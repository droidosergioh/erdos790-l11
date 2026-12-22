#include <algorithm>
#include <array>
#include <cinttypes>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <limits>
#include <set>
#include <utility>
#include <vector>

#ifdef _OPENMP
#include <omp.h>
#endif

namespace {

__extension__ using i128 = __int128;

constexpr int MAX_K = 7;
constexpr int MAX_M = MAX_K - 1;
constexpr int MAX_N = 24;
constexpr int MAX_FORMS = 256;
constexpr int MAX_EQS = 512;

[[noreturn]] inline void fatal_error(const char* msg) {
    std::fprintf(stderr, "FATAL: %s\n", msg);
    std::abort();
}

inline int64_t safe_add(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_add_overflow(a, b, &r)) fatal_error("int64 addition overflow");
    return r;
}

inline int64_t safe_sub(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_sub_overflow(a, b, &r)) fatal_error("int64 subtraction overflow");
    return r;
}

inline int64_t safe_mul(int64_t a, int64_t b) {
    int64_t r = 0;
    if (__builtin_mul_overflow(a, b, &r)) fatal_error("int64 multiplication overflow");
    return r;
}

inline int64_t safe_neg(int64_t a) {
    if (a == std::numeric_limits<int64_t>::min()) fatal_error("int64 negation overflow");
    return -a;
}

inline uint64_t safe_abs_u64(int64_t a) {
    if (a >= 0) return static_cast<uint64_t>(a);
    return static_cast<uint64_t>(-(a + 1)) + 1ULL;
}

inline int64_t safe_i128_to_i64(i128 v) {
    if (v < static_cast<i128>(std::numeric_limits<int64_t>::min()) ||
        v > static_cast<i128>(std::numeric_limits<int64_t>::max())) {
        fatal_error("i128 to int64 overflow");
    }
    return static_cast<int64_t>(v);
}

inline uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

inline uint64_t splitmix64(uint64_t x) {
    x += 0x9e3779b97f4a7c15ULL;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebULL;
    return x ^ (x >> 31);
}

// Normalizes v[0..len-1] by dividing by gcd and making the first nonzero entry > 0.
// Returns false iff v is the zero vector.
inline bool normalize_vec(int64_t* v, int len) {
    uint64_t g = 0;
    int first = -1;
    for (int i = 0; i < len; ++i) {
        if (v[i] != 0) {
            if (first == -1) first = i;
            g = gcd_u64(g, safe_abs_u64(v[i]));
        }
    }
    if (first == -1) return false;
    bool flip = (v[first] < 0);
    for (int i = 0; i < len; ++i) {
        if (v[i] == 0) continue;
        uint64_t mag = safe_abs_u64(v[i]) / g;
        if (mag > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
            fatal_error("normalize_vec overflow");
        }
        int64_t val = static_cast<int64_t>(mag);
        bool is_neg = (v[i] < 0) ^ flip;
        v[i] = is_neg ? -val : val;
    }
    return true;
}

struct Vec {
    std::array<int64_t, MAX_M> c{};
    bool operator==(const Vec& o) const { return c == o.c; }
    bool operator!=(const Vec& o) const { return c != o.c; }
    bool operator<(const Vec& o) const { return c < o.c; }
};

struct Basis {
    int64_t p[MAX_M][MAX_M]{};
};

struct EqSpec {
    uint8_t lhs;
    uint8_t rhs;
};

using SubIdx = std::array<uint8_t, MAX_K>;

struct BranchCand {
    Vec w;
    EqSpec eq;
};

struct RootTask {
    std::array<Vec, MAX_M> E{};
    int k = 0;
    std::array<int, MAX_N> S{};
    int s = 0;
    std::vector<int> C;
    std::vector<SubIdx> unsat;
    std::vector<Vec> forb;
    int d = 0;
};

struct ThreadCtx {
    std::set<std::vector<int64_t>> sols;
    bool has_family = false;
    int family_dim = 0;
};

struct Solver {
    int K = 0;
    int N = 0;
    int M = 0; // K - 1
    int R = 0; // N - M
    int num_forms = 0;

    std::vector<EqSpec> eqs_K;
    std::vector<EqSpec> eqs_M;
    std::vector<Vec> forms;     // F: candidate forms (size num_forms)
    std::vector<Vec> all_forms; // 0..M-1 are basis e_i, M..M+num_forms-1 are forms
    std::vector<std::vector<int>> perm_form; // S_M action on 0..num_forms-1

    static int64_t factorial(int n) {
        int64_t res = 1;
        for (int i = 2; i <= n; ++i) res *= i;
        return res;
    }

    static std::vector<EqSpec> build_eqs(int k) {
        std::vector<EqSpec> res;
        int lim = 1 << k;
        for (int lhs = 0; lhs < k; ++lhs) {
            int lbit = 1 << lhs;
            for (int mask = 0; mask < lim; ++mask) {
                if ((mask & lbit) != 0) continue;
                if (__builtin_popcount(static_cast<unsigned>(mask)) >= 2) {
                    res.push_back(EqSpec{static_cast<uint8_t>(lhs), static_cast<uint8_t>(mask)});
                }
            }
        }
        return res;
    }

    void init(int k_in, int n_in) {
        K = k_in;
        N = n_in;
        M = K - 1;
        R = N - M;

        eqs_K = build_eqs(K);
        eqs_M = build_eqs(M);
        if (static_cast<int>(eqs_K.size()) > MAX_EQS) {
            fatal_error("eqs_K exceeds MAX_EQS");
        }

        // Generate all candidate linear forms F in {-1, 0, 1}^M
        struct FormMeta {
            Vec v;
            int64_t orbit_size;
            int weight;
        };
        std::vector<FormMeta> raw;
        int lim = 1 << M;
        int64_t mfact = factorial(M);

        // Type 1: sum_{j in T} b_j, |T| >= 2
        for (int mask = 0; mask < lim; ++mask) {
            int pc = __builtin_popcount(static_cast<unsigned>(mask));
            if (pc < 2) continue;
            Vec v{};
            for (int j = 0; j < M; ++j) {
                if (mask & (1 << j)) v.c[j] = 1;
            }
            int64_t orb = mfact / (factorial(pc) * factorial(M - pc));
            raw.push_back(FormMeta{v, orb, pc});
        }

        // Type 2: b_i - sum_{j in T'} b_j, i not in T', |T'| >= 1
        for (int i = 0; i < M; ++i) {
            int ibit = 1 << i;
            for (int mask = 1; mask < lim; ++mask) {
                if (mask & ibit) continue;
                int nc = __builtin_popcount(static_cast<unsigned>(mask));
                Vec v{};
                v.c[i] = 1;
                for (int j = 0; j < M; ++j) {
                    if (mask & (1 << j)) v.c[j] = -1;
                }
                int64_t orb = mfact / (factorial(nc) * factorial(M - 1 - nc));
                raw.push_back(FormMeta{v, orb, 1 + nc});
            }
        }

        // Sort F: smallest S_M-orbit first, highest weight first, then lexicographical.
        std::sort(raw.begin(), raw.end(), [](const FormMeta& a, const FormMeta& b) {
            if (a.orbit_size != b.orbit_size) return a.orbit_size < b.orbit_size;
            if (a.weight != b.weight) return a.weight > b.weight;
            return a.v < b.v;
        });

        num_forms = static_cast<int>(raw.size());
        if (num_forms > MAX_FORMS) fatal_error("num_forms exceeds MAX_FORMS");

        forms.resize(num_forms);
        for (int i = 0; i < num_forms; ++i) forms[i] = raw[i].v;

        // Build all_forms: 0..M-1 = standard basis, M..M+num_forms-1 = forms
        all_forms.resize(M + num_forms);
        for (int i = 0; i < M; ++i) {
            Vec e{};
            e.c[i] = 1;
            all_forms[i] = e;
        }
        for (int i = 0; i < num_forms; ++i) {
            all_forms[M + i] = forms[i];
        }

        // Build S_M permutation action on 0..num_forms-1
        std::vector<int> perm(M);
        for (int i = 0; i < M; ++i) perm[i] = i;
        do {
            std::vector<int> map_f(num_forms, -1);
            for (int fi = 0; fi < num_forms; ++fi) {
                Vec pf{};
                for (int j = 0; j < M; ++j) pf.c[j] = forms[fi].c[perm[j]];
                int found = -1;
                for (int fj = 0; fj < num_forms; ++fj) {
                    if (forms[fj] == pf) {
                        found = fj;
                        break;
                    }
                }
                if (found == -1) fatal_error("S_M action closure failure");
                map_f[fi] = found;
            }
            perm_form.push_back(std::move(map_f));
        } while (std::next_permutation(perm.begin(), perm.end()));
    }

    // Exact fraction-free Bareiss-Jordan nullspace of full-row-rank k x M matrix E.
    // Produces d = M - k linearly independent primitive integer basis columns in P.
    void compute_nullspace(const std::array<Vec, MAX_M>& E, int k, Basis& P) const {
        int d = M - k;
        for (int r = 0; r < M; ++r)
            for (int c = 0; c < M; ++c)
                P.p[r][c] = 0;

        if (k == 0) {
            for (int i = 0; i < M; ++i) P.p[i][i] = 1;
            return;
        }

        int64_t A[MAX_M][MAX_M]{};
        for (int r = 0; r < k; ++r)
            for (int c = 0; c < M; ++c)
                A[r][c] = E[r].c[c];

        int piv_col[MAX_M]{};
        bool is_piv[MAX_M]{};
        int64_t prev_piv = 1;

        auto check_bound = [](int64_t x) {
            constexpr int64_t LIM = (1LL << 60);
            if (x < -LIM || x > LIM) fatal_error("Bareiss intermediate bound exceeded");
        };

        for (int r = 0; r < k; ++r) {
            int best_r = -1;
            int best_c = -1;
            uint64_t best_abs = UINT64_MAX;
            for (int c = 0; c < M; ++c) {
                if (is_piv[c]) continue;
                for (int i = r; i < k; ++i) {
                    if (A[i][c] != 0) {
                        uint64_t av = safe_abs_u64(A[i][c]);
                        if (av < best_abs) {
                            best_abs = av;
                            best_r = i;
                            best_c = c;
                        }
                    }
                }
            }
            if (best_r == -1) fatal_error("rank deficiency in compute_nullspace");
            if (best_r != r) {
                for (int c = 0; c < M; ++c) std::swap(A[r][c], A[best_r][c]);
            }
            piv_col[r] = best_c;
            is_piv[best_c] = true;
            int64_t p = A[r][best_c];
            check_bound(p);
            for (int j = 0; j < M; ++j) check_bound(A[r][j]);

            for (int i = 0; i < k; ++i) {
                if (i == r) continue;
                int64_t f = A[i][best_c];
                check_bound(f);
                for (int j = 0; j < M; ++j) {
                    check_bound(A[i][j]);
                    i128 num = static_cast<i128>(p) * static_cast<i128>(A[i][j])
                             - static_cast<i128>(f) * static_cast<i128>(A[r][j]);
                    if (num % static_cast<i128>(prev_piv) != 0) {
                        fatal_error("inexact Bareiss-Jordan division");
                    }
                    A[i][j] = safe_i128_to_i64(num / static_cast<i128>(prev_piv));
                }
            }
            prev_piv = p;
        }

        int free_col[MAX_M]{};
        int n_free = 0;
        for (int c = 0; c < M; ++c) {
            if (!is_piv[c]) free_col[n_free++] = c;
        }
        if (n_free != d) fatal_error("nullspace dimension mismatch");

        for (int col = 0; col < d; ++col) {
            int fc = free_col[col];
            int64_t v[MAX_M]{};
            v[fc] = prev_piv;
            for (int r = 0; r < k; ++r) {
                v[piv_col[r]] = safe_neg(A[r][fc]);
            }
            if (!normalize_vec(v, M)) fatal_error("zero nullspace vector");
            for (int j = 0; j < M; ++j) P.p[j][col] = v[j];
        }

        // Runtime exactness verification: E * P == 0
        for (int r = 0; r < k; ++r) {
            for (int col = 0; col < d; ++col) {
                int64_t dot = 0;
                for (int j = 0; j < M; ++j) {
                    dot = safe_add(dot, safe_mul(E[r].c[j], P.p[j][col]));
                }
                if (dot != 0) fatal_error("nullspace verification E*P == 0 failed");
            }
        }
    }

    inline Vec restrict_form(const Vec& f, const Basis& P, int d) const {
        Vec res{};
        for (int j = 0; j < M; ++j) {
            int64_t coeff = f.c[j];
            if (coeff == 0) continue;
            if (coeff == 1) {
                for (int c = 0; c < d; ++c) res.c[c] = safe_add(res.c[c], P.p[j][c]);
            } else if (coeff == -1) {
                for (int c = 0; c < d; ++c) res.c[c] = safe_sub(res.c[c], P.p[j][c]);
            } else {
                for (int c = 0; c < d; ++c) {
                    res.c[c] = safe_add(res.c[c], safe_mul(coeff, P.p[j][c]));
                }
            }
        }
        return res;
    }

    inline int64_t eval_form_1d(const Vec& f, const Vec& b) const {
        int64_t res = 0;
        for (int j = 0; j < M; ++j) {
            int64_t coeff = f.c[j];
            if (coeff == 0) continue;
            if (coeff == 1) res = safe_add(res, b.c[j]);
            else if (coeff == -1) res = safe_sub(res, b.c[j]);
            else res = safe_add(res, safe_mul(coeff, b.c[j]));
        }
        return res;
    }

    inline int64_t dot_vec(const Vec& a, const Vec& b, int len) const {
        int64_t res = 0;
        for (int j = 0; j < len; ++j) {
            res = safe_add(res, safe_mul(a.c[j], b.c[j]));
        }
        return res;
    }

    static inline bool check_subset_fails_on_V(
        const Vec* vals, int k_size, int d, const std::vector<EqSpec>& eqs)
    {
        if (eqs.empty()) return false;
        Vec ss[1 << MAX_K];
        ss[0] = Vec{};
        int lim = 1 << k_size;
        for (int mask = 1; mask < lim; ++mask) {
            int bit = __builtin_ctz(static_cast<unsigned>(mask));
            int prev = mask ^ (1 << bit);
            for (int c = 0; c < d; ++c) {
                ss[mask].c[c] = safe_add(ss[prev].c[c], vals[bit].c[c]);
            }
        }
        for (const auto& eq : eqs) {
            bool equal = true;
            for (int c = 0; c < d; ++c) {
                if (ss[eq.rhs].c[c] != vals[eq.lhs].c[c]) {
                    equal = false;
                    break;
                }
            }
            if (equal) return true;
        }
        return false;
    }

    static inline bool fails_concrete(
        const int64_t* vals, int k_size, const std::vector<EqSpec>& eqs)
    {
        if (eqs.empty()) return false;
        int64_t ss[1 << MAX_K];
        ss[0] = 0;
        int lim = 1 << k_size;
        for (int mask = 1; mask < lim; ++mask) {
            int bit = __builtin_ctz(static_cast<unsigned>(mask));
            ss[mask] = safe_add(ss[mask ^ (1 << bit)], vals[bit]);
        }
        for (const auto& eq : eqs) {
            if (ss[eq.rhs] == vals[eq.lhs]) return true;
        }
        return false;
    }

    // Independent brute-force verifier on every reported solution.
    void verify_solution_independent(const std::vector<int64_t>& sol) const {
        if (static_cast<int>(sol.size()) != N) fatal_error("verify: wrong size");
        uint64_t g = 0;
        for (int i = 0; i < N; ++i) {
            g = gcd_u64(g, safe_abs_u64(sol[i]));
            if (i > 0 && sol[i] <= sol[i - 1]) fatal_error("verify: not strictly increasing");
        }
        if (g != 1) fatal_error("verify: not primitive");

        int comb[MAX_K];
        for (int i = 0; i < K; ++i) comb[i] = i;
        int lim = 1 << K;
        while (true) {
            int64_t sub[MAX_K];
            for (int i = 0; i < K; ++i) sub[i] = sol[comb[i]];
            int64_t ss[1 << MAX_K];
            ss[0] = 0;
            for (int mask = 1; mask < lim; ++mask) {
                int bit = __builtin_ctz(static_cast<unsigned>(mask));
                ss[mask] = safe_add(ss[mask ^ (1 << bit)], sub[bit]);
            }
            bool bad = false;
            for (int lhs = 0; lhs < K && !bad; ++lhs) {
                int lbit = 1 << lhs;
                for (int mask = 1; mask < lim; ++mask) {
                    if ((mask & lbit) != 0) continue;
                    if (__builtin_popcount(static_cast<unsigned>(mask)) >= 2 &&
                        ss[mask] == sub[lhs]) {
                        bad = true;
                        break;
                    }
                }
            }
            if (!bad) fatal_error("verify: candidate solution has a sum-free K-subset!");

            int pos = K - 1;
            while (pos >= 0 && comb[pos] == N - K + pos) --pos;
            if (pos < 0) break;
            ++comb[pos];
            for (int j = pos + 1; j < K; ++j) comb[j] = comb[j - 1] + 1;
        }
    }

    void record_solution(const int64_t* vals, ThreadCtx& ctx) const {
        std::vector<int64_t> u(N);
        uint64_t g = 0;
        for (int i = 0; i < N; ++i) {
            u[i] = vals[i];
            g = gcd_u64(g, safe_abs_u64(u[i]));
        }
        if (g == 0) fatal_error("record_solution: all-zero set");
        for (int i = 0; i < N; ++i) {
            if (u[i] == 0) continue;
            uint64_t mag = safe_abs_u64(u[i]) / g;
            if (mag > static_cast<uint64_t>(std::numeric_limits<int64_t>::max())) {
                fatal_error("record_solution: magnitude overflow");
            }
            int64_t v = static_cast<int64_t>(mag);
            u[i] = (u[i] < 0) ? -v : v;
        }
        std::sort(u.begin(), u.end());

        std::vector<int64_t> neg_u(N);
        for (int i = 0; i < N; ++i) {
            neg_u[i] = safe_neg(u[N - 1 - i]);
        }
        const std::vector<int64_t>& canon = (neg_u > u) ? neg_u : u;

        if (ctx.sols.find(canon) == ctx.sols.end()) {
            verify_solution_independent(canon);
            ctx.sols.insert(canon);
        }
    }

    // If u_vals[0..M-1] is sum-free, keeps only y in cand[0..n_cand-1] such that
    // u_vals U {y} is NOT sum-free (i.e., y in F(u_vals)). Assumes cand disjoint from u_vals.
    inline void filter_cand_if_sumfree(
        const int64_t* u_vals, int64_t* cand, int& n_cand) const
    {
        int64_t u_ss[1 << MAX_M];
        u_ss[0] = 0;
        int lim = 1 << M;
        for (int mask = 1; mask < lim; ++mask) {
            int bit = __builtin_ctz(static_cast<unsigned>(mask));
            u_ss[mask] = safe_add(u_ss[mask ^ (1 << bit)], u_vals[bit]);
        }
        for (const auto& eq : eqs_M) {
            if (u_ss[eq.rhs] == u_vals[eq.lhs]) return; // u_vals is not sum-free
        }

        int64_t kill_vals[MAX_FORMS];
        int nk = 0;
        uint64_t bloom0 = 0, bloom1 = 0;
        auto add_kill = [&](int64_t v) {
            kill_vals[nk++] = v;
            uint64_t h = splitmix64(static_cast<uint64_t>(v));
            unsigned b = static_cast<unsigned>(h & 127ULL);
            if (b < 64) bloom0 |= (1ULL << b);
            else bloom1 |= (1ULL << (b - 64));
        };

        for (int mask = 1; mask < lim; ++mask) {
            if (__builtin_popcount(static_cast<unsigned>(mask)) >= 2) {
                add_kill(u_ss[mask]);
            }
        }
        for (int j = 0; j < M; ++j) {
            int jbit = 1 << j;
            for (int mask = 1; mask < lim; ++mask) {
                if ((mask & jbit) == 0) {
                    add_kill(safe_sub(u_vals[j], u_ss[mask]));
                }
            }
        }

        int w = 0;
        for (int ci = 0; ci < n_cand; ++ci) {
            int64_t y = cand[ci];
            uint64_t h = splitmix64(static_cast<uint64_t>(y));
            unsigned b = static_cast<unsigned>(h & 127ULL);
            bool maybe = (b < 64) ? (((bloom0 >> b) & 1ULL) != 0)
                                  : (((bloom1 >> (b - 64)) & 1ULL) != 0);
            if (!maybe) continue;
            for (int ki = 0; ki < nk; ++ki) {
                if (kill_vals[ki] == y) {
                    cand[w++] = y;
                    break;
                }
            }
        }
        n_cand = w;
    }

    // Exact 1D completion: cur[0..s-1] has no sum-free K-subset, and every y in cand[0..n_cand-1]
    // is distinct from cur and satisfies cur U {y} has no sum-free K-subset.
    void extend_d1(
        int64_t* cur, int s, const int64_t* cand, int n_cand, ThreadCtx& ctx) const
    {
        int need = N - s;
        if (need == 0) {
            record_solution(cur, ctx);
            return;
        }
        int max_idx = n_cand - need;
        for (int idx = 0; idx <= max_idx; ++idx) {
            int64_t y = cand[idx];
            cur[s] = y;
            if (s + 1 == N) {
                record_solution(cur, ctx);
                continue;
            }
            int64_t next_cand[MAX_FORMS];
            int n_next = 0;
            for (int j = idx + 1; j < n_cand; ++j) {
                next_cand[n_next++] = cand[j];
            }
            // Filter next_cand by all sum-free M-subsets of cur[0..s] containing cur[s] = y.
            int r_sub = M - 1; // >= 1 since K >= 3
            int comb[MAX_K];
            for (int i = 0; i < r_sub; ++i) comb[i] = i;
            while (true) {
                int64_t u_vals[MAX_M];
                for (int i = 0; i < r_sub; ++i) u_vals[i] = cur[comb[i]];
                u_vals[r_sub] = y;
                filter_cand_if_sumfree(u_vals, next_cand, n_next);
                if (s + 1 + n_next < N) break;

                int pos = r_sub - 1;
                while (pos >= 0 && comb[pos] == s - r_sub + pos) --pos;
                if (pos < 0) break;
                ++comb[pos];
                for (int j = pos + 1; j < r_sub; ++j) comb[j] = comb[j - 1] + 1;
            }
            if (s + 1 + n_next >= N) {
                extend_d1(cur, s + 1, next_cand, n_next, ctx);
            }
        }
    }

    // 1D base case: b is primitive in Z^M, S_vals[0..s-1] are distinct, B = S_vals[0..M-1] is
    // sum-free, and every K-subset of S_vals already fails.
    void solve_d1(
        const Vec& b, const int64_t* S_vals, int s,
        const std::vector<int>& C_prime, ThreadCtx& ctx) const
    {
        if (s == N) {
            record_solution(S_vals, ctx);
            return;
        }
        int64_t cand[MAX_FORMS];
        int n_cand = 0;
        for (int fidx : C_prime) {
            int64_t val = eval_form_1d(all_forms[fidx], b);
            bool dup = false;
            for (int i = 0; i < s; ++i) {
                if (S_vals[i] == val) { dup = true; break; }
            }
            if (dup) continue;
            for (int i = 0; i < n_cand; ++i) {
                if (cand[i] == val) { dup = true; break; }
            }
            if (!dup) cand[n_cand++] = val;
        }
        if (s + n_cand < N) return;

        // Filter cand by all sum-free M-subsets of S_vals except B = {0..M-1}
        // (every element of cand already kills B U {y} by construction of F).
        int comb[MAX_K];
        for (int i = 0; i < M; ++i) comb[i] = i;
        bool is_B = true;
        while (true) {
            if (!is_B) {
                int64_t u_vals[MAX_M];
                for (int i = 0; i < M; ++i) u_vals[i] = S_vals[comb[i]];
                filter_cand_if_sumfree(u_vals, cand, n_cand);
                if (s + n_cand < N) return;
            }
            is_B = false;

            int pos = M - 1;
            while (pos >= 0 && comb[pos] == s - M + pos) --pos;
            if (pos < 0) break;
            ++comb[pos];
            for (int j = pos + 1; j < M; ++j) comb[j] = comb[j - 1] + 1;
        }

        int64_t cur[MAX_N];
        for (int i = 0; i < s; ++i) cur[i] = S_vals[i];
        extend_d1(cur, s, cand, n_cand, ctx);
    }

    // Main recursive subspace solver (d = M - k >= 2).
    // When out_tasks != nullptr, expands top-level nodes into balanced tasks.
    void solve(
        const std::array<Vec, MAX_M>& E, int k,
        const std::array<int, MAX_N>& S, int s,
        const std::vector<int>& C,
        const std::vector<SubIdx>& unsat,
        const std::vector<Vec>& forb,
        ThreadCtx& ctx,
        int expand_depth,
        std::vector<RootTask>* out_tasks) const
    {
        int d = M - k;
        if (out_tasks != nullptr && (d < M || expand_depth == 0)) {
            out_tasks->push_back(RootTask{E, k, S, s, C, unsat, forb, d});
            return;
        }

        Basis P;
        compute_nullspace(E, k, P);

        // Step A: restrict S to V, validate B sum-free, S distinct, and forbidden_eqs nonzero.
        Vec S_d[MAX_N];
        for (int i = 0; i < s; ++i) {
            S_d[i] = restrict_form(all_forms[S[i]], P, d);
        }
        if (check_subset_fails_on_V(S_d, M, d, eqs_M)) return;

        for (int i = 0; i < s; ++i) {
            for (int j = i + 1; j < s; ++j) {
                if (S_d[i] == S_d[j]) return;
            }
        }

        std::vector<Vec> forb_d;
        forb_d.reserve(forb.size());
        for (const auto& feq : forb) {
            Vec w = restrict_form(feq, P, d);
            if (!normalize_vec(w.c.data(), d)) return; // feq vanishes identically on V
            forb_d.push_back(w);
        }

        // Filter and deduplicate C on V.
        std::vector<int> C_prime;
        std::vector<Vec> C_d;
        C_prime.reserve(C.size());
        C_d.reserve(C.size());
        for (int fidx : C) {
            Vec v = restrict_form(all_forms[fidx], P, d);
            bool dup = false;
            for (int i = 0; i < s; ++i) {
                if (S_d[i] == v) { dup = true; break; }
            }
            if (dup) continue;
            for (const auto& cv : C_d) {
                if (cv == v) { dup = true; break; }
            }
            if (!dup) {
                C_prime.push_back(fidx);
                C_d.push_back(v);
            }
        }
        if (s + static_cast<int>(C_prime.size()) < N) return;

        // Filter unsat to those K-subsets that still do not fail identically on V.
        std::vector<SubIdx> rem_unsat;
        rem_unsat.reserve(unsat.size());
        for (const auto& sub : unsat) {
            Vec tvals[MAX_K];
            for (int t = 0; t < K; ++t) tvals[t] = S_d[sub[t]];
            if (!check_subset_fails_on_V(tvals, K, d, eqs_K)) {
                rem_unsat.push_back(sub);
            }
        }

        // Subcase C2: all K-subsets of S fail identically on V (with d >= 2).
        if (rem_unsat.empty()) {
            if (s == N) {
                ctx.has_family = true;
                if (d > ctx.family_dim) ctx.family_dim = d;
                return;
            }
            int max_ci = static_cast<int>(C_prime.size()) - (N - s);
            for (int ci = 0; ci <= max_ci; ++ci) {
                auto S_next = S;
                S_next[s] = C_prime[ci];
                std::vector<int> C_next(C_prime.begin() + ci + 1, C_prime.end());

                // Build new unsatisfied K-subsets containing index s (skipping B U {s}).
                std::vector<SubIdx> new_unsat;
                int comb[MAX_K];
                for (int i = 0; i < M; ++i) comb[i] = i;
                bool is_B = true;
                while (true) {
                    if (!is_B) {
                        Vec tvals[MAX_K];
                        SubIdx sub{};
                        for (int i = 0; i < M; ++i) {
                            sub[i] = static_cast<uint8_t>(comb[i]);
                            tvals[i] = S_d[comb[i]];
                        }
                        sub[M] = static_cast<uint8_t>(s);
                        tvals[M] = C_d[ci];
                        if (!check_subset_fails_on_V(tvals, K, d, eqs_K)) {
                            new_unsat.push_back(sub);
                        }
                    }
                    is_B = false;

                    int pos = M - 1;
                    while (pos >= 0 && comb[pos] == s - M + pos) --pos;
                    if (pos < 0) break;
                    ++comb[pos];
                    for (int j = pos + 1; j < M; ++j) comb[j] = comb[j - 1] + 1;
                }

                solve(E, k, S_next, s + 1, C_next, new_unsat, forb, ctx,
                      expand_depth > 0 ? expand_depth - 1 : 0, out_tasks);
            }
            return;
        }

        // Subcase C1 at d == 2: fast 1D line intersection accelerator.
        if (d == 2) {
            const SubIdx& T1 = rem_unsat[0];
            int64_t ss0[1 << MAX_K];
            int64_t ss1[1 << MAX_K];
            ss0[0] = 0;
            ss1[0] = 0;
            int lim = 1 << K;
            for (int mask = 1; mask < lim; ++mask) {
                int bit = __builtin_ctz(static_cast<unsigned>(mask));
                int prev = mask ^ (1 << bit);
                ss0[mask] = safe_add(ss0[prev], S_d[T1[bit]].c[0]);
                ss1[mask] = safe_add(ss1[prev], S_d[T1[bit]].c[1]);
            }

            std::pair<int64_t, int64_t> seen_dirs[MAX_EQS];
            int n_seen = 0;
            int n_rem = static_cast<int>(rem_unsat.size());

            for (const auto& eq : eqs_K) {
                int64_t alpha = safe_sub(ss0[eq.rhs], S_d[T1[eq.lhs]].c[0]);
                int64_t beta = safe_sub(ss1[eq.rhs], S_d[T1[eq.lhs]].c[1]);
                int64_t u = safe_neg(beta);
                int64_t v = alpha;

                // Fast concrete filter on remaining unsatisfied K-subsets before gcd/lifting.
                bool all_fail = true;
                for (int ri = 1; ri < n_rem; ++ri) {
                    const SubIdx& sub = rem_unsat[ri];
                    int64_t tvals[MAX_K];
                    for (int t = 0; t < K; ++t) {
                        tvals[t] = safe_add(safe_mul(S_d[sub[t]].c[0], u),
                                            safe_mul(S_d[sub[t]].c[1], v));
                    }
                    if (!fails_concrete(tvals, K, eqs_K)) {
                        all_fail = false;
                        break;
                    }
                }
                if (!all_fail) continue;

                int64_t uv[2] = {u, v};
                if (!normalize_vec(uv, 2)) fatal_error("zero direction in d == 2");
                bool seen = false;
                for (int si = 0; si < n_seen; ++si) {
                    if (seen_dirs[si].first == uv[0] && seen_dirs[si].second == uv[1]) {
                        seen = true;
                        break;
                    }
                }
                if (seen) continue;
                seen_dirs[n_seen++] = {uv[0], uv[1]};

                // Lift (uv[0], uv[1]) to primitive vector b in Z^M.
                Vec b{};
                for (int r = 0; r < M; ++r) {
                    b.c[r] = safe_add(safe_mul(P.p[r][0], uv[0]),
                                      safe_mul(P.p[r][1], uv[1]));
                }
                if (!normalize_vec(b.c.data(), M)) fatal_error("zero lifted vector b");

                // Skip points lying on any forbidden hyperplane.
                bool is_forb = false;
                for (const auto& feq : forb) {
                    if (dot_vec(feq, b, M) == 0) {
                        is_forb = true;
                        break;
                    }
                }
                if (is_forb) continue;

                // Evaluate S(b), verify distinctness and sum-freeness of B(b).
                int64_t S_vals[MAX_N];
                for (int i = 0; i < s; ++i) {
                    S_vals[i] = eval_form_1d(all_forms[S[i]], b);
                }
                bool distinct = true;
                for (int i = 0; i < s && distinct; ++i) {
                    for (int j = i + 1; j < s; ++j) {
                        if (S_vals[i] == S_vals[j]) { distinct = false; break; }
                    }
                }
                if (!distinct) continue;
                if (fails_concrete(S_vals, M, eqs_M)) continue;

                solve_d1(b, S_vals, s, C_prime, ctx);
            }
            return;
        }

        // Subcase C1 at d >= 3: build forbidden/invalid hyperplane set and apply MRV.
        std::vector<Vec> bad_set;
        bad_set.reserve(eqs_M.size() + static_cast<size_t>(s * (s - 1) / 2) + forb_d.size());

        // Forbidden equations of B on V
        if (!eqs_M.empty()) {
            Vec b_ss[1 << MAX_M];
            b_ss[0] = Vec{};
            int lim_m = 1 << M;
            for (int mask = 1; mask < lim_m; ++mask) {
                int bit = __builtin_ctz(static_cast<unsigned>(mask));
                int prev = mask ^ (1 << bit);
                for (int c = 0; c < d; ++c) {
                    b_ss[mask].c[c] = safe_add(b_ss[prev].c[c], S_d[bit].c[c]);
                }
            }
            for (const auto& eq : eqs_M) {
                Vec w{};
                for (int c = 0; c < d; ++c) {
                    w.c[c] = safe_sub(b_ss[eq.rhs].c[c], S_d[eq.lhs].c[c]);
                }
                if (!normalize_vec(w.c.data(), d)) fatal_error("unexpected zero B eq");
                bad_set.push_back(w);
            }
        }

        // Pairwise equality hyperplanes of S on V
        for (int i = 0; i < s; ++i) {
            for (int j = i + 1; j < s; ++j) {
                Vec w{};
                for (int c = 0; c < d; ++c) {
                    w.c[c] = safe_sub(S_d[i].c[c], S_d[j].c[c]);
                }
                if (!normalize_vec(w.c.data(), d)) fatal_error("unexpected zero diff eq");
                bad_set.push_back(w);
            }
        }

        // Previously explored sibling hyperplanes
        for (const auto& w : forb_d) bad_set.push_back(w);

        std::sort(bad_set.begin(), bad_set.end());
        bad_set.erase(std::unique(bad_set.begin(), bad_set.end()), bad_set.end());

        // MRV: pick unsatisfied K-subset with fewest distinct valid hyperplanes.
        int best_sub_idx = -1;
        int best_count = MAX_EQS + 1;
        BranchCand best_br[MAX_EQS];

        int n_rem = static_cast<int>(rem_unsat.size());
        int lim_k = 1 << K;
        for (int ri = 0; ri < n_rem; ++ri) {
            const SubIdx& T = rem_unsat[ri];
            Vec ss[1 << MAX_K];
            ss[0] = Vec{};
            for (int mask = 1; mask < lim_k; ++mask) {
                int bit = __builtin_ctz(static_cast<unsigned>(mask));
                int prev = mask ^ (1 << bit);
                for (int c = 0; c < d; ++c) {
                    ss[mask].c[c] = safe_add(ss[prev].c[c], S_d[T[bit]].c[c]);
                }
            }

            BranchCand loc_br[MAX_EQS];
            int n_loc = 0;
            bool exceeded = false;
            for (const auto& eq : eqs_K) {
                Vec w{};
                for (int c = 0; c < d; ++c) {
                    w.c[c] = safe_sub(ss[eq.rhs].c[c], S_d[T[eq.lhs]].c[c]);
                }
                if (!normalize_vec(w.c.data(), d)) fatal_error("unexpected zero unsat eq");
                if (std::binary_search(bad_set.begin(), bad_set.end(), w)) continue;

                bool dup = false;
                for (int li = 0; li < n_loc; ++li) {
                    if (loc_br[li].w == w) { dup = true; break; }
                }
                if (dup) continue;

                loc_br[n_loc++] = BranchCand{w, eq};
                if (n_loc >= best_count) {
                    exceeded = true;
                    break;
                }
            }
            if (exceeded) continue;
            if (n_loc == 0) return; // No valid hyperplane can satisfy T: prune immediately.

            best_sub_idx = ri;
            best_count = n_loc;
            for (int li = 0; li < n_loc; ++li) best_br[li] = loc_br[li];
            if (best_count == 1) break; // Unit propagation.
        }

        const SubIdx& best_T = rem_unsat[best_sub_idx];
        std::vector<SubIdx> child_unsat;
        child_unsat.reserve(rem_unsat.size() - 1);
        for (int ri = 0; ri < n_rem; ++ri) {
            if (ri != best_sub_idx) child_unsat.push_back(rem_unsat[ri]);
        }

        std::vector<Vec> child_forb = forb;
        child_forb.reserve(forb.size() + static_cast<size_t>(best_count));

        for (int bi = 0; bi < best_count; ++bi) {
            // Reconstruct the original-coordinate equation row in [-K, K]^M.
            Vec r_e{};
            const EqSpec& eq = best_br[bi].eq;
            for (int j = 0; j < K; ++j) {
                if (eq.rhs & (1 << j)) {
                    const Vec& fj = all_forms[S[best_T[j]]];
                    for (int c = 0; c < M; ++c) {
                        r_e.c[c] = safe_add(r_e.c[c], fj.c[c]);
                    }
                }
            }
            {
                const Vec& fl = all_forms[S[best_T[eq.lhs]]];
                for (int c = 0; c < M; ++c) {
                    r_e.c[c] = safe_sub(r_e.c[c], fl.c[c]);
                }
            }
            if (!normalize_vec(r_e.c.data(), M)) fatal_error("zero reconstructed equation");

            auto child_E = E;
            child_E[k] = r_e;
            solve(child_E, k + 1, S, s, C_prime, child_unsat, child_forb, ctx,
                  expand_depth > 0 ? expand_depth - 1 : 0, out_tasks);

            // Disjoint partition: subsequent branches exclude r_e == 0.
            child_forb.push_back(r_e);
        }
    }

    bool is_lex_min_seed(const int* seed, int t0) const {
        int mapped[4];
        for (const auto& pf : perm_form) {
            for (int i = 0; i < t0; ++i) mapped[i] = pf[seed[i]];
            std::sort(mapped, mapped + t0);
            for (int i = 0; i < t0; ++i) {
                if (mapped[i] < seed[i]) return false;
                if (mapped[i] > seed[i]) break;
            }
        }
        return true;
    }

    void gen_seeds_rec(
        int depth, int start, int t0, int max_last,
        int* cur_seed, std::vector<std::array<int, 3>>& seeds) const
    {
        if (depth == t0) {
            if (is_lex_min_seed(cur_seed, t0)) {
                std::array<int, 3> arr{};
                for (int i = 0; i < t0; ++i) arr[i] = cur_seed[i];
                seeds.push_back(arr);
            }
            return;
        }
        int remaining = t0 - 1 - depth;
        int limit = max_last - remaining;
        for (int idx = start; idx <= limit; ++idx) {
            cur_seed[depth] = idx;
            gen_seeds_rec(depth + 1, idx + 1, t0, max_last, cur_seed, seeds);
        }
    }

    void run() const {
        int t0 = std::min(R, 3);
        int max_last = num_forms - 1 - (R - t0);
        std::vector<std::array<int, 3>> seeds;
        if (max_last >= t0 - 1) {
            int cur_seed[3] = {};
            gen_seeds_rec(0, 0, t0, max_last, cur_seed, seeds);
        }

        // Expand top-level seeds into balanced parallel tasks.
        std::vector<RootTask> tasks;
        ThreadCtx global_ctx;
        Basis id_P;
        std::array<Vec, MAX_M> empty_E{};
        compute_nullspace(empty_E, 0, id_P);
        std::vector<Vec> empty_forb;

        int expand_depth = (M >= 3) ? 2 : 0;
        for (const auto& seed : seeds) {
            std::array<int, MAX_N> S{};
            for (int i = 0; i < M; ++i) S[i] = i;
            for (int i = 0; i < t0; ++i) S[M + i] = M + seed[i];
            int s = M + t0;

            std::vector<int> C;
            for (int j = seed[t0 - 1] + 1; j < num_forms; ++j) {
                C.push_back(M + j);
            }

            // Collect initial K-subsets of S that do not fail identically on Q^M.
            std::vector<SubIdx> unsat;
            int comb[MAX_K];
            for (int i = 0; i < K; ++i) comb[i] = i;
            while (true) {
                SubIdx sub{};
                Vec tvals[MAX_K];
                for (int i = 0; i < K; ++i) {
                    sub[i] = static_cast<uint8_t>(comb[i]);
                    tvals[i] = all_forms[S[comb[i]]];
                }
                if (!check_subset_fails_on_V(tvals, K, M, eqs_K)) {
                    unsat.push_back(sub);
                }
                int pos = K - 1;
                while (pos >= 0 && comb[pos] == s - K + pos) --pos;
                if (pos < 0) break;
                ++comb[pos];
                for (int j = pos + 1; j < K; ++j) comb[j] = comb[j - 1] + 1;
            }

            solve(empty_E, 0, S, s, C, unsat, empty_forb, global_ctx, expand_depth, &tasks);
        }

        // Schedule higher-dimensional (heavier) tasks first for optimal tail load balance.
        std::stable_sort(tasks.begin(), tasks.end(), [](const RootTask& a, const RootTask& b) {
            return a.d > b.d;
        });

        int n_tasks = static_cast<int>(tasks.size());
        #pragma omp parallel
        {
            ThreadCtx local_ctx;
            #pragma omp for schedule(dynamic, 1)
            for (int ti = 0; ti < n_tasks; ++ti) {
                const auto& t = tasks[ti];
                solve(t.E, t.k, t.S, t.s, t.C, t.unsat, t.forb, local_ctx, 0, nullptr);
            }
            #pragma omp critical
            {
                for (const auto& sol : local_ctx.sols) {
                    global_ctx.sols.insert(sol);
                }
                if (local_ctx.has_family) {
                    global_ctx.has_family = true;
                    if (local_ctx.family_dim > global_ctx.family_dim) {
                        global_ctx.family_dim = local_ctx.family_dim;
                    }
                }
            }
        }

        if (global_ctx.has_family) {
            std::fprintf(stderr,
                         "INFINITE_FAMILY detected (max dim=%d): infinitely many non-proportional solutions exist.\n",
                         global_ctx.family_dim);
        }
        for (const auto& sol : global_ctx.sols) {
            std::printf("SOL");
            for (int64_t x : sol) std::printf(" %" PRId64, x);
            std::printf("\n");
        }
        std::printf("DONE count=%zu\n", global_ctx.sols.size());
    }
};

bool parse_int(const char* s, int& out) {
    if (!s || *s == '\0') return false;
    char* end = nullptr;
    long v = std::strtol(s, &end, 10);
    if (*end != '\0' || v < std::numeric_limits<int>::min() || v > std::numeric_limits<int>::max()) {
        return false;
    }
    out = static_cast<int>(v);
    return true;
}

} // namespace

int main(int argc, char** argv) {
    int K = 0, N = 0;
    if (argc != 3 || !parse_int(argv[1], K) || !parse_int(argv[2], N)) {
        std::fprintf(stderr, "Usage: %s K N\n", argc > 0 ? argv[0] : "./a.out");
        return 1;
    }
    if (K < 3 || K > MAX_K || N < K || N > MAX_N) {
        std::fprintf(stderr, "Invalid parameters: require 3 <= K <= %d and K <= N <= %d\n",
                     MAX_K, MAX_N);
        return 1;
    }

    Solver solver;
    solver.init(K, N);
    solver.run();
    return 0;
}
