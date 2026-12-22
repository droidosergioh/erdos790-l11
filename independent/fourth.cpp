#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <unordered_map>
#include <vector>

using V = std::array<int, 4>;
using Space = std::vector<V>;
using Row = std::vector<int>;
using Clauses = std::vector<const Row*>;
using Sets = std::set<Row>;
using Mask = std::uint64_t;

const Space identity{{1,0,0,0},{0,1,0,0},{0,0,1,0},{0,0,0,1}};
const V place{1,16,256,4096};
constexpr int max_code = 5 * (1+16+256+4096);

int dot(const V& a, const V& b) {
    return std::inner_product(a.begin(), a.end(), b.begin(), 0);
}

template<class Array> Array primitive(Array a) {
    int g = 0, sign = 0;
    for (int x : a) {
        g = std::gcd(g, x);
        if (!sign && x) sign = x < 0 ? -1 : 1;
    }
    if (g) for (int& x : a) x /= sign * g;
    return a;
}

bool free4(const V& s) {
    for (int i=0; i<4; ++i) {
        int a=s[i], b=s[(i+1)%4], c=s[(i+2)%4], d=s[(i+3)%4];
        if (a==b+c || a==b+d || a==c+d || a==b+c+d) return false;
    }
    return true;
}

struct Search {
    std::vector<V> forms = identity;
    Row code;
    std::array<V, max_code+1> coefficient{};
    std::array<int, max_code+1> decoded{};
    std::unordered_map<unsigned, Row> rows;
    std::set<std::array<int,6>> seen_planes;
    std::set<V> seen_lines;
    std::array<long long,5> nodes{};
    Row answer;

    Search() {
        for (int m=1; m<16; ++m) {
            V a{};
            for (int i=0; i<4; ++i) a[i]=(m>>i)&1;
            if (std::popcount(unsigned(m))>=2) forms.push_back(a);
            for (int i=0; i<4; ++i) if (!a[i]) {
                V b=a;
                for (int& x : b) x=-x;
                b[i]=1;
                forms.push_back(b);
            }
        }
        for (const V& f : forms) code.push_back(dot(f, place));
        assert(forms.size()==43);
    }

    int normal(int c) {
        c=std::abs(c);
        assert(c<=max_code);
        if (!c || decoded[c]) return decoded[c];
        int v=c;
        V a{};
        for (int& x : a) {
            x=((v+8)&15)-8;
            v=(v-x)/16;
        }
        int g=0;
        for (int x : a) g=std::gcd(g,x);
        assert(g);
        for (int& x : a) x/=g;
        int h=c/g;
        coefficient[h]=a;
        return decoded[c]=h;
    }

    Row relations(const Row& s) {
        int lim=1<<s.size();
        std::array<int,32> sum{};
        for (int m=1; m<lim; ++m)
            sum[m]=sum[m&(m-1)]+code[s[std::countr_zero(unsigned(m))]];
        Row out;
        for (unsigned i=0; i<s.size(); ++i) {
            int rest=(lim-1)^(1<<i);
            for (int m=rest; m; m=(m-1)&rest) if (m&(m-1)) {
                int h=normal(code[s[i]]-sum[m]);
                if (std::find(out.begin(),out.end(),h)==out.end()) out.push_back(h);
            }
        }
        return out;
    }

    Clauses clauses(const Row& s, bool last_only=false) {
        Clauses out;
        for (int e=last_only?int(s.size())-1:4; e<int(s.size()); ++e)
        for (int d=3; d<e; ++d) for (int c=2; c<d; ++c)
        for (int b=1; b<c; ++b) for (int a=0; a<b; ++a) {
            unsigned key=s[a]+64*s[b]+4096*s[c]+262144*s[d]+16777216*s[e];
            auto [it,new_row]=rows.try_emplace(key);
            if (new_row) it->second=relations({s[a],s[b],s[c],s[d],s[e]});
            auto& row=it->second;
            if (std::find(row.begin(),row.end(),0)==row.end()) out.push_back(&row);
        }
        return out;
    }

    void add_distinctness(Row& forbidden, const Row& s, bool last_only=false) {
        for (int i=last_only?int(s.size())-1:1; i<int(s.size()); ++i)
            for (int j=0; j<i; ++j) forbidden.push_back(normal(code[s[i]]-code[s[j]]));
    }

    std::vector<Row> roots() {
        std::vector<Row> permutations;
        V p{0,1,2,3};
        do {
            Row perm;
            for (const V& f : forms) {
                int h=dot(V{f[p[0]],f[p[1]],f[p[2]],f[p[3]]},place);
                auto it=std::find(code.begin(),code.end(),h);
                assert(it!=code.end());
                perm.push_back(it-code.begin());
            }
            permutations.push_back(perm);
        } while (std::next_permutation(p.begin(),p.end()));

        std::vector<Row> out;
        int n=forms.size();
        for (int a=4; a<n; ++a) for (int b=a+1; b<n; ++b)
        for (int c=b+1; c<n; ++c) for (int d=c+1; d<n; ++d) {
            V s{a,b,c,d};
            bool canonical=true;
            for (const auto& perm : permutations) {
                V t{perm[a],perm[b],perm[c],perm[d]};
                std::sort(t.begin(),t.end());
                if (std::lexicographical_compare(t.rbegin(),t.rend(),s.rbegin(),s.rend())) {
                    canonical=false;
                    break;
                }
            }
            if (!canonical) continue;
            Row r{a,b,c,d}, f=relations(r);
            if (std::find(f.begin(),f.end(),0)==f.end()) out.push_back(r);
        }
        return out;
    }

    bool numeric(const V& base, int target, Sets& out, bool all=false,
                 int bound=0, bool mutant=false) {
        if (!free4(base) || std::set<int>(base.begin(),base.end()).size()!=4) return false;
        Row v;
        std::unordered_map<int,int> index;
        for (const auto& f : forms) {
            int x=dot(f,base);
            if (index.try_emplace(x,v.size()).second) v.push_back(x);
        }
        Mask available=0;
        for (unsigned i=4; i<v.size(); ++i)
            if (!bound || (v[i]>=-bound && v[i]<=bound)) available|=Mask(1)<<i;

        std::unordered_map<unsigned,Mask> cache;
        auto blockers=[&](int a,int b,int c,int d) {
            unsigned key=a+64*b+4096*c+262144*d;
            auto [it,fresh]=cache.try_emplace(key);
            Mask& mask=it->second;
            if (!fresh) return mask;
            V s{v[a],v[b],v[c],v[d]};
            if (!free4(s)) return mask=~Mask(0);
            for (unsigned j=4; j<forms.size(); ++j) {
                const auto& f=forms[j];
                if (mutant && std::none_of(f.begin(),f.end(),[](int x){return x==0;})) continue;
                auto x=index.find(dot(f,s));
                if (x!=index.end()) mask|=Mask(1)<<x->second;
            }
            return mask;
        };

        Row chosen{0,1,2,3};
        auto visit=[&](auto&& self,Mask left)->bool {
            int need=target-int(chosen.size());
            while (std::popcount(left)>=need) {
                int t=std::countr_zero(left);
                left&=left-1;
                if (need==1) {
                    Row values{v[t]};
                    for (int i : chosen) values.push_back(v[i]);
                    std::sort(values.begin(),values.end());
                    out.insert(values);
                    if (!all) return true;
                    continue;
                }
                Mask next=left;
                int k=chosen.size();
                for (int a=0; a<k && std::popcount(next)>=need-1; ++a)
                for (int b=a+1; b<k && std::popcount(next)>=need-1; ++b)
                for (int c=b+1; c<k && std::popcount(next)>=need-1; ++c)
                    next&=blockers(chosen[a],chosen[b],chosen[c],t);
                if (std::popcount(next)>=need-1) {
                    chosen.push_back(t);
                    if (self(self,next)) return true;
                    chosen.pop_back();
                }
            }
            return false;
        };
        return visit(visit,available);
    }

    static std::array<int,6> plane_key(const Space& w) {
        std::array<int,6> k{};
        int n=0;
        for (int i=0;i<4;++i) for (int j=i+1;j<4;++j)
            k[n++]=w[0][i]*w[1][j]-w[0][j]*w[1][i];
        return primitive(k);
    }

    static Space split(const Space& w,const V& f) {
        unsigned pivot=0;
        while (pivot<w.size() && !dot(f,w[pivot])) ++pivot;
        assert(pivot<w.size());
        Space next;
        int a=dot(f,w[pivot]);
        for (unsigned i=0;i<w.size();++i) if (i!=pivot) {
            int b=dot(f,w[i]);
            V v{};
            for (int j=0;j<4;++j) v[j]=a*w[i][j]-b*w[pivot][j];
            next.push_back(primitive(v));
        }
        return next;
    }

    bool solve(const Space& w,const Row& s,const Clauses& required,
               const Row& forbidden,int first,int target) {
        const int d=w.size();
        ++nodes[d];
        if (d==1) {
            V b=w.front();
            for (int h : forbidden) if (!dot(coefficient[h],b)) return false;
            for (auto r : required)
                if (std::none_of(r->begin(),r->end(),[&](int h){return !dot(coefficient[h],b);}))
                    return false;
            std::sort(b.begin(),b.end());
            if (b[0]+b[3]<0 || (b[0]+b[3]==0 && b[1]+b[2]<0)) {
                std::reverse(b.begin(),b.end());
                for (int& x : b) x=-x;
            }
            if (!seen_lines.insert(b).second) return false;
            Sets out;
            if (!numeric(b,target,out)) return false;
            answer=*out.begin();
            return true;
        }

        if (d==2 && s.size()==8 && !seen_planes.insert(plane_key(w)).second) return false;
        std::unordered_map<int,V> memo;
        auto restriction=[&](int h) {
            auto [it,fresh]=memo.try_emplace(h);
            if (fresh) {
                V v{};
                for (int i=0;i<d;++i) v[i]=dot(coefficient[h],w[i]);
                it->second=primitive(v);
            }
            return it->second;
        };

        std::set<V> bad;
        for (int h : forbidden) {
            auto v=restriction(h);
            if (v==V{}) return false;
            bad.insert(v);
        }

        Clauses pending;
        std::map<V,int> best;
        for (auto row : required) {
            bool forced=false;
            std::map<V,int> directions;
            for (int h : *row) {
                V v=restriction(h);
                if (v==V{}) { forced=true; break; }
                if (!bad.contains(v)) directions.emplace(v,h);
            }
            if (forced) continue;
            if (directions.empty()) return false;
            if (d==2 && !best.empty()) {
                std::erase_if(best,[&](const auto& kv){return !directions.contains(kv.first);});
                if (best.empty()) return false;
            } else if (best.empty() || directions.size()<best.size()) {
                best=std::move(directions);
            }
            pending.push_back(row);
        }
        if (!best.empty()) {
            for (const auto& [direction,h] : best)
                if (solve(split(w,coefficient[h]),s,pending,forbidden,first,target)) return true;
            return false;
        }

        if (int(s.size())==target) {
            // Each forbidden form gives a nonzero polynomial in t.
            for (int t=0;;++t) {
                std::int64_t power=1;
                V b{};
                for (const auto& u : w) {
                    for (int i=0;i<4;++i) b[i]+=power*u[i];
                    power*=t;
                }
                if (std::any_of(forbidden.begin(),forbidden.end(),[&](int h) {
                    return dot(coefficient[h],b)==0;
                })) continue;
                for (int i : s) answer.push_back(dot(forms[i],b));
                std::sort(answer.begin(),answer.end());
                return true;
            }
        }

        for (int i=first; int(forms.size())-i>=target-int(s.size()); ++i) {
            if (std::find(s.begin(),s.end(),i)!=s.end()) continue;
            Row next=s, f=forbidden;
            next.push_back(i);
            add_distinctness(f,next,true);
            if (solve(w,next,clauses(next,true),f,i+1,target)) return true;
        }
        return false;
    }

    bool run(int target,int begin,int end) {
        const Row base{0,1,2,3};
        auto orbit=roots();
        if (orbit.size()!=3522) {
            std::cerr << "Unexpected orbit count\n";
            std::exit(2);
        }
        int processed=0;
        for (int r=begin;r<end;++r) {
            ++processed;
            Row s=base, f=relations(base), c=relations(orbit[r]);
            s.insert(s.end(),orbit[r].begin(),orbit[r].end());
            f.insert(f.end(),c.begin(),c.end());
            add_distinctness(f,s);
            seen_planes.clear();
            if (solve(identity,s,clauses(s),f,4,target)) break;
        }
        std::cout << "target=" << target << " roots=" << processed << " nodes";
        for (int d=1;d<=4;++d) std::cout << ' ' << nodes[d];
        std::cout << " witness";
        for (int x : answer) std::cout << ' ' << x;
        std::cout << (answer.empty()?" none\n":"\n");
        return !answer.empty();
    }
};

Sets brute_control() {
    constexpr unsigned limit=1<<21;
    std::vector<int> sum(limit);
    std::vector<bool> good(limit);
    Sets out;
    for (unsigned m=1;m<limit;++m) {
        unsigned rest=m&(m-1), bit=m^rest;
        sum[m]=sum[rest]+std::countr_zero(bit)-10;
        int k=std::popcount(m);
        if (k<5||k>10) continue;
        if (k==5) {
            good[m]=true;
            for (unsigned left=m; left && good[m]; left&=left-1) {
                unsigned b=left&(~left+1), avail=m^b;
                for (unsigned s=avail;s;s=(s-1)&avail)
                    if ((s&(s-1)) && sum[b]==sum[s]) { good[m]=false; break; }
            }
        } else {
            for (unsigned left=m;left;left&=left-1)
                if (good[m^(left&(~left+1))]) { good[m]=true; break; }
        }
        if (k==10 && !good[m]) {
            Row s;
            for (int i=0;i<21;++i) if ((m>>i)&1) s.push_back(i-10);
            out.insert(s);
        }
    }
    return out;
}

int main(int argc,char** argv) {
    Search search;
    std::string mode=argc>1?argv[1]:"prove";
    if (mode=="prove") {
        int begin=argc>2?std::stoi(argv[2]):0;
        int end=argc>3?std::stoi(argv[3]):3522;
        if (begin<0 || begin>end || end>3522) return 2;
        return search.run(11,begin,end)?1:0;
    }
    if (mode=="positive") return search.run(10,0,3522)?0:1;
    if (mode!="control" && mode!="mutant") return 2;
    const bool mutant=mode=="mutant";
    Sets found, brute=brute_control();
    for (int a=-10;a<=10;++a) for (int b=a+1;b<=10;++b)
    for (int c=b+1;c<=10;++c) for (int d=c+1;d<=10;++d)
        search.numeric(V{a,b,c,d},10,found,true,10,mutant);
    int missing=0, extra=0;
    for (const auto& s : brute) if (!found.contains(s)) ++missing;
    for (const auto& s : found) if (!brute.contains(s)) ++extra;
    std::cout << mode << " by_seed=" << found.size() << " brute=" << brute.size()
              << " missing=" << missing << " extra=" << extra << '\n';
    return (((missing||extra)==mutant) && brute.size()==70)?0:1;
}
