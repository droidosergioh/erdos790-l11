// sf k n [orbit] [part nparts] : enumerate all n-sets of integers (up to scaling) with NO sum-free k-subset.
//
// Setup: S has a sum-free (k-1)-subset B=(b_1..b_m), m=k-1 (hypothesis H, proved by the previous level).
// Every other element of S is one of finitely many linear forms in b.  A node of the DFS is
//   V  : a rational subspace of Q^m, dim d, given by restricting ALL forms to coordinates t of V;
//   A  : chosen elements (indices of forms), A[0..m-1]=B;
//   cand: forms still allowed as further elements;  excl: values forbidden to be elements added later;
//   NZ : linear forms known to be nonzero at the point sought;  open: k-subsets of A not known to be non-free.
// Meaning of a node: all S (points b in V, S containing A, S\A inside cand values) satisfying NZ.
//
// Rules
//  R1 (branch on relation) an open k-subset T of A must satisfy some relation x=sum(T'), |T'|>=2: branch over all.
//  R2 (skip relation) if r is proportional to a form in NZ then r=0 contradicts NZ.
//  R3 (after branch r=0 is done, add r to NZ): the remaining S have r!=0.
//  R4 (branch on element) S\A nonempty -> some candidate y is in S; after y done, forbid y (excl, with time stamp |A|).
//  R5 (count) need n-|A| distinct further values, so |cand|<n-|A| is dead.
//  R6 (lookahead) candidate y is dropped if a k-subset of A+y containing y has no zero and no admissible relation on V.
//  R7 (merge) candidates equal as forms on V are the same value: keep one; equal to an element of A: drop;
//      equal to an excluded form: drop.  excl y (stamp s) equal to A[i], i>=s: dead (S was covered in y's branch).
//  R8 (symmetry, root only) S_m permutes B and permutes the forms: if S\B meets orbit O_i but not O_1..O_{i-1}, relabel B
//      so that a fixed representative of O_i is in S; O_1..O_{i-1} are excluded with stamp m.
//  d==1: a single projective point: everything is an explicit integer and is tested by definition.
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <vector>
#include <array>
#include <set>
#include <map>
#include <algorithm>
#include <numeric>
#include <ctime>
using namespace std;
typedef long long ll;
#define CHECK(c) do{ if(!(c)){ printf("FATAL line %d: %s\n",__LINE__,#c); fflush(stdout); exit(3);} }while(0)
static int K,M,N,MUT=0;
static int NF; // number of forms
static int F0[64][4];
static vector<vector<int>> REL; // relations on k positions (coeffs -1,0,1)
static ll nodes[5],pts,fam;
static set<vector<ll>> sols;
static map<vector<vector<ll>>,int> fams;

static ll mulc(ll a,ll b){ ll r; if(__builtin_mul_overflow(a,b,&r)){printf("FATAL overflow\n");exit(4);} return r;}
static ll subc(ll a,ll b){ ll r; if(__builtin_sub_overflow(a,b,&r)){printf("FATAL overflow\n");exit(4);} return r;}
static ll gcdl(ll a,ll b){ if(a<0)a=-a; if(b<0)b=-b; while(b){ll t=a%b;a=b;b=t;} return a; }

struct V4{ ll c[4]; };
// primitive, first nonzero coordinate positive, packed 16 bits each; 0 iff zero vector
static uint64_t key(const ll*c,int d){
  ll g=0; for(int i=0;i<d;i++) g=gcdl(g,c[i]);
  if(!g) return 0;
  int s=0; for(int i=0;i<d;i++) if(c[i]){ s=c[i]>0?1:-1; break; }
  g*=s; uint64_t k=0;
  for(int i=0;i<d;i++){ ll x=c[i]/g; CHECK(x>-32768&&x<32768); k|=(uint64_t)(uint16_t)(int16_t)x<<(16*i); }
  return k;
}
static void unkey(uint64_t k,ll*c){ for(int i=0;i<4;i++) c[i]=(int16_t)(uint16_t)(k>>(16*i)); }

typedef array<uint8_t,5> Sub; // form indices
struct St{
  int d; V4 F[43]; vector<int> A; uint64_t cand; vector<pair<int,int>> excl; vector<uint64_t> NZ; vector<Sub> open;
};
static bool inNZ(const vector<uint64_t>&z,uint64_t k){ return binary_search(z.begin(),z.end(),k); }
static void addNZ(vector<uint64_t>&z,uint64_t k){ auto it=lower_bound(z.begin(),z.end(),k); if(it==z.end()||*it!=k) z.insert(it,k); }
static bool eq(const St&s,int a,int b){ for(int i=0;i<s.d;i++) if(s.F[a].c[i]!=s.F[b].c[i]) return false; return true; }

// status of a k-subset on V: returns -1 if some relation vanishes identically, else fills admissible primitive relations
static int rels(const St&s,const Sub&T,vector<uint64_t>&out){
  out.clear();
  for(auto&R:REL){
    ll r[4]={0,0,0,0};
    for(int j=0;j<K;j++) if(R[j]) for(int i=0;i<s.d;i++) r[i]+=R[j]*s.F[T[j]].c[i];
    uint64_t k=key(r,s.d);
    if(!k) return -1;
    if(s.d==1) continue;              // r!=0 on a line: r=0 only at the origin (R2: origin violates NZ)
    if(!inNZ(s.NZ,k)) out.push_back(k);
  }
  sort(out.begin(),out.end()); out.erase(unique(out.begin(),out.end()),out.end());
  return out.size();
}
// clean candidates; false if dead
static bool clean(St&s){
  for(auto&e:s.excl) for(size_t i=e.second;i<s.A.size();i++) if(eq(s,e.first,s.A[i])) return false; // R7
  uint64_t seen=0;
  for(int y=0;y<NF;y++) if(s.cand>>y&1){
    bool bad=false;
    for(int a:s.A) if(eq(s,a,y)){bad=true;break;}
    if(!bad) for(auto&e:s.excl) if(eq(s,e.first,y)){bad=true;break;}
    if(!bad) for(int z=0;z<y;z++) if((seen>>z&1)&&eq(s,z,y)){bad=true;break;}
    if(!bad) seen|=1ull<<y;
  }
  s.cand=seen;
  return __builtin_popcountll(seen)>=N-(int)s.A.size(); // R5
}
// restrict to hyperplane r=0: x_p=-(sum_{j!=p} r_j t_j), x_j=r_p t_j ; f -> r_p f_j - f_p r_j
static bool impose(const St&s,uint64_t rk,St&o){
  ll r[4]; unkey(rk,r); int p=-1;
  for(int i=0;i<s.d;i++) if(r[i]&&(p<0||llabs(r[i])<llabs(r[p]))) p=i;
  CHECK(p>=0&&s.d>=2);
  o.d=s.d-1; o.A=s.A; o.cand=s.cand; o.excl=s.excl; o.open=s.open; o.NZ.clear();
  ll g=0;
  for(int f=0;f<NF;f++){ int q=0; for(int i=0;i<s.d;i++) if(i!=p){
      ll a=mulc(r[p],s.F[f].c[i]), b=mulc(s.F[f].c[p],r[i]);
      o.F[f].c[q]= MUT==3 ? a+b : subc(a,b); g=gcdl(g,o.F[f].c[q]); q++; } }
  CHECK(g>0);
  for(int f=0;f<NF;f++) for(int i=0;i<o.d;i++) o.F[f].c[i]/=g;
  for(uint64_t z:s.NZ){ ll c[4],e[4]; unkey(z,c); int q=0;
    for(int i=0;i<s.d;i++) if(i!=p) e[q++]=subc(mulc(r[p],c[i]),mulc(c[p],r[i]));
    uint64_t k=0; if(o.d==1){ if(!e[0]) return false; } else { k=key(e,o.d); if(!k) return false; o.NZ.push_back(k);} }
  sort(o.NZ.begin(),o.NZ.end()); o.NZ.erase(unique(o.NZ.begin(),o.NZ.end()),o.NZ.end());
  return clean(o);
}
// ---- d==1 : explicit integers
static bool nonfree(const ll*x){ // k numbers: some x_i is a sum of >=2 others
  ll s[32]; s[0]=0;
  for(int m=1;m<(1<<K);m++){ int l=__builtin_ctz(m); s[m]=s[m&(m-1)]+x[l];
    if((m&(m-1)) && !(MUT==1 && __builtin_popcount(m)==K-1)) for(int i=0;i<K;i++) if(!(m>>i&1)&&s[m]==x[i]) return true; }
  return false;
}
// definition check, written separately, any list of integers; used on every recorded solution
static bool defFree(const vector<ll>&T){
  int k=T.size();
  for(int i=0;i<k;i++) for(int m=0;m<(1<<k);m++) if(!(m>>i&1)&&__builtin_popcount(m)>=2){ ll s=0; for(int j=0;j<k;j++) if(m>>j&1) s+=T[j]; if(s==T[i]) return false; }
  return true;
}
static void record1(vector<ll> S){
  ll g=0; for(ll x:S) g=gcdl(g,x); for(ll&x:S) x/=g; sort(S.begin(),S.end());
  vector<ll> T; for(auto it=S.rbegin();it!=S.rend();++it) T.push_back(-*it);
  if(T<S) S=T;
  if(sols.count(S)) return;
  CHECK((int)S.size()==N); for(int i=1;i<N;i++) CHECK(S[i-1]<S[i]);
  for(int m=0;m<(1<<N);m++) if(__builtin_popcount(m)==K){ vector<ll> U; for(int i=0;i<N;i++) if(m>>i&1) U.push_back(S[i]); CHECK(!defFree(U)); }
  sols.insert(S);
}
// all k-subsets of cur+{y} (+{z}) containing y (and z) non-free?
static bool okAdd(const ll*cur,int n,int need,ll*x,int pos,int start){
  if(need==0) return nonfree(x);
  for(int i=start;i<=n-need;i++){ x[pos]=cur[i]; if(!okAdd(cur,n,need-1,x,pos+1,i+1)) return false; }
  return true;
}
static void grow(ll*cur,int n,const vector<ll>&c){
  if(n==N){ record1(vector<ll>(cur,cur+n)); return; }
  for(size_t i=0;i<c.size();i++){
    if((int)(c.size()-i)<N-n) return; // R5
    vector<ll> c2; ll x[5];
    for(size_t j=i+1;j<c.size();j++){ x[0]=c[i]; x[1]=c[j]; if(okAdd(cur,n,K-2,x,2,0)) c2.push_back(c[j]); }
    if((int)c2.size()<N-n-1) continue;
    cur[n]=c[i]; grow(cur,n+1,c2);
  }
}
static void point(const St&s){
  pts++;
  for(auto&T:s.open){ ll x[5]; for(int j=0;j<K;j++) x[j]=s.F[T[j]].c[0]; if(!nonfree(x)) return; }
  ll cur[16]; int n=s.A.size(); for(int i=0;i<n;i++) cur[i]=s.F[s.A[i]].c[0];
  vector<ll> c; int left=__builtin_popcountll(s.cand);
  for(int y=0;y<NF;y++) if(s.cand>>y&1){ ll x[5]; x[0]=s.F[y].c[0]; if(okAdd(cur,n,K-1,x,1,0)) c.push_back(x[0]); else if(--left<N-n) return; }
  if((int)c.size()>=N-n) grow(cur,n,c);
}
static void subsetsWith(const vector<int>&A,int y,vector<Sub>&out){ // y + (k-1)-subsets of A
  int n=A.size(); for(int m=0;m<(1<<n);m++) if(__builtin_popcount(m)==K-1){ Sub T{}; int q=0; T[q++]=y; for(int i=0;i<n;i++) if(m>>i&1) T[q++]=A[i]; out.push_back(T);} }
static bool addElem(const St&s,int y,St&o){
  o=s; o.cand&=~(1ull<<y);
  for(int a:s.A){ ll c[4]; for(int i=0;i<s.d;i++) c[i]=s.F[y].c[i]-s.F[a].c[i]; uint64_t k=key(c,s.d); if(!k) return false; if(s.d>1) addNZ(o.NZ,k); }
  o.A.push_back(y); subsetsWith(s.A,y,o.open); return true;
}
static void dfs(St&s){
  nodes[s.d]++;
  if(s.d==1){ point(s); return; }
  // R1
  vector<uint64_t> best,cur; int bc=-1; vector<Sub> op;
  for(auto&T:s.open){ int c=rels(s,T,cur); if(c<0) continue; if(c==0) return; op.push_back(T); if(bc<0||c<bc){bc=c;best=cur;} }
  s.open=op;
  if(bc>0){
    for(uint64_t r:best){ St o; if(impose(s,r,o)) dfs(o); addNZ(s.NZ,r); }
    return;
  }
  if((int)s.A.size()==N){ fam++; vector<vector<ll>> f; for(int a:s.A) f.push_back(vector<ll>(s.F[a].c,s.F[a].c+s.d)); sort(f.begin(),f.end()); fams[f]++; return; }
  // R4 with lookahead R6
  vector<pair<int,int>> ord;
  for(int y=0;y<NF;y++) if(s.cand>>y&1){
    vector<Sub> T; subsetsWith(s.A,y,T); int worst=0,mn=1<<30; bool dead=false;
    for(auto&t:T){ int c=rels(s,t,cur); if(c<0) continue; if(c==0){dead=true;break;} worst++; mn=min(mn,c); }
    if(dead){ s.cand&=~(1ull<<y); continue; }
    ord.push_back({worst?mn:0,y});
  }
  sort(ord.begin(),ord.end());
  for(auto&oy:ord){
    if(__builtin_popcountll(s.cand)<N-(int)s.A.size()) return; // R5
    int y=oy.second; St o; if(addElem(s,y,o)) dfs(o);
    s.cand&=~(1ull<<y); s.excl.push_back({y,(int)s.A.size()});
  }
}
int main(int argc,char**argv){
  if(argc<3) return 1;
  K=atoi(argv[1]); N=atoi(argv[2]); M=K-1; int only=argc>3?atoi(argv[3]):-1; int part=argc>5?atoi(argv[4]):0,np=argc>5?atoi(argv[5]):1;
  if(getenv("MUT")) MUT=atoi(getenv("MUT")); if(MUT) printf("*** MUTATED BUILD %d ***\n",MUT);
  CHECK(K>=3&&K<=5&&N>K&&N<=12);
  for(int i=0;i<K;i++) for(int m=0;m<(1<<K);m++) if(!(m>>i&1)&&__builtin_popcount(m)>=2){
    if(MUT==1&&__builtin_popcount(m)==K-1) continue;           // planted bug 1: longest sums forgotten
    vector<int> r(K,0); r[i]=-1; for(int j=0;j<K;j++) if(m>>j&1) r[j]=1;
    if(MUT==2&&i==0) r[i]=1;                                    // planted bug 2: a wrong sign in relations solved for position 0
    REL.push_back(r); }
  // forms, with orbit label
  vector<int> orb; vector<int> cnt; NF=0;
  auto add=[&](vector<int> v,int o){ for(int i=0;i<4;i++) F0[NF][i]=i<M?v[i]:0; orb.push_back(o); NF++; };
  for(int i=0;i<M;i++){ vector<int> v(M,0); v[i]=1; add(v,-1); }
  int no=0;
  // orbits ordered: b_i - (j others), j=1..M-1, then sums of size 2..M
  for(int j=1;j<M;j++,no++) for(int i=0;i<M;i++) for(int m=0;m<(1<<M);m++) if(!(m>>i&1)&&__builtin_popcount(m)==j){ vector<int> v(M,0); v[i]=1; for(int q=0;q<M;q++) if(m>>q&1) v[q]=-1; add(v,no); }
  for(int j=2;j<=M;j++,no++) for(int m=0;m<(1<<M);m++) if(__builtin_popcount(m)==j){ vector<int> v(M,0); for(int q=0;q<M;q++) if(m>>q&1) v[q]=1; add(v,no); }
  printf("k=%d n=%d relations=%zu forms=%d (+%d base) orbits=%d\n",K,N,REL.size(),NF-M,M,no);
  // root
  St s; s.d=M; for(int f=0;f<NF;f++) for(int i=0;i<4;i++) s.F[f].c[i]=F0[f][i];
  for(int i=0;i<M;i++) s.A.push_back(i);
  s.cand=((1ull<<NF)-1)&~((1ull<<M)-1);
  for(int i=0;i<M;i++) for(int j=0;j<i;j++){ ll c[4]={0,0,0,0}; c[i]=1;c[j]=-1; addNZ(s.NZ,key(c,M)); }
  for(int i=0;i<M;i++) for(int m=0;m<(1<<M);m++) if(!(m>>i&1)&&__builtin_popcount(m)>=2){ ll c[4]={0,0,0,0}; c[i]=-1; for(int j=0;j<M;j++) if(m>>j&1) c[j]=1; addNZ(s.NZ,key(c,M)); }
  for(int o=0;o<no;o++){
    int rep=-1; for(int f=0;f<NF;f++) if(orb[f]==o){rep=f;break;}
    if(only<0||only==o){
      clock_t t0=clock(); St r; CHECK(addElem(s,rep,r));
      if(np==1) dfs(r);
      else { // split second-element branching: same loop as in dfs, only branch index i==part mod np is explored
        CHECK(rels(r,r.open[0],*new vector<uint64_t>)==-1); r.open.clear();
        int i=0; for(int y=0;y<NF;y++) if(r.cand>>y&1){ St q; if(i++%np==part&&addElem(r,y,q)) dfs(q); r.cand&=~(1ull<<y); r.excl.push_back({y,(int)r.A.size()}); }
      }
      printf("orbit %d rep %d done: nodes d4=%lld d3=%lld d2=%lld pts=%lld sols=%zu fams=%zu  %.1fs\n",o,rep,nodes[4],nodes[3],nodes[2],pts,sols.size(),fams.size(),(double)(clock()-t0)/CLOCKS_PER_SEC); fflush(stdout);
    }
    for(int f=0;f<NF;f++) if(orb[f]==o){ s.cand&=~(1ull<<f); s.excl.push_back({f,M}); } // R8
  }
  for(auto&S:sols){ printf("SOL"); for(ll x:S) printf(" %lld",x); puts(""); }
  for(auto&f:fams){ printf("FAM d=%zu",f.first[0].size()); for(auto&v:f.first){ printf(" ("); for(ll x:v) printf(" %lld",x); printf(" )"); } puts(""); }
  printf("RESULT k=%d n=%d orbit=%d part=%d/%d sols=%zu fams=%zu\n",K,N,only,part,np,sols.size(),fams.size());
}
