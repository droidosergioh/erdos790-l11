// Exact unbounded search, level-synchronous over subspaces V of parameter space Q^D (D=K-1), up to S_D.
// Finds all N-sets (up to scaling) of rationals with no sum-free K-subset that contain a sum-free D-subset B.
// At V: elements = distinct linear forms restricted to V. DFS over sets all of whose K-subsets are bad IDENTICALLY on V.
// When K-subset Q of (ch+x) is not identically bad, any solution containing ch+x lies in V∩{rel=0} for one of Q's relations:
// all those hyperplane sections are queued, and x is dropped for this ch.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <set>
#include <map>
#include <algorithm>
#include <numeric>
#include <omp.h>
using namespace std; typedef long long ll; typedef vector<int> VI; typedef vector<VI> Mat; // Mat: D rows x d cols
int K,N,D; vector<VI> forms; vector<VI> perms;
static int ig(int a,int b){a=abs(a);b=abs(b);while(b){int t=a%b;a=b;b=t;}return a;}
static void die(const char*s){puts(s);exit(9);}
static const int SH=15, LIM=1<<11; // |coef|<2^11, sums/doubles of <=6 terms < 2^14: packing is injective on everything compared
static ll pack(const VI&v){ll p=0;for(int x:v){if(v.size()>1&&abs(x)>=LIM)die("LIMIT");p=p*(1LL<<SH)+x;}return p;}
static ll det(const Mat&M,const int*r,int d){ if(d==1)return M[r[0]][0]; if(d==2)return (ll)M[r[0]][0]*M[r[1]][1]-(ll)M[r[0]][1]*M[r[1]][0];
  ll s=0;int q[6];for(int i=0;i<d;i++){int c=0;for(int j=0;j<d;j++)if(j!=i)q[c++]=r[j];if(M[r[i]][d-1])s+=(((i+d-1)&1)?-1:1)*(ll)M[r[i]][d-1]*det(M,q,d-1);}return s;}
typedef vector<ll> Key;
static void nrm(Key&k){ll g=0;for(ll x:k)g=std::gcd(g,llabs(x));if(!g)return;for(ll&x:k)x/=g;for(ll x:k)if(x){if(x<0)for(ll&y:k)y=-y;break;}}
static Key canon(const Mat&M){int d=M[0].size();vector<vector<int>> S;for(int m=0;m<(1<<D);m++)if(__builtin_popcount(m)==d){VI s;for(int i=0;i<D;i++)if(m>>i&1)s.push_back(i);S.push_back(s);}
  Key best;for(auto&p:perms){Key k;k.reserve(S.size());for(auto&s:S){int r[6];for(int i=0;i<d;i++)r[i]=p[s[i]];k.push_back(det(M,r,d));}nrm(k);if(best.empty()||k<best){best=k;}}
  return best;}
struct Ctx{int d;const Mat*B;vector<VI> el;vector<ll> pk;set<VI> seen;vector<Mat> kids;vector<vector<VI>> sol;ll nodes=0;};
static vector<pair<int,vector<int>>> MS[9]; // subsets of size>=3 with members
static void initMS(){for(int k=0;k<9;k++)for(int m=0;m<(1<<k);m++)if(__builtin_popcount(m)>=3){vector<int>t;for(int i=0;i<k;i++)if(m>>i&1)t.push_back(i);MS[k].push_back({m,t});}}
static inline bool sfree(const ll*b,int k){ ll S[256];S[0]=0;for(int m=1;m<(1<<k);m++)S[m]=S[m&(m-1)]+b[__builtin_ctz(m)];
  for(auto&q:MS[k]){ll s=S[q.first];for(int i:q.second)if(2*b[i]==s)return false;}return true;}
// relation vectors of Q (over el), normalised, not yet seen
static void newrels(Ctx&C,const int*q,vector<VI>&out){int d=C.d;out.clear();for(int m=0;m<(1<<K);m++)if(__builtin_popcount(m)>=3){VI s(d,0);for(int i=0;i<K;i++)if(m>>i&1)for(int c=0;c<d;c++)s[c]+=C.el[q[i]][c];
   for(int t=0;t<K;t++)if(m>>t&1){VI r(d);int g=0;for(int c=0;c<d;c++){r[c]=s[c]-2*C.el[q[t]][c];g=ig(g,r[c]);}if(!g)die("identity?");for(int&x:r)x/=g;for(int x:r)if(x){if(x<0)for(int&y:r)y=-y;break;}
     if(!C.seen.count(r)&&find(out.begin(),out.end(),r)==out.end())out.push_back(r);}}}
static Mat section(const Mat&B,const VI&r){int d=r.size(),j=-1;for(int i=0;i<d;i++)if(r[i]&&(j<0||abs(r[i])<abs(r[j])))j=i;Mat R(D,VI(d-1));int c=0;
  for(int i=0;i<d;i++)if(i!=j){int h=ig(r[i],r[j]),p=r[j]/h,q=r[i]/h,g=0;for(int e=0;e<D;e++){R[e][c]=p*B[e][i]-q*B[e][j];g=ig(g,R[e][c]);}if(g>1)for(int e=0;e<D;e++)R[e][c]/=g;c++;}
  // size-reduce columns greedily to keep entries small
  for(bool ch=true;ch;){ch=false;for(int a=0;a<d-1;a++)for(int b=0;b<d-1;b++)if(a!=b)for(int s=-1;s<=1;s+=2){ll o=0,n=0;for(int e=0;e<D;e++){o+=(ll)R[e][a]*R[e][a];ll v=(ll)R[e][a]+s*R[e][b];n+=v*v;}if(n<o){for(int e=0;e<D;e++)R[e][a]+=s*R[e][b];ch=true;}}}
  return R;}
static bool tryAdd(Ctx&C,const int*ch,int n,int x){ // true if identically bad; else queue children
  if(n<K-1)return true;int c[8],q[8];ll b[8];for(int i=0;i<K-1;i++)c[i]=i;bool any=false;vector<VI> cur,bst;
  for(;;){for(int i=0;i<K-1;i++){q[i]=ch[c[i]];b[i]=C.pk[q[i]];}q[K-1]=x;b[K-1]=C.pk[x];
    if(sfree(b,K)){if(C.d==1)return false;newrels(C,q,cur);if(!any||cur.size()<bst.size())bst=cur;any=true;if(bst.empty())return false;}
    int i=K-2;while(i>=0&&c[i]==n-(K-1)+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<K-1;j++)c[j]=c[j-1]+1;}
  if(!any)return true;for(auto&r:bst){C.seen.insert(r);C.kids.push_back(section(*C.B,r));}return false;}
static void dfs(Ctx&C,int*ch,int n,const VI&cand){C.nodes++;if(n==N){vector<VI> s;for(int i=0;i<n;i++)s.push_back(C.el[ch[i]]);C.sol.push_back(s);return;}
  for(size_t i=0;i<cand.size();i++){ if(C.d==1&&n+(int)(cand.size()-i)<N)return; ch[n]=cand[i];VI nc;for(size_t j=i+1;j<cand.size();j++)if(tryAdd(C,ch,n+1,cand[j]))nc.push_back(cand[j]);
    if(n+1+(int)nc.size()>=N)dfs(C,ch,n+1,nc);}}
static bool solve(const Mat&B,Ctx&C){C.B=&B;C.d=B[0].size();set<VI> have;for(int i=0;i<D;i++){if(!have.insert(B[i]).second)return false;C.el.push_back(B[i]);C.pk.push_back(pack(B[i]));}
  if(sfree(C.pk.data(),D)==false)return false;
  for(auto&f:forms){VI v(C.d,0);for(int i=0;i<D;i++)if(f[i])for(int c=0;c<C.d;c++)v[c]+=f[i]*B[i][c];if(have.insert(v).second){C.el.push_back(v);C.pk.push_back(pack(v));}}
  if((int)C.el.size()<N)return true;int ch[64];iota(ch,ch+D,0);VI cand(C.el.size()-D);iota(cand.begin(),cand.end(),D);
  if(C.d==1){int m=cand.size();vector<unsigned __int128> g(m,0),one(1,1);for(int i=0;i<m;i++){ch[D]=cand[i];for(int j=i+1;j<m;j++)if(tryAdd(C,ch,D+1,cand[j])){g[i]|=one[0]<<j;g[j]|=one[0]<<i;}}
    unsigned __int128 al=(m==128)?~(unsigned __int128)0:((one[0]<<m)-1);auto pc=[](unsigned __int128 x){return __builtin_popcountll((ll)x)+__builtin_popcountll((ll)(x>>64));};
    for(bool c=true;c;){c=false;for(int i=0;i<m;i++)if((al>>i&1)&&pc(g[i]&al)<N-D-1){al&=~(one[0]<<i);c=true;}}
    VI nc;for(int i=0;i<m;i++)if(al>>i&1)nc.push_back(cand[i]);if((int)nc.size()<N-D)return true;cand=nc;}
  dfs(C,ch,D,cand);return true;}
int main(int ac,char**av){initMS();if(ac<3)die("usage: levels K N [pairs]");K=atoi(av[1]);N=atoi(av[2]);D=K-1;bool pairs=ac>3;if(K<3||K>5||N<K)die("RANGE: need 3<=K<=5, N>=K");VI p(D);iota(p.begin(),p.end(),0);do perms.push_back(p);while(next_permutation(p.begin(),p.end()));
  for(int m=1;m<(1<<D);m++)if(__builtin_popcount(m)>=2){VI x(D,0);for(int i=0;i<D;i++)x[i]=m>>i&1;forms.push_back(x);}
  for(int t=0;t<D;t++)for(int m=1;m<(1<<D);m++)if(!(m>>t&1)){VI x(D,0);x[t]=1;for(int i=0;i<D;i++)if(m>>i&1)x[i]=-1;forms.push_back(x);}
  Mat I(D,VI(D,0));for(int i=0;i<D;i++)I[i][i]=1;vector<Mat> L={I};set<vector<ll>> sols;ll fam=0;double t0=omp_get_wtime();
  for(int d=D;d>=1;d--){vector<map<Key,Mat>> loc(L.size());ll nodes=0,alive=0,kids=0,rep=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:nodes,alive,kids,rep)
    for(size_t i=0;i<L.size();i++){Ctx C;if(!solve(L[i],C))continue;alive++;nodes+=C.nodes;kids+=C.kids.size();rep+=C.sol.size();auto&m=loc[i];
      for(auto&k:C.kids){Key q=canon(k);m.emplace(q,k);}
      if(C.sol.size()){
        #pragma omp critical
        {for(auto&s:C.sol){if(d>1){if(fam++<5){printf("FAMILY dim %d:",d);for(auto&v:s){printf("(");for(int y:v)printf("%d ",y);printf(")");}puts("");}continue;}
          if(pairs){printf("PAIR");for(auto&x:s)printf(" %d",x[0]);puts("");}
          vector<ll> v;ll g=0;for(auto&x:s){v.push_back(x[0]);g=std::gcd(g,(ll)abs(x[0]));}for(ll&x:v)x/=g;sort(v.begin(),v.end());auto w=v;for(ll&x:w)x=-x;sort(w.begin(),w.end());sols.insert(min(v,w));}}}}
    printf("dim %d: subspaces=%zu alive=%lld nodes=%lld children=%lld reported=%lld  t=%.1fs\n",d,L.size(),alive,nodes,kids,rep,omp_get_wtime()-t0);fflush(stdout);
    map<Key,Mat> nx;for(auto&m:loc){for(auto&k:m)nx.emplace(k.first,k.second);m.clear();}L.clear();for(auto&k:nx)L.push_back(k.second);}
  printf("K=%d N=%d RESULT: isolated solutions=%zu, families=%lld\n",K,N,sols.size(),fam);int k=0;for(auto&s:sols){if(k++>=100000)break;printf("  ");for(ll x:s)printf("%lld ",x);puts("");}}
