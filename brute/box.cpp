// Exhaustive: largest A in [-R,R] with no sum-free k-subset. "bad" property is hereditary downward, so DFS prunes.
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <algorithm>
#include <atomic>
using namespace std;
static bool sf(const int*b,int k){ // no element = sum of >=2 distinct others
  for(int m=1;m<(1<<k);m++){ if(__builtin_popcount(m)<2)continue; int s=0;for(int i=0;i<k;i++)if(m>>i&1)s+=b[i];
    for(int i=0;i<k;i++)if(!(m>>i&1)&&b[i]==s)return false;} return true;}
int K,R,N; atomic<long long> nodes,found; atomic<int> best;
// can x be added to a[0..n) with no sum-free K-subset containing x?
static bool ok(const int*a,int n,int x){ if(n<K-1)return true; int c[8],b[8]; for(int i=0;i<K-1;i++)c[i]=i;
  for(;;){ for(int i=0;i<K-1;i++)b[i]=a[c[i]]; b[K-1]=x; if(sf(b,K))return false;
    int i=K-2; while(i>=0&&c[i]==n-(K-1)+i)i--; if(i<0)return true; c[i]++; for(int j=i+1;j<K-1;j++)c[j]=c[j-1]+1; } }
static void rec(int*a,int n,const vector<int>&cand){ nodes++; int bb=best;
  while(n>bb&&!best.compare_exchange_weak(bb,n)); 
  if(n>=N){ if(found++<100000000){
    #pragma omp critical
    { printf("  SIZE %d:",n); vector<int>v(a,a+n); sort(v.begin(),v.end()); for(int x:v)printf(" %d",x); puts(""); fflush(stdout);} } return; }
  for(size_t i=0;i<cand.size();i++){ if(n+(int)(cand.size()-i)<N)return; a[n]=cand[i]; vector<int> nc;
    for(size_t j=i+1;j<cand.size();j++) if(ok(a,n+1,cand[j]))nc.push_back(cand[j]);
    rec(a,n+1,nc);} }
int main(int c,char**v){ K=atoi(v[1]);N=atoi(v[2]);R=atoi(v[3]); vector<int> o; for(int d=R;d>=1;d--){o.push_back(d);o.push_back(-d);} o.push_back(0);
  // largest |a| first; by symmetry A->-A top element may be taken positive only if -top absent earlier: keep all, simple & safe
  int m=o.size();
  #pragma omp parallel for collapse(2) schedule(dynamic,1)
  for(int i=0;i<m;i++)for(int j=0;j<m;j++){ if(j<=i)continue; int a[32]; a[0]=o[i];a[1]=o[j]; vector<int> nc; for(int k=j+1;k<m;k++)if(ok(a,2,o[k]))nc.push_back(o[k]); if((int)nc.size()+2>=N)rec(a,2,nc);}
  printf("K=%d target N=%d R=%d: found=%lld maxsize_seen=%d nodes=%lld\n",K,N,R,(long long)found,(int)best,(long long)nodes); }
