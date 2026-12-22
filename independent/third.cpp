// Independent reimplementation. Subspace = RREF of the RELATION space W in (Q^D)*, not a parametrisation.
// Elements = forms reduced mod W. First failing K-subset is branched on (no min-heuristic). No degree core. Reverse order of forms.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; typedef long long ll; typedef array<ll,5> V; typedef vector<V> W;
int K,N,D; vector<V> F; vector<vector<int>> P; V H={(ll)0x9E3779B97F4A7C15ULL,(ll)0xC2B2AE3D27D4EB4FULL,0x165667B19E3779F9LL,(ll)0xD6E8FEB86659FD93ULL,0x27D4EB2F165667C5LL};
ll M(ll a,ll b){ll r;if(__builtin_mul_overflow(a,b,&r)){puts("OVF");exit(9);}return r;} ll A(ll a,ll b){ll r;if(__builtin_add_overflow(a,b,&r)){puts("OVF");exit(9);}return r;}
void prim(V&v){ll g=0;for(ll x:v)g=__gcd(g,llabs(x));if(!g)return;for(ll&x:v)x/=g;for(ll x:v)if(x){if(x<0)for(ll&y:v)y=-y;break;}}
W rref(W w){size_t r=0;for(int c=0;c<D&&r<w.size();c++){size_t p=r;while(p<w.size()&&!w[p][c])p++;if(p==w.size())continue;swap(w[p],w[r]);prim(w[r]);
  for(size_t i=0;i<w.size();i++)if(i!=r&&w[i][c]){ll a=w[r][c],b=w[i][c];for(int j=0;j<D;j++)w[i][j]=A(M(w[i][j],a),-M(w[r][j],b));prim(w[i]);}r++;}
  w.resize(r);for(auto&v:w)prim(v);return w;}
W canon(const W&w){W best;bool f=true;for(auto&p:P){W u=w;for(size_t i=0;i<w.size();i++)for(int j=0;j<D;j++)u[i][j]=w[i][p[j]];u=rref(u);if(f||u<best){best=u;f=false;}}return best;}
struct S{const W*w;int d;vector<V> el;vector<ll> h;set<V> rel;vector<vector<int>> sol;ll nodes=0;};
V red(const W&w,const V&f){ll L=1;vector<int> pv;for(auto&r:w){int c=0;while(!r[c])c++;pv.push_back(c);L=M(L/__gcd(L,r[c]),r[c]);}V o{};for(int j=0;j<D;j++)o[j]=M(f[j],L);
  for(size_t i=0;i<w.size();i++){ll m=M(f[pv[i]],L/w[i][pv[i]]);for(int j=0;j<D;j++)o[j]=A(o[j],-M(m,w[i][j]));}return o;}
// is set q (size k) identically bad?
bool badset(const S&s,const int*q,int k){for(int t=0;t<k;t++)for(int m=0;m<(1<<k);m++)if(!(m>>t&1)&&__builtin_popcount(m)>=2){unsigned long long x=0;for(int i=0;i<k;i++)if(m>>i&1)x+=(unsigned long long)s.h[q[i]];
   if((ll)x==s.h[q[t]]){V v{};for(int i=0;i<k;i++)if(m>>i&1)for(int j=0;j<D;j++)v[j]+=s.el[q[i]][j];if(v==s.el[q[t]])return true;}}return false;}
void queue_(S&s,const int*q){for(int t=0;t<K;t++)for(int m=0;m<(1<<K);m++)if(!(m>>t&1)&&__builtin_popcount(m)>=2){V v{};for(int i=0;i<K;i++)if(m>>i&1)for(int j=0;j<D;j++)v[j]+=s.el[q[i]][j];for(int j=0;j<D;j++)v[j]-=s.el[q[t]][j];prim(v);s.rel.insert(v);}}
bool ok(S&s,const vector<int>&ch,int x){int n=ch.size();for(int m=(1<<n)-1;m>0;m--)if(__builtin_popcount(m)==K-1){int q[8],c=0;for(int i=0;i<n;i++)if(m>>i&1)q[c++]=ch[i];q[c]=x;if(c>=1&&(m>>(n-1)&1||n==D)&&!badset(s,q,K)){if(s.d>1)queue_(s,q);return false;}}return true;}
void dfs(S&s,vector<int>&ch,const vector<int>&cand){s.nodes++;if((int)ch.size()==N){s.sol.push_back(ch);return;}
  for(size_t i=0;i<cand.size();i++){ch.push_back(cand[i]);vector<int> nc;for(size_t j=i+1;j<cand.size();j++)if(ok(s,ch,cand[j]))nc.push_back(cand[j]);if((int)(ch.size()+nc.size())>=N)dfs(s,ch,nc);ch.pop_back();}}
bool run(const W&w,S&s){s.w=&w;s.d=D-w.size();set<V> have;for(int i=0;i<D;i++){V e{};e[i]=1;V r=red(w,e);if(!have.insert(r).second)return false;s.el.push_back(r);}
  auto hs=[&](const V&v){unsigned long long x=0;for(int j=0;j<D;j++)x+=(unsigned long long)v[j]*(unsigned long long)H[j];return (ll)x;};for(auto&v:s.el)s.h.push_back(hs(v));
  int q[8];iota(q,q+8,0);if(badset(s,q,D))return false;for(int i=(int)F.size()-1;i>=0;i--){V r=red(w,F[i]);if(have.insert(r).second){s.el.push_back(r);s.h.push_back(hs(r));}}
  vector<int> ch(D),c;iota(ch.begin(),ch.end(),0);for(int i=D;i<(int)s.el.size();i++)if(ok(s,ch,i))c.push_back(i);else{puts("BUG form not bad");exit(3);}
  dfs(s,ch,c);return true;}
int main(int c,char**v){K=atoi(v[1]);N=atoi(v[2]);D=K-1;vector<int>p(D);iota(p.begin(),p.end(),0);do P.push_back(p);while(next_permutation(p.begin(),p.end()));
  // forms: brute generation, all x with coefficient vectors solving a violated relation of B+x
  set<V> fs;for(int t=0;t<=D;t++)for(int m=0;m<(1<<(D+1));m++)if(!(m>>t&1)&&__builtin_popcount(m)>=2&&(t==D||(m>>D&1))){V e{};if(t==D){for(int i=0;i<D;i++)e[i]=m>>i&1;}else{e[t]=1;for(int i=0;i<D;i++)if(m>>i&1)e[i]-=1;}fs.insert(e);}
  F.assign(fs.begin(),fs.end());fprintf(stderr,"forms %zu\n",F.size());
  set<W> L;L.insert(W());set<vector<ll>> sols;ll fam=0;
  for(int d=D;d>=1;d--){vector<W> l(L.begin(),L.end());set<W> nx;ll nodes=0,alive=0;double t0=omp_get_wtime();
   #pragma omp parallel for schedule(dynamic,8) reduction(+:nodes,alive)
   for(size_t i=0;i<l.size();i++){S s;if(!run(l[i],s))continue;alive++;nodes+=s.nodes;set<W> loc;for(auto&r:s.rel){W u=l[i];u.push_back(r);W q=canon(u);if(q.size()!=l[i].size()+1){puts("RANK");exit(4);}loc.insert(q);}
    #pragma omp critical
    {nx.insert(loc.begin(),loc.end());for(auto&z:s.sol){if(d>1){fam++;printf("FAMILY dim %d W=",d);for(auto&r:l[i]){printf("[");for(int j=0;j<D;j++)printf("%lld ",r[j]);printf("]");}for(int e:z){printf("(");for(int j=0;j<D;j++)printf("%lld ",s.el[e][j]);printf(")");}puts("");}
      else{int j=0;while(j<D&&!s.el[z[0]][j]&&!s.el[z[1]][j])j++;vector<ll> x;ll g=0;for(int e:z){x.push_back(s.el[e][j]);g=__gcd(g,llabs(x.back()));}for(ll&y:x)y/=g;sort(x.begin(),x.end());auto y=x;for(ll&u:y)u=-u;sort(y.begin(),y.end());sols.insert(min(x,y));}}}}
   fprintf(stderr,"dim %d subspaces %zu alive %lld nodes %lld t %.1f\n",d,l.size(),alive,nodes,omp_get_wtime()-t0);L.swap(nx);}
  fprintf(stderr,"K%d N%d isolated %zu families %lld\n",K,N,sols.size(),fam);for(auto&s:sols){printf("  ");for(ll x:s)printf("%lld ",x);puts("");}puts("DONE");}
