// Local search for large sets without a sum-free 6-subset. Usage: ./hunt17 seconds seed
// Repeatedly removes some elements and extends again. All possible new elements come from the finite list of Lemma 2.1,
// so the size of the entries is not bounded. A heuristic: it proves nothing about the maximum size.
#include <bits/stdc++.h>
#include <omp.h>
using namespace std; const int K=6;
static bool sf(const int*b,int k){for(int m=1;m<(1<<k);m++){if(__builtin_popcount(m)<2)continue;int s=0;for(int i=0;i<k;i++)if(m>>i&1)s+=b[i];for(int i=0;i<k;i++)if(!(m>>i&1)&&b[i]==s)return false;}return true;}
static vector<int> cand(const vector<int>&a){ // all x such that a+x is still bad
  int n=a.size();vector<int> res;bool first=true;vector<int>c(K-1);iota(c.begin(),c.end(),0);int b[8];
  for(;;){for(int i=0;i<K-1;i++)b[i]=a[c[i]];
    if(sf(b,K-1)){if(first){set<int> X;for(int m=1;m<32;m++){int s=0;for(int i=0;i<5;i++)if(m>>i&1)s+=b[i];if(__builtin_popcount(m)>1)X.insert(s);for(int i=0;i<5;i++)if(!(m>>i&1))X.insert(b[i]-s);}for(int x:a)X.erase(x);res.assign(X.begin(),X.end());first=false;}
      else{size_t w=0;for(int x:res){b[K-1]=x;if(!sf(b,K))res[w++]=x;}res.resize(w);}if(res.empty())return res;}
    int i=K-2;while(i>=0&&c[i]==n-(K-1)+i)i--;if(i<0)break;c[i]++;for(int j=i+1;j<K-1;j++)c[j]=c[j-1]+1;}
  return res;}
int main(int ac,char**av){if(ac<3){puts("usage: hunt17 seconds seed");return 1;}double T=atof(av[1]);unsigned seed=atoi(av[2]);double t0=omp_get_wtime();size_t best=0;map<size_t,set<vector<int>>> F;long it=0;
 #pragma omp parallel reduction(+:it)
 {mt19937 g(seed+omp_get_thread_num());vector<int> base={-10,-7,-6,-5,-4,-3,-2,-1,0,1,2,3,4,5,8,9},cur=base;
  while(omp_get_wtime()-t0<T){it++;vector<int> a=cur;shuffle(a.begin(),a.end(),g);int r=2+g()%6;a.resize(max<int>(9,(int)a.size()-r));
   for(;;){auto c=cand(a);if(c.empty())break;a.push_back(c[g()%c.size()]);}
   if(a.size()+1>=cur.size()||g()%50==0)cur=a;if(a.size()<11)cur=base;
   if(a.size()>=16){long gg=0;for(int x:a)gg=std::gcd(gg,(long)abs(x));for(int&x:a)x/=gg;sort(a.begin(),a.end());auto m=a;for(int&x:m)x=-x;sort(m.begin(),m.end());a=min(a,m);
    #pragma omp critical
    {F[a.size()].insert(a);best=max(best,a.size());}}}}
 printf("rounds %ld best %zu\n",it,best);for(auto&p:F){int mx=0;for(auto&s:p.second)for(int x:s)mx=max(mx,abs(x));printf("size %zu: %zu primitive sets, largest entry %d\n",p.first,p.second.size(),mx);for(auto&s:p.second){printf("  ");for(int x:s)printf("%d ",x);puts("");}}}
