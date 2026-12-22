// independent brute force: all N-subsets of [-R,R] with every K-subset violating; bitmask/hash free, naive check.
#include <bits/stdc++.h>
using namespace std; int K,N,R; vector<vector<int>> out; long long nodes;
bool sumfree(const vector<int>&s){ // achievable sums per element with >=2 others
  for(size_t t=0;t<s.size();t++){ vector<pair<int,int>> st{{0,0}}; for(size_t i=0;i<s.size();i++)if(i!=t){size_t z=st.size();for(size_t j=0;j<z;j++)st.push_back({st[j].first+s[i],st[j].second+1});}
    for(auto&p:st)if(p.second>=2&&p.first==s[t])return false;} return true;}
bool okx(const vector<int>&a,int x){int n=a.size();if(n<K-1)return true;vector<int> sel(n,0);fill(sel.begin(),sel.begin()+K-1,1);
  do{vector<int> q;for(int i=0;i<n;i++)if(sel[i])q.push_back(a[i]);q.push_back(x);if(sumfree(q))return false;}while(prev_permutation(sel.begin(),sel.end()));return true;}
void rec(vector<int>&a,vector<int> cand){nodes++;if((int)a.size()==N){out.push_back(a);return;}
  while(!cand.empty()){if((int)(a.size()+cand.size())<N)return;int x=cand.back();cand.pop_back();a.push_back(x);vector<int> nc;for(int y:cand)if(okx(a,y))nc.push_back(y);rec(a,nc);a.pop_back();}}
int main(int c,char**v){K=atoi(v[1]);N=atoi(v[2]);R=atoi(v[3]);vector<int> cand;cand.push_back(0);for(int d=1;d<=R;d++){cand.push_back(-d);cand.push_back(d);}vector<int>a;rec(a,cand);
  set<vector<int>> S;for(auto s:out){int g=0;for(int x:s)g=__gcd(g,abs(x));for(int&x:s)x/=g;sort(s.begin(),s.end());auto w=s;for(int&x:w)x=-x;sort(w.begin(),w.end());S.insert(min(s,w));}
  for(auto&s:S){for(int x:s)printf("%d ",x);puts("");}fprintf(stderr,"K%d N%d R%d raw=%zu primitive=%zu nodes=%lld\n",K,N,R,out.size(),S.size(),nodes);}
