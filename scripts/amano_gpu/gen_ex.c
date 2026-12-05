/* Fast C re-implementation of Amano's make_ex.py (same semantics).
   Usage: gen_ex L  > exL.txt   (prints "i z" for i in [1,3^L), i%3!=0, in increasing i) */
#include <stdio.h>
#include <stdlib.h>
static int L, allmx;
static void dfs(long long s, int depth, int ex, int mx){
  if (depth==L-1){ if (mx>allmx) allmx=mx; return; }
  int r=(int)(s%9);
  if (r==1||r==4||r==5||r==7){ long long t=2*s; int e=ex-1; dfs(t,depth+1,e,mx); }
  else if (r==2||r==8){
    long long t=(2*s-1)/3; int e=ex+(int)(t&1); dfs(t,depth+1,e,e>mx?e:mx);
    t=2*s; e=ex-1; dfs(t,depth+1,e,mx);
  }
}
int main(int argc,char**argv){
  L=atoi(argv[1]); long long n=1; for(int i=0;i<L;i++) n*=3;
  for(long long i=1;i<n;i++){ if(i%3==0) continue; allmx=0; dfs(i,0,0,0); printf("%lld %d\n",i,allmx); }
  return 0;
}
