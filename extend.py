# Checks that need no search: the listed sets, the upper-bound example, and one-element extensions.
import re
from itertools import combinations as C
def sf(S): return not any(s==sum(T) for s in S for r in range(2,len(S)) for T in C([y for y in S if y!=s],r))
assert sf([1,2,4,8]) and not sf([1,2,3]) and not sf([-1,0,1]) and sf([0,5,7])
def bad(S,k): return not any(sf(T) for T in C(S,k))
def ext(A,k):   # all rational x with A+x still k-bad: finite list of forms in a sum-free (k-1)-subset
    B=next(T for T in C(A,k-1) if sf(T)); X={sum(T) for r in range(2,k) for T in C(B,r)}
    for b in B:
        o=[y for y in B if y!=b]; X|={b-sum(T) for r in range(1,k-1) for T in C(o,r)}
    return sorted(x for x in X-set(A) if all(not sf(T+(x,)) for T in C(A,k-1)))
ten=[list(map(int,l.split())) for l in open('run_5_10.txt') if re.match(r'^  -?\d',l)]
assert len(ten)==34 and len({tuple(s) for s in ten})==34 and all(len(set(s))==10 and bad(s,5) for s in ten)
print('34 ten-element sets, none has a sum-free 5-subset; extendable:',[s for s in ten if ext(s,5)])
assert ext(ten[0][:9],5); print('control: a 9-element subset extends')
six=[[-6,-5,-3,-2,-1,4],[-6,-4,-3,-2,-1,5],[-5,-4,-3,-2,1,2],[-5,-4,-2,-1,1,3],[-5,-1,1,2,3,4],[-4,-3,-2,-1,1,2],[-4,-2,-1,1,2,3],[-3,-2,-1,0,1,2]]
assert all(bad(s,4) for s in six); print('8 six-element sets, none has a sum-free 4-subset; extendable:',[s for s in six if ext(s,4)])
cnt=[sum(sf(T) for T in C(s,4)) for s in ten]; assert (min(cnt),max(cnt))==(43,84); print('sum-free 4-subsets per ten-element set: from',min(cnt),'to',max(cnt))
A=[-10]+list(range(-7,6))+[8,9]
assert len(A)==16 and bad(A,6) and not bad(A,5); print('16-element set',A,'has no sum-free 6-subset; extensions:',ext(A,6))
assert next(T for T in C(A,5) if sf(T))==(-10,-7,-6,-5,0) and ext(A,6)==[]
