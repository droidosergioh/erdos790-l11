# every (A,B): A bad N-set (from brute file), B sum-free D-subset, must be output as PAIR
import sys,itertools
from math import gcd
K=int(sys.argv[1]);D=K-1
def sf(q): return not any(sum(c)==t for t in q for r in range(2,len(q)) for c in itertools.combinations([y for y in q if y!=t],r))
def nm(A,B):
    g=0
    for x in A:g=gcd(g,abs(x))
    A=sorted(x//g for x in A);B=sorted(x//g for x in B)
    return min((tuple(A),tuple(B)),(tuple(sorted(-x for x in A)),tuple(sorted(-x for x in B))))
exp=set()
for l in open(sys.argv[2]):
    A=tuple(map(int,l.split()))
    if A:
        for B in itertools.combinations(A,D):
            if sf(B): exp.add(nm(A,B))
got=set()
for l in open(sys.argv[3]):
    if l.startswith('PAIR'):
        A=list(map(int,l.split()[1:])); got.add(nm(A,A[:D]))
print('expected pairs',len(exp),'got',len(got),'MISSED',len(exp-got),'extra',len(got-exp))
