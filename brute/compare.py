import re
from math import gcd
from functools import reduce
def norm(v):
    g=reduce(gcd,v); v=sorted(x//g for x in v); w=sorted(-x for x in v); return tuple(min(v,w))
R=24
box={norm(list(map(int,l.split(':')[1].split()))) for l in open(f'brute/box_5_10_{R}.txt') if l.startswith('  SIZE')}
ex={norm(list(map(int,l.split()))) for l in open('run_5_10.txt') if re.match(r'^  -?\d',l)}
inb={s for s in ex if max(map(abs,s))<=R}
print('exact list:',len(ex),' largest entry:',max((max(map(abs,s)) for s in ex),default=None))
print('brute force primitive sets in box',R,':',len(box),' exact list within box:',len(inb),' identical:',box==inb)
