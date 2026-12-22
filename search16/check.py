"""Checks the sets in the given file directly: 16 distinct integers with gcd 1, no sum-free subset of size 6,
and no two sets equal up to scaling. Usage: python3 check.py sets16.txt"""
import re
import sys
from functools import reduce
from itertools import combinations
from math import gcd


def sum_free(t):
    s = set(t)
    return not any(sum(u) in s and sum(u) not in u for r in range(2, len(t)) for u in combinations(t, r))


sets = [tuple(sorted(map(int, l.split()))) for l in open(sys.argv[1]) if re.match(r"  -?\d", l)]
for a in sets:
    assert len(set(a)) == 16 and reduce(gcd, a) == 1, a
    assert not any(sum_free(t) for t in combinations(a, 6)), a
classes = {min(a, tuple(sorted(-x for x in a))) for a in sets}
assert len(classes) == len(sets)
assert all(a != tuple(sorted(-x for x in a)) for a in sets)
assert 2 * sum(max(map(abs, a)) <= 12 for a in sets) == 178  # the count of jartox11 in [-12, 12]
print(len(sets), "sets of size 16 without a sum-free 6-subset, pairwise inequivalent, largest entry",
      max(abs(x) for a in sets for x in a))
