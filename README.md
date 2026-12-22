# Sum-free subsets of small sets of integers

**Version 1.2, 22 December 2026.** Author: Sergio Hernandez Lopez (Accon Smart, Spain), ORCID [0009-0005-5391-1259](https://orcid.org/0009-0005-5391-1259). Start with [the paper](sumfree11.pdf) ([TeX source](sumfree11.tex)).

## Result

A finite set of integers is *sum-free* here if no element is a sum of two or more distinct other elements. Zero and negative numbers are allowed. Let l(n) be the largest k such that every set of n integers has a sum-free subset of size k. This is the function in [Erdős problem #790](https://erdosproblemaday.com/problem/790).

- **Every set of 11 integers has a sum-free subset of size 5.** This is the question left open as (8) in the [working report on #790](https://erdosproblemaday.com/report/790) of July 2026. It was answered first by jartox11, see below.
- The 16-element set {-10, -7, -6, ..., 4, 5, 8, 9} has no sum-free subset of size 6. Hence **l(n) = 5 for 11 ≤ n ≤ 16**. The report had 4 ≤ l(n) ≤ 5 for 11 ≤ n ≤ 14.
- Up to scaling there are exactly 34 sets of ten integers without a sum-free subset of size 5.

The lower bound is computer-assisted: the paper reduces it to a finite search and proves that the search is exhaustive. The growth of l(n), which is the main question of #790, is not addressed. The proof has not been formalized in Lean.

## Priority and related work

- **jartox11** submitted the same values, l(n) = 5 for 11 ≤ n ≤ 16, on [21 December 2026](https://erdosproblemaday.com/submission/4ewhpn), about 19 hours before [our submission](https://erdosproblemaday.com/submission/8ng8j9) of 22 December. Their proof uses a different exact method and covers real numbers: [write-up](https://github.com/jartox11/erdos-mining/blob/main/problems/790/WRITEUP.md). We did not know of it when we did this work. The result here is an independent confirmation, not the first proof.
- The growth of l(n): a lower bound of order n/(log n)² is due to S. Korsky ([Lean formalization](https://github.com/JENW1N/erdos790-lean)). A [public repository](https://github.com/Ghuffy1/erdos790-jsp) of 3 December 2026 claims the matching upper bound. We have not checked that claim.

## Reproduction

    ./verify.sh         # proof, controls, two independent programs
    ./verify.sh full    # also the two slower independent programs

This needs Linux, g++ with OpenMP and C++20, and Python 3. The proof alone takes about a minute on four cores:

    g++ -std=c++17 -O3 -march=native -fopenmp levels.cpp -o levels
    ./levels 3 4; ./levels 4 7; ./levels 5 11

Each run must end with `isolated solutions=0, families=0`. Compare with [the log](run_main.txt).

## Files

- `levels.cpp`: the search of the paper.
- `run_5_10.txt`: the 34 sets of ten integers. `extend.py`: direct checks of all listed sets.
- `independent/`: four separately written programs for the same question.
- `search16/`: 96 sets of 16 integers without a sum-free subset of size 6, and the local search that found them (a heuristic).
- `pairs.py`, `brute/`: completeness test on known sets, and brute force in an interval.

## AI assistance

The work used AI assistance, as described in the paper. The author takes full responsibility for its content.

## Licence

Code: [MIT](LICENSE). Paper: [CC BY 4.0](LICENSE-PAPER). [How to cite](CITATION.cff).
