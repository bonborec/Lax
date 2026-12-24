For every fixed integer $k \ge 7$, deciding whether a finite simple graph has clique-width at most $k$ is NP-complete under polynomial-time many-one reductions. The input consists of the graph alone.

For $k = 7$, we reduce from unary 3-Partition. We use Szeider’s lift from Proposition 4 of [Computing clique-width up to 6 in polynomial time](https://doi.org/10.5281/zenodo.25071327) to extend hardness to every larger fixed bound. Membership in NP follows by guessing a $k$-expression and checking it in polynomial time.
