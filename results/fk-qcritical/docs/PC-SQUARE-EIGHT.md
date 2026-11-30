# Eight-block square-lattice first moments

Public module: `FK.PcSquareEight`.

The eight-block refinement rejects every genuine collision in the local
predecessor/endpath window, not only immediate backtracking and four/six-step
loops. A depth-bounded self-avoiding-code DFS gives 4067 accepted extensions per
incoming direction, proving $p_c\ge1769/5000=0.3538$ and another larger actual
source-FK window. It is not a reuse of $543^2$ or a supplied connective constant.

## Depth-bounded exact search and real-path containment

Starting from the predecessor and current endpoint, `localCodes` appends one of
the four unit directions only if the new vertex was not visited. That internal
state has current vertex at its head, so its reverse plus appended vertices is
the complete local path. `localCount` counts the same leaves without requiring
a large flat accepted-code reduction. `decide +kernel`, at default options,
checks **exactly 4067** for each of the four incoming directions.

For a normal chained prefix, induction preserves whole-path `Nodup`. A generic
auxiliary lemma translates that invariant into membership of the finite local
code search. `mem_localCodes_eight_of_nodup` and the real extension proof show
that every true eight-step extension is in `eightCandidates`; the two anchors
make closures through the predecessor explicit. Search-side cardinalities are
used only as inequalities, which is exactly what the first-moment argument needs.

## Arm and critical-probability consequences

Using `walkLists_add` and the one-edge base case, self-avoiding lists satisfy
$$\#\operatorname{walkLists}(8k+1)\le4\cdot4067^k.$$
The actual independent open-path cylinder probabilities then give
$$\mathbb P(\mathrm{Arm}_{8k+1})\le4p(4067p^8)^k.$$
Geometric decay when $4067p^8<1$ forces ordinary root nonpercolation, while a
verified rational instance supplies
$$\frac{1769}{5000}\le\operatorname{criticalProb}(\mathbb Z^2),$$
strictly beyond $350/1000$. At that rate the preceding six-block test is shown to
fail. There is no assertion at the eight-block boundary $4067p^8=1$.

## Actual upper-rate source-FK window

The established zero-upper-root source theorem applies without modification:
full square-grid `SourceFKMeasures` is a singleton and a.s. nonpercolating and
`GlobalAtMostOne` whenever $4067\,upperRateNN^8<1$; at $0<q<1$ the exact prime-rate
form applies too. The ordinary Bernoulli global nonpercolation statement is also
proved.

At $q=1/2,p=1769/8231$, $\operatorname{primeNN}=1769/5000$, giving an explicit
new source-family singleton, almost-sure nonpercolation and global at-most-one,
while the old six-block $543(7/20)^6$ family of hypotheses is shown to fail on
its general form for the same rate.

## Scope

This is a longer-block first-moment refinement, not a connective-constant or
sharp critical evaluation. It supplies no $p_c=1/2$, Harris–Kesten, endpoint
probability, annular RSW, enhanced AG, or paper-main-theorem result. See the
preceding [six-block calculation](PC-SQUARE-SIX.md).
