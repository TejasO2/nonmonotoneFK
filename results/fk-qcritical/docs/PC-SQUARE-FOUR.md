# Four-block square-grid first moments

Public module: `FK.PcSquareFour`.

The nonbacktracking arm bound $\mathbb P(\mathrm{Arm}_n)\le4p(3p)^{n-1}$ is
improved by grouping four steps and excluding square closures. A finite kernel-
checked code calculation gives 75 rather than $3^4=81$, proving
$339/1000\le p_c$ on the square grid and enlarging the controlled source window.

## Exact extension decomposition and the 75 codes

`walkExtensions G o l k` inductively appends neighbours not already in a list,
and `walkLists_add` identifies every self-avoiding prefix/suffix decomposition
exactly. A four-step extension therefore maps to four unit displacements, with
no loss of real grid paths in the required containment.

For a fixed incoming direction, the code filter excludes reversal against it,
all three later immediate backtracks, and return to the starting endpoint after
four steps. There are 81 codes after just the backtracking restrictions. Six
square closures remain and are excluded, leaving **75**. The four incoming
orientations are discharged by kernel `decide`; an actual extension maps into
these codes by the adjacency and visited-vertex conditions. Earlier prefix history
may exclude still more codes, but the displayed superset suffices.

The prefix/suffix recursion yields
$$\#\operatorname{walkLists}(4k+1)\le4\,75^k,$$
and the ordinary independent-path cylinder bound yields
$$\mathbb P(\mathrm{Arm}_{4k+1})\le4p(75p^4)^k.$$
If $75p^4<1$, the arm probabilities have a geometric subsequence tending to
zero, so root percolation is zero. A rational instance gives
$$339/1000\le\operatorname{criticalProb}(\mathbb Z^2),$$
strictly beyond the old $1/3$. The calculation is a first-moment refinement, not
an evaluation of the self-avoiding-walk connective constant and no statement at
$75p^4=1$.

## Bernoulli and genuine source-family consequences

The same geometric vanishing gives a.e. global nonpercolation of the Bernoulli
law in the open four-block window. Feeding zero upper-root percolation into the
already proved source theorem extends the entire actual square-grid
`SourceFKMeasures` singleton/nonpercolation/GlobalAtMostOne conclusion to
$$75(\operatorname{upperRateNN}(q,p))^4<1,$$
with an interior $q<1$ form using the prime rate.

At $q=1/2,p=169/831$, the actual prime rate is $169/500$. It satisfies
$75p'^4<1$ while $3p'>1$, so the older nonbacktracking criterion does not apply.
The new theorem therefore adds a genuine full source-family singleton,
nonpercolation and at-most-one instance.

## Scope

This is only a four-step first-moment improvement. It does not establish
exponential decay through the subcritical phase, a sharp threshold, $p_c=1/2$,
Harris–Kesten, enhanced FK/AG, RSW or any numbered main theorem. See the
[nonbacktracking predecessor](PC-PRED.md).

## Six-block square/hexagon refinement

The follow-up modules [PcSquareSix and PcSquareSixCodes](PC-SQUARE-SIX.md) use
16 independent two-step prefix checks to prove 543 accepted six-step codes.
Besides immediate reversals and square closures, all six-step closures through
the predecessor are excluded. The resulting arm bound is $4p(543p^6)^k$ and the
explicit threshold improves to $350/1000$. A source-FK singleton at
$q=1/2,p=7/33$ goes beyond the present four-block test, while remaining far from
an evaluated connective constant or critical identity.
