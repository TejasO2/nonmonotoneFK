# A finite nonexchangeable closed-frontier coupling

`FK.NonexchangeableClosedFrontier` gives a concrete answer to the narrow
question whether stopped conditional agreement requires global source
exchangeability: it does not, but the closed-frontier selection can also fail
cofinality with positive mass.

## A generic ordered product–join construction

For arbitrary finite source PMFs $\mu,\nu$, sample independently and retain
`(first,second,join first second)`. Exact first and second PMF and
`ProbabilityMeasure` marginals are proved, including positive zero-mass
formulas off the join relation. The join dominates both sources on the
supported points and almost everywhere.

The useful conditional statement is only local: if a history is itself fixed
by source exchange and the PMF is pointwise symmetric on its fibre, normalized
first and second conditional masses agree there. Positive-mass points also
have equality of the actual stopped conditional expectations. No off-fibre
source-swap measure preservation is required.

## Genuine finite FK sources and non-swap joint law

The example uses two disjoint copies of the actual one-edge finite model at
$q=p=1/2$. The sources are their actual FK PMFs at
`sumBoundary freeBoundary freeBoundary` versus
`sumBoundary freeBoundary wiredBoundary`: common free interior, different
exterior laws. Factorization is from the public Markov product theorem.
All-open source masses are respectively $4/9$ and $1/3$, so swap can not
preserve either marginal or their joint PMF. The ordered join dominant is
constructed too.

Stage zero chooses the interior only on closed exterior; positive stages
choose the whole graph there, otherwise nothing. On closed exterior the
actual FK factorization makes source weights symmetric, and full masking
makes the stopped history swap fixed. The resulting `condExp_interior_eq_at_closed_fromPair`
is a pointwise first/second conditional equality for every interior cylinder
and supported closed pair at every positive stage.

The detailed history consists of three pairs of joint masses
$1/27,2/27,1/27$. Two numerator pairs carry mass total $1/9$, the whole history
has $4/27$, so history condition and both stopped conditional values are
exactly $3/4$.

## What is deliberately not proved

The positive-stage geometry is cofinal only on closed exterior. On positive-
mass open exterior, all stages remain empty and cofinality fails explicitly.
The dominant is merely the join, not an arbitrary common subcritical law.
There is no source-DLR/infinite-volume construction, reverse-limit, fixed-
stage averaging assertion, general likelihood recovery or Theorem 5.1.

A continuation must restrict disintegration to the closed event and prove
its reverse-limit comparison, joint posterior weighting and marginal residual
law; global cofinality cannot be assumed. This is a genuine finite FK coupling
and conditional calculation, not a general uniqueness or DLR proof. The join
is not presumed supercritical, subcritical or unrelated to the candidates.
