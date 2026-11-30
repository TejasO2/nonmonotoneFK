# One-site crossing-polynomial obstruction

`FK.BBRCrossingNoGo` is a finite counterexample to dropping BBR's
quantitative slope/window condition on a comparison curve. It is not an
obstruction to BBR's theorem or to a different deactivation proof.

## Structural conditions are genuinely satisfied

The event `orInd` says that at least one of the two single-site inputs is open.
Its `ModProp` erases both configurations, selecting the sole site as an
activation pivot; agreement elsewhere is vacuous. The module proves every
structural hypothesis needed by `tauF_curve_le`: a $0/1$ measurable event,
monotonicity in activation, neighbourhood range and cardinality constraints,
symmetry, and that modification property. There is no hidden empty device.

Evaluating all four input states gives exactly

$$\tau(p,s)=p+s-ps,\qquad D_p\tau=1-s,\qquad D_s\tau=1-p.
$$

For every $T>0$ the comparison formula is exactly

$$\tau(p+gT,s-T)-\tau(p,s)
  =T\bigl(g(1-s)-(1-p)+gT\bigr).
$$

The antitone conclusion is therefore equivalent to nonpositivity of the
inside bracket. If the initial directional derivative is positive and $g\ge0$,
then the bracket is positive for every $T>0$, so the function **strictly
increases** rather than decreasing.

## Interior failure and the failed slope bound

At $p=3/4$, $s=1/2$, $g=1$, $T=1/8$, all ordinary endpoint restrictions can
be met with $(p_1,p_2,s_1,s_2)=(1/2,15/16,1/4,3/4)$. The polynomial increases
from $7/8$ to $59/64$, a strict jump $3/64$. Only the small-slope bound fails:
at this particular point it would require $4\le1/64$, while the actual product
of minima on the right is $1/64$. This failure cannot be repaired merely by
adding device-existence or `ModProp` assumptions: they are already proved.

A second result shows that no positive fixed $g$ satisfies $gD_p\tau\le
D_s\tau$ over the entire open unit square, since $D_s\tau=1-p$ approaches zero.
That is evidence for restricting to a compact parameter window, not a proof
that an appropriate local slope/window cannot exist on such a window.

## Scope

The theorem does not rule out deactivation, a different geometric enhancement,
an inhomogeneous product-critical window, or any FK result. It refutes two
shortcuts: dropping BBR's quantitative condition, and expecting the genuine
initial derivative criterion to imply an antitone curve when it is positive.
All 19 declarations were freshly rebuilt with Lean 4.35/default heartbeats,
using only `propext`, `Classical.choice`, and `Quot.sound`.
