# Alternating-contact collision on the true square lattice

Public module: `FK.HarrisContactCollision`.

This proves genuine finite primal/complementary-dual collision geometry in
origin and integer-translated boxes, plus a global robust-arm obstruction.
It supplies neither positive-probability robust arm existence nor a Harris
criticality theorem.

## Finite collision with exterior-row collapsed correctly

An actual open primal walk supported in a public vertex box becomes a walk of
`primalGraph`. An actual open complementary-dual adjacency becomes
`CellClosedAdj`. A closed-cell walk then maps to the collapsed public
closed-bond box graph. The exterior-row collapse erases only those horizontal
steps whose two collapsed labels coincide; every remaining step becomes a
valid `DCellStep`. No artificial ban on horizontal exterior steps is assumed.

Three primal walks (left arm, connector, right arm) hence establish a primal
left-to-right crossing. Three dual walks (bottom arm, connector, top arm)
likewise establish bottom-to-top closed reachability after collapsing the
bottom/top exterior rows. The already-proved finite noncrossing-the argument
then implies `not_primal_and_dual_alternatingContact`.

After additional exact configuration-pullback translation lemmas, the same
argument works in any integer-translated frame. `backPrimal a ω e` evaluates
$\omega$ on the truly translated edge, so there is no reinterpretation of
dualization as a separate model.

## Global collision with actual robust arms

A robust left/right arm from a contact means: in **every integer rectangle**
containing the contact there is an actual open walk from the contact to the
respective wall with all support in the rectangle. Robust top/bottom arms in
the complementary face dual are analogous on exterior cell rows.

The global theorem takes genuine `CriticalCoexistence`, two primal infinite
cluster contacts and two complementary-dual infinite cluster contacts, plus
all four robust arms. The exact-one hypotheses yield actual primal and dual
connectors. Their finite supports determine a positive radius square covering
the primal connector and dual connector alike. Robustness provides all four arm prefixes inside that square, so the translated finite
collision applies and gives False.

Thus robust alternating arm existence, infinite contacts and coexistence
cannot occur together. This uses no reverse square-crossing identity, no
generic Jordan theorem and no asymptotic power estimates.

## Nonvacuity of the arm predicates

A single configuration `splitRayConfig` opens only the horizontal bonds on the
west ray from $(0,0)$ and the east ray from $(2,0)$. These are two disjoint
primal infinite rays. Complementarily, the dual north rays on $x=1$ are open.
Explicit ray supports show all four robust arms simultaneously: west, east,
bottom and top. This is real nonvacuity of the local geometry, **not** a
CriticalCoexistence configuration, not positive Bernoulli mass, and not an
existence proof for robust arms at criticality.

## The unproved remaining piece

One must still produce the robust alternating arms with positive probability
in the intended critical random model (or replace them with a robust finite
verification estimate). Without that probabilistic input, the conditional
collision proves no almost-sure exclusion of critical coexistence and no
$p_c\ge1/2$. Harris/Kesten, RSW, source FK uniqueness and enhanced phases remain

independent open goals. For the opposite finite-patch obstruction explaining
why a naive fixed-configuration approach cannot suffice, see
[the coexistence patch robustness](RAY-COEXISTENCE-OBSTRUCTION.md).
