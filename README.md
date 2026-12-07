# nonmonotoneFK: Lean formalization

This repository contains an ongoing Lean 4 formalization of Beffara–Faipeur–Oke,
*A New Bound for the Critical Point of the FK Model for q < 1*,
arXiv:2512.16486v1.

The source project and build instructions are in
[`results/fk-qcritical`](results/fk-qcritical/README.md). Start with its
[proof-status guide](results/fk-qcritical/docs/PROOF-STATUS.md): the actual
finite FK model, finite Theorem 1.2, enhanced dynamics, substantial
infinite-volume transport, finite duality, and critical-window components are
implemented. The full source Theorem 1.4 is assembled for $q\ne1$ modulo the
named AG inputs; Theorems 1.10 and 1.11 remain incomplete.

The [phase-two source assembly](results/fk-qcritical/docs/PHASE-2-SOURCE-ASSEMBLY.md)
also removes a redundant endpoint premise from the exact source Theorem 1.9,
proves the arbitrary-source Lemma 2.1 stop/resume identities, and instantiates
ordinary square-grid critical source uniqueness from named Harris/Kesten
inputs. A [checked countermodel](results/fk-qcritical/docs/PROPER-PLANE-DUAL-OBSTRUCTION.md)
shows that the old continuous plane-pair record lacks necessary compatibility;
this is an interface obstruction, not a counterexample to Theorem 1.11. The
new [certified planar transport](results/fk-qcritical/docs/CERTIFIED-PLANAR-TRANSPORT.md)
does prove conditional exterior summation, nested equation (12), and cofinal
free-boundary identification; separate global compatible geometry and final
strong uniqueness remain. On the actual square grid, the new [classical
cluster-window theorem](results/fk-qcritical/docs/SHARP-CLASSICAL-CLUSTER-WINDOW.md)
goes beyond the previous first-moment phase: every source law at $q<1$ has
at-most-one for $p\ge1/2$ modulo Harris and exactly-one for $1/2<p<1$ modulo
Kesten. It also belongs to every compatible source-DLR class but is not proved
strongly unique or extended below $1/2$ by this result.

A verified [cluster-count delimitation](results/fk-qcritical/docs/CLUSTER-COUNT-MONOTONICITY.md)
uses actual grid rows and a Dirac stochastic dominance to prove at-most-one
cannot be transferred by the nonpercolation domination step or by a
finite-change/tail shortcut. This is an obstruction to those proof routes,
not a counterexample to Theorem 1.11.

The new [sealed-region defect analysis](results/fk-qcritical/docs/SEALED-REGION-DEFECT.md)
gives exact marginal closed-frontier identities, defect bounds, and a proof
that uniformly positive outgoing edge marginals rule out vanishing deterministic
sealed defects. This does not prove general dominated uniqueness; it identifies
why the adaptive coupled region structure is indispensable.
The two-class reduced-word tree now has a [complete two-rate critical criterion](results/fk-qcritical/docs/AG-TWO-RATE-CORNER.md). With $D=2b+s+4bs$, positive open-cluster percolation holds exactly when $D>1$ or $D=1,b=0$. Its previously excluded corner $(0,1)$ is proved to have probability one by an almost-sure alternating activation ray. The critical base curve remains $(1-s)/(2+4s)$; this is the Bernoulli tree model, not the paper's general AG, FK-window or uniqueness result.

The explicit Husimi triangle cactus now has an [exact homogeneous criticality and
direct-bond penalty window](results/fk-qcritical/docs/CACTUS-EFFECTIVE.md) on its actual
independent bonds, together with separated triangle/double-ray geometry at bounded
line-graph distance. It is a complete scoped cactus theorem, not the general AG
essential-enhancement shift or the paper's Theorem 1.4.

A new [planar cut analysis](results/fk-qcritical/docs/PLANAR-CUT-OBSTRUCTION.md)
shows that the strict all-open-cut construction is unsatisfiable for arbitrary finite
sets on the existing dual-nonpercolating staircase. This delimits a sufficient proof
interface, not the paper's planar theorem or its at-most-one-cluster conclusion.

Added [exterior-only good-intersection refinements](results/fk-qcritical/docs/NESTED-EXTERIOR-STRATA.md)
and a [bounded-degree first-moment bound](results/fk-qcritical/docs/BERNOULLI-PC-POSITIVE.md)
proving $1/d\le p_c$ and explicit subcritical comparison-rate parameters. These do
not establish ordinary nested-metric $hgood$, FK domination, or uniqueness.

The [finite normalized FKG bridge](results/fk-qcritical/docs/WIRED-FKG.md) now
identifies wired component counts with the $\mathbb F_2$ corank and proves
positive association and correctly oriented Bernoulli comparison at $q\ge1$.
It remains finite; its $q<1$ reversal is not negative association.

Additional releases add [random-region disintegration](results/fk-qcritical/docs/RANDOM-REGION-KERNEL.md)
on genuine countable strata and a [covering-based reference comparison](results/fk-qcritical/docs/AG-COVERING-REFERENCE.md)
for the sleeved Bernoulli model. The first is not yet full Theorem 5.1 assembly;
the second requires selecting every original bond, not merely positive density.

A [net-indexed region comparison](results/fk-qcritical/docs/NET-CONVERGENCE-INTERFACE.md)
is also included, but only conditionally on `HasNetExteriorConvergence`; the net
upcrossing/martingale theorem this needs is still open.

A separately published [edge-domain comparison](results/fk-qcritical/docs/EDGE-DOMAIN-MONOTONICITY.md)
uses an explicit finite association hypothesis and stage monotonicity. Its correspondence
with genuine `finiteVolumeLaw` exhaustion and no-mass-escape remains to be established.

The planar [vertex-sealed circuit release](results/fk-qcritical/docs/SEALED-SEPARATION.md)
both rules out the older crossing-controlled exhaustion by a closed ray and provides
a valid replacement interface with concrete open-box-border/staircase instances. It
does not construct the general sealed family from dual nonpercolation.

The new [isolated-vertex FK-law result](results/fk-qcritical/docs/ISOLATED-VERTEX-LAW.md)
proves normalized invariance under adding free new vertices, including genuine
`finiteVolumeLaw` equality, with a wired counterexample marking the boundary restriction.
The new [fixed-vertex stage results](results/fk-qcritical/docs/FINITE-STAGE-NO-ESCAPE.md)
supply association and no-mass-escape at $q\\ge1$ on genuine nested finite boxes,
including a fully unconditional $q=1$ loop instance. An [independent-region mean repair](results/fk-qcritical/docs/RANDOM-REGION-L1-REPAIR.md)
and [countable exhaustion theorem](results/fk-qcritical/docs/NET-EXHAUSTIONS.md)
address different convergence hypotheses, not the general far-connection/AG geometry.

The planar [finite cut-graph crossing](results/fk-qcritical/docs/CUT-CROSSING-DUALITY.md)
proves below-to-above dual connectivity from left/right wall separation, through exact
outer/cell degree counts and handshake. This is the foundation of the subsequent
finite box duality, not a proof of Theorem 1.11.

The follow-up [finite primal/closed-bond duality](results/fk-qcritical/docs/CLOSED-BOND-PRIMAL-DUALITY.md)
now instantiates left-reachability, proves every cut edge closed, and gives a primal open
left-to-right walk in the absence of a closed dual crossing. Exact `gridCrossEquiv` and
`dualConfig` incidence is included; global uniqueness and compactness remain open.

The complementary [sealed parity-barrier component](results/fk-qcritical/docs/BOX-SEAM-SEPARATION.md)
proves that a simple bottom-to-top closed cell chain blocks every open primal
left-to-right walk, using a $\mathbb Z/2$ potential.

The completed [finite box crossing duality](results/fk-qcritical/docs/FINITE-BOX-DUALITY.md)
joins these results. For $n>0$, an open primal left-to-right crossing exists
exactly when there is no closed below-to-above path, with the corresponding
exclusive dichotomy. This is the bounded collapsed-dual result, not an
un-collapsing, compactness, infinite primal non-switching-order, or
`GlobalAtMostOne` theorem.

The new [source-form Proposition 4.2](results/fk-qcritical/docs/PROPOSITION42-SOURCE.md)
constructs the uniform star/cycle enhanced comparisons for source-boundary weak
limits and DLR classes, together with the quasi-transitive separated devices.
It also records the source's swapped enhanced-set labels in the subsequent
Theorem 1.4 paragraph. The essential-enhancement strict shift remains unproved.
The [AG-interface sharpness checks](results/fk-qcritical/docs/AG-SHARPNESS.md)
confirm that the strict decrement content is not avoidable and supply full-
device non-vacuity examples, but do not prove the positive-density shift.

The [actual profile-mass derivatives](results/fk-qcritical/docs/AG-MASS-DERIVATIVE.md)
now identify finite/cylinder derivatives with pivotal masses and repair the previous
closed-domain differentiability premise on the interior. The geometric pivot trade
inequality and supercritical baseline remain missing. Moreover, minimal cycle devices
[refute the old whole-region pivot premise](results/fk-qcritical/docs/PIVOT-TRADE-WINDOW.md);
only a per-event compact-window repair and approximation-conditional shift exist.
This is a correction to the repository route, not essential enhancement or a source counterexample.

The [subcritical Bernoulli baseline](results/fk-qcritical/docs/SUBCRITICAL-BASELINE.md)
is now proved from finite energy along a fixed walk, including root-independent criticality.
`FK.ReferenceBaseline` also proves the ordinary [supercritical baseline](results/fk-qcritical/docs/REFERENCE-BASELINE.md).

New bounded components also cover [clopen/dominated escape](results/fk-qcritical/docs/CLOPEN-ESCAPE.md),
[fixed-vertex monotone limit existence](results/fk-qcritical/docs/MONOTONE-LIMIT-EXISTENCE.md),
and [closed-staircase dual percolation](results/fk-qcritical/docs/BLOCKED-STAIRCASE.md).
The genuine FK finite-stage/source-partition instantiations, growing-vertex canonical limits,
and separating planar barrier remain open.

The [normalized nested exterior mixture](results/fk-qcritical/docs/NESTED-MIXTURE.md)
now proves genuine growing-vertex free finite-volume weak limits using real
vertex/edge inclusions and normalized fibre conditioning. Source lattice boundary
fields, wired-family limits, and canonicality remain open.

A [DLR specification-deviation reduction](results/fk-qcritical/docs/SPECIFICATION-DEVIATION.md)
proves mean-insensitivity uniqueness and constant/free-convention singletons. The
vanishing input for the genuine varying convention is still open.

A [conditional dual-limit bridge](results/fk-qcritical/docs/DUAL-LIMIT.md)
now lifts external-boundary equation (12) through weak convergence and reduces
total FK-family uniqueness to dual uniqueness plus `hdualizable`. The closed
versus all-open exterior bookkeeping is explicit. Dual strong uniqueness,
Euler certificates, actual dualizability and the planar cluster separation
remain open.

The latest bounded additions are [boundary-wiring order](results/fk-qcritical/docs/BOUNDARY-WIRING.md),
[finite specification nesting](results/fk-qcritical/docs/SPECIFICATION-NESTING.md),
[shell-first exploration](results/fk-qcritical/docs/NESTED-REGION-EXPLORATION.md),
[un-collapsed duality and cofinal crossings](results/fk-qcritical/docs/GRID-COFINAL-CROSSINGS.md),
and a [total arbitrary-event region kernel](results/fk-qcritical/docs/REGION-KERNEL-TOTAL.md).
The last proves an arbitrary-event disintegration identity and its dominated finite-region
form. The subsequent [conditional fibre-product coupling](results/fk-qcritical/docs/CONDITIONALLY-INDEPENDENT-COUPLING.md)
supplies the three-marginal ordered coupling and filtration-uniform upcrossing estimate;
the measurable random-region DLR assembly, metric exploitation, and final global/strong
uniqueness theorems remain open.

The [dual-parameter planar equation](results/fk-qcritical/docs/DUAL-PARAMETER-DUALITY.md)
now instantiates equation (12) at $p^*=1-p'$ exactly, including normalized FK relabelling,
its exterior-boundary conventions and DLR transport. The shared Euler input and global
planar/uniqueness arguments remain; this is the finite one-box result, not Theorem 1.11.

The new [infinite-volume FKG theorem](results/fk-qcritical/docs/INFINITE-VOLUME-FKG.md)
proves positive association for arbitrary weak FK limits at $q\ge1$ on every measurable
increasing pair, using cylinder continuity and inner-regularity. It does not construct
canonical limits or a DLR/uniqueness theorem.

Additional bounded packages prove [lattice circuit separation](results/fk-qcritical/docs/LATTICE-SEPARATION.md),
[frontier-mass determination](results/fk-qcritical/docs/FRONTIER-DETERMINATION.md),
and [fixed closed-boundary uniqueness](results/fk-qcritical/docs/COFINAL-FREE-BOUNDARY.md).
Their adaptive-region and cofinal-circuit obligations remain explicit.

Additional [source-region and ordered-fibre components](results/fk-qcritical/docs/ORDERED-FIBRE-CYLINDERS.md)
prove the integration/classification step once the source's ordered fibre limit
has been supplied. The [closed-frontier region packaging](results/fk-qcritical/docs/SOURCE-REGIONS.md)
gives general nested source conventions, correct finite `Finset` regions, and
ordered-kernel nonpercolation transfer; no completed global uniqueness or AG
critical shift follows from those inputs.

The random-region additions prove [joint conditional measurability](results/fk-qcritical/docs/RANDOM-EXHAUSTION.md)
and [finite sealed-region conditioning](results/fk-qcritical/docs/REGION-SEAL.md).
A [shell-first coupling bound](results/fk-qcritical/docs/NESTED-SPLIT-COMPARISON.md)
has its fixed shell-touching error, not the paper's vanishing arm event, and the
[AG shift interface](results/fk-qcritical/docs/AG-SHIFT.md) retains its two
critical-shift hypotheses. These are scoped building blocks, not completions
of Theorems 1.4, 1.9, 1.10 or 5.1.

The new [prime-dominated metric DLR package](results/fk-qcritical/docs/METRIC-DOMINATED-DLR.md)
proves nested-stage/free DLR closure from a nonpercolating stochastic majorant,
constructs the canonical metric growing family, and derives finite-stage prime
domination. Global uniqueness is now automatic, and the finite-stage-free
corollary removes exterior support as well. This remains restricted to metric
exhaustions and geometric boundary assignments, not general Proposition 1.8(2)
or Theorem 1.9.

[Source-union Proposition 1.8(2) is now proved](results/fk-qcritical/docs/PROPOSITION18-EXTERNAL.md):
actual exterior-configuration weak limits and coherent geometric Gibbs inputs with
`GlobalAtMostOne` belong to every coherent geometric all-box DLR target, at all
parameters. Unrelated noncoherent setoids remain excluded.

The new [exterior determination and planar assembly package](results/fk-qcritical/docs/PLANAR-ASSEMBLY.md)
adds finite convention-determining windows, almost-everywhere dual kernels and
all-box DLR transport, plus explicit primal/dual exactly-one-cluster assembly.
The enclosing-circuit, finite free duality, dual-uniqueness and phase hypotheses
remain explicit rather than being relabelled as a completed Theorem 1.11.

A second [nested outer-stage DLR proof](results/fk-qcritical/docs/GLOBAL-OUTER-CLOSURE.md)
supplies orientation-free moving-clopen rates and off-edge escape geometry. Its
source-form Proposition 1.8(2) remains explicitly tied to nested geometry and
edge-complement-supported boundaries. The same guide records an exact ordered-seal
counterexample relevant to Theorem 5.1's coupling route—not a refutation of the theorem.

The new [finite combinatorial enclosure theorem](results/fk-qcritical/docs/COMBINATORIAL-ENCLOSURE.md)
gives an exact cellular primal circuit with connected inside/outside and a
sealed path-hit statement. Arbitrary continuous global windows and cofinality
remain open, so Theorem 1.11 is still not claimed complete.

The follow-up [cellular sealed-cut assembly](results/fk-qcritical/docs/CELLULAR-SEALED-CUTS.md)
tolerates closed exit edges, restricts exact global closed frontiers to local
rotation windows, and constructs those windows' metric dual exhaustion from
actual dual nonpercolation. Pairwise-cofinal exact windows now yield the
original graph's `GlobalAtMostOne`. The required continuous embeddings,
strict-interior incidence and cofinality remain explicit inputs; finite free
duality, dual strong uniqueness and the enhancement/phase steps remain open.

A separate [dual-enhancement density theorem](results/fk-qcritical/docs/DUAL-ENHANCEMENT-DENSITY.md)
transports primal bounded-distance enhancement sets through exact local corner
links without assuming dual quasi-transitivity. This is a simple-dual graph
component; rotation data, finite-device duality and dual essentialness remain
unproved, as does Theorem 1.11.

The follow-up [dual source-window assembly](results/fk-qcritical/docs/PLANAR-SOURCE-WINDOW.md)
proves exact primal-lower/dual-upper enhanced profiles, all-source lower
comparison, conditional exactly-one-cluster windows and dual singleton windows.
The latter require matched dual devices, AG and literal equation (9); finite
free duality and the final dual-box/source and all-box compatibility still
remain. The separate primal/dual thresholds have not yet been combined into
an unconditional Theorem 1.11.

A small [continuous plane package](results/fk-qcritical/docs/CONTINUOUS-PLANE.md)
now defines actual finite Jordan-arc embeddings and complementary faces, proves
segment separation by an explicit detour, and constructs an exact one-edge
spherical window with primal incidence coverage. This is a useful local
realization check, not arbitrary continuous rotation extraction, cofinality or
a stochastic planar theorem.

A new [arbitrary-exhaustion strong-uniqueness bridge](results/fk-qcritical/docs/SOURCE-UNIQUENESS.md)
proves source-family singleton and nonpercolation from the literal nested
cylinder estimate and nonpercolating dominant. Compactness, boundary geometry,
exhaustion selection and Choquet are finished; Lemma 2.1 and AG remain as inputs.

The follow-up [source upper-window assembly](results/fk-qcritical/docs/SOURCE-WINDOW.md)
applies Prop 4.2 to every arbitrary-exhaustion source weak limit, identifies its
upper product with the AG window, handles the $p=0$ endpoint, and obtains one
positive radius uniformly over $p\le1$. This retains the actual AG strict shift
and nested equation (9) at every interior $p$; it is not unconditional Theorem
1.10.

A separate [deterministic-dominant uniqueness result](results/fk-qcritical/docs/DETERMINISTIC-DOMINATOR.md)
treats any geometric all-region source convention dominated by a Dirac mass at
a nonpercolating configuration, even one with infinitely many open edges. It
constructs an adaptive closed-frontier exhaustion and proves uniqueness within
that DLR class; its singleton wrappers require class membership. The general
random-dominant Theorem 5.1 remains unresolved.

A stronger [comparable-laws mechanism](results/fk-qcritical/docs/COMPARABLE-NONPERCOLATING.md)
now proves equality of any stochastically comparable, almost-surely
nonpercolating laws for one geometric all-region source convention. A
nonpercolating dominant **inside that DLR class** gives its singleton, using
normalized finite-base frontier strata rather than ordered-fibre martingales.
An arbitrary external common dominant and mutually unordered members remain
outside its scope, so general Theorem 5.1 is still unresolved.

A finite [arm-correction obstruction](results/fk-qcritical/docs/ARM-CORRECTION-OBSTRUCTION.md)
gives exact FK filtered masses $17/59$ and $21/71$ at $q=2$, $p=4/5$ on five
edges. Conditioning away a root-to-boundary arm therefore need not erase
boundary influence. This rejects one proposed repair, not closed-frontier
conditioning or the general theorem itself.

A new [local-pivot MSS and cylinder analysis package](results/fk-qcritical/docs/AG-LOCAL-PIVOT-MSS.md)
supplies uniform local modification trade constants and both clamp-free
arbitrary-coordinate increment/decrement windows. The local maps, uniformity,
convergence and baseline inputs remain open; it is not the general AG shift.

The earlier [finite adaptive nested exploration package](results/fk-qcritical/docs/ADAPTIVE-NESTED.md)
proved stopped free interiors, synchronized good intersections, and exact
nested transported marginal laws. The follow-up [ordinary nested-window package](results/fk-qcritical/docs/ORDINARY-NESTED-ARMS.md)
now proves exact induced small free laws, maximal-frontier stability, and
outside-coordinate copying. The follow-up [arbitrary nested global equation](results/fk-qcritical/docs/NESTED-GLOBAL-EQUATION-NINE.md)
proves the literal `NestedEquationNine` for every abstract NestedBox at interior
parameters, the exact `boundaryConnection` vanishing error, and the classical
source-family uniqueness assembly. The enhanced-profile coupling and AG strict
shift remain unresolved, so this is not all of Theorems 1.4 or 1.10.

A new [Burton–Keane component library](results/fk-qcritical/docs/BURTON-KEANE-COMPONENTS.md)
proves finite three-arm patches, positive encounters under explicit insertion
tolerance, and first-moment/Følner and finite-tree bounds. The separate
[DLR insertion-tolerance module](results/fk-qcritical/docs/DLR-INSERTION-TOLERANCE.md)
now proves actual finite-pattern finite energy for genuine FK-DLR laws at
interior parameters. The [encounter-tree package](results/fk-qcritical/docs/ENCOUNTER-TREE.md)
constructs an actual finite tree with centre degree at least three and all
leaves on the prescribed metric sphere. The follow-up
[automorphism and marked-forest package](results/fk-qcritical/docs/BURTON-KEANE-INVARIANCE.md)
proves actual $q=1$ source-law invariance, a conditional centre-local Følner
adapter, configurationwise forest bounds with a supplied forest, and a
finite-patch exactly-two argument. Its zero-mass exactly-two theorem requires
an explicit ergodic automorphism; its three-cluster theorem still requires the
multi-centre Følner bound. Full count constancy, general source invariance at
$q\ne1$ and a global BK theorem remain open.

The [affine-basis triangle package](results/fk-qcritical/docs/TRIANGLE-CIRCUIT.md)
proves genuine bounded/unbounded plane separation, a faithful three-segment
embedding, and an exact six-dart rotation/face equivalence. It is a complete
triangle instance, not arbitrary polygonal Jordan separation or a global dual
window construction.

The follow-up [straight-forest package](results/fk-qcritical/docs/STRAIGHT-FOREST.md)
proves path-connected complements for every straight labelled forest and
constructs connected spherical rotations/face equivalences from local incidence
ranks. Explicit tube attachment handles labelled-leaf induction, including
isolated and disconnected vertices. This still uses straight ranges, not
arbitrary continuous arcs or angular/dual incidence.

The [unit-total upper-law comparison](results/fk-qcritical/docs/ARBITRARY-FRONTIER-TOTAL.md)
makes a non-DLR upper law force common DLR frontier masses only when its
finite-base strata have unit totals. Nonpercolation does not itself supply that
property, so an arbitrary common-dominant Theorem 5.1 is still open.

The related [dominated source-compactness package](results/fk-qcritical/docs/DOMINATED-SOURCE-COMPACTNESS.md)
closes source-DLR laws under dominated weak limits, barycenters and coherent
conditional-stage subsequences. A two-sided stage sandwich produces a common
DLR dominant and cylinder equality, but an arbitrary global nonpercolating
dominant does not supply these finite-stage bounds.

An additional [endpoint-inclusive nested equation (9) route](results/fk-qcritical/docs/NESTED-GLOBAL-EQUATION-NINE.md)
now proves the literal estimate for every abstract `NestedBox` and every $0\le p\le1$
by arbitrary-boundary isolated-vertex deletion and an intersection-box transport.
It retains the actual observation roots and ordinary $\max(p,p')$ upper product;
it is not an enhanced adaptive coupling or an AG shift.

The [classical subcritical source-uniqueness theorem](results/fk-qcritical/docs/CLASSICAL-SUBCRITICAL.md)
is now proved for every $q>0$ at $p=0$ and in the interior, with the strict
condition $\max(p,p')<p_c(G,o)$ extended to all $0\le p<1$. It proves a
singleton full source family and a.s. nonpercolation, without an artificial
seed-edge premise. Empty-device comparisons, nested equation (9), the $q=1$
Bernoulli classification and edge-free handling replace any AG input. The
zero-$\theta$ critical exception and general nonpercolating-upper wrapper are
proved at every bounded rate. The unit-rate family is exactly the all-open
singleton; its nonpercolation is only used when genuinely assumed. Enhanced
windows and non-source conventions remain outside this scope.

The subsequent [source Proposition 1.8(2) and Theorem 1.9 completion](results/fk-qcritical/docs/SOURCE-THEOREM-19.md)
now proves the actual exterior-support bridge for arbitrary source-boundary
schedules. Consequently, every source-family member with almost-sure global
at-most-one belongs to every compatible geometric source convention, and the
classical source singleton is also the unique DLR law for each such convention.
This handles the allowed zero-$\theta$ critical case as well as strict
$\max(p,p')<p_c$, without an enhanced window or arbitrary raw non-source
setoids. No FKG inference is needed, including for $q<1$.

The [continuous arc transport package](results/fk-qcritical/docs/CONTINUOUS-REPARAMETRIZATION.md)
proves segment-range coverage by an intermediate-value argument and transports
exact carriers/actual faces through range-preserving Jordan parametrizations,
with segment and nondegenerate-triangle instances. It does not provide angular
extraction, arbitrary curved ranges, or the cofinal dual windows still needed
for Theorem 1.11. A new [exact unit-square window](results/fk-qcritical/docs/POLYGONAL-WINDOW.md)
then constructs bounded path-connected inside and unbounded path-connected
outside, real two-face and eight-dart spherical-rotation equivalences, plus
literal coverage on its own four-edge graph. Same-segment Jordan
reparametrizations include a genuinely non-affine quadratic example; this
remains a finite polygon, not a general induction or cofinal family.

A separate [common-frontier replacement analysis](results/fk-qcritical/docs/COMMON-FRONTIER-REPLACEMENT.md)
proves that constructing either a common DLR upper law or a common canonical-DLR
frontier minorant is already equivalent to pairwise uniqueness. This rules out
obtaining that replacement from compactness alone; it neither proves nor refutes
general Theorem 5.1. The companion [fixed-stage averaging counterexample](results/fk-qcritical/docs/ADAPTIVE-MARGINAL-OBSTRUCTION.md)
has two fair candidates satisfying the actual conditional-stage identities but
a common integral of $3/8$ instead of the fair mass $1/2$. The exact defect is
$1/8$, due to correlation with the upper-selected region. This refutes that
averaging step, not uniqueness or cofinal martingale convergence. The
[stopped joint-history calculation](results/fk-qcritical/docs/STOPPED-CONDITIONAL-OBSTRUCTION.md)
identifies the precise alternative: the actual joint conditional is $2/3$ on
upper-open and restores tower mass $1/2$, whereas the original marginal stage
is different. A common actual stopped joint conditional expectation does imply
equal observable integrals, but such an identification remains unconstructed
for general DLR candidates.

A new [square-lattice bond-star theorem](results/fk-qcritical/docs/SQUARE-LATTICE-STAR.md)
proves ordinary nonpercolation at $p=1/8$ and positive enhanced root
percolation for some interior independent activation. The coarse even-grid
law is exactly BBR's independent site law, and its Peierls chain is included
with CC-BY-4.0 attribution. This is a fixed-base strict comparison, not a
critical-window or arbitrary essential-enhancement theorem. A separate
[multi-centre pruning counterexample](results/fk-qcritical/docs/MULTICENTRE-FOREST-OBSTRUCTION.md)
shows that all-scales three-way arms can coexist with no forest preserving
all marked-centre degrees; that obstructs naïve pruning, not Burton–Keane.

A further independently rebuilt [upstream $\mathbb Z^d$ essential-enhancement library](results/fk-qcritical/docs/UPSTREAM-BBRAG.md)
now provides all 37 source modules and audited `theorem_1_1_unconditional`,
`theorem_1_1_full`, and `agStep` for single-rule site percolation. It is a
usable external theorem with the official CC-BY-4.0 licence, not a proof of
FK Theorems 1.4/1.10/1.11. Its translation-invariant activation rule has not
not being identified with the deterministic inhomogeneous profiles from Prop 4.2:
the new [bridge no-go](results/fk-qcritical/docs/BBR-BRIDGE-OBSTRUCTION.md)
proves that a finite-range BBR enhanced law has equal one-point marginals,
whereas the actual configured FK product has selected rate $7/12$ and
unselected rate $2/3$. Literal law equality is impossible for every BBR rule
and activation/base rate. This refutes only that representation, not
one-sided coupling or inhomogeneous phase proofs.

A new [square-grid scalar comparison](results/fk-qcritical/docs/SQUARE-LATTICE-PHASE-OBSTRUCTION.md)
proves that zero upper percolation requires $p'-\varepsilon\le p_c$ and that,
above that ordinary critical point, every unthinned edge defeats a homogeneous
subcritical majorant. An explicit two-edge example computes joint open mass
$2691/5000$. This refines the required deactivation theorem rather than proving
or disproving an inhomogeneous/BBR approach.

The [conditional-independence stopped-history package](results/fk-qcritical/docs/STOPPED-SELECTION.md)
then adds a genuine ordered triple with fair candidates, proves its joint
stopped values are $2/3$ and retains exact defect $1/8$. It explicitly computes
all attained/null fibres and the likelihood ratio producing a fair open fibre,
while proving that global history weighting is an additional condition. This
sharpens the missing joint-kernel input without proving or refuting Theorem 5.1.
The follow-up [analytic stopped-kernel layer](results/fk-qcritical/docs/JOINT-STOPPED-KERNEL.md)
now proves a genuine reverse joint filtration with actual Markov fibres and
cofinal cylinder equalities whenever the joint stopped conditionals agree.
This removes an analytic gap while leaving that DLR-specific agreement itself
explicitly unproved.

Four further checked packages now document precise mathematics rather than
placeholders: a [one-site slope obstruction](results/fk-qcritical/docs/CROSSING-POLYNOMIAL-NOGO.md)
satisfying `ModProp`, [actual square Følner windows](results/fk-qcritical/docs/FOLNER-SQUARE-GRID.md)
with boundary ratio vanishing, a [stationary finite-tile upper coupling](results/fk-qcritical/docs/UPPER-PROFILE-PERIODIZATION.md)
with ordered support, and a [cell-dual exterior-face obstruction](results/fk-qcritical/docs/CELLULAR-RECTANGLE-OBSTRUCTION.md)
for finite rectangles. They add useful components while retaining the still
unproved critical, forest, conditional and global-dual obligations. A newly
proved [exterior-separated bridge trifurcation theorem](results/fk-qcritical/docs/EXTERIOR-SEPARATED-TRIFURCATION.md)
constructs a canonical acyclic bridge forest preserving all marked centres’
degree whenever the stronger arm condition holds. It explicitly includes a
nonvacuous four-star witness and central-cycle exclusions; the percolation and
Følner instantiation is separate work. I subsequently recovered and freshly
compiled an abandoned worker's explicit [Bernoulli east-shift ergodicity proof](results/fk-qcritical/docs/BERNOULLI-SHIFT.md)
on the actual square grid. It gets general wandering-coordinate ergodicity,
all constant product laws, and zero probability of exactly two clusters at
interior rates; this does not establish the separate three-cluster theorem.
A new [actual-grid encounter-density obstruction](results/fk-qcritical/docs/SQUARE-ENCOUNTER-OBSTRUCTION.md)
further proves that all-open supplies genuine all-scale arms at every vertex,
making the patched marked count quadratic rather than sublinear. Thus that
particular Følner marker cannot be instantiated on Z² at all; exterior-separated
geometry or a different analytic support is required. This is not a
Burton–Keane counterexample.

Two subsequent checked scoped components extend the coordinate theorem to
[ergodicity of every nonzero square-grid translation](results/fk-qcritical/docs/ARBITRARY-GRID-TRANSLATION.md)
and repair the old unit-square exterior-cell obstruction with a
[globally embedded five-cell, exterior-wired dual](results/fk-qcritical/docs/GRID-SQUARE-CELL-REPAIR.md).
The former gives invariant zero/one laws and exactly-two exclusion, not a
third-cluster/count-constancy result. The latter proves exact finite FK weight
and normalized PMF equalities, but cannot discard its exterior wiring and does
not create cofinal geometry or a dual phase/strong-uniqueness theorem.

Three more freshly built scoped packages add a
[finite domino planar assembly](results/fk-qcritical/docs/DOMINO-ASSEMBLY.md),
a [bridged square comb for axis-supported counting](results/fk-qcritical/docs/COMB-ENCOUNTER.md),
and a [periodized-mixture componentwise bound and mean-rate counterexample](results/fk-qcritical/docs/PERIODIZED-MEAN-OBSTRUCTION.md).
They retain their finite/axis/endpoint scopes; none closes the stopped-conditional,
general FK enhancement, global planar or three-cluster theorem. A further
[finite exchangeable closed-region package](results/fk-qcritical/docs/FINITE-CLOSED-REGION.md)
proves correct stopped-condition transport, general finite normalized-fibre
disintegration, and a positive uniform model satisfying the stopped-agreement
premise. Its independent main and audit rebuilds are clean; it is not an
infinite-volume FK or nonexchangeable Theorem 5.1 construction. A complementary
[spanning-tree vertex-cut theorem](results/fk-qcritical/docs/SEPARATING-SPANNING-TREE.md)
also preserves genuine three-way separation under every connected spanning
subgraph and supplies a genuine marked-count adapter. It does not construct the
probabilistic trifurcation boxes or open forests still required by Burton–Keane.
The newly checked
[full infinite-cluster-cardinality theorem](results/fk-qcritical/docs/INFINITE-CLUSTER-ERGODICITY.md),
[selective joint-tail identification](results/fk-qcritical/docs/RANDOM-STOPPED-TAIL.md),
and [explicit stationary BBR bridge window](results/fk-qcritical/docs/STATIONARY-BRIDGE-SHIFT.md)
add distinct analytic and reference-model components. They respectively do not
bound the cluster cardinal by one, do not supply the FK conditional agreement,
and do not identify the enhanced BBR law with the FK path profile. Three
subsequent checked packages now cover
[genuine trifurcation-box patches](results/fk-qcritical/docs/BOX-TRIFURCATION.md),
[actual square-grid dual-cut separation](results/fk-qcritical/docs/GRID-DUAL-CIRCUIT-SEPARATION.md),
and [stationary actual FK upper-profile mixtures](results/fk-qcritical/docs/UPPER-ROW-PERIODIZATION.md).
These prove finite-energy box positivity with all automorphism hypotheses,
configurationwise closed-cut trapping, and exact mean-rate formulas plus the
baseline phase comparisons. The Følner box count, dual-shell probability and
middle enhanced phase range remain open, so the paper's main results are still
not formalized. The new [quantitative block-resampling layer](results/fk-qcritical/docs/BLOCK-RESAMPLING.md)
proves normalized arbitrary finite-block conditional FK laws and DLR lower
insertion bounds, while keeping its floor fixed-block and no exhaustion uniform.
Finally, [arbitrary rectangular finite duality](results/fk-qcritical/docs/GRID-RECTANGLE-CELL-REPAIR.md)
proves the explicit F2 cellular sphere, normalized spherical dual and exact
exterior-wired whole-grid model for all positive rectangle dimensions. A subsequent [cofinal carrier family](results/fk-qcritical/docs/GRID-RECTANGLE-COFINAL.md)
proves nested/cofinal global vertices, bonds and interior cells, with exact
exterior-wired dual PMF transport at each stage. It does not construct the
projective/external DLR limits needed for global dual uniqueness.
The new [ordered star-enhancement interval](results/fk-qcritical/docs/SQUARE-LATTICE-STAR-INTERVAL.md)
also proves ordinary-zero versus enhanced-positive root percolation throughout
$0<p<1/4$, with exact marginals and pointwise ordering; it is not an FK
critical-window theorem.

Five further scoped components are documented for [disjoint-tile normalization](results/fk-qcritical/docs/TRIFURCATION-BOX-FOLNER.md), [one-box contraction](results/fk-qcritical/docs/BOX-COMPONENT-CONTRACTION.md), [exact block posteriors](results/fk-qcritical/docs/POSITIVE-BLOCK-POSTERIOR.md), [quasi-transitive pivot bounds](results/fk-qcritical/docs/QUASI-TRANSITIVE-ORBIT-COVER.md), and [nonexchangeable finite coupling](results/fk-qcritical/docs/NONEXCHANGEABLE-CLOSED-FRONTIER.md). The last model really has unequal FK source marginals and a non-swap joint PMF, local closed-history agreement $3/4$, and explicit positive-mass loss of cofinality on open exteriors. The disjoint-clump count, enhanced phase, general AG and tail recovery remain open.

The subsequent [external split-rectangle theorem](results/fk-qcritical/docs/RECTANGLE-EXTERNAL-DUALITY.md) now proves normalized FK duality for every finite interior/exterior split, with the actual exterior-component conventions and correct dual parameter, plus finite-label DLR transport and stage forms. This is equation (12) at the explicit finite-label scope; it does not prove a projective/full-grid convention or enhanced phase theorem.

Five additional scoped packages now cover [finite terminal forest counting](results/fk-qcritical/docs/TERMINAL-FOREST.md), [open-connected trifurcation cores](results/fk-qcritical/docs/CONNECTED-TRIFURCATION-CORE.md), [complete closed-stratum reconstruction](results/fk-qcritical/docs/CLOSED-STRATUM-REVERSE.md), [exact likelihood normalizers](results/fk-qcritical/docs/CLOSED-FRONTIER-LIKELIHOOD.md), and [exterior-forced split planar windows](results/fk-qcritical/docs/EXTERIOR-FORCED-CELLULAR-SEALED.md). They establish the finite/local mechanisms exactly, while the disjoint-clump count, actual grid split-window realization, enhanced phase and global tail reconstruction remain unresolved.

Two newly reviewed packages add [pair-closed trace derivatives](results/fk-qcritical/docs/QUASI-TRANSITIVE-TRACE.md)
and [decreasing arm-mass limits](results/fk-qcritical/docs/ARM-MASS-LIMIT.md).
The first gives actual finite dependent-window independent-product derivatives
under self-covering, not a strict FK critical shift. The second proves the needed
continuity-from-above and fixed-root baseline; its deactivation/source-window
conclusions retain the genuine local-map or `DeactivationShift` inputs.

The next two checked components add a [conditional root-uniform source window](results/fk-qcritical/docs/ROOT-UNIFORM-SOURCE.md)
and a [complete finite residual formula](results/fk-qcritical/docs/GLOBAL-CLOSED-RESIDUAL.md).
The first takes finite orbit minima after genuine device/law transport and still
requires every representative deactivation shift. The second retains the exact
noncofinal mass $5/6$ in the finite source calculation; it is not a tail or
uniqueness theorem.

A subsequent checked [square-grid split-window package](results/fk-qcritical/docs/GRID-SQUARE-SPLIT-WINDOW.md)
realizes actual translated one-cell and domino `SplitDualRegionWindow`s, with
exact global endpoints and a genuine shared-side two-cell connection. Their
strict primal interiors are empty, so cofinality and global uniqueness remain
open rather than being inferred vacuously.

The new [cactus deactivation theorem](results/fk-qcritical/docs/CACTUS-DEACTIVATION-SHIFT.md)
proves actual fixed-root and global `DeactivationShift` at the explicit Husimi
cactus's exact ordinary critical value, using its two-rate branching penalty
window rather than pivot surgery. The later [matched source-device package](results/fk-qcritical/docs/CACTUS-SOURCE-DEVICES.md)
now identifies its direct-bond family exactly; obtaining the source weak-limit
and full FK/source phase remain separate open steps.

The [sparse-tile assembly](results/fk-qcritical/docs/SPARSE-TILE-ASSEMBLY.md)
now proves simultaneous marked-clump contraction, real first-exit square-
boundary terminals and the affine count `markedCount ≤ 8 * tileBound + 12`
from one explicit finite clump certificate. The certificate and its global-to-
finite clump packaging are still missing, so Burton–Keane is not yet proved.

The [weighted residual recovery layer](results/fk-qcritical/docs/WEIGHTED-RESIDUAL-REVERSE.md)
proves the exact selected-plus-ordinary decomposition and the bound
$|\mu[B|C]-\mu(B)|\le2\mu(C^c)$, with convergence when selected normalizers
tend to one and complete positive-stage stopped-history mixtures. Full-mass
closed-stage exhaustion and vanishing posterior deviation remain explicit FK
inputs; this does not complete Theorem 5.1.

Two further checked packages added the [cofinal exterior assembly](results/fk-qcritical/docs/GRID-DUAL-EXTERIOR-ASSEMBLY.md)
and [constructed disjoint trifurcation clumps](results/fk-qcritical/docs/DISJOINT-TRIFURCATION-CLUMPS.md).
The subsequent [rectangular orientation obstruction](results/fk-qcritical/docs/RECTANGLE-ROTATION-OBSTRUCTION.md)
proves the first package's exact incidence premises inconsistent, so its Global
AtMostOne implication is vacuous. A later [signed coverage adapter](results/fk-qcritical/docs/SIGNED-RECTANGLE-COVERAGE.md)
proves the required whole-grid exterior-avoiding coverage condition, but the
the [generic signed split/sealed assembly](results/fk-qcritical/docs/SIGNED-SPLIT-ASSEMBLY.md)
proved the repaired conditional `GlobalAtMostOne` interface, now instantiated by a direct [all-rectangle family and global theorem](results/fk-qcritical/docs/SIGNED-GRID-GLOBAL-UNIQUENESS.md).
The
second genuinely constructs fixed connected clumps, sparse disjoint translates
and finite arm data. The subsequent [fixed-clump Følner composition](results/fk-qcritical/docs/FIXED-CLUMP-BURTON-KEANE.md)
now proves three-cluster exclusion for translation-invariant probability
measures with finite-pattern insertion tolerance. The [classical count assembly](results/fk-qcritical/docs/CLASSICAL-BURTON-KEANE.md)
now proves full at-most-one and count constancy in `{0,1}` for interior
Bernoulli bond percolation and the stated ergodic square-grid class. Phase,
endpoint and enhanced/supercritical `q≠1` phases remain open, as is Theorem 1.11.
Separate [source subcritical at-most-one windows](results/fk-qcritical/docs/SOURCE-CLUSTER-CONSEQUENCES.md)
also exist for every bounded-degree graph and every positive `q`.

A subsequent [fixed-clump counting adapter](results/fk-qcritical/docs/FIXED-CLUMP-MARKED-COUNT.md)
now discharges the actual `hcount` for the constructed clump event on both
centered and tile-indexed sparse windows. It proves the affine bound without
extra geometry; [its direct Følner composition](results/fk-qcritical/docs/FIXED-CLUMP-BURTON-KEANE.md)
then proves the three-cluster exclusion for the exact measure classes just
described, without identifying the fixed event with the older square event.

A separate [cactus source-device construction](results/fk-qcritical/docs/CACTUS-SOURCE-DEVICES.md)
now supplies the actual `SourceEnhancementDevices` package with
`Scycle = Set.range baseEdge`, exactly matching the proved cactus deactivation
shift. Its [source weak-limit window](results/fk-qcritical/docs/CACTUS-SOURCE-WINDOW.md)
now proves global and root-uniform nonpercolation for the interior cactus
weak-limit family. All-source-DLR uniqueness and the general enhanced FK phase
remain separate.

For rectangular duality, [the actual stage dual limits](results/fk-qcritical/docs/STAGE-DUAL-LIMITS.md)
construct a global `BoxExhaustion` and transport free-primal/exterior-wired-dual
conditional weak limits at the exact dual parameter. This is genuine external
convergence, not arbitrary-convention projectivity or supplied dual uniqueness.

Two finite [full-mass closed-stage examples](results/fk-qcritical/docs/FULL-MASS-CLOSED-STAGES.md)
now instantiate the residual theorem nondegenerately: one uses an actual
finite-box DLR law for all cylinders, the other distinct finite sources on one
cylinder. Both become universal from stage one, so the infinite adaptive
cofinality and all-region source-DLR construction remain open.

A direct [signed two-by-two rectangular rotation](results/fk-qcritical/docs/SIGNED-RECTANGLE-TWO-BY-TWO.md)
now constructs a genuine 24-dart `RotationSphere`, proves its five face cycles
and signed incidence, and instantiates whole-grid coverage at every translation.
It is a nonvacuous finite example, not the all-rectangle or global assembly.

A new [left-spoke AG comparison](results/fk-qcritical/docs/CACTUS-LEFT-SPOKE.md)
proves real fixed-root/global `DeactivationShift` and an interval above `pc0`
where homogeneous percolation is positive but the left-spoke-deactivated cactus
product has zero percolation. The comparison uses an exact penalty window and
one-sided product domination, not a mean rate or cactus pivot surgery; it is
not a general FK/DLR phase theorem.

The new [proper infinite residual instance](results/fk-qcritical/docs/PROPER-INFINITE-RESIDUAL.md)
uses strictly growing proper stages on an actual q=1 Bernoulli DLR source,
retaining the non-regionally-cofinal residual branch while recovering full mass.
The [cactus source-DLR bridge](results/fk-qcritical/docs/CACTUS-DLR-DOMINATION.md)
extends the cactus dominant to every source-FK law and all source conventions,
but leaves the singleton DLR class unproved.

The [dual-stage strong-uniqueness package](results/fk-qcritical/docs/STAGE-DUAL-STRONG-UNIQUENESS.md)
proves actual dual singleton FKLimit/FKFamily at `q=1`, identifies the
arbitrary-exterior primal Bernoulli limit and supplies nonpercolation for
`3/4<p<1`. It also constructs real crossed source geometry and prime-subcritical
DLR transport; the canonical crossed free-DLR singleton needed for general
`q<1` strong uniqueness remains unproved.

The new [two-class tree deactivation theorem](results/fk-qcritical/docs/TREE-DEACTIVATION.md)
proves `criticalProb = 1/4` with critical nonpercolation and an exact strict
window `1/4 < b < 1/4+s/16` where deactivated class-zero bonds do not
percolate while the homogeneous law does. This is an exact independent-product
result, not an FK/DLR/source phase theorem.

The [ordinary subcritical assembly](results/fk-qcritical/docs/SUBCRITICAL-PLANAR-ASSEMBLY.md)
proves full source-FK and compatible source-DLR singleton/nonpercolation/on-
at-most-one under `4 * upperRateNN < 1`, including actual `q<1` instances such
as `q=1/2,p=1/16`. It also identifies ordinary primal Bernoulli limits and
their arbitrary-exterior free conditionals on the same grid. This is not an
enhanced window, threshold result, or completed all-rectangle theorem.

Two further results now close ordinary phase scopes rather than merely naming
inputs: [ordinary exact-one above the actual threshold](results/fk-qcritical/docs/ORDINARY-EXACT-ONE.md),
with zero count below, and [cactus source-FK and all-compatible source-DLR
singleton through upperRateNN ≤ pc0](results/fk-qcritical/docs/CACTUS-CRITICAL-SOURCE-UNIQUENESS.md).
The exact Bernoulli critical value is not asserted, and the enhanced cactus
`pc0+δ'` uniqueness remains open because above `pc0` ordinary NonPercolating is
null; a new fibre/likelihood argument is needed there.

The new [nonexchangeable infinite-tail residual theorem](results/fk-qcritical/docs/NONEXCHANGEABLE-INFINITE-RESIDUAL.md)
uses doubled independent products and exact prefix/tail independence to recover
full mass for every exterior-tail event on genuinely different sources while
proving nonvanishing deviation on a separating cylinder. This cleanly separates
tail likelihood recovery from the still-open finite-cylinder DLR uniqueness
problem.

That global configurationwise result is now actual, not merely conditional:
`globalAtMostOne_of_dualNonpercolation` uses the direct all-rectangle family to
prove primal at-most-one from dual nonpercolation. Discrete FK phases, crossed
free-DLR singleton, exact-one and full Theorem 1.11 remain separate.

The new [canonical crossed free-DLR singleton](results/fk-qcritical/docs/CROSSED-FREE-DLR-UNIQUENESS.md)
completes nonemptiness and uniqueness on the actual changing-face exhaustion for
`q<1` prime-subcritical parameters, including the explicit `4p'<1` window, and
identifies arbitrary-exterior primal limits. This is a genuine discrete unique
window, not a general enhanced/supercritical phase or finished Theorem 1.11.

The supplementary [quadrilateral attachment and one-column construction](results/fk-qcritical/docs/SIGNED-CELL-ATTACHMENT.md)
proves a generic non-loop cell attachment with exact face quotient, sphere and
flip-reindexing, then signed one-cell-wide `rectanglePrimal 0 n` rotations for
every `n`. This is independent of the completed direct all-rectangle family and
has no enhanced/FK-phase claim.

The new [high-rate primal source-FK phase](results/fk-qcritical/docs/HIGH-PARAMETER-EXACT-ONE.md)
proves almost-sure exactly-one infinite cluster for every source FK law when
$0<q<1$, $\operatorname{criticalProb}<p<1$ and $4(1-p)<1$. Ordinary lower
supercriticality uses empty-device Prop 4.2, while complementary dual first-moment
nonpercolation drives the completed all-rectangle planar theorem. Nonvacuous
actual $q<1$ source measures are supplied, but neither the FK family singleton,
$p_c=1/2$ nor the general enhanced Theorem 1.11 is asserted.

The new [four-bond cell-cycle reference model](results/fk-qcritical/docs/SQUARE-CYCLE-ENHANCEMENT.md)
proves DeviceEssential cell activations, neighbouring-cell connectivity, exact
inhomogeneous/BBR marginals, and a strict root-percolation comparison uniformly
for arbitrary $r\le p<1/4$ and activation bounded below by one proved interior
rate. It is a non-FK independent-product model, with no `hAG` or phase assertion.

The [cactus enhanced unit-total reduction](results/fk-qcritical/docs/CACTUS-ENHANCED-UNIT-TOTAL.md)
isolates the sole remaining unit-stratum premise for the strict-window dominant
and proves $p=0$ and positive-rate $q=1,pc0$ nonvacuity. Positive $q<1$ enhanced
uniqueness and general Theorem 5.1 remain explicitly open.

The [modular tail-to-DLR bridge](results/fk-qcritical/docs/RESIDUAL-TAIL-DLR.md)
proves same-specification DLR equality iff exterior-tail restrictions agree.
A specification liminf is tail measurable and reverse-martingale/recovering-
integration identifies every finite-cylinder mass. Product residual and coherent
source-DLR adapters retain their actual hypotheses; arbitrary pair equality is
not supplied.

The [critical self-duality and coexistence package](results/fk-qcritical/docs/CRITICAL-SELF-DUALITY.md)
proves the exact Bernoulli face-dual law at 1/2, dual Burton–Keane on one sample,
and exact root-theta/probability characterizations of primal/dual exact-one
coexistence. Excluding such coexistence yields pc≥1/2 conditionally; no planar
arms, RSW or threshold equality is claimed.

Two more finite-volume inputs now strengthen the ordinary threshold program. The
[self-dual crossing module](results/fk-qcritical/docs/SELF-DUAL-CROSSING.md)
proves $1\le P_p(\operatorname{Cross}_n)+P_{1-p}(\operatorname{Cross}_n)$
for positive $n$, hence its $1/2$ crossing bound, but not the reverse event
equality, RSW or Kesten completion.

The [adaptive-frontier defect estimate](results/fk-qcritical/docs/ADAPTIVE-FRONTIER-DEFECT.md)
bounds same-base canonical DLR cylinder disagreement by the common upper law's
missing stratum mass, with limiting/zero corollaries. It does not construct
zero-defect replacements or general source uniqueness.

The [acyclic FK window](results/fk-qcritical/docs/EMPTY-CUTSET-WINDOW.md)
proves actual constant-free shifted-metric DLR nonpercolation on the reduced-word
tree for $q>1$ and $1/4<p<q/(q+3)$, including an explicit prime-product member.
This is not canonical SourceFK/source-DLR uniqueness, a $q<1$ window, or general
AG enhancement.

The [general ordinary rectangle package](results/fk-qcritical/docs/RECTANGLE-SELF-DUAL.md)
proves exact swapped-dimension complementary crossing bounds and a $1/2$ bound for
long rectangles with $0<k\le n$, including $n=2k$. These are valid one-sided
inclusion results, not the missing hard wide-aspect RSW estimate.

The [forest upper-law fibre computation](results/fk-qcritical/docs/FOREST-UPPER-ZERO-DEFECT.md)
proves prime-product stratum terms equal actual random-region probabilities on
acyclic graphs, yielding zero adaptive-frontier defect from nonpercolation. A
positive-parameter $q=1/2$ tree instance and source-FK dominant pair are genuine.
Cyclic/enhanced products, source-FK singleton and general Theorem 5.1 stay separate.

The [high-rate fixed square-stage branch](results/fk-qcritical/docs/HIGH-PARAMETER-STAGE-UNIQUENESS.md)
now has full-sequence convergence and a nonempty singleton for $0<q<1$ and
$4(1-p)<1$, using strict reindexing, crossed-dual uniqueness and compactness.
Its selected law also has exact-one under the additional ordinary supercritical
condition. Arbitrary-exhaustion source-FK and canonical all-region uniqueness
are still separate.

The [cycle-cutset obstruction](results/fk-qcritical/docs/CYCLE-CUTSET-OBSTRUCTION.md)
rules out all-empty certificate shortcuts under arbitrary boundary partitions
and shows that cofinal all-empty free certificates force acyclicity. It contains
an actual triangle-cactus instance, not a stochastic phase conclusion.

The [ordered FK-upper/BBR reference bridge](results/fk-qcritical/docs/FK-BBR-ESSENTIAL-BRIDGE.md)
uses the actual essential BBR-enhanced cell law, has exact ordinary/overlay bond
marginals, and proves the literal upper product's p'<1/4 nonpercolation and
selected-open decrement with computed examples. No FK-overlay identification or
enhanced phase theorem follows.

The [literal upper-law counterexample](results/fk-qcritical/docs/LITERAL-UPPER-UNIT-TOTAL-OBSTRUCTION.md)
computes a positive q<1 unit-total sum of exactly 7/6 on the complete two-vertex
graph. This blocks a universal normalization argument for arbitrary upper
products, but does not decide the infinite cactus hypothesis.

The [finite-patch coexistence robustness theorem](results/fk-qcritical/docs/RAY-COEXISTENCE-OBSTRUCTION.md)
proves exact-one primal and complementary-dual clusters on a real positive-ray
configuration and after every arbitrary finite Boolean patch. It defeats a
purely configurationwise Harris exclusion, not the probabilistic theorem.

The [Harris contact-collision package](results/fk-qcritical/docs/HARRIS-CONTACT-COLLISION.md)
proves actual alternating-contact collision in arbitrary integer boxes and a
global obstruction for four robust directional arms, with simultaneous split-
ray witnesses for those arms. No positive arm probability, RSW or critical bound
has been derived.

The [robust-contact nullity theorem](results/fk-qcritical/docs/ROBUST-CONTACT-NULLITY.md)
proves ordinary critical Bernoulli mass zero for the full four-infinite-contact
robust-arm package. Same-sample primal/dual at-most-one creates contradiction
through the actual collision, without assuming Harris nonpercolation. Weaker,
bounded or alternative positive-probability arms remain necessary.

The [explicit quantitative Peierls example](results/fk-qcritical/docs/EXPLICIT-PEIERLS.md)
proves a numerical positive root-percolation lower bound and criticalProb≤sqrt(2703/2704)
through exact two-bond block transport, with ordinary almost-sure exact-one at
that high rate. It does not identify criticality or strengthen the near-1/2 case.

The [selected high-law source-DLR membership](results/fk-qcritical/docs/HIGH-PARAMETER-SOURCE-DLR.md)
places highPrimalStageLaw in every compatible all-region source-DLR class at
positive q<1, ordinary critical p, and dual first-moment parameters. This is a
common member, not source-class uniqueness or arbitrary weak-limit equality.

The [robust-arm degeneration theorem](results/fk-qcritical/docs/ROBUST-ARM-NULL.md)
proves literal RobustLeftArm is exactly the full straight west ray via height-
zero cuts, giving fixed/contact/four-arm Bernoulli-null events at every p<1.
Alternative bounded or probabilistic arms remain necessary.

The [finite mixed-contact certificate](results/fk-qcritical/docs/FINITE-CONTACT-CERTIFICATE.md)
constructs a genuine six-bond Bernoulli(1/2) cylinder of mass 1/64 whose every
member has bounded primal and complementary-dual contact packages in separate
boxes, with a robust coexistence witness at rayConfig. Arbitrary finite patches
also get positive cylinders with a coexistence point. Robust arms, positive
coexistence mass and criticality remain unproved.

The [finite max-rate refresh obstruction](results/fk-qcritical/docs/MAX-RATE-REFRESH-OBSTRUCTION.md)
computes the free parallel-edge partition 7/16 and open marginal 4/7 at
q=p=1/2, but 2/3 after an unconditional p' refresh, a discrepancy 2/21. The
auxiliary-open/closed rates 1/2 versus 2/3 identify the required state-dependent
FK heat bath; valid state-dependent invariance is not contradicted.

The [cyclic literal-upper obstruction](results/fk-qcritical/docs/CYCLIC-LITERAL-UPPER.md)
computes base strata 1/9 and 20/23 on a real free triangle, giving 203/207<1 at
positive q<1. It includes region-orientation and free-FK normalization tests,
but makes no claim about the infinite-cactus enhanced hypothesis.

The [wide-crossing and planar-junction package](results/fk-qcritical/docs/WIDE-CROSSING.md)
proves bottom-cylinder exact masses and P_half(Cross_{2k,k})≥2^{-(2k+1)}>0,
ordinary covariance/transpose FKG, and any-open-horizontal/vertical-walk meeting
in a real finite box via explicit cell-chain separation. This is deterministic
finite geometry, not uniform RSW or Kesten.

The [ordinary four-wall contact result](results/fk-qcritical/docs/FOUR-WALL-CONTACT.md)
proves an exact shared-vertex equivalence between horizontal-and-vertical
crossing and one component meeting all four walls. Ordinary-product FKG gives
critical mass at least 1/4 throughout the stated near-square scales and integer
translations. No disjoint arms, wide RSW, or criticality is inferred.

The [state-dependent parallel-edge enhancement](results/fk-qcritical/docs/PARALLEL-CUTSET-STATE-DEPENDENT.md)
produces the exact 5/9 lower enhanced rate from auxiliary closure, a genuinely
IID ordered stationary density invariant for the actual modified jump, and
lower stochastic domination below actual FK 4/7. This is a finite calculation,
not an infinite AG/phase proof or an FK law equality.

The [explicit enhanced cactus interval](results/fk-qcritical/docs/EXPLICIT-CACTUS-GATE.md)
covers every original parameter in $[43/357,21501/178499]$ at $q=1/2$. Its
literal source upper products are nonpercolating, dominate all actual source-FK
laws, and retain all compatible geometric source-DLR memberships. The enhanced
prime rates exceed ordinary cactus criticality, but neither source singleton
nor general AG follows.

An [actual-grid boundary obstruction](results/fk-qcritical/docs/HIGH-PARAMETER-BOUNDARY-OBSTRUCTION.md)
opens a three-edge exterior detour that exactly wires the canonical boundary
of a one-bond primal box. Constant-free and source specifications have
normalizations $pq+(1-p)q^2$ versus $q$ and all-open masses
$\operatorname{prime}(q,p)$ versus $p$. This blocks a naive pointwise
identification, not a claim of infinite-volume DLR nonuniqueness.

The [countable-carrier dominant theorem](results/fk-qcritical/docs/COUNTABLY-SUPPORTED-DOMINATOR.md)
intersects reverse-martingale good sets before selecting one of countably many
selected closed-frontier exhaustions. It proves pairwise and strong source
uniqueness for a common dominant with a countable full-mass nonpercolating
carrier. The arbitrary-dominant form of Theorem 5.1 remains open.

The [infinite-cactus triangle-stratum calculation](results/fk-qcritical/docs/CACTUS-TRIANGLE-BLOCK.md)
now preserves the full exterior product while comparing a literal upper-law
region mass $F(8/9)$ with its free-FK stratum term $F(20/23)$, and proves the
strict missing factor $F(4/207)$. This is an exact one-block defect, not a
unit-total identity or a source-uniqueness theorem.

The [scale-bounded alternating-arm package](results/fk-qcritical/docs/SCALE-CONTACT-CERTIFICATE.md)
replaces null robust all-box arms by paths in one genuine translated box. An
explicit cylinder has positive critical mass at every $N$ and lower bound
$2^{-(4N+10)}$; a constructed member has exact-one primal/dual coexistence
and four infinite contacts. Positivity of the coexistence event and uniform
RSW remain unproved.

The [non-square free-limit theorem](results/fk-qcritical/docs/WIDE-RECTANGLE-GEOMETRY.md)
extends the selected high parameter law beyond squares to actual
$2k\times4k$-cell boxes at $(-k,-2k)$. It proves arbitrary-exterior full
sequence convergence for $4(1-p)<1$ through exact rectangle duality and strict
reindexing into the square crossed-DLR class. This remains one fixed free
exhaustion, not arbitrary-source uniqueness.

The [high-param common source specification](results/fk-qcritical/docs/HIGH-PARAMETER-SOURCE-FAMILY.md)
identifies the entire `SourceFKMeasures` family with every compatible
all-region source-DLR class in the supercritical first-moment regime. All
such DLR classes are set-equal, and the wide free-limit member belongs to the
common class. Strong uniqueness is reduced exactly to agreement of the
exterior-tail trims; that agreement remains unproved.

A new [Borel–Cantelli recurrence theorem](results/fk-qcritical/docs/RECURRENT-SCALE-CONTACT.md)
constructs independent disjoint-support copies of the scale-contact cylinder,
proving almost-sure infinitely recurring bounded alternating arms at each
finite scale and all scales jointly. It is a recurrence of separated finite
boxes, not positive coexistence, fixed infinite arms, or RSW.

The [detour-sensitive source bridge](results/fk-qcritical/docs/SOURCE-DETOUR-BRIDGE.md)
identifies exactly when the canonical external-component source partition is
free, then derives normalized law equality and cofinal/eventual comparison.
It also gives same-exterior free–source–wired comparisons for $q\ge1$ and an
actual nonclosed two-spoke boundary that remains free. Detour-freeness is an
explicit additional geometric hypothesis, not a consequence inferred from
any uniqueness or percolation statement.

The [wide-crossing junction obstruction](results/fk-qcritical/docs/WIDE-CROSSING-JUNCTION-OBSTRUCTION.md)
shows two half-box horizontal crossings and a broad vertical crossing need not
glue into a horizontal crossing. Exact endpoint analysis gives this at every
positive scale, and FKG gives premise mass at least $1/8$ for $n\ge2$. It is
an obstruction to that naive shortcut only, not to a selected-path RSW proof.

The [disagreement-cluster/interchange package](results/fk-qcritical/docs/DISAGREEMENT-CLUSTERS.md)
shows disagreement nodes form finite clusters below a nonpercolating upper
configuration, and isolates the required FK interchange symmetry. It includes
exact general regional-swap identities and a real independent Bernoulli/Boolean
join example, but no general FK-switching theorem.

The [finite disjoint enhanced-device family](results/fk-qcritical/docs/DISJOINT-PARALLEL-STATE-DEPENDENT.md)
proves state-dependent invariance and actual normalized FK factorization for
arbitrary finite disjoint parallel-pair families. Joint half-parameter rates
show the lower enhanced product remains strictly below FK; this is not an
infinite volume AG shift.

Finally, [translated and aspect-reversed limits](results/fk-qcritical/docs/TRANSLATED-WIDE-GEOMETRY.md)
transport arbitrary-exterior conditional laws exactly, and construct a new
fixed quarter-turn wide exhaustion with the same high limit. Translations
remain explicitly pushforwards; arbitrary isometry/source uniqueness is not
asserted.

The [cactus midpoint-defect theorem](results/fk-qcritical/docs/CACTUS-MIDPOINT-DEFECT.md)
proves that the literal enhanced upper common dominant does **not** have unit
stratum totals anywhere in the explicit enhanced interval. A true canonical
DLR law has both spokes closed with mass exceeding $(1-p')^2$, while the
independent upper product has exactly $(1-p')^2$. One strict term makes the
whole upper series less than one. This invalidates that literal
normalization route without providing source nonuniqueness or a replacement
uniqueness proof.

The [ordinary two-point collision estimates](results/fk-qcritical/docs/ORDINARY-TWO-POINT.md)
combine FKG with almost-sure at-most-one to prove
$\theta_x\theta_y\le P(x\leftrightarrow y)$ for actual open paths, with
translation giving a distance-free root bound. A finite-set induction gives
$\theta_0^{|S|}$ for all-pair collision. Explicit formulas are numerical
consequences above the existing root threshold—not new threshold estimates.

Additional results show [upper strengthening cannot repair cactus unit totals](results/fk-qcritical/docs/CACTUS-PRODUCT-DOMINANT-OBSTRUCTION.md),
construct an explicit [picket-fence canonical source assembly](results/fk-qcritical/docs/PICKET-FENCE-SOURCE.md)
with disconnected infinite exterior branches, and synchronize
[BBR-cell reference windows](results/fk-qcritical/docs/BBR-CELL-CRITICAL-WINDOW.md)
below the actual grid threshold. The third is a strict separation of reference
marginals—not an FK source/DLR phase. The first restricts replacement
dominants but does not prove or disprove source uniqueness.

The next modules prove [sealed FK disagreement-fibre interchange](results/fk-qcritical/docs/DISAGREEMENT-FK-FIBRES.md)
and exhibit its $1/6\mapsto1/3$ bypass failure, compute the
[dependent parallel-bank](results/fk-qcritical/docs/DEPENDENT-PARALLEL-BANK.md)
normalized FK and state-dependent rates, and formalize
[first-crossing-height selection](results/fk-qcritical/docs/FIRST-CROSSING-HEIGHT.md)
with reflection, disjoint-support resampling and exact strata masses. These
are finite constructions: none of them proves general DLR uniqueness or RSW.

The final package from this batch proves [actual translation invariance](results/fk-qcritical/docs/TRANSLATED-HIGH-PARAMETER.md)
of `highPrimalStageLaw` at every square-lattice translation, after exact induced
box automorphism transport and identification through the crossed-dual source
singleton. Hence every translated wide free limit is now the same singleton.
More generally, every singleton `SourceFKMeasures` law is invariant under every
graph automorphism at interior parameters. This is not arbitrary-source tail
agreement or an enhanced threshold theorem.

A new [detour-free source-limit theorem](results/fk-qcritical/docs/DETOUR-FREE-SOURCE-LIMITS.md)
shows every strictly increasing cofinal selected detour-free source sequence
converges to `highPrimalStageLaw`, with omitted stages unrestricted. A
convergent full frequently-detour-free sequence is identified, and eventual
detour-freeness proves convergence. The explicit frequent-detour-free limit
class is nonempty by the nonclosed picket schedule, with published high-law
membership at the usual additional supercritical premise. No arbitrary
schedule is shown to have these geometric properties.

The [parallel multi-enhancement obstruction](results/fk-qcritical/docs/PARALLEL-MULTI-ENHANCEMENT-OBSTRUCTION.md)
shows every non-subsingleton shared enhanced set leaves the lower enhanced law
exactly equal to the base Bernoulli product, because each other enhanced edge
is an unblockable alternative. Normalized FK open mass remains strictly above
base at interior parameters, while the subsingleton mechanism retains positive
improvement. It is a cutset failure only, not evidence against general
essential enhancement.

Four new packages analyze [cluster completion](results/fk-qcritical/docs/CLUSTER-COMPLETION-OBSTRUCTION.md),
[forest projective laws](results/fk-qcritical/docs/FOREST-PROJECTIVE.md),
[high-parameter ergodicity](results/fk-qcritical/docs/HIGH-PARAMETER-ERGODICITY.md),
and [supercritical block contacts](results/fk-qcritical/docs/SUPERCRITICAL-BLOCK-LIMIT.md).
Completion preserves rather than repairs the cactus normalization defect. The
forest projective law has a sharp tree phase. The high-primal law is ergodic
under every nonzero translation, with a still-unidentified cluster-count
constant. Block common-contact/exit probabilities tend to one above the
ordinary critical point, not at a computed critical value.

The [stopped FK assembly](results/fk-qcritical/docs/STOPPED-FK-ASSEMBLY.md)
now proves global interchange invariance for finite independent FK product–join
laws on sealed/free selected regions. Its complete normalized stopped-history
fibres preserve the same interchange, producing cofinal conditional agreement
and—when those regions are increasing and edge-cofinal a.s.—equality of the two
finite FK PMFs. A true nonexchangeable model confirms the symmetry is regional,
not source exchange. General arbitrary-dominant Theorem 5.1 remains open.

The final package formalizes [attached first-height primal/dual contours](results/fk-qcritical/docs/FIRST-CROSSING-CONTOUR.md):
a projection induction locates a top cut dart, with a closed-cell dual endpoint
exactly equal to its `dualLo`, while allowing non-bottom-to-top paths. A
rightmost attachment column yields disjoint refined first-height strata,
exact mass sums and off-support factorization. Reflection is reconstructed
without a false pathwise-equivariance claim. Standard lowest-crossing/RSW
remains open.

A [source-family BBR obstruction](results/fk-qcritical/docs/BBR-SOURCE-OBSTRUCTION.md)
now separates percolation classes, not just formulas: all actual source-FK laws
have zero global percolation when $p'<p_c$, but positive BBR activation forces
mass $>0$ for its cell overlay. That overlay is excluded from the source family
and no source member can stochastically dominate it. A synchronized window
retains genuine source existence and base-profile positivity; it does not
construct an FK enhancement or identity.

The [off-critical self-duality theorem](results/fk-qcritical/docs/OFF-CRITICAL-COEXISTENCE.md)
characterizes exact-one primal/complementary-dual coexistence by the two root
probabilities and gives its zero-one law. Above the common complementary
threshold coexistence has full mass and below either it vanishes. At an
off-centre interior point full coexistence is equivalent to $p_c<1/2$;
excluding it everywhere off centre yields $1/2\le p_c$. The actual critical
point remains unresolved.

The [supercritical free-tree cluster theorem](results/fk-qcritical/docs/FOREST-SUPERCRITICAL-CLUSTERS.md)
proves positive probability of two disjoint infinite clusters for the projective
free-forest source law when $p'>1/4$, with independence and root-child separation
proved constructively. A [nonparallel bypass enhancement](results/fk-qcritical/docs/NONPARALLEL-MULTI-ENHANCEMENT.md)
avoids the shared-bank collapse by closing a common unenhanced coordinate;
its triangle rates are strict lower below actual FK. And
[overlap-crossing gluing](results/fk-qcritical/docs/OVERLAP-CROSSING-GLUING.md)
extends square crossings by two columns at cost $c^2/2$, into an iterated
additive bound $(1/2)^{2^{m+1}-1}$—not fixed multiplicative RSW.

The next three checked packages add [anchored block/external-arm certificates](results/fk-qcritical/docs/ANCHORED-BLOCK-LIMIT.md), a [selected high-primal dual and cluster-count window](results/fk-qcritical/docs/HIGH-PARAMETER-COUNT-WINDOW.md), and [dependent stopped FK mixtures](results/fk-qcritical/docs/DEPENDENT-STOPPED-MIXTURE.md). The first has exact cofinal mass limits and fixed-support Bernoulli factorization—not RSW. The second removes primal supercriticality from selected-law at-most-one and compatible DLR membership, and bounds its ergodic cluster count by zero or one without choosing the branch or proving all-source uniqueness. The third preserves regional interchange under shared-latent mixtures and computes a genuine finite dependence defect of $1/972$, without constructing an arbitrary-dominant or cofinal uniqueness theorem.

A subsequent [unequal-width square extension](results/fk-qcritical/docs/SQUARE-EXTENSION-GLUING.md) improves critical additive crossing bounds: one existing wide crossing, an added square and one easy vertical overlap give $c/4$ per two columns, hence $P_{1/2}(Cross(n+2m,n))\ge(1/2)^{2m+1}$ and the concrete uniform-in-$n$ bound $1/32$ at $n+4$. The $3n$-aspect bound still decays as $(1/2)^{2n+1}$, so this is not fixed-aspect RSW or a proof of $p_c=1/2$.

The new [general-source high-window theorem](results/fk-qcritical/docs/GENERAL-SOURCE-HIGH-WINDOW.md) proves `dual(μ) ≼ Ber(1-p)` for every actual source-FK law from the empty-device lower comparison and complement order reversal. In the window $0<q<1$, $0<p<1$, $4(1-p)<1$, **every** source law now has almost-sure primal at-most-one without $p>p_c$, belongs to every compatible source-DLR class, and shares that same total class across conventions. Equality with the selected high law is reduced exactly to exterior-tail agreement. Cluster existence, the zero/one branch, and that tail agreement remain open; this is not source uniqueness or $p_c=1/2$.

Four more independently rebuilt packages are included. [Reverse planar global uniqueness](results/fk-qcritical/docs/DUAL-GLOBAL-UNIQUENESS.md) uses the exact fact that double grid duality is a translation to prove primal nonpercolation implies dual at-most-one. [Forced-axis Peierls tails](results/fk-qcritical/docs/PEIERLS-TAIL.md) improve the explicit ordinary upper bound to $p_c\le\sqrt{169/170}$, without claiming endpoint positivity or $p_c=1/2$. [Anchored block recurrence](results/fk-qcritical/docs/ANCHORED-BLOCK-RECURRENCE.md) proves positive deterministic seeds recur along ergodic nonlocal translations, not that they are disjoint or dense. Finally, [nonbacktracking first moments](results/fk-qcritical/docs/PC-PRED.md) prove $p_c\ge1/(d-1)$, hence $p_c\ge1/3$ on the square grid, and enlarge the controlled upper-rate source window to $3\,upperRateNN<1$, including source singleton/nonpercolation at $q=1/2,p=1/6$.

The last package in this batch, [QuantitativeStoppedMixture](results/fk-qcritical/docs/QUANTITATIVE-STOPPED-MIXTURE.md), proves a direct enclosed-cylinder identity and the sharp coefficient-one residual bound: candidate disagreement is bounded by nonenclosure plus any interchange defect. Vanishing residual for every finite support, together with vanishing defect in the approximate version, identifies the two candidates without monotonicity or pointwise cofinality. Shared-latent finite mixtures inherit the criterion. Instantiating it on genuine arbitrary-dominant FK regions and proving those residuals vanish remain open.

Two further packages close additional honest windows. [SourceDualExactWindow](results/fk-qcritical/docs/SOURCE-DUAL-EXACT-WINDOW.md) combines upper-comparison reversal with reverse planar geometry and dual supercriticality to prove **every source law's actual dual pushforward is almost-surely exact-one** in the explicit prime-rate phase window, including $q=1/2,p=1/1000$; it does not identify that dual with an FK/DLR law. [PeierlsScaledAxis](results/fk-qcritical/docs/PEIERLS-SCALED-AXIS.md) retains and cancels the forced-axis mass in every shell cylinder, removes the old $r<p$ requirement, and improves the explicit ordinary upper bound again to $p_c\le\sqrt{168/169}$. The endpoint is only an upper estimate, not a positivity claim.

Two more checked packages add [exterior first-height caps](results/fk-qcritical/docs/FIRST-CROSSING-EXTERIOR-CAP.md), whose three explicitly box-disjoint bonds have exact $p^3$ stratum and union mass with modified realizations and a true four-edge closed walk, and [finite-level two-rate iteration](results/fk-qcritical/docs/AG-TWO-RATE-ITERATION.md), whose actual class extinction is the least nonnegative generating-map fixed point and actual survival is greatest among fixed points bounded by one. Neither closes an RSW, unique-supercritical or paper-main-theorem gap.

The next checked package, [AnchoredBlockDensity](results/fk-qcritical/docs/ANCHORED-BLOCK-DENSITY.md), proves almost surely $\mu(A)\le L(f,A,x)$ for the upper orbit frequency under any measure-preserving ergodic transformation, using adjacent-average bounds, finite-time stationarity, reverse Fatou and a first-moment lemma. Applied to the fixed anchored seed above ordinary $p_c$, its actual positive Bernoulli mass lower-bounds its upper frequency along every nonzero grid translation. This is upper density without a frequency limit, arm disjointness or block percolation.

The latest checked package, [OpenRegion](results/fk-qcritical/docs/OPEN-REGION.md), instantiates the quantitative residual estimate on a real shared-latent normalized finite FK model. Selecting the whole left summand only when the dominant left edge is open is proved sealed/free and exactly interchangeable. Since both independent left coordinates must close to defeat enclosure and each has mass $1/3$, the exact component and mixed residuals are $1/9$. Zero interchange defect and positive residual are both proved; no vanishing-residual, candidate equality, infinite-volume or Theorem 5.1 conclusion is made.

The new [PcSquareFour](results/fk-qcritical/docs/PC-SQUARE-FOUR.md) package groups self-avoiding paths in four-step blocks and kernel-checks 75 admissible codes after each incoming direction, excluding the six square closures. It proves $\mathbb P(Arm_{4k+1})\le4p(75p^4)^k$ and $339/1000\le p_c$. The genuine full source singleton/nonpercolation window enlarges to $75\,upperRateNN^4<1$; at $q=1/2,p=169/831$, prime is $169/500$, which the previous $3p'<1$ test missed. This improves a first-moment bound, not the critical identity.

The final package in this batch, [AlternatingOneShot](results/fk-qcritical/docs/ALTERNATING-ONE-SHOT.md), constructs a new class-alternating independent-product tree and proves $\Pr(\operatorname{AltPerc})>0$ exactly when $6ps>1$, including critical nonpercolation. Mandatory class-zero bonds stay unenhanced while class-one bonds receive an independent per-edge activation, whose true joint-product marginal is identified. At $p=1/3$, zero activation gives $6p^2=2/3$ and no percolation, while $\delta=1/2$ gives effective class-one rate $2/3$, discriminant $4/3$, and positive percolation. This is a new independent-product reference, not FK/hAG or the original two-rate substitution.

The new [AlternatingZeroOne](results/fk-qcritical/docs/ALTERNATING-ZERO-ONE.md) package shows `AltPerc` is invariant under every finite ambient edge change and applies the actual inhomogeneous cylinder-independence zero–one law. Supercritical alternating percolation is therefore probability one, not merely positive. Both class sub-fixed points also give positive fixed-vertex infinite-cluster probability exactly above $6ps=1$, without needing transitivity or claiming simultaneous survival of all vertices.

The subsequent [FirstCrossingExteriorSimpleCycle](results/fk-qcritical/docs/FIRST-CROSSING-EXTERIOR-SIMPLE-CYCLE.md) proves that each capped attachment really contains an `IsCycle` of length four, not just a closed walk. The three-edge detour has four pairwise-distinct vertices and the horizontal base is shown absent from its edges in either dart orientation. This strengthens deterministic geometry while leaving the exact $p^3$ Bernoulli mass identity, RSW and phase obligations unchanged.

Two checked extensions address open routes. [RepeatedOpenRegion](results/fk-qcritical/docs/REPEATED-OPEN-REGION.md) uses $n$ independent normalized one-edge FK triggers to make exact nonenclosure $(1/9)^n$, preserving exact component/mixed interchange and zero defect. Left-supported residuals and cylinder discrepancies then tend to zero across growing finite models, not one fixed space. [SourceDualScaledAxisWindow](results/fk-qcritical/docs/SOURCE-DUAL-SCALED-AXIS-WINDOW.md) transports the stronger scaled-axis Peierls bound into all-source dual exact-one and proves the whole $0<p\le1/677$ phase interval at $q=1/2$, with primal singleton/nonpercolation. The endpoint's $p'=1/339$ falsifies the old $\sqrt{169/170}$ hypothesis, certifying genuine extension rather than repackaging.

The new [AnchoredBlockSeparatedPairs](results/fk-qcritical/docs/ANCHORED-BLOCK-SEPARATED-PAIRS.md) package produces an inverse translation with disjoint finite incidence supports using genuine edge-coordinate wandering. Measure preservation and FKG give positive complete pair mass at least $\mu(A)^2$, and the anchored upper-density theorem yields the same lower bound on upper pair frequency. Exact near-field independence is proved on the disjoint supports, explicitly without factoring or separating the infinite arms.

The next package, [RiserTower](results/fk-qcritical/docs/RISER-TOWER.md), uses fresh riser coordinates proved disjoint from both the attachment box and the original cap to construct arbitrary finite exterior continuations. Exact Bernoulli independence gives $p^n$ joint and already-capped conditional masses, including for the enlarged event, with explicit injective tower paths and positive nonvacuity. This is a finite supported joining extension, not an infinite arm or uniform RSW estimate.

The new [SourceDualDLRIdentification](results/fk-qcritical/docs/SOURCE-DUAL-DLR-IDENTIFICATION.md) establishes true dual/source membership for a selected family, rather than only a dual phase comparison. For $4(1-r)<1$ and low primal $p=\operatorname{dualParameter}(q,r)$, every source law dualizes exactly to `highPrimalStageLaw(q,r)` after low-primal singleton uniqueness and a rigorously cancelled $(-1,-1)$ double-cross translation. The pushforward therefore belongs to compatible high source-DLR/source-FK classes, and is exact-one when the additional Peierls inequality holds. At $q=1/2,r=999/1001$, the primal rate is exactly $1/1000$. Arbitrary high-source uniqueness and tail agreement remain open.

The final accepted package of this batch is a genuine six-block strengthening in [PcSquareSix](results/fk-qcritical/docs/PC-SQUARE-SIX.md), with 16 disjoint two-step prefix enumerations proving **543** codes per incoming direction. Real whole-path noduplicity proves containment rather than relying on a loop shape guess. It gives $Arm_{6k+1}\le4p(543p^6)^k$, $p_c\ge350/1000$, and extends full source singleton/nonpercolation to $543\,upperRate^6<1$. At $q=1/2,p=7/33$, the exact prime is $7/20$, so the six-block test holds with value $0.998178234375$ although the previous $75p'^4$ test fails.

The next [HighSourceDualPreimage](results/fk-qcritical/docs/HIGH-SOURCE-DUAL-PREIMAGE.md) package proves that the **whole inverse image** of the low-primal source family under the actual face-dual map is exactly `{highPrimalStageLaw}`. Double dualization gives a diagonal translation whose injectivity determines every preimage element, while the selected crossed law supplies the reverse witness. Dual-compatible high sources are therefore a singleton. Unrestricted high uniqueness is now exactly equivalent to the remaining premise that every high source dual belongs to the low source family; that transport is still open.

Two checked extensions connect earlier results. [SourceDualScaledDLRIdentification](results/fk-qcritical/docs/SOURCE-DUAL-SCALED-DLR-IDENTIFICATION.md) combines low-primal singleton nonpercolation with the true dual source-DLR/FK identification and scaled-axis exact-one. At $q=1/2,r=338/339$ it adds actual DLR/FK membership to the previous $1/677$ phase endpoint, while falsifying the older square-root premise. [CrossCapRiserFork](results/fk-qcritical/docs/CROSS-CAP-RISER-FORK.md) constructs mutually disjoint left and right risers with exact $p^{m+n}$ conditional mass, positive explicit examples, and a genuine simple path of length $m+1+n$ connecting their tips across the cap. The selected cap cycle coexists, but no uniform RSW, infinite arm or arbitrary-contour inference follows.

Two new packages complete previously open analytic scopes. [ApproximateStoppedMixture](results/fk-qcritical/docs/APPROXIMATE-STOPPED-MIXTURE.md) proves latent-weighted interchange errors, residual-plus-weighted-defect estimates, mixed-marginal criteria, and nonuniform pointwise convergence by dominated convergence. Its fair Dirac example attains total error $1/2$ with zero nonenclosure. [AlternatingFixedPoint](results/fk-qcritical/docs/ALTERNATING-FIXED-POINT.md) proves the entire unit-square survival fixed-point set is exactly `{0, clusterSurvival}`, using finite-level generating iteration and strict convexity of the eliminated scalar extinction equation. It collapses to zero at $6ps\le1$. Both are scoped analytic advances, not Theorem 5.1 or general hAG.

A genuine longer-block refinement now follows in [PcSquareEight](results/fk-qcritical/docs/PC-SQUARE-EIGHT.md). A depth-bounded collision-free DFS computes exactly **4067** codes for each incoming unit direction, with actual `Nodup` coverage through predecessor and endpoint. This gives $Arm_{8k+1}\le4p(4067p^8)^k$ and $p_c\ge1769/5000=0.3538$, another strictly stronger first-moment lower bound. The full source singleton/nonpercolation window relaxes to $4067\,upperRateNN^8<1$; at $q=1/2,p=1769/8231$, prime is $1769/5000$ and the preceding six-block test fails. No critical identity or endpoint result is inferred.

The next analytic extension, [PcSquareSixExponent](results/fk-qcritical/docs/PC-SQUARE-SIX-EXPONENT.md), fills all residue classes of the six-block estimate and proves an ordinary sixth-root exponential bound with explicit prefactor. Graph-distance/diamond-level containment produces point-to-point exponential decay and finite susceptibility bounded by the product of two integer geometric series. The same statements hold for every actual source-FK law in the strict six-block upper-rate window, using the literal upper comparison and exact $q=1$ identification without introducing new source uniqueness.

The final package in this batch, [RepeatedOpenProjective](results/fk-qcritical/docs/REPEATED-OPEN-PROJECTIVE.md), realizes every normalized repeated FK stage as an exact marginal of one infinite-coordinate measure, proved by independent product splitting and normalized FK factorization. Its gated left interchange preserves the full mixed joint law. The prefix residual is exactly $(1/9)^n$, so residuals vanish on that same fixed measure; the global any-open event has mass one, and the two infinite candidate-LEFT laws are proved equal. The right boundary conventions are not identified, and no infinite-volume DLR, source singleton, tail agreement or Theorem 5.1 conclusion follows.

A new source-faithful package, [ForestStrictQShift](results/fk-qcritical/docs/FOREST-STRICT-Q-SHIFT.md), proves an actual projective q-FK phase contrast at one original edge rate. For $q/(q+3)<p<1/4$, its normalized q<1 `freeForestLaw` is in `SourceFKMeasures` and gives positive mass to global percolation, while the entire $q=1$ family at that same $p$ is the nonpercolating free-forest singleton. The midpoint hypothesis is always nonempty, and $q=1/2,p=11/56$ has exact prime rate $22/67$. Acyclicity and projective membership are discharged, but supercritical q<1 uniqueness and general hAG remain untouched.


The latest globally scoped localization is [HighSourceDLRTransport](results/fk-qcritical/docs/HIGH-SOURCE-DLR-TRANSPORT.md), which identifies canonical free source-DLR on **all finite induced square-dual vertex regions** with crossed free-DLR at every interior $q,p$, using genuine weak nested restrictions. Every high-source dual is nonpercolating directly from domination and first moments. High-source singleton is therefore exactly equivalent to all these duals belonging to that crossed class; the premise itself is still missing. [ProjectiveExteriorObstruction](results/fk-qcritical/docs/PROJECTIVE-EXTERIOR-OBSTRUCTION.md) explicitly computes both infinite candidate-left laws and gives exterior-exchanged probability laws with identical products but actual exterior masses $7/18$ versus $7/24$. This rules out recovering the joint law from the left marginal alone, not source/DLR uniqueness or tail equality.

Related finite and analytic additions are: [PcSquareEightExponent](results/fk-qcritical/docs/PC-SQUARE-EIGHT-EXPONENT.md), with all-distance exponential decay and explicit finite susceptibility for actual source laws at $4067\,\mathrm{upperRateNN}^8<1$; [PcSquareNine](results/fk-qcritical/docs/PC-SQUARE-NINE.md), with depth-generic true-path coverage and four kernel-checked depth-nine counts $11025$, giving $p_c\ge711/2000=0.3555$ and a new source window (not $p_c=1/2$ or an endpoint); [CrossCapCircuitBlock](results/fk-qcritical/docs/CROSS-CAP-CIRCUIT-BLOCK.md), an exact finite-cycle/two-riser block with FKG crossing estimate, not uniform RSW; and [ApproximateStoppedJointSharpness](results/fk-qcritical/docs/APPROXIMATE-STOPPED-JOINT-SHARPNESS.md), explicitly normalizing arbitrary three-fibre latent weights so residual and defect are simultaneously nonzero and exactly sum to the discrepancy, not a completed FK Theorem 5.1.

The final package from the batch, [RepeatedOpenStoppedHistory](results/fk-qcritical/docs/REPEATED-OPEN-STOPPED-HISTORY.md), proves actual prefix/future independence and exact history×restart factorization on the projective common measure. Its all-closed conditional histories are Dirac, and its first-open strata have exact mass $(1/9)^n(8/9)$ with explicit normalized closed/open-pair histories, exact renewal and equal stopped candidate laws. Restart equality applies to positive finite strata, not the null all-closed fibre; no right/tail/source uniqueness or general adaptive-time theorem is asserted.

The next accepted analytic module, [PcSquareNineExponent](results/fk-qcritical/docs/PC-SQUARE-NINE-EXPONENT.md), upgrades the nine-block first-moment estimate to genuine all-distance exponential decay and finite real susceptibility. The exact majorant is $K((1+\rho)/(1-\rho))^2$ at $r=11025p^9$, $\rho=r^{1/9}$, and every actual source-FK member in the strict $11025\,\operatorname{upperRateNN}^9<1$ window inherits it. At $q=1/2,p=711/3289$ the new test holds while eight-block fails. No depth-10 kernel certificate, new critical bound or new DLR mechanism is claimed.

[UpperLeftCrossing](results/fk-qcritical/docs/UPPER-LEFT-CROSSING.md) adds a genuinely scale-uniform probabilistic input, without promoting it to RSW. Its upper/lower left-contact events exactly cover every ordinary even-square crossing and are exchanged by an explicit graph-grid reflection. Their equal masses and ordinary FKG yield selected-crossing probabilities at least $1-\sqrt{1-P(\mathrm{Cross})}$, hence at least $1-\sqrt{1/2}\ge1/4$ in either half at every even scale at $p=1/2$. Lowest-crossing strata, support separation and wide-box amplification remain open; no Harris/Kesten or FK theorem is inferred.

Two new accepted packages strengthen different quantitative aspects without closing the source-class gaps. [HighSourceDualDecay](results/fk-qcritical/docs/HIGH-SOURCE-DUAL-DECAY.md) proves explicit exponential two-point and arm bounds, exact arm limit zero and finite susceptibility for **every** actual high-source dual in $4(1-r)<1$, directly from the arbitrary-law upper comparison; no crossed-DLR or low-source premise appears. [RepeatedOpenGlobalMixture](results/fk-qcritical/docs/REPEATED-OPEN-GLOBAL-MIXTURE.md) sums all positive first-open strata into one normalized tagged probability law with actual geometric weights, exact point-mass/history/restart products, literal global stopping-fibre conditionals and global renewal. Its complete stopped left candidates agree, while both actual exterior laws are computed and remain different with masses $7/18$ versus $7/24$. Neither result is a source singleton, tail identity or Theorem 5.1 completion.

[NormalizedFrontierResidual](results/fk-qcritical/docs/NORMALIZED-FRONTIER-RESIDUAL.md) supplies a new positive-defect replacement mechanism for arbitrary dominants. Lower-minus-upper frontier gaps are proved to form a normalized finite-region PMF, with explicit per-region conditional probabilities and exact posterior disintegration. For lower DLR laws $\mu,\nu$ under a common upper law, the exact identity $\mu(A)-\nu(A)=d(\mathrm{Posterior}_\mu-\mathrm{Posterior}_\nu)$ permits positive defects whose normalized residual deviations vanish. Actual geometric source-DLR wrappers admit arbitrary nonpercolating non-DLR dominants. The required posterior coequality/convergence is still an explicit unproved input, and no source singleton or Theorem 5.1 claim is made.

[CoarseStoppedFibre](results/fk-qcritical/docs/COARSE-STOPPED-FIBRE.md) adds the actual normalized forest-fibre tower transport needed to control later stages. A subregion swap inside revealed $T_n$ preserves the exact history fibre, so any explicitly measure-preserving swap preserves the entire coarse conditional law and original-weight residual recovery. Disjoint swaps commute, compose as their union, and retain those identities; monotone stages have earlier-to-later coherence. Finite corollaries discharge the preservation premises via the actual sealed/free FK product–join law, including disjoint selections. No conditional-independence, Bernoulli-upper, infinite DLR or source uniqueness conclusion is added.

[HighSourceFrontierCollision](results/fk-qcritical/docs/HIGH-SOURCE-FRONTIER-COLLISION.md) proves actual normalized finite-frontier collisions for every high source law: joint-infinite events have positive lower-Bernoulli bounds, and exact-one makes their conditional pairwise-connection probability one. Its exterior-fibre results identify compatible source partitions and normalized conditional FK probability laws with canonical exterior components almost everywhere, using genuine DLR disintegration and finite FK full support. These are not arbitrary sources' marginal/tail identities: common conditional probabilities can still integrate to different masses under different exterior marginals. High-source singleton, strong Theorem 1.10/1.11 and Theorem 5.1 remain open.

This batch concludes with [PcSquareNineSecondMoment](results/fk-qcritical/docs/PC-SQUARE-NINE-SECOND-MOMENT.md), which proves a genuine finite second raw open-cluster moment—not merely a two-point susceptibility restatement. Its actual counting-measure cluster cardinality is integrated in ENNReal, and Tonelli gives the exact ordered-pair connection sum without truncating infinite clusters. The square-root marginal-product inequality uses no independence or FKG. Every actual source law under $11025\,\mathrm{upperRateNN}^9<1$ inherits finite $N^2$ expectation and an explicit closed-form bound. No higher moment, enhanced-phase or uniqueness claim is made.

Current release check: **9,781 build jobs**, **7,085 audited declarations**, and
**644 documented FK modules**.
 The audit accepts only the standard Lean axioms
`propext`, `Classical.choice`, and `Quot.sound`; no `sorry`, `admit`, custom
axiom, or `unsafe` declaration is used in the formalization sources.
