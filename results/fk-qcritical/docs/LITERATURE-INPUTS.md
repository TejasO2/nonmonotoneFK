# Literature inputs for arXiv:2512.16486v1

Source audited: Beffara–Faipeur–Oke, *A New Bound for the Critical Point of
the FK Model for q < 1*, arXiv:2512.16486v1 (18 December 2025), all 30 pages.
This ledger concerns inputs used in the paper's main results, especially
Theorems 1.4, 1.10 and 1.11. The original objective in this repository is to
machine-check those results **modulo precisely the mathematical inputs invoked
from the literature**, rather than silently assuming paper-internal steps.

## Rules for interpreting this table

* **Proved** means a machine-checked result is already available here. Prefer it
  over assuming an external theorem with the same content.
* **Named hypothesis** means the corresponding `FK.Literature` proposition is an
  explicit hypothesis of an eventual assembled theorem. None is an axiom: the
  declarations use ordinary `Prop` arguments, not `axiom` declarations.
* **Paper-internal** means that the cited statement is part of this paper or
  its own immediate proof obligations. A citation commuting between numbered
  statements does not turn that into a literature input.
* Bibliography items are not automatically assumed. If a citation supports only
  notation, motivation, background, or an open question, it does not belong in
  the main theorems' trust boundary.

The main paper's bibliography and every use in Sections 1–5 were reviewed;
references used only in Section 6's open questions are deliberately excluded
from required hypotheses. Casual citations of a book for general definitions
are not promoted to unproved assumptions when the relevant facts are already
part of the implementation or Mathlib.

## Principal theorem-level external inputs

| Input and precise source statement | Where the paper uses it | Status and non-vacuity check |
|---|---|---|
| **L-AG. Aizenman–Grimmett essential enhancement**, exactly Conjecture 1 of Balister–Bollobás–Riordan: for an essential enhancement with $0<p_c<1$ and every activation probability $s>0$, there exists $\pi(s)<p_c$ so that its enhanced probability is positive for every $\pi(s)<p<p_c$. For finite-range translation-covariant rules on a lattice, essential means that activation at one site/bond can create a doubly infinite path. References: Aizenman–Grimmett, *Strict monotonicity for critical points in percolation and ferromagnetic models*, JSP 63 (1991), DOI 10.1007/bf01029985; BBR, *Essential enhancements revisited*, arXiv:1402.0834, Conjecture 1 and valid special cases Theorems 2–3. **The paper uses both this weak positive probability form and 0–1 percolation for translation-invariant lattices.** | Theorem 1.4 proof, p. 22: the local star/cycle device packings select enhanced edges that lie on double rays, and every edge has bounded distance from the enhanced set. Those satisfy essentiality. Applied to the lower profile to get supercriticality and to the upper thinned profile (complementarily) to get subcriticality; also used on the dual graph in Theorem 1.11. BBR Theorem 3 supplies the needed bond-percolation case on $Z^d$, $d\ge2$; the general quasi-transitive setting is the strong version actually invoked by BFO. | **Named hypothesis.** Repository `AGShift.ActivationShift` and `DeactivationShift` express the real product-measure activation and thinning consequences with the actual `Percolating` event; their increment/decrement translations cover the exact profile used here. Unconditional BBR `$Z^d$` site models and verified vendored BBR results provide checked instances. The proposition is not trivially true: merely arbitrary independent activations need not give supercriticality, while every genuine essential positive-density input matters. The erroneous original general combinatorial path lemma is **not** treated as a hypothesis. |
| **L-Gibbs. Cited positive-specification, extremality and Choquet facts.** [Geo11] Theorems 1.33 and 7.26, plus [FV18] Theorems 6.58 and 6.63: positive specifications are determined by singletons; Gibbs spaces form a simplex and extremal uniqueness yields uniqueness; extremal Gibbs measures are tail-trivial and are weak limits along any sequence of boxes with their own exterior boundary configurations. [Gri06] Theorem 4.31: at most one infinite cluster passes an FK limit to the FK Gibbs specification. | Proposition 1.8(1), Prop. 4.2 and Theorem 5.1. Under dominating nonpercolation, every extremal μ has mean boundary region limit, and both extremal laws' tail conditions match. | Most of the specific required conclusions are **proved here** in `OnePointDetermination`, `ExtremalTail`, `ReverseMartingale`, `TailConditionalTriviality`, `TailChoquet`, `SourceTheorem19`, `FreeNestedGeometry`, etc. Do not restate these as extra hypotheses for existing theorems. Only a genuinely missing generic step will be given a proposition named after the cited fact. |
| **L-ProbTools. Standard product/cylinder weak convergence**, stochastic coupling equivalence for stochastic domination (Strassen), finite product zero–one law (Kolmogorov), reverse-martingale convergence and dominated convergence, plus compactness/Prokhorov on finite-coordinate product spaces. Sources explicitly invoked by the paper: the Strassen theorem and standard martingale theorem in Sections 4/5; classic compactness facts in Sections 1.2, 4 and 5. | Existence of limits and product-measure couplings (Theorems 5.1 and 5.1's triple), convergence of cylinder masses of enhanced measures, conditional-to-unconditional limits and extremality. | **Proved where needed.** `StrassenCountable`, `FiniteTransport`, `ClusterTail`, `BackwardConditional`, `ReverseMartingale`, `NestedMixture`, `Compactness` and public weak-limit tools are already present. No named external hypothesis should be added if the available result has the exact required type and convergence topology. |
| **L-BK. Burton–Keane cluster uniqueness.** Burton–Keane, *Density and uniqueness in percolation* (1989): translation-invariant percolation on the amenable square lattice has almost surely at most one infinite cluster, with ordinary FKG/product laws at the same rate providing the existence of the supercritical phase. | General mechanism identifying free/wired conventions at at-most-one infinite cluster (Section 1.3) and, for $Z^2$, planarity/coexistence and exact-one arguments under ordinary stochastic comparisons. | **Proved here** at `ClassicalBurtonKeane` and downstream `ReferenceBaseline`, `OrdinaryExactlyOne`, `SignedGridGlobalUniqueness`, `DualGlobalUniqueness`. The proposition does not say that a general FK law is translation-invariant or that source-FK measures are singletons; those are additional missing facts. |
| **L-HK. Square-lattice critical probability and critical nonpercolation.** Kesten, *The critical probability of bond percolation on the square lattice equals $1/2$* (1980), with Harris' nonpercolation at $1/2$; $\theta(1/2)=0$ and $p_c(Z^2)=1/2$. Required here at its actual ordinary-Bernoulli bond scope, not as an FK statement. | §1.4 ($Z^2$ bounds), complements to critical-wired uniqueness, critical dual square-lattice argument and enhanced phases depending on critical nonpercolation. | **Named hypothesis at general scope; only sufficiently strong ordinary upper/lower Peierls bounds and conditional Harris reductions proved here.** Existing modules `ExplicitPeierls`, `PcSquareNine`, `SelfDualCrossing`, `CriticalSelfDuality`, `HarrisContactCollision` and `OrdinaryExactlyOne` do **not** establish $p_c=1/2$. Sanity: $0<p_c<1$ and full exact-one above the (uncomputed) $p_c$ are proved. Classical nonpercolation below $p_c$ is proved. |
| **L-SharpGT. Duminil-Copin–Tassion sharp phase transition**, and Beekenkamp–Hulshof generalization to quasi-transitive quasi-periodic edge weights: on suitable connected locally finite quasi-transitive graphs, subcritical percolation has finite mean cluster size/exponential connectivity decay and no infinite cluster; above the threshold there is a supercritical product percolation. DT16, CMP 343, 725–745 (2016), DOI 10.1007/s00220-015-2480-z; BH19, SPL 152, 28–34 (2019), DOI 10.1016/j.spl.2019.03.013. The main use here is existence of non-trivial sub/supercritical thresholds and, in Remark 1.12, the planar critical comparison. | Remark 1.5 ($p_c>0$); Remark 1.12 ($1-p_c(G^*)\ge p_c(G)$), and the existence half of Theorem 1.11 in the quasi-transitive plane case. Products on actual graphs are used rather than an abstract phase assertion. | **The ordinary supercritical-phase baseline and first-moment positive $p_c$ are proved locally, so those parts need no hypothesis.** The sharpness form and planar threshold relation are currently **named hypotheses** only at the exact graph/embedding class where none is proved. Verified ordinary-source and selected-source special windows are not taken to be a general proof of either result. |
| **L-PlanarTopology. Standard plane-graph/Jordan/Euler inputs used without proof by BFO** (most explicitly [Gri06] §6.1). For a finite connected plane cell complex with local finiteness, the graph rotation/dual cycle-space construction detects components, the finite Euler relation holds, and the finite FK dual PMF has $p^*=q(1-p)/(p+q(1-p))$. For an infinite properly embedded locally finite plane graph and disjoint proper embedding dual, dual open components yield finite primal-open circuits and, conversely, primal cluster obstruction gives dual connection. The needed **configuration-dependent, cofinal** formulation is recorded in the Lean signature, not an arbitrary abstract graph-pair claim. | Theorem 1.11's at-most-one implication, finite duality relation (12), boundary conventions, and $1-p_c(G^*)\ge p_c(G)$ relation with sharpness. | Existing modules provide general spherical rotation systems, cycle-matroid Euler identities and actual finite normalized FK dualities; exact square-grid incidence, signed rectangle finite box duality, and dual nonpercolation $\Rightarrow$ primal at-most-one are proved there. **Discrete-square special case proved; general continuous/Jordan/cofinal realization remains a named hypothesis.** The named statement is deliberately compatible with those checked results and rejects the known counterexamples requiring local finiteness/proper embeddings. |

## Confirmed planar-interface defect

`FK/ProperPlaneDualCounterexample.lean` proves that the fields of the present
`ProperPlaneDualGraph` record do **not** suffice to derive
`PlanarDualTopology`. Its explicitly constructed two-ray record has proper
vertex realizations and arbitrary continuous edge paths, but its all-open
primal has two infinite clusters while the identity-complementary dual is all
closed. Thus the named separation premise cannot be derived merely from those
fields; it must either be supplied as the actual geometric input or the record
must be strengthened with matched-edge embedding, face-incidence and
noncrossing/Jordan compatibility.

This is an obstruction in the repository interface, **not** a counterexample to
Theorem 1.11 or to the separately stated
`PlanarDualNonpercolationAtMostOne` predicate. See
[the countermodel guide](PROPER-PLANE-DUAL-OBSTRUCTION.md). Existing finite
Euler and discrete square-grid results are unaffected.

## Background and already-proved lemmas: no external hypothesis left

The paper also uses FKG monotone coupling, Gla ber heat-bath/Markov
convergence, finite Margulis–Russo formulas, first-moment path counting,
monotone event $0/1$, full positive support of finite FK conditionals and the
free disconnected-component Markov factorization. They are **not** placed in the
trust boundary. The corresponding implementations include `FiniteComparison`,
`FKGlauber`, `CanonicalDynamics`, `MargulisRussoFinite`, `AGSourceHypotheses`,
`ClusterTail`, `NestedMixture`, `OnePointDetermination`, `RegionSeal`,
`StoppedFKAssembly`, and the various public source-DLR adapters.

The named literature propositions represent no paper-internal content. In
particular, the following remain **proof obligations**, regardless of what
bibliographic shorthand is used to describe them:

* Lemma 2.1's adaptive ordered triple and every conditional maximal-cutset
  free boundary marginal;
* Prop. 1.8, equation (9), equation (12) and the exact conventions held by them;
* Prop. 4.2's uniform finite-to-infinite comparison (including arbitrary
  exhaustion/boundary sources and weak-limit reconstruction);
* Theorem 5.1's common adaptive-region limit, arbitrary-dominant extremal
  comparison and appropriate choice of closed regions;
* Theorem 1.4's **complete quasi-transitive device packing**, FK-to-product-law
  comparisons, parameter conversion and resulting global stochastic windows;
* Theorem 1.9's classical proof and all steps needed outside the explicitly
  classed literature hypotheses; and
* Theorem 1.11's full source-FK dual mapping, conditional external
  compatibility, almost-sure exact-one conclusion and conversion of dual
  strong uniqueness into primal strong uniqueness.

If a fact marked **Proved** is not consumed by the response API, add a precise
local bridge rather than introducing the same fact as `FK.Literature.*` again.

## Aizenman–Grimmett caveat and Tomar resolution

BBR's primary abstract and Section 2 explicitly identify a false combinatorial
path lemma in the original AG argument; the general original claim cannot be
silently quoted through it. BBR prove site percolation $Z^2$/$Z^3$ and bond
percolation $Z^d$, $d\ge2$, and special triangular-lattice cases. The ledger's
named AG proposition is Conjecture 1 itself, with the BBR-valid applicability
made visible on each final theorem, supplemented by BFO's actual quasi-
transitive controlled enhancement interpretation. The repo's earlier Z^d BBR
site models and `AGTree` etc. are sanity constructions, not a substitute for
the full source setting.

Tejasvi Singh Tomar, *Essential enhancements of site percolation in every
dimension and on periodic lattices*, preprint arXiv:2611.00465 (2026),
resolves BBR Conjecture 1 for site percolation on every $Z^d$, $d\ge2$.
Tomar gives a pivotal-ball/mass-transport proof by rerouting paths locally and
also handles additional periodic lattices, including all Archimedean lattices
except the square lattice, and bond percolation on the honeycomb lattice. This
new resolution is cited here as a modern primary reference; it is **not**
silently used to assert every quasi-transitive bond- or enhanced-FK case. The
work advertises verified Lean proofs for the $Z^d$ major results and nine
lattice cases, but reliance in this project must still be explicit and local,
not inferred from that announcement alone. The older full 37-module upstream
BBR closure is partial at that source scope.

## Non-vacuity requirements for `FK.Literature`

Every named proposition has a corresponding check that it is not trivially
false or vacuously true. These checks use the repository's explicit constructions
and the proved special cases described above. Routine utility lemmas (e.g.
`True`, `False`, `∀ ε, ...`) are not used as proofs of these propositions.

Primary citations consulted in full or their precise statement pages:

* [BFO paper, arXiv:2512.16486v1](https://arxiv.org/pdf/2512.16486).
* [Balister–Bollobás–Riordan, arXiv:1402.0834](https://arxiv.org/abs/1402.0834).
* [Tomar, Hexagon/arXiv:2611.00465v1](https://hexagonmath.org/2611.00465v1).
* [Beekenkamp–Hulshof abstract, 2019](https://epub.ub.uni-muenchen.de/82367/).
