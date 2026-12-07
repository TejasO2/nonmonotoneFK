# Proof status and remaining obligations

## Read this table correctly

The development targets arXiv:2512.16486v1. Its current state is a substantial
verified library, **not a completed formalization of every main result**.
Completion here is recorded at the source-result level. The finite Theorem 1.2
is now proved, but a finite Markov stratum or a critical-window reduction still
is not a proof of the higher-level main results.

The labels below have distinct meanings:

- **Proved:** the declaration is built and uses no `sorry`, custom axiom, or
  `unsafe` declaration; its stated mathematical scope is checked against the
  corresponding source passage.
- **Scoped result:** an unconditional result, but weaker or different from the
  paper's full claim.
- **Conditional:** the statement has an explicit mathematical input which is
  itself part of the requested theorem's proof.
- **Missing:** the implementation has not yet constructed the result or its
  necessary inputs.

All completed and conditional results are ordinary Lean theorems. The
classification, not a simplistic "has axioms" test, tells them apart.

## Numbered paper results

| Source | Current state | Existing entry point and remaining work |
|---|---|---|
| Eq. (1), Remark 1.1 on model | **Proved finite model**, general normalization | `FK/FiniteModel.lean`: normalized labelled-multigraph FK PMF/measure, including arbitrary setoid wiring. Endpoint laws and $q=1$ Bernoulli specialization are proved. Wiring is represented directly by the boundary setoid rather than requiring a separate quotient graph witness for every application. |
| Eq. (2) | **Proved** | `FK/FiniteConditional.lean`: both endpoint-connection branches yield exactly `p` or `p'`. Positive-mass off-edge fibers make the normalization explicit. |
| Eq. (3) | **Proved** | `FK/FiniteComparison.lean` has both inequalities over actual labelled multigraphs and arbitrary setoids. The `q=1` identity is in `FK/ClassicalOne.lean`. |
| **Theorem 1.2**, finite enhanced comparisons | **Proved for interior $0\lt p\lt1$ and $0\lt q$, $q\ne1$** | `FK.EnhancedComparisons.theorem_1_2_of_lt_one` proves the lower-cutset/upper-open-path inequalities for $q<1$; `theorem_1_2_of_one_lt_q` proves the reverse direction for $1<q$. Both produce a nonempty enhanced set with strict local enhancement and use actual normalized FK measures. `Theorem12Fidelity` exposes the corresponding raw enhancement families in the paper’s explicit $p+\\varepsilon$ and $p-\\varepsilon'$ notation, case by case. `hconn`/`htwo`/`hnotforest` are the wired non-tree and at-least-two-quotients hypotheses. |
| **Theorem 1.4**, extended phases | **Assembled at full source scope for both $q\ne1$ regimes, conditional on the named AG shifts** | `FK/SourceTheorem14.lean` gives `theorem_1_4_source_ne_one`: positive radii, actual lower/upper inhomogeneous Bernoulli products with full/zero percolation, and stochastic comparison to every source FK measure for every $p\le1$. `RegimeAGShifts` keeps only the activation/thinning inputs needed in the applicable regime. Earlier exploration of AG constructions is retained below, but is not part of this theorem's premise. The current source integration record is [the phase-two guide](PHASE-2-SOURCE-ASSEMBLY.md). Historical library details follow.  Device packing and route certificates, analytic decrement/increment monotonicity, phase-law bridges and percolation event are proved. `FK.EssentialWindow` and `FK.AGWindow` still require reference shift hypotheses. `FK/AGDifferentialShift.lean` now gives an explicit differential trade-bound reduction for `decrementProfile`/`incrementProfile`, along with continuity from below and exact trade-line chain-rule arguments. Its older closed-region derivative premise is unsatisfiable on clamp collisions. `FK/AGMassDerivative.lean` supplies the genuine finite/cylinder interior derivative and pivotal identification, together with the repaired interior mean-value reduction. `FK/PivotTradeObstruction.lean` and `FK/PivotTradeObstructionCycle3.lean` prove the old whole-region pivot-trade premise false on minimal cycle devices: it is a defect in this auxiliary reduction, not the source. `FK/PivotTradeWindow.lean` gives per-event compact constants and the two repair modules re-run the shift on that window. `FK/SubcriticalBaseline.lean` discharges the zero-enhancement subcritical mass of the actual `Percolating G` event through finite energy along a walk and root-independent Bernoulli criticality. `FK/ReferenceBaseline.lean` proves the ordinary supercritical phase and enhanced full mass, and `FK/ReferenceBaselinePercolating.lean` adapts it to the exact AG event. Approximation-index uniformity in the repaired window remains the geometric input; neither baseline alone creates a reference shift. `FK/AGSleevedAnnulus.lean` constructs a genuine simple graph with a distinct two-edge bypass per base bond, one shared activation repairing any finite selected bond annulus, disjoint annulus/support, actual pivot conversions and exact finite-product ratios; connectedness/local finiteness are preserved and explicit vertex/edge transitivity gives quasi-transitivity. `FK/AGUniformSleevePacking.lean` supplies exact lifted-template transport and pairwise-disjoint whole-template packing under base edge-transitivity and a double-ray seed, with bounded-distance double-ray pivots, size at most $3|S|$ and exact no-overlap sums. `FK/AGSleeveDifferential.lean` proves exact shared-activation pivot sums, a velocity-weighted affine finite derivative and the normalized selected-coordinate one-arm slope, together with monotonicity and actual normalized finite-product endpoint comparisons on a single sleeve. Its exact speed is $(\min(a,1-b))^{|S|}/(2^{|S|}|S|)$, and selected base bonds alone move while spokes/unselected bonds stay fixed. `FK/AGMultiDeviceIndependence.lean` now gives genuinely indexed finite activation product laws with exact profile/event marginals and per-device/total pivot and derivative bounds. The packed templates supply disjoint annuli and exact base/activation support and overlap estimates, while a common positive annulus size is retained for the uniform speed. `FK/AGSleeveInfinite.lean` proves a genuine one-shared-sleeve infinite-product enhanced-percolation comparison through exact finite-trace marginals and continuity from above, without exchanging a derivative with the limit. The indexed multi-device reference law and its strict critical shift remain unproved. `FK/IndexedSleeveInfinite.lean` separately proves exact finite-family activation marginals and arm/percolation comparisons on the actual indexed infinite product, using packed disjoint common-size annuli and continuity from above. It does not prove an infinite-device or reference-law limit. `FK/AGConstructedPathShift.lean` also proves a genuine strict shift on the connected locally finite homogeneous ray, with $p_c=1$ before enhancement and critical zero for every positive activation. The one synchronized activation opens every edge, so this is an **unbounded-range** example, not the general bounded-range AG reference shift. `FK/BoundedRangeGraphShift.lean` now gives a separate explicit connected locally finite chained-bundle example whose independent activations open single random route edges. It proves an exact base threshold $1/2$ and enhanced threshold $1/3$ at activation $1/4$. Deterministically open stems make its full graph law inhomogeneous, so this is a bounded-range strict example, not the required uniform/quasi-transitive reference theorem. `FK/AGBoundedCoordinateBridge.lean` additionally removes disjointness from the finite-family differential comparison by using a nonnegative union-sum bound. It preserves exact per-device pivot transport, traces, normalized derivative curves and actual infinite-product arm/cluster probabilities, but keeps finite indices and uniform positive annulus cardinality rather than the global essential-enhancement/reference conclusion. `FK/InfinitePackedSleeves.lean` now proves arbitrary-index edge-unique enhancement measurability, an incident-device cardinality bound, exact enhanced-percolation/decreasing-arm identification, and the non-strict infinite-product arm/percolation comparison, including whole pairwise-disjoint translated-template packing. Only probabilities, not derivatives, are passed to the infinite-cluster limit. `FK/AGPackingDensity.lean` now supplies explicit covering-driven device-density estimates and exact all-inactive cylinders/exponential tails on the genuine independent product; `FK/AGPackedSleeveDensity.lean` applies this to actual whole-template packings with explicit cover/uniform-ball/growth inputs. `FK/AGPackingDensityExample.lean` gives degree-two essential single-bond devices at density $1/3$ on the integer line. These are density/tail inputs, not a strict reference shift or an `hAG` proof. `FK/AGTree/` now gives an explicit reduced-word five-regular tree, an exact independent block-disjoint branching recursion, decreasing-cluster convergence and a positive forward-cluster point for the activated two-rate law with base/activation class rates $3/10$ and $1/2$. `FK/AGTree/{Interface,BaseNonpercolation,ShiftThreshold,SharpThreshold,ThresholdExamples}.lean` subsequently establishes the genuine open-cluster/root-ancestor interface, base nonpercolation below threshold, and positivity above it: with activation closed, `base_critical_one_half` is proved for the same `Perc`. Consequently $(3/10,0)$ has probability zero and $(3/10,1/2)$ has positive probability by the explicit contraction/point criterion, a genuine strict open-cluster comparison. The tree is now proved vertex transitive (one orbit) and regular of degree five via explicit prefix cancellation isomorphisms. Its word automorphisms preserve edge classes, and the two-rate normalized law is invariant. `FK/AGTree/{Aut,Transitive,Degree,EdgeClass,Spine,Devices,Invariant}.lean` provides an explicit double ray, separated star supports of size at most five, and uniform percolation probabilities at every vertex (base zero/activated positive). `FK/AGTree/TwoRateCritical.lean` now proves the exact two-class tree criterion $2b+s+4bs\lt1\Rightarrow\operatorname{pr}(\mathrm{Perc})=0$, the reverse positivity above $1$, and nonpercolation at equality when $b\gt0$. The critical base rate is exactly $(1-s)/(2+4s)$, yielding a strict enhanced-versus-base shift for every positive activation. This uses the actual two-class independent bond law and genuine open-cluster event. `FK/AGTree/TwoRateCorner.lean` subsequently proves probability one at the formerly excluded corner $(0,1)$ via an almost-sure alternating activation ray, and gives the exact full criterion $0<\operatorname{pr}(\mathrm{Perc})\iff D>1\lor(D=1\land b=0)$. It remains a tree-model result, not a general `hAG`, FK-window or DLR/uniqueness conclusion. `FK/AGFiniteReferenceCurve.lean` separately proves monotonicity on the whole admissible finite-family reference line, phase propagation and an explicit maximal admissible time independent of the finite index cardinality. These are comparison components, not the required reference strict shift. `FK/AGCoveringReference.lean` proves arbitrary-index monotone global-line/percolation comparisons and a strict decrement of the constructed model's critical original-bond rate when **every** original bond is selected, with an explicit three-rate endpoint (spokes do not move). It also supplies corrected spoke-pivot/trace transport. `CoveringBase`, not mere positive density, is used; singleton annuli give an edge-unique instance, not a quasi-transitive packing. This is a Bernoulli sleeve-model result, not positive-density hAG, uniform-spoke enhancement or FK/DLR. `hAG` must be constructed, not renamed. `FK/AGShift.lean` now proves exact activation/deactivation versus constant-profile window conversions and the inhomogeneous-product percolation zero–one/root implication. Its two critical shifts remain explicit hypotheses; no enhanced bounded-distance set is supplied with a shift. `FK/AGSourceHypotheses.lean` now derives $0\lt p_c$ from the source's connected locally finite quasi-transitive graph assumptions and constructs the graph package without that former extra premise; the strict enhancement shift remains unproved. `FK/AGLocalPivotMSS.lean` and `FK/AGCylinderLocalPivot.lean` now complete local-to-global MSS transport with uniform positive pivot trade and both arbitrary-coordinate cylinder windows; the local maps, uniform geometry and baselines remain explicit inputs. |
| **Proposition 1.8(1)** | **Proved, including Choquet decomposition and uniqueness from extremal uniqueness** | `FK/ExtremalTail.lean` proves tail triviality and mixture uniqueness around actual DLR classes. `FK/ReverseMartingale.lean` proves full a.e. reverse conditional convergence using finite reversals and upcrossing bounds, genuine weak convergence of the actual exterior FK conditional laws, and `FK.InfiniteVolume.mem_fkLimitMeasures_of_extremal_dlr`. Thus every extremal DLR law is represented as a weak limit with a deterministically selected boundary sequence. `FK/ExteriorIdentification.lean` supplies the exact supported-event conversion. `FK/TailChoquet.lean` constructs the actual tail mixture and its barycenter identity. `FK/TailConditionalTriviality.lean` then proves simultaneous tail zero-one for a.e. tail RCP fibre by the covariance/backward-convergence argument of Berti–Rigo Theorem 15. Consequently almost every fibre is extremal DLR, every DLR law has an extremal tail-fibre Choquet decomposition, and extremal DLR uniqueness implies DLR uniqueness. The same fibres also belong to `FKLimitMeasures`. `FK/ClusterCover.lean` covers full open clusters by finitely many edge-avoiding clusters, proving infinite existence invariant under finite changes. `FK/ClusterTail.lean` proves existence tail-measurable and Kolmogorov 0–1; `FK/TailSigmaBridge.lean` gives exact tail characterization and Bernoulli/extermal-DLR zero–one/dichotomy. Explicit ray/integer-line witnesses show fixed-root and multiplicity events are outside that scope: Burton–Keane uniqueness and count constancy are not proved and require graph invariance. These results need no countably-generated-tail assumption or Giry extremal-locus measurability proof. |
| **Proposition 1.8(2)** | **Proved for actual `SourceFKMeasures` and every compatible `SourceConvention` under almost-sure global at-most-one; arbitrary raw non-source setoids remain excluded** | `FK/FreeNestedGeometry.lean` proves `proposition_1_8_2_allBox` for every $q\gt0$ and $0\le p\le1$: any source Gibbs member or exterior-configuration weak limit with actual global at-most-one cluster belongs to every coherent geometric all-box target. Its nested free Markov identity is configurationwise; arbitrary exterior schedules and arbitrary genuine graph exhaustions are included. This closes the source proposition, not the false unrestricted noncoherent-setoid claim. Independently, `FK/NestedFinDLR.GlobalClosure.proposition_1_8_2_growingFamily` gives a second all-parameter source-form proof through outer-stage clopen escape, with edge-complement support required from every weak-limit witness. Earlier coherent and scoped results follow. `FK/GlobalFiniteEnergy.lean` derives exterior uniqueness from global uniqueness before DLR membership for coherent interior limits, and `FK/EndpointGlobalFiniteEnergy.lean` supplies exact deterministic arbitrary-exterior endpoint limits and all-rate coherent/fixed-specification DLR closure. Separately, `FK/NoncoherentFiniteEnergy.lean` proves a uniform closing bound for **every** finite FK boundary setoid using one-edge weight ratios and a proved $2^{|B|}$ fibre bound. This passes to arbitrary `IsFKLimit`s (whose boundaries need not cohere) and yields actual `AEAtMostOne` from global uniqueness before DLR membership at $0<p<1$. No fixed source convention or target DLR equation is inferred from this geometric conclusion. `FK/CoherentLimitAssembly.lean` also proves weak convergence of actual normalized binary mixtures and exact exterior-marginal identities, assembling fixed, varying coherent and two-source conditional/finite-volume limits into DLR/Gibbs classes. Source limits, local constancy or stabilization, geometric certificates and componentwise global uniqueness remain explicit inputs. `FK/OnePointDetermination.lean` proves the finite positive-specification theorem: laws sharing strictly positive singleton conditionals coincide, and the exact equation-(2) odds family identifies the normalized finite FK PMF without an additional full-support premise. `FK/FullSupportNecessary.lean` gives the explicit two-law counterexample without full support. `FK/FibreAssembly.lean` now completes the finite-box disintegration step: `Measure.condKernel` produces actual exterior fibre kernels, and finite off-edge odds collection plus positivity gives an exact DLR/fibre-odds characterization. `FK/OneEdgeLimit.lean` additionally proves every finite-volume singleton identity, a sharp general lower inequality for continuous-decreasing rates, and a per-edge-to-box DLR chain via off-space restrict/withDensity pushforwards and arbitrary measurable tests. It makes explicit that only the liminf connection bound is automatic: a uniform no-mass-escape estimate and identification of the limiting rate through actual exhaustion vertex/incidence geometry remain necessary. `FK/OneEdgeNoEscape.lean` sharpens this to an exact equivalent limsup/no-escape condition and a fixed-box far-vanishing condition, includes stabilization/event-agreement/domination sufficient cases and the correct two-valued/openRate orientation. An explicit moving-atom configuration sequence demonstrates that weak convergence alone cannot supply escape prevention. The generic `FK/ClopenEscape.lean` and `FK/ClusterEscape.lean` now prove clopen and dominated far-vanishing, direct wired-walk escape and nonpercolating tail lemmas. Their DLR wrappers still require the genuine nested finite-stage identity, source connectivity-partition escape inclusion and appropriate event/rate inputs; the general clopen family is not constructed. `FK/SourceTheorem19.lean` now completes the source Proposition 1.8(2): any member of the actual source FK family with global at-most-one belongs to every coherent geometric `SourceConvention`, with an exterior-support proof covering arbitrary source-boundary schedules. No arbitrary-raw-setoid or enhanced/AG window is inferred. Coherent interior branches retain geometry, local finiteness and almost-sure global uniqueness; endpoints are handled directly rather than by positivity. `FK/NoncoherentStabilization.lean` now proves varying-source finite-box/exhaustion DLR closure from joint neighbourhood stabilization, using compact Portmanteau/zero-disagreement mass and convergent lower integrals of genuinely varying kernels. It also constructs strict countable-product and dense-probe diagonal subsequences. Dense pointwise convergence is explicitly insufficient and is not promoted to that input. `FK/NoncoherentClosedExceptional.lean` proves the sharper sufficient condition of eventual agreement outside a closed null set, automatically derives smaller-box DLR from coherent source conventions, and includes a compact point-mass example with null dense disagreement for which stabilization fails. This is varying coherent DLR closure, not the unrestricted fixed-source implication. `FK/NoncoherentCounterexample.lean` proves the unrestricted version itself false: a constant fully wired one-edge `IsFKLimit` has global/exterior uniqueness but no geometric DLR class (its all-open wired mass is $1/2$, while the canonical free mass is $1/3$). `FK/CoherentMixtures.lean` additionally proves that exact finite-box DLR equations and coherent classes are closed under arbitrary probability-weighted Markov-kernel mixtures and normalized binary convex combinations. Components may use different coherent geometric sources, each transported to one target under its own global-uniqueness hypothesis. This does not give arbitrary noncoherent fixed-source DLR membership. `FK/CoherentAllBoxes.lean` further proves that a genuinely compatible specification on every finite box can be tested on any genuine exhaustion, and `FK/CoherentAllBoxesAdapters.lean` gives its finite-volume/fixed-source transport and deterministic endpoint closures. All-pair compatibility and, at interior rates, geometric/global-uniqueness inputs remain explicit. `FK/FKLimitClosure.lean` proves a quantitative $2\|f\|$ exterior-disagreement bound and DLR weak closure under eventual a.e. agreement with a continuous specification, plus a one-edge measurable flip-specification whose DLR class is not sequentially closed. Thus measurability alone is insufficient, independently of the unrestricted noncoherent counterexample. Compactness also yields subsequent FK limits after genuine coarsening, but not full fixed-class closedness. The intended geometric/coherent hypotheses cannot simply be deleted; the finite example is not a counterexample to the paper's infinite-graph statement. `FK/RandomRegionConvergence.lean` now supplies region-uniform $L^1$ tail-remainder bounds and a genuine reduction of configuration-dependent cylinder comparison to `HasNetExteriorConvergence` on both laws. `HasNetExteriorConvergence` is not derived from tail triviality alone. `FK/RandomRegionL1Repair` instead supplies the independent-region mean-convergence comparison, and `FK/NetExhaustions` supplies one joint null set for countably many exhaustions. A general directed-index upcrossing theorem is not supplied, and the actual geometric coupling is still required. The normalized diagonal example correctly shows section-null does not pass to arbitrary couplings; the finite atomic Markov caution uses counting measure and is not a probability-normalized general maximal-inequality counterexample. The exact geometric local-conditional and exhaustion inputs are still necessary. `FK/EdgeDomainMonotonicity.lean` additionally proves exact closed-extension weight factors and edge-injection comparison under the named finite `PosAssoc` assumption, and a limsup/no-escape result from explicit stage monotonicity. Those finite stage comparisons are not identified with actual `finiteVolumeLaw` exhaustions, so the genuinely model-specific far-connection estimate is still missing. `FK/IsolatedVertexLaw.lean` now establishes the genuinely normalized isolated-vertex invariance: free new vertices add exactly $|X|$ components and a cancelling constant factor to the weights and partition function, so the normalized PMFs and actual `finiteVolumeLaw` measures agree on common edge types, including arbitrary carried old boundaries and free new vertices. The wired one-edge counterexample shows cross-wiring cannot be allowed. `FK/StageInstantiation.lean` now proves `PosAssoc` from the normalized finite FKG bridge and derives genuine `finiteVolumeLaw` stage monotonicity and no-mass-escape for the fixed-vertex nested family (all boundary setoids, $q\ge1$, $0\lt p\le1$). It supplies conditional limit no-mass-escape with fully included endpoint Dirac stages, explicit loop/parallel instances, and a fully unconditional $q=1$ loop limit. `FK/NestedMixture.lean` now proves the normalized exterior-fibre mixture, real nested-box free-mass comparison and full-sequence free FK limit existence for genuine growing vertex/edge families, with path/loop instances. The remaining geometric obligations are `hfin`, actual far-connection/exhaustion events and source lattice/boundary-field/wired-family instantiations; no equality/uniqueness of these limits is claimed. `FK/PrimeMetricAutoGlobal.lean` now proves a further **restricted metric-exhaustion DLR result**: at interior $p$ and $0\lt q\lt1$, an actual prime-subcritical weak limit with edge-complement-supported stage boundaries satisfies all metric-box DLR equations for each supplied geometric boundary assignment. Nonpercolation and global at-most-one-cluster uniqueness are derived from the prime majorant, not separately assumed; the finite-stage-free corollary also removes exterior support. This is not an all-finite-box coherent-Gibbs statement, an arbitrary-exhaustion Proposition 1.8(2), or a proof of Theorem 1.9. |
| **Theorem 1.9**, classical subcritical strong uniqueness | **Proved for the classical source family and every compatible source convention, including all $q>0$ and admissible nonpercolating critical cases; enhanced windows and non-source conventions remain** | `FK/NestedArmUniqueness.lean` proves finite-root and metric-crossing errors vanish under nonpercolation, Bernoulli nonpercolation from zero root probabilities, and equality of genuine FK weak limits under eventual nested arm bounds. `FK/NestedFiniteCoupling.lean` constructs the actual triple along `EΔ ⊕ EO ≃ EΣ`, including exact first/third marginals, exact FK second restriction to the smaller graph, and an equation-(9) estimate with the second restriction proved internally rather than assumed as `hsecond`. `FK/NestedBoundaryUniqueness.lean` proves DLR uniqueness from vanishing conditional-cylinder coupling errors using reverse convergence and the completed Choquet theorem. `FK/NestedArbitraryInterior.lean` proves arbitrary-boundary exterior filters and two-sided maximal-stratum laws, and `FK/NestedFiniteAssembly.lean` gives exact cylinder/Bernoulli/reindexing identities and the single-scale `farConnection` estimate between actual finiteVolumeLaw probabilities. `FK/NestedConditionalAssembly.lean` now transports outer/inner finite-volume estimates to the true exterior conditional kernels on the product law, composes them with reverse convergence, and proves fixed-class DLR uniqueness from pairwise vanishing far-connection estimates via Choquet. `FK/NestedMetricGeometry.lean` now constructs actual metric boxes/exhaustions with exact global endpoints, canonical nested edge splits and cylinder/root widths, local `farConnection` realizations and double-index arm bounds. It proves `hD` from an explicit finite maximal-split/endpoint/root-radius certificate and has a same-centered-exhaustion FK-limit equality theorem with `d J m = m + dataWidth`. `FK/NestedMetricConditionalAssembly.lean` now specializes actual boundary/exterior evaluations on the centered exhaustion to fixed-class conditional DLR uniqueness, choosing outer/inner scale `2n` and smaller parameter `2n - dataWidth`, with arm antitonicity and zero-percolation conversion proved. Its maximal-split version discharges `hD` from fully indexed finite presentations, but the displayed diagonal common-upper `hgood` remains. `FK/NestedMetricRegionSplit.lean` now constructs the canonical vertex/internal-edge split and actual radial maximal stratum, proves its endpoint/root-radius identities and all-closed support, and leaves only `hgood` in the finite radial bound. Its roots are the whole finite ball at the same radius, so this is not a fixed-small-root growing-radius vanishing theorem. `FK/NestedCommonUpperGood.lean` proves actual `hgood` on right-disjoint two-sided extensions, and `FK/NestedExteriorStrata.lean` extends it to every exterior-only refinement contained in the separated stratum, with equation (9) for the actual third-event restriction. Interior-dependent refinements and ordinary nested metric boxes remain outside that class. Those older conditional metric routes do not by themselves supply arbitrary two-exhaustion conclusions. The completed classical source-scope theorem is instead assembled by the later arbitrary nested global equation-(9), empty-device comparison, and endpoint packages documented below. |
| **Theorem 1.10** | **Conditional on literal nested equation (9) and the AG window; arbitrary-exhaustion bridge and compactness/Choquet are proved** | `FK.SourceUniqueness.lean` proves `theorem_1_10_modulo_AG_window_and_lemma_2_1`: a nonpercolating dominant and the literal nested cylinder bound imply `SourceFKMeasures = {μ₀}` with almost-sure nonpercolation. Source weak-limit existence, arbitrary two-exhaustion selection, literal boundary vanishing, all-region DLR restriction, and the Choquet argument are completed. The adaptive Lemma 2.1 coupling and strict AG window remain genuine inputs. `FK/PcPos.lean` proves bounded-degree non-degeneracy for the actual Bernoulli objects: a first-moment bound $\Pr(\mathrm{Arm}_n)\le(pd)^n$ implies $1/d\le p_c$, with an explicit positive small-$p$ window where `FK.prime q p` is below $p_c$. This avoids a vacuous comparison hypothesis but is not FK domination or uniqueness. `FK/SubcriticalPercolation.lean` proves monotone Bernoulli percolation and $s<p_c\Rightarrow\theta(s)=0$, then transfers nonpercolation through a genuine ordered coupling below a subcritical Bernoulli law to any FK limit in the displayed class. `FK/Theorem110Assembly.lean` proves the total DLR/FK-limit family uniqueness equivalence through extremal weak limits and Choquet, endpoint singleton families, and existence of some compactness-selected exhaustion. `theorem_1_10_modulo_theorem_5_1` retains singleton membership of one convention and Gibbs membership of all displayed FK limits; `theorem_1_10_modulo_inputs` additionally retains actual subcritical coupling domination and fixed-exhaustion FK-limit nonemptiness. There is no unconditional whole-theorem declaration. **At the full parameter line $q=1$, uniqueness is now unconditional:** `FK/QOneLine.lean` proves that every exhaustion and boundary schedule has a genuine Bernoulli-$(p)$ FK limit, that every FK limit and every DLR class is that Bernoulli product, and consequently `fkFamily exh 1 hp = {bernoulliConst p hp}` for every $p\le1$. Thus arbitrary schedules and fixed-box nonemptiness are resolved at $q=1$, without Theorem 5.1/Prop 1.8(2) or AG inputs. This is **not** subcriticality, which is false in general; `InfiniteSharpness` separately supplies distinct limits at $q=2,p=1/2$, and the $q\ne1$ phase-window gaps remain. `FK/RandomClosedBoundary.lean` now constructs the actual open-cluster region from any cofinal finite connected base family, proves membership/subset/equality/region measurability and finite-stratum disjoint subdivision, and handles both ordered lower coordinates on an upper-configuration closed-frontier event. `FK/RegionEdgeBox.lean` and `FK/RegionFiniteBox.lean` prove finite interior support and exact free interior normalization. `FK/FiniteTransport.lean` proves the genuine finite hard direction of Strassen via weighted Hall transport, with exact probability marginals, pointwise order, an iff characterization and finite-cylinder ordered couplings on countable coordinate types. `FK/CountableOrderedCoupling.lean` adds the projection/order-graph/disintegration preparation. The infinite-volume gluing and compactness step is now proved in `FK/StrassenCountable.lean`: finite-coordinate conditional fibre extension gives exact ordered cylinder marginals, and directed closed candidate sets give a normalized countable-product coupling with full pointwise-order support. `CountableStrassen.strassen_iff`, its support form and `FKLimit.exists_orderedCoupling_of_stochasticallyDominates` expose it in project notation. Compatible cylinder systems also have an exact realization theorem, with a direct diagonal nonvacuity example. `FK/Theorem110Strassen.lean` additionally derives the coupling form from event-form Bernoulli domination by countable Strassen, and from event domination alone lifts to a.s. nonpercolation and the FK-family statements. `FK/Theorem110GeomFamily.lean` defines the geometric family and proves its Choquet closures. `FK/Theorem110Scope.lean` proves this restriction essential: arbitrary measurable assignments admit two one-edge limits, but geometric limits are necessarily free and exclude the wired member. `FK/Theorem110OneEdgeInstance.lean` fully discharges all named inputs in that one-edge example, including actual Bernoulli domination and the unique geometric FK-family/nonpercolation conclusion. The remaining general inputs are still Theorem 5.1, general Prop 1.8(2), and the enhanced/AG window. `FK/RegionStrata.lean` proves the random region stratum is the product of closed-frontier exterior and forced interior connectivity. `FK/RegionFibre.lean` measurably constructs the actual induced boundary partition, and `FK/RegionFibreIdentity.lean` gives its DLR factorization, using all appropriate random box equations or only one frozen box as stated. The interior is free FK restricted to forced connection, not naively free (`RegionFibreCounterexample`). `FiniteVolumeDLR` supplies the reflexive finite source case. `FK/RandomRegionKernel.lean` now represents the actual random region and exterior field and proves one genuine countable-strata disintegration integral for arbitrary measurable interior-supported events and global cylinders, preserving forced interior connectivity and giving law-independent conditionals and normalized attained-stratum fibre laws. FK/RegionKernelTotal.lean supplies a genuine conditional kernel identity for every measurable global event as well as its a.s. finite-region form with valid domination, plus free closed-frontier conditionals. FK/ConditionallyIndependentOrderedCoupling.lean now constructs the exact conditionally independent three-marginal coupling by disintegration over the common dominating law, and FK/UniformUpcrossing.lean proves a filtration-uniform reverse upcrossing estimate. `FK/SpecificationDeviation.lean` now adds a deterministic common-specification integral and mean-insensitivity uniqueness reduction, including increasing-event recovery and genuine constant/free-convention singleton classes. Its vanishing deviation/free-wired-gap inputs remain unproved; the source varying convention is not a constant one. Fixed boxes now have additional verified infrastructure: `FK/CoFinalFreeUniqueness.lean` proves uniqueness from closed boundaries infinitely often, with reverse martingale for arbitrary DLR laws; `FK/SourceConventionFree.lean` discharges the source closed-frontier partition identity, and `FK/RegionFrontierDetermination.lean` proves uniqueness from equal whole-region frontier masses. The matching `ClosedBoundaryObstruction` verifies these special assumptions cannot follow from nonpercolation at a fixed exhaustion. Adaptive exhaustions, common frontier masses and joint varying-fibre assembly remain unproved. `FK/SourceRegions.lean` now proves a general nested source convention is free at each closed frontier, including correct measurable finite vertex/edge packaging and fixed-box DLR. `FK/OrderedKernelNonpercolation.lean` supplies the domination/nonpercolation input along an ordered fibre. `FK/FibreCylinder.lean` and `FK/FibreClass.lean` prove final cylinder and `Subsingleton`/nonempty-singleton integration, but require the ordered-fibre region/index-dependent limits as input; they are not a completed Theorem 5.1. `FK/RandomExhaustion.lean` now proves joint measurability for countable random finite regions, fixed-region fibre constancy under a marginal coupling, and separately product-coupling reverse convergence/integral identities; `FK/ClosedFrontierExhaustion.lean` gives genuine closed-frontier cluster-union geometry. These do not identify the common limit for the ordered coupling. `FK/RegionSeal.lean` supplies the general finite normalized sealed-fibre identity, not its full infinite-volume DLR instantiation. The joint-null reverse-martingale, metric-base instantiation and general-convention reduction remain, along with general Prop 1.8(2) and the enhanced/AG window. |
| **Theorem 1.11** | **Conditional; certified nested equation (12) and finite determination proved, compatible global geometry and strong uniqueness still open** | `FK/PlanarDLRDuality.lean` proves generic conditional DLR transport by configuration complementation and gives free component/open-edge reindexing helpers. `FK/DualParameterDuality.lean` now completes the finite equation-(12) instantiation with the paper's actual parameter $p^*=1-p'$ and source exterior conventions, retaining the Euler hypothesis; it also gives arbitrary-boundary normalized PMF relabelling. `FK/DualLimit.lean` now lifts equation (12) through conditional-law weak limits to dual exhaustions and identifies primal total FK families from dual uniqueness and a supplied `hdualizable`, including all-box and general-exterior forms. That condition and the Euler certificate remain explicit; dual strong uniqueness, AG windows, genuine planar separation/exterior-cluster geometry and exact-one-cluster assembly are not supplied. `FK/PlanarMatroid.lean` constructs general finite labelled cycle matroids and proves graphic-matroid Euler/FK duality from a supplied certificate. `FK/ThetaDuality.lean` constructs exact certificates for labelled cycles and parallel duals; `FK/GeneralizedTheta.lean` proves length-two bundled-cycle duality, and `FK/ArbitraryLengthTheta.lean` extends it to arbitrary positive branch lengths by exact subdivision-chain cardinality. `FK/UnicyclicForest.lean` extends exact two-face certificates to connected unicyclic graphs with arbitrary finite rooted-forest attachments. `FK/RotationSystemDuality.lean` constructs actual face quotients from darts and proves `GraphicDualCertificate` for connected spherical rotation systems; `FK/CellularExactnessRepair.lean` gives the alternative exact-chain route. `FK/WedgeDuality.lean` adds one-point assembly and `FK/FacialSubdivision.lean` proves exact certificate preservation under primal subdivision/facial duplication. `FK/PlaneCutCircuit.lean` proves finite dual-open interface circuits from a supplied certificate. `FK/PlaneClusterTarget.lean` only names the remaining dual-nonpercolation implication. `FK/EmbeddedCircuitSeparation.lean` proves genuine path-realization avoidance and sphere-confinement, including finite-cluster consequences from dual-open boundary circuits when the root is enclosed. `FK/InfiniteOpenCircuitUniqueness.lean` proves `GlobalAtMostOne` from a cofinal connected primal-open circuit exhaustion and finite ball preimages, without hiding the exhaustion construction from dual nonpercolation. `FK/PrimalOpenBoundary.lean` proves that circuit carriers are genuinely open-connected and constructs primal-open circuits on boundaries of finite dual-open components, including spherical/cofinal wrappers under explicit geometric data. `FK/DualFiniteEnclosure.lean` now constructs metrically cofinal finite connected simple-graph dual boxes from dual nonpercolation, preconnectedness, local finiteness and dual ball-properness. Their edge cuts are finite, trap the corresponding rooted dual-open components, and map to genuinely primal-open labels via the actual global edge equivalence. `FK/GlobalPrimalCompatibility.lean` now handles noninjective parallel-label collapse and exact dual-configuration restriction through explicit labelled/global embeddings, transports circuit-connectedness to the original global graph, and concludes its actual `GlobalAtMostOne` from cofinal compatible boundary circuits and primal properness. `FK/PlaneDualWindowCompatibility.lean` additionally lifts global open walks under dual-vertex injectivity and component coverage, identifies labelled vertex cuts with actual global edge cuts, constructs rotation-system embeddings, and derives metric-box coverage from boxwise vertex/edge incidence. `FK/JordanUnicyclicEnclosure.lean` proves a general two-face exclusion theorem: the whole inside-component vertex cut is the unique primal-open cycle, with connectivity and explicit spherical/polygonal geometry. Its fixed scaled disjoint-union/all-open example proves `HasOpenCircuitExhaustion` and `GlobalAtMostOne`, but is not a connected-graph or stochastic theorem. `FK/ConnectedUnicyclicWindow.lean` strengthens the two-face criterion to exact equivalences cycle-open ↔ exterior exclusion ↔ full vertex cut equals the unique cycle, and proves simple-quotient arc/crossing transport plus a connected core-open/pendant-closed window with west-centred enclosure and outside-leaf proofs. This is finite rescaled geometry, not an infinite connected exhaustion. `FK/GeneralizedThetaWindow.lean` additionally proves two-branch circuits and explicit connected non-all-open theta realizations, with bundled plane-dual certificates, spherical connectedness, actual segment crossings and a closed inner branch. These remain finite rescaled windows rather than cofinal infinite Jordan geometry. Realizing arbitrary metric-box incidence and the graphic certificate, deriving exterior exclusion from dual nonpercolation, and cofinal general Jordan geometry with primal properness remain explicit inputs. `FK/ConnectedCycleChainExhaustion.lean` proves cofinal spherical open prefixes, an infinite open component and fixed-configuration `GlobalAtMostOne` for one properly realized connected locally finite graph with a two-valued configuration, but not from dual nonpercolation or arbitrary geometry. `FK/SeparatorCircuits.lean` replaces the fixed-sphere shape by genuine two-sided/complement-path-component separators, proves level-set and convex-frontier separation without assuming Jordan’s theorem, gives scalable convex cofinality and labelled dual/primal circuit transport, and recovers the spherical theorems as instances. Half-space and unit-square witnesses prove that the new interface is strictly more general. The remaining realization/crossing/avoidance/finite-inside obligations are still explicit, and dual nonpercolation is not assumed to produce them. `FK/OpenCutSeparation.lean` isolates the exact geometry-free cluster step: finite open cuts with connected incident vertices join all infinite clusters, finite closed cuts trap clusters, and the spherical circuit theorem is recovered. `FK/StripDualCounterexample.lean` proves that the bare combinatorial dual-nonpercolation target is false for a genuine locally finite three-row strip and its face-index dual (whose outer face has infinite degree), and even for a locally finite self-pairing. This is **not** a counterexample to Theorem 1.11, whose genuine locally finite dual and planar separation data remain essential. `FK/GridFrontier.lean` now instantiates that interface on an actual straight-segment square lattice: $\ell^1$ is affine on every bond segment, diamond crossing edges are exact and finite, and their staircases are proved open-connected. Closed diamond cuts trap interior open components in any configuration. The all-open theorem gives a genuine cofinal separator exhaustion/interface check, while disconnected square shells and the every-diamond-forces-all-open obstruction show why a nontrivial model-specific cofinal realization still has to be constructed. `FK/GridDualIncidence.lean` proves an exact square-lattice face-edge bijection and its inverse with dual local finiteness. `FK/GridOpenCuts.lean` yields finite closed-edge global uniqueness instances via the actual open-cut criterion. `FK/PlanarTarget.lean` proves dual nonpercolation of a primal staircase ray while every fixed ℓ¹ shell contains a closed edge; `FK/StaircaseConnected.lean` nevertheless proves primal open connectedness. `FK/PlanarCutObstruction.lean` strengthens this obstruction to arbitrary finite sets: an all-open cut through a vertex must contain its whole closed-edge component, and the staircase's infinite closed ray therefore rules out every such cut through its origin. The strict all-open-cut/label-set hypotheses of `OpenCutSeparation` are consequently unsatisfiable on the square lattice even though dual nonpercolation and primal open uniqueness hold. The already-public `WeakOpenCut` open-incident criterion remains valid, but `PlanarCutObstruction` also proves it equivalent to the original pair-connectivity goal, so neither reformulation is a construction. A complementary closed vertical strip carries an infinite dual-open cluster and two infinite primal-open clusters. This is a delimitation of sufficient interfaces, not a counterexample to the paper's Theorem 1.11. `FK/SealedSeparation.lean` extends this to exact cofinal obstacles: an infinite closed walk cannot leave the inside under crossing control, so the older crossing-controlled and spherical exhaustions do not exist on the staircase at any centre. A new vertex-sealed circuit variant allows barrier edges to be circuit labels or merely incident to the circuit, and still joins infinite clusters through finite inside/barrier bookkeeping. Its $\ell^\infty$ box-border construction genuinely lives on the staircase and confirms `GlobalAtMostOne`, while arbitrarily large open box borders give another positive instance. The general dual-nonpercolation-to-sealed-family construction is still unproved; no probabilistic closed-ray exclusion or general planar theorem is claimed. `FK/CutCrossingDuality.lean` now supplies a genuine finite boxed dual-cut connection: exact cell and outside degree counts. The outer below/above handshake yields a dual-cut path through the cell graph, and any supergraph inherits that path. The closed-bond graph containment and primal left-reachable configuration are now completed by `FK/PrimalClosedDuality.lean`: all cut bonds are closed, the released crossing map applies, and its contrapositive gives a genuine primal left-to-right open walk. Exact closed `gridCrossEquiv` crossings and their dual-open values are proved. `FK/BoxSeamSeparation.lean` supplies a complementary finite parity-barrier theorem: a simple bottom-to-top closed cell chain satisfies a sealed-seam condition and blocks every open primal left-to-right walk. `FK/FiniteBoxDuality.lean` now supplies the missing bridge: it extracts a simple `CellChain` from `closedGraph` using `Walk.toPath`, identifies every seam bond as closed and maps open primal walks into the seam box. On the same `k n ω` with $n>0$, it proves `primal_open_crossing_iff_no_closed_dual` and the exclusive dichotomy `closed_reachable_xor_primal_open`, with all-open and all-closed instances in opposition. GridBoxCrossing/GridDualCofinal/GridDualConfigBridge remove outer-row uncollapsing as a finite-model barrier and derive cofinal primal strip crossings from actual dual nonpercolation; these are not a primal-open circuit family, FK measure coupling or global uniqueness conclusion. `FK/BlockedStaircase.lean` subsequently proves the shared-closed-bond upgrade from an injective turn-at-every-step staircase to an infinite dual component. Its separating `StaircaseBarrierExists` premise and ordinary primal circuits remain unconstructed. `FK/LatticeSeparation.lean` now proves mod-2 circuit parity/exterior crossing and a deterministic cofinal-circuit primitive uniqueness engine, without forcing the unsatisfiable metric-sphere interface. It is not the missing cofinal circuit construction from dual nonpercolation, exterior face selection or general embedding; those remain, along with measure/convention inputs. These are finite dual/primal results, not Theorem 1.11 or a finite at-most-one-crossing-cluster claim. Thus fixed norm families cannot in general produce the required circuits, and configuration-dependent filling/Jordan region steps remain necessary. Arbitrary continuous realizations, the full exhaustion argument from dual nonpercolation and full strong uniqueness remain open. `FK/FiniteExteriorDetermination.lean` now constructs the finite window determining every geometric exterior convention at an at-most-one-cluster configuration; `FK/PlanarAllBoxDuality.lean` supplies all-finite-box free-convention replacement and almost-everywhere dual transport. The remaining wrapper still requires the actual planar at-most-one geometry, finite free duality, dual uniqueness and enhanced phase bounds. These are verified assembly ingredients, not the full theorem. `FK/CombinatorialEnclosure.lean` now gives a genuine finite cellular enclosing circuit/cut with proper connected inside/outside, open-connected carrier and sealed path incidence, and constructs graphic duality from rotation/Euler data. Compatible continuous global windows, use of dual nonpercolation in them, and cofinality remain unconstructed. |
| **Lemma 2.1** | **Proved at arbitrary abstract source nesting with exact stopped/resumed free-interior laws and original finite marginals** | `FK/Lemma21Stopped.lean` gives the actual adaptive outside-copied triple, canonical maximal closed frontier, exact conditional resumes and both free-region marginals; its interior-rate and initial-edge scopes are explicit. The all-endpoint global equation (9) is the already imported `nestedEquationNine_upperBernoulli`. Historical nested results follow.  `FK/NestedFiniteCoupling.lean` constructs the actual FK/FK/Bernoulli triple for arbitrary finite boundary setoids and proves all marginal/restriction identities and conditional equation (9). `FK/NestedArbitraryInterior.lean` contracts the fixed exterior/wired graph to an effective boundary, preserving arbitrary cross relations, and obtains exact component/weight and normalized exterior-filter identities. Its two-sided specialization permits an arbitrary shared left setoid and independently arbitrary right setoids with no cross-summand wiring, and proves their normalized maximal-stratum configuration laws equal. `FK/NestedCommonUpperGood.lean` now proves the actual nested-triple `hgood` identity on right-disjoint two-sided extensions with arbitrary shared left setoid and independently varying right setoids, by normalized prefix continuations, exact pair-mass summation and first/third versus second/third projection. It does not construct the intended metric exploration split or transport arbitrary metric-box boundary assignments into this class. `FK/NestedExteriorStrata.lean` now extends that same right-extended ordered-triple identity to arbitrary exterior-only events contained in the separated stratum. Exterior-only refinements recover the maximal stratum as $E=\operatorname{SepExt}$ and feed equation (9), but do not include constraints on upper interior bits or resolve ordinary nested metric boxes. `FK/NestedRadialCounterexample.lean` proves the obstacle concretely: on the Hasse path, nonpercolation holds for every $p<1$, yet a single open boundary edge forces the same-radius radial event, giving mass at least $p$. Its `RootAttached` results supply the exact extra criterion yielding finite-root arms from failed maximal strata; `FK/NestedBadRootAttachment.lean` weakens this to attachment on bad configurations, supplies explicit finite metric support, and proves the corresponding conditional nested/centered cylinder bounds while retaining `hgood`. Under those fully indexed inputs, `FK/NestedBadRootArmVanishing.lean` now proves growing-radius fixed-root cylinder-error vanishing and equality of two genuine centered-exhaustion FK weak limits from zero upper-Bernoulli percolation. The unproved split/`hgood`/bad-root certificates prevent an unconditional or arbitrary-exhaustion strong-uniqueness conclusion. The original whole-ball split does not prove this attachment property. `FK/FixedRootObstruction.lean` now proves a stronger geometric obstruction: on the semi-infinite path, a single open crossing edge is outside the maximal stratum and leaves all other vertices isolated, so bad-only attachment with root radius $L$ forces $R\le L+1$ for split radius $R$. Hence no fixed finite roots serve every whole-ball radius; `FK/GeneralObstruction.lean` gives the graph-independent external-edge/far-vertex criterion. This does not rule out a random explored region with closed exterior boundary, which remains to be constructed. `FK/NestedMetricRightExtension.lean` now instantiates the accepted nested `hgood` on actual right-disjoint boxes, builds every internal global cylinder, and proves its maximal-split `hD` through the actual open-path certificate. Its radial closed-exterior cylinder estimates use precise two-sided source laws and disjoint added labels. `FK/NestedMetricRightExtensionCompatibility.lean` proves the exact edge-index identities and two obstructions: `largeSourceLaw` cannot be a setoid pullback along any left/right identification, and its duplicated vertex type cannot be equivalent to the ordinary larger metric-box vertex type. This is a negative model-compatibility result, not a repair of the gluing. `FK/OrdinaryNestedGluing.lean` constructs the distinct positive alternative: actual surjective vertex gluing with pullback fibre-wiring preserves component counts, normalized FK PMFs and ordinary radial cylinder probabilities. It does not glue the old no-cross law or supply its `hgood`/arm estimates. `FK/MetricRegionGood.lean` makes the remaining continuation problem concrete: added edges avoid the open metric region but can meet the small box at its distance-$r$ shell, so they need not live on its fresh vertex complement; a line example proves the obstruction and a strict shell criterion supplies complementary endpoint freshness. `smallGraphEq` identifies the smaller box with the two-sided ambient, but no generalized free-region continuation or common-upper `hgood` is proved. `FK/RegionConfinement.lean` now generalizes free-region continuation from vertex-freshness to explicit boundary confinement. With an arbitrary region setoid and no boundary block mixing region and outside vertices, the induced interior graph and PMF are exactly the region FK law, and prefix fibre weights factor by an effective right-block factor. `FK/PrefixContinuation.lean` now proves the normalized prefix marginal and the same region FK law conditioned on any added stratum under the confinement/separation hypotheses, with arbitrary-set factorization and the corresponding two-sided specialization. It then generalizes the same methods in `FK/ConfinedStrata.lean` to arbitrary separated exterior strata and proves nested strata give the same conditional region law. `FK/ConfinedStrataObstruction.lean` and `FK/ConditionalLaw.lean` prove a two-vertex exterior-edge example with offending closed-state weight $1/8$ versus proposed $1/16$, so those separation requirements cannot be deleted. `FK/OrdinaryNestedTriple.lean` now closes the corresponding confined common-upper ordered-triple identity and equation-(9) bound via `nestedOrderedTriple_good_annFirst` and `nested_annFirst_abs_sub_le`. It does not by itself assert arbitrary-setoid metric `hgood` or the adaptive arm estimate; metric convention confinement remains open. The further `FK/Adaptive*.lean` chain constructs an arbitrary-history synchronized adaptive ordered coupling, exact stop/resume free-region conditional laws and good intersections, and transported big/original/restricted-small marginals. The nested transport is exact but there is still no ordinary induced-region compatibility or outside-coordinate copying theorem, so the remaining ordinary nested equation and vanishing arm estimate still require new work. `FK/ConfinementNecessary.lean` proves a cross-wired four-vertex obstruction to dropping that confinement (separate exact computation gives induced region-edge probability $1/2$ versus free-region $2/3$), and `FK/MetricInterior.lean` proves boundary-edge exclusion for vertices closer than `N`. Checking specific conventions/confined laws is still required. Added labels are not identified with an ordinary larger metric box and roots remain the whole ball, so DLR/strong uniqueness and the fixed-small-root vanishing step remain open. `FK/RegionSeal.lean` gives the general finite normalized free-interior law on a sealed region with no boundary wiring on that region, while `FK/NestedSplitComparison.lean` constructs the shell-first ordered triple and derives its coupling bound. The latter error is failure of shell separation at a fixed region, not the vanishing arm event in equation (9); adaptive cutset construction and actual metric transport remain unproved. |
| **Proposition 3.1(1)** | **Proved for interior parameters and exact finite dynamics inputs** | `FKEnhancement.graphConnectionEvent_lower_comparison` in `FK/LowerCutsetComparison.lean`: $0\lt q\lt1$, $0\lt r\lt1$, actual FK at parameters `(q,r)`, arbitrary enhanced set, positive clocks, full schedule, exact auxiliary enumeration. The ordinary FK stochastic comparison is against the lower enhanced product. |
| **Proposition 3.1(2)** | **Proved in the corresponding interior direction** | `FKEnhancement.graphConnectionEvent_upper_comparison` in `FK/UpperCutsetComparison.lean`: interior $q\gt1$ and $0\lt r\lt1$. It retains FK as the middle coordinate and the upper enhanced product as the dominant law. |
| **Proposition 3.2(1)** | **Proved for interior $q<1$ and $0\lt p\lt1$** | `FKEnhancement.graphConnectionEvent_upper_path_comparison` in `FK/UpperPathStationarity.lean`: actual FK PMF stochastically below the exact upper open-path enhancement. The ordered outer pair is stationary and the FK middle chain starts at its ordinary lower marginal. The canonical wrapper needs no explicit clock or schedule. |
| **Proposition 3.2(2)** | **Proved for interior $1<q$ and $0\lt p\lt1$** | `OpenPath.LowerPathCoupling.lower_path_comparison_of_one_lt_q` constructs the all-closed ordered joint path/FK dynamics and proves exact lower path-enhanced domination. No joint limit or externally supplied stationary coupling is assumed; the canonical wrapper constructs uniform clocks and schedules. |
| **Proposition 4.2** | **Source-scope uniform star/cycle comparisons and quasi-transitive device assembly proved; AG shift remains** | `FK/Proposition42Interior.lean` and `FK/FKWeakLimitActiveDevices.lean` prove exact active-device comparisons for actual DLR laws and genuine `IsFKLimit`s. `FK/FKQuasiTransitiveDevices.lean` constructs separated global families and uniform bounds. `FK/StarBoundaryCutset.lean` and `FK/CycleBoundaryPaths.lean` supply genuine localized stars and complementary cycle walks with singleton-center wiring and injectivity restrictions kept explicit. `FK/GeometricActiveComparisons.lean` chooses canonical whole-device containment admissibility, proving it eventually and deriving every selected pivot's eventual activation. It completes both the $q<1$ star-lower/cycle-upper and $q>1$ cycle-lower/star-upper geometric DLR sandwiches, with quasi-transitive corollaries constructing the actual separated bounded-distance families. `FK/Proposition42Source.lean` now constructs the finite star cutset and cycle path certificates internally, and gives `proposition_4_2_lt`/`_gt` for arbitrary boundary partitions of the source's literal boundary sets together with DLR laws of measurable source conventions, plus exhaustion-free forms `proposition_4_2_lt_forall`/`_gt_forall`. `HasSourceBoundaryClass` records that full-star centers are singletons, exactly the restriction of the labelled all-vertex model to $\Pi(\partial\Lambda)$; it is not assumed for arbitrary public `IsFKLimit`s. `lt/gtLowerParameters_apply` verifies the exact source formulae $\hat\varepsilon=|p'-p|(1-\max(p,p'))^{\Delta-1}$ and $\tilde\varepsilon=|p'-p|\min(p,p')^{L-1}$. `proposition_4_2_lt_of_quasiTransitive`/`_gt` construct separated star/cycle devices with bounded-distance families for the graph class of Theorem 1.4. The source-label swap in the later Theorem 1.4 discussion is documented as an erratum. The Aizenman–Grimmett strict critical shift and Theorem 1.4/1.10/1.11 assembly remain unproved. |

## What is already unconditional

These are substantive lemmas, not definitions of an assumed model:

- **Finite FK:** actual normalized FK PMFs/measure and weights, free/wired
  component calculations, exact off-edge conditionals, comparison with
  independent Bernoulli bounds, and $q=1$ specialization.
- **Glauber dynamics:** singleton conditional-refresh invariance, FK modified
  block invariance over $0\lt p\le1$, duplicate-free total refresh identities,
  positive-power reachability, variation contraction and arbitrary-initial-law
  convergence in the interior. A stationary-support variant permits zero mass
  away from the stationary support.
- **Closed-cutset comparison:** exact block-level product stationarity,
  identifications of certificate probabilities, order-preserving triple updates,
  and both final actual-model comparisons listed above. It does not need an
  enhanced limiting law or an externally supplied ordered joint process.
- **Enhancement witnesses:** explicit closed cutsets at nonloops after wiring,
  finite routes for nonforest graphs, rate identities and positivity in the
  appropriate q-direction. These witness the possibility of strict improvement
  but are not by themselves the comparison inequality.
- **Infinite volume:** actual finite-box FK kernels, arbitrary wiring
  partitions, measurability and DLR equations, coherent-convention uniqueness
  under at most one infinite exterior cluster, weak-limit/DLR class wrappers,
  and actual all-open/all-closed endpoint laws with endpoint enhanced
  comparisons.
- **Tail and mixtures:** ordered triple gluing, finite-exterior/tail sigma
  relations, exterior conditional DLR preservation, tail-zero-one for extremal
  DLR laws, and equality from a kernel mixture of a known common extremal law.
- **Geometric conventions:** actual exterior merge/finite-separation data and
  DLR/Gibbs transport under a global at-most-one-cluster hypothesis, with finite
  singleton positivity deriving exterior uniqueness from global uniqueness.
  Endpoint classes and the corresponding weak-limit implications are exact.
- **Exterior identification:** DLR conditioning is exactly the global FK
  conditional law on every event supported in a finite box, with arbitrary setoid
  wiring; exterior-to-unconditional $L^1$ convergence follows under extremality.
- **Downward conditioning:** common representatives on the tail infimum,
  decreasing orthogonal-projection convergence, exterior-to-tail $L^1$
  convergence for $L^2$ observables, and a stronger equality theorem for
  extremal DLR laws from eventual agreement of exterior conditional laws.
- **Exploration:** canonical outer regions are minimal closed regions;
  frontier edges are closed; separated events are exhausted by disjoint region
  strata; exterior-fiber conditioning is the correct `PMF.filter`; separated
  interior weights factor by a *fixed* exterior component count; hence the
  conditional interior law is the actual free-interior FK law. Graphs with
  loops, parallel labels, and setoid wiring are handled.
- **Closed-cutset and open-path comparisons:** stationary ordered pairs in both
  parameter directions, exact finite-time FK-middle marginals, full block
  invariance and limiting comparisons. `FK.CanonicalDynamics` enables all four
  propositions without supplied clock/schedule data.
- **Finite Theorem 1.2:** actual normalized FK measures in both directions, with
  strict enhancement at a selected edge of each nonempty enhancing family.
- **Finite Markov factorization:** actual free FK products on disjoint graphs,
  and the filtered FK law on all-closed exterior strata, including independent
  finite products for an arbitrary finite family of summands.
- **Planar matroid duality:** general finite labelled forests, independence,
  basis/rank and component identities, plus Euler and actual FK duality from a
  `GraphicDualCertificate`. This is substantive finite geometry, not a supplied
  general plane embedding or infinite-cluster theorem.
- **Planar special cases:** exact finite PMF duality for labelled forests with
  one-face loop duals and certified labelled cycles with two-face parallel
  duals; the latter includes a genuine two-vertex/two-edge example.
- **Critical-window components:** essential-edge versus double-ray geometry,
  bounded-distance device packing, enhancement continuity and uniform compact
  positivity, exact FK-parameter conversion and inverse formulas, monotone
  analytic profiles, the actual increasing percolation event, and the first-loss
  pivot-peeling, bounded-local probability transport and finite Margulis–Russo
  formulas in `FK.AGPeeling`, `FK.AGPivotTransport`, and `FK.MargulisRussoFinite`:
  $\delta^{|R|}$ likelihood ratios, fibre bounds $2^{|R|}$, and exact
  pivotal derivatives including endpoints. `FK.AGDifferential` also proves
  joint bond/activation derivatives and $(\delta/2)\,\partial_p\tau\le\partial_s\tau$
  from actual expected pivot counts for the one-edge OR gadget, plus its
  finite-arm specialization. `FK.AGInfiniteLimit` proves the exact normalized
  infinite OR-product marginal and its limiting percolation probability;
  exhaustion and derivative/limit interchange are still missing. `FK.AGStrictShiftExample`
  gives one concrete strict shift only for an explicitly inhomogeneous,
  non-locally-finite path/star product, not a general AG or locally finite shift.
  `FK.AGDeviceEssentiality` additionally proves genuine double-ray essentiality
  for shared activations and quasi-transitive template/star/cycle packings; the
  general strict reference shift is still missing.
- **Finite normalized FKG bridge:** `FK.WiredFKG` identifies the $\mathbb F_2$
  corank with actual labelled-multigraph component counts, including arbitrary
  boundary wiring through an explicit augmented free skeleton. At $q\ge1$ and
  interior $p$ it proves positive association, $p$-monotonicity and
  $\mathbb E_{\mathrm{FK}}[f]\le\mathbb E_{\mathrm{Bernoulli}(p)}[f]$ for
  increasing nonnegative observables on the actual normalized FK PMF.
  Reversed lattice conditions at $q<1$ and the parallel-edge strict obstruction
  are not upgraded to negative association, and `FK.InfiniteVolumeFKG` now provides the arbitrary-FK-weak-limit positive association for all measurable increasing events at $q\ge1$, including both endpoint rates, via cylinder continuity and compact-neighborhood/inner-regularity. It does not existentially construct FK limits or infer DLR conventions, Burton–Keane one-cluster properties or uniqueness as result inequalities.
- **Positive Bernoulli critical probability:** `FK/PcPos.lean` enumerates self-avoiding walks to give $\Pr(\mathrm{Arm}_n)\le(pd)^n$, yielding $1/d\le p_c$ on connected locally finite countable bounded-degree graphs and positive subcritical comparison-rate parameters. No FK domination or uniqueness is inferred.
- **Exact two-class tree phase transition:** `FK.AGTree.TwoRateCritical` proves
  nonpercolation for $2b+s+4bs\lt1$, positive open-cluster percolation above $1$,
  and nonpercolation at equality when $b\gt0$. The critical base curve
  $(1-s)/(2+4s)$ gives a strict activated-versus-base comparison for every
  positive activation. The $(0,1)$ corner is not decided by that original theorem;
  `FK.AGTree.TwoRateCorner` now gives it probability one and completes the exact
  positive-percolation iff over the entire parameter square. This
  is a theorem for the actual two-class independent bond model on the reduced-
  word tree, not a general AG reference, FK critical-window or Gibbs result.
- **Exact triangle-cactus homogeneous criticality and penalty window:**
  `FK.CactusShift` and `FK.CactusGeometry` prove original-bond percolation
  transport, exact criticality below/at/above the homogeneous `pc0`, and a
  positive right window on which decrementing every direct bond by a fixed
  positive amount still gives nonpercolation. Direct triangles are actual
  separated three-cycle devices on double rays, and every original bond is at
  line-graph distance at most one from the direct family. This is an
  unconditional theorem for the explicit Husimi triangle cactus over the
  five-regular junction tree, not an arbitrary-quasi-transitive
  essential-enhancement or general AG result.

## Ordinary nested finite-cylinder and arm bounds

`FK/NestedAdaptiveGood.lean`, `FK/NestedMetricWindow.lean`, and
`FK/SourceNestedWindow.lean` complete the ordinary induced finite exploration,
including outside-coordinate copying. No outside-edge endpoint enters the
core, so the large free component count factors into the actual small free
count and a residual graph. The exact first marginal is consequently the
ordinary small free FK law. Resuming hidden upper bits preserves the maximal
frontier, and supported stopped interiors yield a common nested good
identity. The copied second coordinate reaches upper upper outside labels,
with only its exact small FK marginal asserted, not an independent outside law.

These prove real finite equation-(9)-type estimates at `0 < q` and interior
`0 < p < 1`, for ordinary compatible nests, centered metric boxes and the
canonical `VertexExhaustion.nest`, with actual source boundary singleton
conditions. **The remaining geometric/measure bridge is now complete:** the
follow-up modules `SourceGlobalWindow`, `ArbitrarySourceNestedWindow`,
`SourceNestedBounds` and `SourceNestedEquationNine` establish the literal
`NestedEquationNine` for every abstract nested box, using $\max(p,p')$ and
actual `boundaryConnection`, along with nonpercolation-arm vanishing and
classical source-family existence/uniqueness. For arbitrary nested walks,
non-core endpoints yield either a true boundary or a trivial isolated path,
depending on global incidence.

This is not an enhanced adaptive profile theorem and not AG. The enhanced
strict shift needed by Theorem 1.10 and the actual profile coupling/phase input
remain outstanding, as are general Theorem 5.1 and the arbitrary continuous
planar window.

The follow-up `IsolatedBoundaryTransport` and `ArbitraryNestedEquationNine`
supply an independent intersection-box proof and extend the literal nested
estimate to every $0\le p\le1$, still at the ordinary rate $\max(p,p')$.
`FK.SourceUniqueness.nestedEquationNine_upperBernoulli` has arbitrary abstract
`NestedBox` hypotheses, actual `edgeRoots`, and no vertex-region inclusion or
interior-rate premise. Arbitrary-boundary isolated-vertex deletion identifies
the intersection cylinder; an intersection boundary is an original boundary,
and the two endpoint rates are handled directly. No enhanced profile or strict
critical enhancement is implied.

## Classical subcritical source uniqueness in all bounded parameter ranges

The all-$q$ assembly
`FK.ClassicalSubcritical.sourceFKMeasures_singleton_and_nonpercolating`
proves a singleton `SourceFKMeasures` family and almost-sure nonpercolation
whenever $0<q$, $0<p<1$, and $\max(p,p')<p_c(G,o)$. It needs a countable
nonempty locally finite connected simple graph and a root. This is a genuine
interior-parameter source-family form of Theorem 1.9: the $q<1$ comparison is
at $p'$, the $q>1$ comparison is at $p$, and $q=1$ is the proved Bernoulli
classification. Edge-free graphs are handled separately, so no seed edge is
needed in the final statement. No AG or enhanced phase is used, and arbitrary
non-source boundary conventions and enhanced critical windows remain outside
its scope. See [the classical subcritical guide](CLASSICAL-SUBCRITICAL.md).

The stronger `sourceFKMeasures_singleton_of_nonpercolating_upper` replaces the
strict critical inequality with actual nonpercolation of the literal ordinary
upper product, and removes the graph/root inputs used only to establish that
nonpercolation. `sourceFKMeasures_singleton_of_zero_percolationProb_upper`
instead assumes zero one-root ordinary percolation probability at this rate.
It therefore includes $\max(p,p')=p_c(G,o)$ with $\theta_o(p_c)=0$, exactly
the classical critical exception, still without an enhanced shift.

The follow-up `ClassicalSubcriticalAllParameters` completes the endpoints and
all bounded rates. `sourceFKMeasures_singleton_and_nonpercolating_of_lt_criticalProb`
proves the strict theorem for every $q>0$ and $0\le p<1$, now also at $p=0$.
`sourceFKMeasures_singleton_of_zero_percolationProb_upper_all` covers the
zero one-root-probability form at every $0\le p\le1$, while
`sourceFKMeasures_existsUnique_of_nonpercolating_upper_all` supplies existence
and uniqueness for all bounded rates from actual upper nonpercolation via the
endpoint-inclusive nested estimate. `sourceFKMeasures_one` exactly identifies
the unit-rate family with `openLaw`; its nonpercolation is used only when the
supplied upper-law hypothesis genuinely holds. Thus the classical source-scope
Theorem 1.9 is completed at $p=0$, in the interior, and under the critical
zero-$\theta$ exception—without assuming critical percolation vanishes or
misstating the all-open endpoint.

The principal branch components are as follows.
`FK.ClassicalSubcriticalGt.sourceFKMeasures_singleton_of_one_lt_q_subcritical`
now proves a genuine singleton `SourceFKMeasures` family and almost-sure
nonpercolation for $1<q$ and $0<p<p_c(G,o)$. It takes a connected locally
finite countable simple graph, a root, a countable edge set and a seed edge.
The seed selects an exhaustion tail with nonempty boxes, and connectedness
supplies the one-root ordinary Bernoulli subcriticality theorem.

For $q>1$, `upperRateNN_eq_of_one_lt_q` proves $\max(p,p')=p$. Empty enhanced
star/cycle families in Proposition 4.2(2) produce the ordinary global
Bernoulli$(p)$ upper dominant of every source weak limit and every source
geometric DLR law. The accepted arbitrary nested equation (9) uses this same
ordinary product, so its boundary error vanishes; compactness and the proved
source Choquet assembly supply uniqueness. No AG or enhanced shift is used.
This completes this branch of Theorem 1.9 at the stated source scope, not the
all-$q$ or enhanced critical-window assertion. See
[the classical subcritical guide](CLASSICAL-SUBCRITICAL.md).

## Continuous arc reparametrization and exact local faces

`ContinuousSegmentWindow.lean` proves that a continuous Jordan arc from $a$ to
$b$, contained in the nondegenerate straight segment between them, has exactly
that segment as its range. The arbitrary-param one-edge embedding has the
expected carrier, actual-face equivalence and one-edge `InteriorEdgeCoverage`.
`ContinuousReparametrization.lean` transports every finite arc embedding along
new Jordan parametrizations with identical endpoints **and ranges**, preserving
noncrossing, carrier and actual connected-component faces. Its affine-basis
triangle instance admits arbitrary continuous parametrizations of the straight
sides and has an exact six-dart spherical-rotation/actual-face equivalence.

These are exact local continuous geometry results, not arbitrary curved-range
realization, angular-order extraction, finite/global connected-graph windows,
dual-box construction or cofinality. They therefore do not close Theorem 1.11;
the new `InteriorEdgeCoverage` is explicitly only for `SimpleGraph.edge a b`.
See [the reparametrization guide](CONTINUOUS-REPARAMETRIZATION.md).

The follow-up `PolygonalWindow.lean` constructs the actual unit-square
four-cycle: exact four-side frontier/carrier, bounded path-connected inside,
unbounded path-connected outside, actual `Bool` faces, an eight-dart spherical
rotation and an exact face equivalence. Arbitrary Jordan reparametrizations of
the same four segments preserve all of this, with an explicit quadratic bottom
arc proving the presentation need not be affine. The literal coverage theorem
is still only for the square's own four-edge graph. This is a new scoped
polygonal example, not a general simple-polygon Jordan induction or a global
cofinal/dual construction. See [the polygonal-window guide](POLYGONAL-WINDOW.md).

## Exact obstruction to replacement-by-compactness

`FK.CommonFrontierReplacement` proves that a common canonical-DLR finite-base
frontier minorant for two candidates exists exactly when they are already
equal. Its unit-total series proof turns pointwise frontier minorisation into
equality without assuming global stochastic order. A companion biconditional
shows that a common nonpercolating source-DLR upper law exists exactly when
the candidates are equal. This remains true in the exact presence of an
arbitrary non-DLR nonpercolating common upper law; no unit totals or DLR
replacement are inferred from it. The result delimits compactness/barycentre
replacement, not Theorem 5.1 itself. See
[the replacement-criteria guide](COMMON-FRONTIER-REPLACEMENT.md).

More decisively, `FK.AdaptiveMarginalObstruction` gives both candidates as the
same fair one-coordinate law under the usual $(1/4,1/4,1/2)$ ordered coupling.
The actual fixed-region outside-sigma conditional identifications and both
accepted joint-stage/integral identities hold, yet the common conditional value
integral is $3/8$ against the original fair mass $1/2$, with defect $1/8$.
Correlation of the upper-selected stage with the original lower coordinate is
the exact obstruction. This rules out product-coupling fixed-stage averaging;
it does not refute DLR uniqueness or a genuinely cofinal martingale route. See
[the fixed-stage obstruction guide](ADAPTIVE-MARGINAL-OBSTRUCTION.md).

`FK.StoppedConditionalObstruction` replaces the original marginal’s selected
region by the genuine joint stopped-history sigma algebra and computes its
conditional expectation through exact set-integral identities. On the
upper-open fibre with masses
$1/4$ and $1/2$, this conditional expectation is $2/3$, including pointwise at
`(false,true)`, and its tower integral is correctly $1/2$. Order forces this
ratio for every coupling with the stated marginals. The original $1/2$ stage
still integrates to $3/8$, so it is **not** the stopped joint conditional. In
general, sharing one actual stopped joint conditional expectation for two
observables proves equality of their integrals by the tower property. That
conditional-marginal identification is now the precise missing input; it is
not constructed here, and no cofinal/general-DLR conclusion follows. See
[the stopped-conditional guide](STOPPED-CONDITIONAL-OBSTRUCTION.md).

## Burton–Keane positive encounters and analytic/tree components

The new BK component library proves a genuine deterministic three-cluster patch
with open simple arms at one centre at every scale, on actual connected locally
finite graphs. An all-scales encounter event is measurable and has positive
mass under an explicit finite-pattern insertion-tolerance predicate; interior
Bernoulli products satisfy that predicate. The old broken double-patch glue was
repaired by proving internal-opening idempotence and the exact finite
`updateFinset` identity, with every dependency freshly rebuilt.

`FolnerFirstMoment` proves `F.card * c ≤ b`, the ratio bound and the zero
consequence of sublinear marked-centre bounds. `HomogeneousEvents` explicitly
requires actual measure-preserving shifts pulling events back to the root.
Finite-tree degree sums bound branchpoints by leaves/boundary, with an adapter
to marked-count bounds **once an encounter tree with the needed geometry is
supplied**.

This is not yet a Burton–Keane or Theorem 1.11 proof. The follow-up
[automorphism/forest guide](BURTON-KEANE-INVARIANCE.md) proves actual $q=1$
source-law invariance, centre-local patched marked events, a disconnected
multi-centre forest bound supplied its forest, and a separate finite-patch
exactly-two argument. Its three-cluster conclusion retains the configurationwise
marked-count bound and root-transitive shift; its exactly-two zero-mass theorem
retains an explicit ergodic automorphism. Actual Følner/multi-centre forest
construction, ergodic shifts, $q\ne1$ source invariance and full cluster-count
constancy remain open. Global planar separation, AG, Eq9 and general Theorem
5.1 are independent unfinished inputs.

## Actual FK-DLR finite-pattern insertion tolerance

`FK/DLRInsertionToleranceCore.lean` and `FK/DLRInsertionToleranceRegions.lean`
fill the missing **actual FK finite-energy** ingredient. For every genuine
finite-box DLR law at $q>0$ and $0<p<1$, any positive off-patch event retains
positive mass with any Boolean pattern imposed on that finite patch. The
proof uses strict positivity of finite FK fibres and the actual DLR
comp-product formula, not independence or a bespoke insertion axiom.

Finite patches fit in finite induced regions, so this applies to exhaustion
DLR/Gibbs classes, canonical-region DLR, and **every**
`SourceDLRMeasures Φ`; the class's geometric validity predicate is not required
for the energy inequality. Interior Bernoulli products now specialize too, but
there is no endpoint-$p$ claim.

The direct corollaries turn positive probability of three actual infinite
clusters into positive probability of an all-scales encounter. They do not
provide encounter-tree pruning, invariant event masses, or count constancy.
Exactly two is not addressed. Arbitrary weak limits without DLR compatibility
are excluded by the theorem type; there is still no global Burton–Keane,
Theorem 5.1 or Theorem 1.11 claim.

## Finite three-arm trees with sphere boundaries

`FK/EncounterTreeConstruction.lean` now constructs the missing local finite
encounter tree from actual positive-scale three-way arms. First-exit prefixes
keep the support within the closed metric ball, end on the exact metric sphere,
and remain simple/open; only traversed edges (not ambient chords) are used.
Connectedness and exact vertex/edge cardinalities prove the union is a tree.
The centre has degree at least three, all leaves have radius exactly `n`, and
retained edges are open inside the explicit finite edge window.

The public finite-tree branch inequality now applies: branch points are bounded
by the fixed ambient metric sphere. This closes a **one-centre, fixed-scale**
geometric gap and gives its all-scales specialization. It does not prove a
multi-centre marked-count event, law/event invariance, Følner bound, cluster
constancy or exact-two exclusion. Also no arbitrary-dominant nor planar
uniqueness conclusion follows automatically.

## Comparable nonpercolating DLR laws

`FK/ComparableNonpercolating.lean` proves equality of any two stochastically
comparable, almost-surely nonpercolating DLR laws for one geometric all-region
source convention. Finite-base random regions decompose into normalized closed
frontier strata and a free interior law; taking the base itself makes the
latter trivial. Closed frontiers are decreasing, so domination and the total
mass one identity force all frontier masses to agree, which then determines
every cylinder. Both laws also have canonical exterior-component DLR forms in
the nonpercolating regime.

If the common nonpercolating dominant **itself is a member** of the source DLR
class, domination of every class member descends nonpercolation and yields
`SourceDLRMeasures Φ = {ρ}`. This does not settle general Theorem 5.1: the
source's arbitrary common dominant need not be a DLR member, and two class
members need not be mutually ordered. The independent source result avoids
invalid ordered-fibre and correlated-filtration arguments but does not remove
these substantive remaining requirements.

## Arbitrary upper law with unit stratum totals

`FK/ArbitraryFrontierTotal.lean` extends the comparable-law mechanism to an
arbitrary non-DLR upper law with an explicit `HasUnitStratumTotals` condition.
The unit totals replace the DLR sum normalization, so ordered decreasing
frontier summands with equal total force every canonical DLR frontier mass to
match the upper law. Every finite-base and geometric source variant yields
actual cylinder equality, with downward nonpercolation proved through the
accepted ordered-coupling theorem on connected graphs.

This is not arbitrary-dominant Theorem 5.1: unit totals are a substantive new
hypothesis. A one-edge Dirac-open diagnostic has total equal to the free FK
open rate, not one, so nonpercolation alone does not imply it; that diagnostic
is not a counterexample to the finite uniqueness theorem. No dominant
replacement, general combinatorial coupling argument or global-strong-uniqueness
claim is being relabelled as a result.

## Dominated DLR compactness and conditional-stage replacement

`FK/DominatedSourceCompactness.lean` proves nonpercolation-preserving weak
closure of genuine geometric source-DLR laws under one common upper dominant,
including two generalized eventual-box forms and arbitrary measurable
probability-kernel barycenters. The nonpercolating limit makes exterior
uniqueness vacuous, enabling local DLR identification without alleging global
percolation/cluster constancy.

It also proves a genuine conditional-stage DLR replacement: coherent dominated
finite-volume stages have a nonpercolating source-DLR subsequential limit. An
explicit **two-sided sandwich**, with every stage above both given source laws
and below a nonpercolating upper law, produces a common DLR dominant and hence
true equality of all three by the comparable-law theorem.

The exact arbitrary-`P` input does not supply the conditional upper bounds or
two-sided lower bounds. No `P`-DLR, stratum sum, coherent sampling of `P`, or
closed-boundary/random-filtration assertion is thereby obtained. These are
useful compactness and mixture theorems, not full Theorem 5.1.

## Finite arm-correction obstruction

`FK/ArmCorrectionObstruction.lean` rules out the proposed elementary repair of
Theorem 5.1 in which conditioning on no open arm from the cylinder endpoints to
the boundary would erase boundary dependence. On five edges at $q=2$,
$p=4/5$, the actual filtered finite FK masses are $17/59$ for the free law and
$21/71$ after wiring only boundary vertices $3$ and $4$. Different root-cluster
strata carry different exterior normalizations.

This finite example is **not** a refutation of general Theorem 5.1 or of free
conditioning at a genuinely closed frontier. Its purpose is to prevent another
invalid arm-correction argument. `FK/NormalizedFilter.lean` supplies the exact
general normalized-weight mass-ratio lemma used to connect computable integer
weights to `PMF.filter.toMeasure.real`.

## Deterministic nonpercolating dominant

`FK/DeterministicDominator.lean` proves uniqueness of an all-region geometric
source DLR class when the stochastic dominant is a Dirac mass at a fixed
nonpercolating configuration. Nonpercolation supplies a genuine adaptive
closed-frontier vertex exhaustion, and every source convention is free along
those closed frontiers. This handles infinitely many open primal edges; unlike
the `ClosedBoundaryObstruction` example, it does not require a prescribed box
exhaustion to have closed frontiers.

The singleton wrappers explicitly assume a member of the source DLR class.
They do not construct existence, include arbitrary weak limits, or solve the
general random-dominant Theorem 5.1. This is a verified deterministic dominant
case, not a missing general coupling or adaptive random-filtration argument.

## Source upper-window assembly for Theorem 1.10

`FK/SourceWindow.lean` supplies the previously separate nonpercolating dominant
for the arbitrary-exhaustion `SourceUniqueness` theorem. Proposition 4.2 now
**is applied to every source weak limit**, with tail reindexing discharging the
all-stage nonempty-box premise and exact parameter equalities identifying its
upper product with the AG window. The `p=0` source-family conclusion and
nonpercolation are proved directly; the radius is reduced to exclude `p=1`.
One positive radius therefore works uniformly over all `p≤1`.

This does not complete Theorem 1.10. The two full-window declarations still
take the genuine cycle/star `DeactivationShift` and, for every interior `p`,
the literal `NestedEquationNine` for the upper law. No additional external
dominant, Theorem 5.1 or Prop 1.8(2) hypothesis is hidden in those statements;
general AG and ordinary nested equation (9) remain the main open inputs.

## Enhanced profiles and dual source windows

`FK/DualEnhancedProfiles.lean` and `FK/SourceLowerWindow.lean` prove the exact
primal-lower/dual-upper enhanced-profile identity at $p^*=1-p'$, with star/cycle
and exponent exchange. Prop 4.2 now supplies the corresponding lower
comparison for **every** arbitrary-exhaustion source weak limit and geometric
all-region source DLR law; no final DLR bridge is assumed by this comparison.
Actual complemented products map to the exchanged upper product.
`FK/PlanarSourceAssembly.lean` then derives exact exactly-one-cluster source
windows from primal activation, dual deactivation and named planar separation;
`FK/DualSourceSingleton.lean` derives dual singleton/nonpercolation windows
from matched dual devices, dual AG and literal Eq9.

This is a conditional parameter/measure assembly, not Theorem 1.11. Supplied
compatible devices are not constructed from the continuous embedding. AG,
Eq9, `hfreeDual`, dual-box/source class membership and primal all-box
compatibility remain explicit. The primal/dual radii are separate: the
comparison $1-p_c(G^*)\ge p_c(G)$ required for one common threshold is not
proved. No endpoint or $q=1$ supercritical claim is added.

## Dual-enhancement density

`FK/DualEnhancementDensity.lean` proves that bounded-distance enhancement
density transports to the image edge set on a simple dual graph. The necessary
local corner links are equivalent to a global Lipschitz estimate for the
line-graph edge map; primal quasi-transitivity supplies the degree bound, so
**dual quasi-transitivity is not needed for this step**. A true edge pairing
and dual line-graph corner data are required, not supplied by abstract
planarity.

This does not construct the finite planar comparison devices or establish
their essentialness, dual critical bounds, the AG shift or nested equation (9).
General multigraph duals and rotation data from arbitrary continuous embeddings
are also outside its scope. It therefore repairs a density inference in the
Theorem 1.11 proof without claiming the unresolved dual probabilistic steps.

## Straight finite labelled forests: local geometry and face theory

The forest package closes the arbitrary labelled-forest straight-segment case.
A local-link/tube argument proves one-endpoint segment attachments preserve
path-connected complements. Labelled-leaf deletion is faithful, preserves the
bridge condition, and yields one actual complementary face for every straight
finite labelled forest, with disconnected and isolated vertices included.
Rotation systems come from finite incidence enumeration, not geometric angles.
A separate coboundary-rank proof gives one face on a connected forest, hence
`RotationSphere` when a dart exists, and a real combinatorial/continuous
one-face equivalence.

**Straight edges, not arbitrary arcs**, are required. Disconnected forests are
not artificially assigned one `RotationSphere`; a connected zero-edge graph
lacks the dart required by that API. There is still no oriented edge-side
incidence or angular-order equivalence, general cofinal dual-box window,
device, AG or stochastic conclusion. This closes a local geometry problem
rather than Theorem 1.11.

## Affine-basis triangle: actual two-face separation and rotation

`FK/TriangleCircuit.lean`, `FK/TriangleEmbedding.lean`, and
`FK/TriangleRotation.lean` complete the first direct continuous polygonal
Jordan-style instance. For every nondegenerate affine-basis triangle, the three
segments are the actual frontier, no path avoiding them links inside to
outside, the bounded inside is path connected, and the unbounded outside is
path connected by explicit radial projections to a distant sphere. Arc
noncrossing is proved by affine independence. The carrier has exactly two
relatively clopen connected complementary regions, identified with Bool.
The explicit six-dart `RotationSphere` also has precisely two face orbits and a
final equivalence with those actual plane faces.

This is a complete **triangle** result, not the arbitrary-polygon or continuous
finite graph theorem. It does not yet supply `InteriorEdgeCoverage`, general
dual-window incidence, cofinality, dual devices or any stochastic conclusion.
The follow-up forest/polygon problem remains nontrivial; a triangle Bool
orientation equivalence is not the required global winding/sidedness theory.

## Actual continuous arc embeddings and the one-segment window

`FK/ContinuousPlane.lean` introduces finite plane embeddings by injective
continuous Jordan arcs with the source's exact endpoint/noncrossing conditions.
Their compact carriers yield actual open complementary faces and exact
connected/path-component semantics. `FK/PolygonalSegment.lean` proves every
nondegenerate straight segment has a path-connected complement, by an explicit
three-leg detour, without assuming Jordan separation.
`FK/OneSegmentWindow.lean` then constructs the two-vertex/one-edge
`RotationSphere`, identifies its face with the real complementary face, and
proves exact primal `InteriorEdgeCoverage` for every face region.

This is a **one-edge geometric instance**, not arbitrary finite graph rotation
extraction or cofinality. Its bridge has a loop dual and therefore does not fit
the simple-global-dual interface. No `DualRegionWindow`, dual nonpercolation or
stochastic uniqueness conclusion is supplied. General continuous plane/cellular
rotation extraction and cofinal dual boxes remain the real planar gap.

## Cellular sealed cuts and exact dual-window assembly

`FK/CellularSealedCuts.lean` strengthens the finite cellular enclosure mechanism
into a genuinely global, closed-exit-edge tolerant `SealedRegion` criterion.
Given a family of exact spherical rotation windows representing the constructed
metric dual exhaustion, dual nonpercolation now supplies the connected closed
boxes. The resulting potential-class circuits have connected inside/outside and
an open-connected global carrier. Pairwise cofinal strict-interior incidence
for these windows implies the actual original-graph `GlobalAtMostOne`.

This is a **scoped planar completion**, not Theorem 1.11. An arbitrary
continuous plane embedding must still construct the exact finite rotation
windows, their global vertex/edge incidence, the strict-interior lift of every
edge, and pairwise cofinality around any two primal vertices. Those geometric
inputs are not fired by a discrete `GraphicDualCertificate` or metric-dual
box alone. Finite free duality, dual strong uniqueness, enhancement bounds and
the final parameter/phase assembly also remain separate obligations.

## The remaining mathematical obligations

The repository should not be described as finished until at least these are
closed or the intended scope is explicitly narrowed:

1. **Aizenman–Grimmett reference theorem.** Construct the reference zero/one
   percolation conclusion for small decrements and increments of the essential
   enhanced product, including the semifinite/criticality hypotheses actually
   used. The constructed-graph sleeve theorem gives real replacement geometry
   and exact pivot ratios. Connected edge-transitive bases now have disjoint
   uniform whole-template packing, and a single selected sleeve has an exact
   normalized differential/comparison-curve theorem. These have now been joined
   by an indexed finite independent-activation model with exact marginals,
   multi-device differential bounds and packed disjointness, and by a one-sleeve
   infinite-product percolation comparison using only arm limits/continuity.
   multi-device differential bounds and packed disjointness, and by a one-sleeve
   infinite-product percolation comparison using only arm limits/continuity.
   `IndexedSleeveInfinite` supplies the corresponding finite-family arm and
   percolation results on the actual indexed infinite product. The infinite-
   family limit and reference critical shift remain unproved.
2. **Aizenman–Grimmett bridge after Proposition 4.2.** The source-scope
   DLR/weak-limit star/cycle sandwiches, canonical containment/admissibility,
   localized certificates, internal device construction and quasi-transitive
   device packings are now proved in `FK.Proposition42Source`.
   `AGDifferentialShift` proves an exact trade-bound reduction, but its old
   closed-region differentiability premise is unsatisfiable on a clamp collision.
   `AGMassDerivative` proves the genuine finite/cylinder interior derivative and
   pivotal identification, and repairs the mean-value argument on its actual region.
   The whole-region pivot premise is now formally refuted on simple cycles;
   the compact-window repair leaves uniformity over approximation indices open.
   Both ordinary reference baselines are now proved, but the remaining strict
   reference shift and its
   `Proposition42Source` assembly. A pivot-conditional window is not essential
   enhancement.
3. **Complete Lemma 2.1.** Right-disjoint boxes now have exact `hgood`,
   radial maximal-stratum inclusion and internal-cylinder finite-volume arm
   bounds. Match ordinary larger nested metric boxes and arbitrary boundary
   laws to that compatible-cross class, then prove the root-attached property
   needed for a fixed-small-root growing-radius error. The Hasse-path
   counterexample proves nonpercolation alone cannot justify whole-ball arm
   vanishing; actual right-extended `hgood`/`hD` is not by itself strong uniqueness.
4. **Theorem 5.1: common adaptive-region conditional limit.** Source regions
   and exact free-boundary identities, ordered nonpercolation transfer,
   generic Markov-kernel reverse limits, and final cylinder integration are
   proved. Arbitrary transfers of marginal null sections through ordered
   fibres are refuted instead. `FK/CouplingSealCounterexample.lean` also proves
   that an arbitrary ordered coupling need not preserve the original free
   interior on an attained upper stratum; this obstructs the joint adaptive-seal
   shortcut, not the theorem. The remaining mathematical step is the valid
   shared-limit/disagreement argument leading to class uniqueness; no wrapper
   completing it from these ingredients alone has been established.
   Proposition 1.8(2) is now proved at the source-union/all-finite-box level
   by `FK.FreeNestedGeometry.proposition_1_8_2_allBox`. The general
   noncoherent-setoid variant is separately refuted and is not a missing
   obligation of the paper's source statement.
5. **General planar topology.** Metric finite dual boxes, connected primal-open
   boundary circuits and exact labelled/global window transport are available.
   Two-face unicyclic graphs now have an exact outer-cut theorem and concrete
   polygonal geometry. Finite cellular spheres additionally yield an exact
   enclosing primal-open circuit with connected inside/outside and a proper
   complete cut, independently constructed from rotation/Euler data.
   Continuous compatible windows and cofinal selection remain the obstruction. Extend this beyond the deliberately disconnected,
   all-open example by deriving exterior exclusion, selecting a general Jordan
   enclosing circuit with cofinal radius and supplying primal properness for
   the original global configuration. `FK/PlanarDLRDuality.lean` adds conditional
   DLR complement transport and reindexing tools, but leaves the actual
   equation-(12) dual-parameter/graph, matched-boundary and at-most-one-cluster
   instantiation explicit. Continuous embeddings and enhanced dual
   comparisons remain inputs.
6. **Assemble numbered theorems.** After those inputs exist, make and audit
   explicit statements of Theorems 1.4, 1.10 and 1.11 (and the
   graph-qualified Theorem 1.9 as appropriate), with no leftover paper
   obligations hidden inside arguments named `hAG`, `hseq`, `hmaps`, `heuler`,
   and similar.

## How to check this table against the source

Read a displayed theorem statement in the paper, locate the named Lean module,
and expand every binder. If an implication supplies a step required by the
paper, the wrapper is conditional even if it compiles without `sorry`.
Conversely, extra hypotheses for an auxiliary proof algorithm (positive clock
law or full enumeration) can be instantiated canonically and need not indicate
an unproved paper hypothesis when the constructed enhanced law and finite FK
measure are unchanged. `FK.CanonicalDynamics` supplies precisely those
instances: uniform positive clock mass, a duplicate-free auxiliary list, and a
complete schedule on each nonempty finite edge type.

The source-specific corrections and representation conventions are in
[ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md). The axiom-check
instructions are in [START-HERE.md](START-HERE.md).

## Independent square-lattice bond-star comparison

`FK.SquareLatticeStar` constructs the independent product of ordinary grid
bonds and incident-star activations. It proves ordinary root nonpercolation at
the explicit $p=1/8$, and positive enhanced root percolation for some
activation rate strictly between zero and one. Coarse even centres are exactly
BBR's independent site model; adjacent activated centres join by two grid
edges through a midpoint, and the Peierls `pcSite_lt_one` theorem supplies
positive probability. This is a genuine fixed-base strict comparison, not a
critical-point shift, activation/deactivation window, source FK law, or general
AG proof. The selected Peierls sources are from Tejasvi Singh Tomar's
CC-BY-4.0 [Zenodo software record](https://doi.org/10.5281/zenodo.23692474);
the archive checksum and local adaptations are recorded in `THIRD_PARTY.md`.
See [the module guide](SQUARE-LATTICE-STAR.md).

## Multi-centre forest-pruning obstruction

`MultiCentreForestObstruction.lean` and `InfiniteTriangleWithRays.lean` give
finite and all-scales counterexamples to supplying the desired encounter
forest from current `ThreeWayArms` alone. All three centres have genuine arm
paths, and at every scale in the infinite example, but forcing degree at least
three at all centres retains the triangle cycle. No locally finite spanning
subgraph meets all the degree requirements and is acyclic. This does not refute
Burton–Keane or stronger exterior-separated trifurcation constructions; it
means a viable multi-centre proof needs extra correlated geometry or a
simpler different count. See [the pruning-obstruction guide](MULTICENTRE-FOREST-OBSTRUCTION.md).

## Audited upstream $\mathbb Z^d$ site-enhancement theorem

The repository now includes the full 37-module upstream BBRAG proof of
`theorem_1_1_unconditional`, `theorem_1_1_full`, and `agStep`. For every
essential finite-range single-rule site enhancement, it proves for every
$s>0$ some $\pi(s)<p_c$ with positive enhanced origin-cluster probability for
$\pi(s)<p<p_c$. These declarations were independently rebuilt and audit to
the same three standard axioms. This is a validated upstream $\mathbb Z^d$
site-model result, not just an archive citation. It does **not** establish the
paper's general quasi-transitive claim or adapt Proposition 4.2's bounded-distance
inhomogeneous Bernoulli products to BBR's translation-invariant activation rule.
A reduced Peierls-only definition set that omitted the AG statement types has
been replaced with the original upstream definitions; that adaptation error is
not retained. See [the upstream theorem and compatibility boundary](UPSTREAM-BBRAG.md).

## Literal BBR/FK product-equality obstruction

`FK.BBRBridge` now proves the relevant negative bridge statement for the
actual BBR enhanced law. Translation covariance of `enhanced` and
translation invariance of its independent base/activation joint law give
stationarity of the entire enhanced law, not only of crossing probabilities.
All its one-point probabilities therefore coincide. FK's explicit selected
rate $7/12$ and unselected rate $2/3$ make even one-point agreement with an
inhomogeneous product impossible for every BBR rule and parameters. This is
a hard obstruction to literal representation, not to one-sided comparison,
periodization/stationary mixtures, inhomogeneous enhancement, or an FK phase
window itself. See [the bridge-obstruction guide](BBR-BRIDGE-OBSTRUCTION.md).


## Scalar obstruction to homogeneous upper comparators

`FK.SquareLatticePhase` proves the literal upper product is sandwiched between
the homogeneous products at $p'-\varepsilon$ and $p'$ in the branch $p\le p'$.
Below $p'$, the upper product has zero percolation probability. Above
$p'-\varepsilon$, it has mass-one percolation, so zero upper percolation forces
$p'-\varepsilon\le p_c$. If an edge remains unthinned, its singleton cylinder
forces every constant-rate majorant to have rate at least $p'$, hence full
percolation whenever $p'>p_c$. This rules out constant-rate majorants for the
desired enhanced phase range, not BBR or any other genuine inhomogeneous
deactivation theorem. The remaining `AGShift.DeactivationShift` on the source
cycle set is unchanged.

An exact $p=3/5,q=1/2,m=3$ example on two distinct grid edges computes rates
$3/4$ and $897/1250$, and actual independent-product joint open mass
$2691/5000$. All 13 declarations were independently rebuilt and axiom-clean.
See [the scalar-phase guide](SQUARE-LATTICE-PHASE-OBSTRUCTION.md).

## Conditional independence is not the stopped-kernel repair

`FK.StoppedSelection` constructs an explicit triple with conditional
independence given the dominant, fair original candidate marginals and both
order relations. Its genuine joint stopped conditionals nevertheless equal
$2/3$ at the open history and have tower mass $1/2$, rather than the intended
free value $1/2$; the original-stage defect remains exactly $1/8$. Attained
fibres are normalized, all null fibres use the zero convention, and the
countable disintegration and joint-$L^1$-convergence conditions are proved.
The precise fibre selection likelihood ratio is $2\ell(1)=\ell(0)$, with
normalized weights $(3/4,3/2)$, yielding an actual fair PMF and fair joint
weights. This is a local likelihood correction, not a global history-mixture
or DLR theorem; another explicit condition remains for global recovery. All
68 declarations were rebuilt and audit to the standard three axioms. See
[the stopped-selection guide](STOPPED-SELECTION.md).

## Joint stopped filtration and cofinal marginal equality

`FK.JointStoppedKernel` now supplies the analytic joint stopping layer that
those obstructions require. It retains the full dominant coordinate, computes
later regions from it, and masks both candidates inside the region, yielding a
genuinely antitone stopped filtration. `condExpKernel` provides normalized
Markov fibres and exact `comp_trim` disintegration, proving the kernel masses
are the actual joint conditional probabilities. Reverse convergence to the
infimum history follows, and measurable increasing cofinal regions give
cylinder equality once the support is enclosed. The final theorem concludes
that the two exact candidate marginals agree on every finite-support cylinder
when the genuine joint stopped conditionals agree there. This requires no
product/order/tail assumption. It is not general Theorem 5.1 because that
agreement is still an explicit model-specific input, not derived from DLR
closures or unconditional frontier geometry. See
[the joint-kernel guide](JOINT-STOPPED-KERNEL.md).

## Checked finite input computations for the remaining work

`FK.BBRCrossingNoGo` gives a genuine `ModProp` device with exact polynomial
$p+s-ps$ and slope formula $g(1-s)-(1-p)+gT$. An interior $3/4,1/2,1/8$
instance increases from $7/8$ to $59/64$ despite satisfying all structural
conditions. This refutes deleting BBR's quantitative small-slope hypothesis,
not deactivation itself. See [the polynomial guide](CROSSING-POLYNOMIAL-NOGO.md).

`FK.BurtonKeane.Folner.SquareGrid` proves exact centred square area,
four-side boundary at most $8n+4$ and vanishing affine/actual-boundary ratios.
`FolnerSquareGridThreeClusters` supplies corresponding three-cluster wrappers,
while still retaining root-transitivity, all-automorphism invariance, insertion
tolerance and the actual multi-centre marked-count bound. No forest or
Bernoulli ergodicity is constructed. See [the square-window guide](FOLNER-SQUARE-GRID.md).

**The raw patched-encounter marked-count argument is itself obstructed on Z²,**
not merely unfinished. `FK.BurtonKeane.SquareEncounterObstruction` constructs
genuine all-scale three-way rays at every grid vertex in all-open, hence empty-
patch encounters. The all-open marked count is exactly $(2n+1)^2$,
contradicting every uniform zero-density sequence, every affine bound, the
standard $8n+4$ bound and the actual boundary-card bound. All-open has one
infinite cluster, so this is not contradictory to Burton–Keane. It means the
public three-cluster wrapper **cannot be instantiated on gridGraph with this
marker**, even though its conditional statement remains valid. A replacement
must impose exterior-separated geometry or prove a different support/mean-
parameter argument. See [the exact density obstruction](SQUARE-ENCOUNTER-OBSTRUCTION.md).

`FK.UpperProfilePeriodization` produces an actual stationary ordered coupling
whose lower marginal is ordinary Bernoulli$(p)$ and whose upper marginal is an
explicit stationary average. Singleton enhancement is strict under nonempty
admissible paths and collapses with an empty path, so no percolation window is
claimed. See [the periodization guide](UPPER-PROFILE-PERIODIZATION.md).

`FK.PlaneTopology.GridCellularRectangles` proves that adjacent-bottom/left
unit bonds with equal incident face pairs cannot admit the required endpoint-
preserving whole-grid dual-pair embedding: their distinct global exterior
cells would have to merge. This applies to the usual finite rectangle and to
its eight-dart square. It blocks that exact embedding, not a differently
sealed or quotiented cell construction. See
[the exterior-cell obstruction guide](CELLULAR-RECTANGLE-OBSTRUCTION.md).

## Exterior-separated trifurcation overcomes the cyclic forest obstruction

`FK.BurtonKeane.ExteriorSeparatedTrifurcation` strengthens the original
`ThreeWayArms` condition by demanding that all three incident edges are ambient
bridges. Passing between distinct endpoints through the centre is then proved
by bridge avoidance. The canonical subgraph of exactly those bridges is
acyclic for every graph, inherits local finiteness, and has degree at least
three simultaneously at every marked centre. At ambient degree at most three
such a centre cannot lie on a cycle, explaining precisely why the earlier
lollipop and all-scales triangle-with-rays cannot meet the stronger premise.
The four-star construction supplies a genuine positive instance. This is a
checked stronger geometry adapter, not a multi-centre FK first-moment or BK
conclusion: non-isolated vertices/leaf boundaries and actual positive-density
bridge encounters/Følner data still remain to be supplied. All 22 audits are
clean. See [the trifurcation guide](EXTERIOR-SEPARATED-TRIFURCATION.md).

## Actual ergodic horizontal square-grid shift

`FK.BernoulliShift` now proves genuine ergodicity for Bernoulli bond
percolation on the actual `gridGraph`, rather than assuming it. A generic
wandering-coordinate result uses finite-cylinder approximation and disjoint-
support independence to prove invariant events have probability zero or one.
The explicit east translation is a graph automorphism, has its edge action
identified exactly with `permConfig`, and satisfies wandering by an explicit
minimum-endpoint-$x$ bound. Consequently
`ergodic_eastTranslation_percolation` holds for every Bernoulli rate, with the
corresponding exact invariant-event zero/one theorem. At interior rates,
`measure_exactlyTwoInfiniteClusters_eq_zero_percolation` gives probability zero
for the exactly-two event using the existing deterministic patch merge and
Bernoulli insertion tolerance. This does not solve the separate three-cluster,
full count constancy or FK-exterior-Følner obligations. See
[the Bernoulli shift guide](BERNOULLI-SHIFT.md).

## Every nonzero square-grid translation is ergodic

`FK.ArbitraryGridTranslation` replaces the minimum-first-coordinate argument
with an arbitrary additive endpoint functional. For any lattice vector on
which the functional is nonzero, a sufficiently long inverse translation
separates every finite bond set from itself. Choosing a nonzero coordinate
proves `ergodic_translation_percolation` for every nonzero $\mathbb Z^2$
translation and every ordinary Bernoulli rate. Every strictly invariant
measurable event for one prescribed shift consequently has probability zero
or one. `measure_exactlyTwoInfiniteClusters_eq_zero_percolation_of_translation`
uses the already-proved finite-patch merge and interior Bernoulli insertion
tolerance, not a new multi-cluster theorem. It does not prove general count
constancy, repair the raw patched-encounter Følner obstruction, or establish
an FK critical/AG conclusion. See
[the translation guide](ARBITRARY-GRID-TRANSLATION.md).

## A globally embedded, exterior-wired five-cell unit-square dual

The spherical unit square's exterior-cell mismatch is now repaired at finite
scope. `FK.GridSquareCellRepair` constructs four distinct exterior cells and
a genuine `LabelledDualPairEmbedding cellPair gridGraph gridDual
gridCrossEquiv`. Its exterior boundary setoid wires precisely those cells,
leaving the interior singleton. Regardless of the dual configuration, its
component count is the same two-case count as the free spherical dual. It
therefore gives **exact normalized FK weight, partition-function and PMF
equalities** at arbitrary $q>0$, $p\le1$, and also transports component counts
for complemented genuine global square restrictions. This is not a free
certificate: `no_free_graphicDualCertificate` gives the Euler obstruction
$5+4=1+1+4$ to discarding the exterior boundary. The theorem is a bounded
square repair, not arbitrary rectangles, cofinality, dual nonpercolation,
enhanced phase transport or Theorem 1.11. See
[the cell repair guide](GRID-SQUARE-CELL-REPAIR.md).

## A genuine finite two-square planar assembly

`FK.DominoAssembly` constructs a seven-arc continuous embedding of the
six-vertex domino graph and rules out crossing by actual segment-coordinate
calculations. Its full plane complement has the two bounded open squares and
one unbounded exterior component, all proved path connected. An explicit
fourteen-dart spherical rotation has three real face-traversal orbits, the
identity $3+6=7+2$, and its common arc separates both combinatorial and
geometric faces. This gives exact finite face incidence, not a general cellular
gluing algorithm, continuous global atlas or cofinal dual construction. See
[the domino guide](DOMINO-ASSEMBLY.md).

## An explicit comb nonisolated encounter forest

`FK.CombEncounter` meets the remaining forest-interface bookkeeping only on a
concrete model: its vertical columns and horizontal-axis path are all bridges
via unique-edge cuts, all its axis centres have degree at least three, and every
leaf belongs to the actual square perimeter. Any configuration-indexed family
of events supported on the horizontal axis therefore has marked count at most
the real square perimeter and at most $8n+4$ in every window. The existing
`HomogeneousEvents` structure gives a zero root mass corollary for such an
axis-supported family. It does not instantiate the intended positive-density
FK/Bernoulli three-cluster event, build a forest on arbitrary configurations,
repair the raw all-open marker, address cyclic multi-centre geometry or prove
Burton–Keane. See [the comb guide](COMB-ENCOUNTER.md).

## Periodized nonpercolation needs componentwise control

The additional `FK.PeriodizedMean` contrast is exact. A common Bernoulli
majorant at rate below $p_c$ does force any finite uniform mixture of
inhomogeneous product laws to be nonpercolating. But a periodic small-mean
average by itself does not: an explicit finite uniform mixture chooses a
modulo-$k$ row, opens only its horizontal edges, and each component percolates
almost surely. The uniform mixture is invariant under every real $\mathbb Z^2$
translation, has mass one percolation and horizontal edge mass $1/\!k$, with
some $k$ making this less than $p_c>0$. This is a correct endpoint-profile
no-go for the mean-rate shortcut, not an interior FK deactivation result or a
counterexample to BBR essential enhancement. See
[the periodized-mean guide](PERIODIZED-MEAN-OBSTRUCTION.md).

## Finite exchangeable stopped fibres

`FK.FiniteClosedRegion` proves source-swap equivariance for genuine stopped
conditional expectations, equality after full-region masking, and normalized
full-fibre equality including null fibres. Its separate general finite-history
decomposition identifies normalized fibre averages with actual conditional
expectations on the comap history. A concrete uniform two-coordinate stochastic
closed-region family constructs all `CofinalJointStoppedAgreement` premises,
with a genuine random stage-zero full/empty choice and a computed $1/2$ common
conditional value at positive mass. The resulting two candidate marginals
coincide, as exchangeability already forces: this is an exact finite mechanism
instance, not a nonexchangeable DLR construction or Theorem 5.1. See
[the finite closed-region guide](FINITE-CLOSED-REGION.md).

## True vertex separation survives every spanning tree

`FK.SeparatingSpanningTree` supplies exact graph machinery for replacing the
incorrect arm-counting idea. If three original neighbours are pairwise unable
to join by a walk avoiding their common centre, then every connected spanning
subgraph must contain three distinct neighbours of that centre. The proof only
takes first darts of simple paths and maps their remaining supports; no bridge
condition on those incident edges is imposed. The corresponding finite marked-
count theorem retains every acyclicity, non-isolation and leaf-boundary
hypothesis explicitly. This eliminates one incorrect combinatorial inference,
not the central probability construction: new outer-separated finite-box
trifurcations and associated open graphs still must be constructed, with their
boundary estimates. The empty patch/all-open event still fails the necessary
three-way exterior-splitting premise. See
[the spanning-tree separation guide](SEPARATING-SPANNING-TREE.md).

## Full infinite-cluster cardinal and its ergodic constancy

`FK.InfiniteClusterErgodicity` proves the previously missing general dynamical
statement, not merely a second two-cluster exclusion. Its `infiniteClusterCount`
is the actual extended-natural cardinality of infinite connected components of
`openGraph`. Under exact graph-automorphism transportation, every finite
threshold is expressed as finite rooted infinite-cluster data, the whole card
is measurable on every countable graph, and one genuine ergodicity hypothesis
gives a single deterministic $\mathbb N\cup\{\infty\}$ value almost everywhere.
Every nonzero grid translation instantiates this for ordinary Bernoulli bonds.
The result retains the fundamental missing FK inputs: it does **not** show that
this value is at most one or guarantee FK non-Bernoulli ergodicity, finite
energy or a correct trifurcation-box construction. See
[the cluster-count guide](INFINITE-CLUSTER-ERGODICITY.md).

## Exact residual joint stopped tail

`FK.RandomStoppedTail` identifies the infimum of every measurable pointwise-
cofinal dominant-based stopped filtration with the infimum of all fixed-
region histories, without assuming monotone regions. The latter has exactly
ambient-measurable sets invariant under arbitrary finite changes to both
candidates with the dominant retained. The limiting martingale therefore has
an explicit joint-tail conditional expectation; both candidate tails and the
entire dominant remain measurable. This fixes analytic identification of the
history, not source-specific conditional agreement, nor recovery of a marginal
extremal tail constant. See [the selective-tail guide](RANDOM-STOPPED-TAIL.md).

## Explicit range-one stationary BBR enhancement

`FK.StationaryBridgeShift` constructs an admissible two-neighbour
site enhancement on $\mathbb Z^d$: range one, essentiality from a genuine
punctured-axis no-bi-infinite-path proof, full translation invariance and
actual independent site-activation mass. At $d\ge2$ and positive $s$, the full
upstream BBR theorem produces a genuinely strict interval below the ordinary
critical point on which ordinary origin percolation is zero while enhanced
origin percolation is positive. Ordinary zero below `pcSite` is also proved,
not just referenced. This is a useful concrete reference model, **not** a
one-sided bridge for the inhomogeneous FK profile or a general FK phase window.
See [the stationary bridge guide](STATIONARY-BRIDGE-SHIFT.md).

## Genuine finite-box trifurcation from finite energy

`FK.BoxTrifurcation` now requires three genuinely infinite open clusters which
stay separated after removing all edges incident to a finite box, while their
representatives are connected before removal. Starting from actual
`ThreeInfiniteClusters`, it makes a connected box patch preserving exactly the
three selected stems and all exterior edges, proving three separated exterior
infinite clusters remain and all stems join through the open box. This is a
finite Boolean patch. Positive three-cluster probability and actual insertion
tolerance therefore imply positive probability of the measurable box event;
automorphism invariance/root shifts give positive probability of every root
**belonging to a box**, not yet any Følner bound for boxes. Exact automorphism
transport and an all-open square-grid exclusion are proved using the actual
finite closed-cut theorem. This closes the failed empty-patch marker, but does
not supply finite-window box multiplicity, the full first-moment bound or
uniqueness of infinite clusters. See [the trifurcation guide](BOX-TRIFURCATION.md).

## Exact primal separation by an open dual diamond cut

For the literal square-lattice dual,
`FK.GridDualCircuitSeparation` computes that any horizontal or vertical bond
crossing the boundary of a shifted primal diamond has precisely one prescribed
dual diamond-cut edge through `crossEdge`. Every orientation and all integer
sign cases are handled. When that entire dual cut is open, `dualConfig` forces
those bonds closed; open clusters rooted in the finite interior are confined
and finite. Cofinal open diamond cuts imply actual primal nonpercolation, while
the exact interiors also satisfy existing open-connected/separator interfaces.
This is checked combinatorial planar separation, not constructing the open
shell from dual nonpercolation, not arbitrary continuous planar geometry, and
not the remaining Theorem 1.11 conclusion. See
[the dual-cut guide](GRID-DUAL-CIRCUIT-SEPARATION.md).

## Stationary actual FK upper profiles, without a middle-range claim

`FK.UpperRowPeriodization` proves general edge-equivalence covariance of the
real `upperWeights`, then builds an infinite-volume uniform residue-row phase
mixture on the actual square grid, invariant under every translation. The
horizontal open-bond rate is exactly $p'-k^{-1}\varepsilon$, strictly below
$p'$ for positive enhancement, with the exact selected/unselected $7/12$,
$2/3$ and averaged $2/3-1/(12k)$ at $p=q=1/2$. Nonpercolation follows only for
$p'<p_c$; full percolation follows only for $p_c<p'-\varepsilon$. The pivotal
middle range is unresolved, and no mean-rate shortcut or essential-enhancement
window is inferred. Phase averaging is a Bernoulli-majorant construction, not
DLR or FK-law stationarity. See [the upper-row guide](UPPER-ROW-PERIODIZATION.md).

## Quantitative block finite energy through actual DLR

`FK.BlockResampling` computes the actual off-block fibre law by FK-weight
normalization simultaneously for every finite block and arbitrary finite
boundary partition. It supplies two-pattern likelihood balance, arbitrary
exterior-event factorization, and a positive `blockFloor` bounding all block
conditional point masses at fixed block and interior $q,p$. For actual
`FiniteBox.IsDLR` laws with measurable exterior-dependent boundary assignment,
an outside-block measurable event gets
$\operatorname{blockFloor}\,\mu(A)\le\mu(A\cap\operatorname{forcedBlock})$;
the forced pattern has positive mass on every positive-mass outside event.
This is genuinely quantitative finite energy without FKG, but the noncomputable
floor is not claimed uniform under exhaustion or optimally parameterized.
No critical phase or generic stopped-history agreement is inferred. See
[the block resampling guide](BLOCK-RESAMPLING.md).

## Arbitrary finite rectangular duality

`FK.GridRectangleCellRepair` proves arbitrary $(m+1)\times(n+1)$ rectangular
cell-grids' actual cellular spheres. Both primal and dual connectivity are
constructed by paths, Euler's relation is arithmetic, and the F2 boundary
calculation is reduced to explicit four-edge cell cycles. Normalized FK duality
under the actual dual parameter follows from the proved graphic certificate.
The repaired dual keeps every incident exterior cell distinct in the real
whole-grid embedding, including at corners, then identifies exactly those
exterior cells by its boundary setoid. Surjective collapse gives configuration,
weight, partition and normalized mass agreement with the spherical dual,
including endpoint normalized masses. This is a broad finite equation-(12)-
type tool; it does **not** yet provide translated/cofinal windows, prescribed
exterior-configuration equation (12), weak-limit phase transport or Theorem
1.11. See [the rectangular repair guide](GRID-RECTANGLE-CELL-REPAIR.md).

## Classical Proposition 1.8(2) and Theorem 1.9 now close at source scope

The previously identified arbitrary-source-boundary branch is now completed.
`externallySupportedOn_sourceBoundaryClasses` proves that the singleton-class
restriction on every star contained in a box forces any nonreflexively merged
boundary vertices to have exterior witnesses. This discharges the actual
outer-stage DLR closure assumptions without collapsing an arbitrary boundary
schedule to an externally generated schedule.

Thus `mem_sourceDLRMeasures_of_mem_sourceFKMeasures_of_globalAtMostOne` now
places **every** source-family member with global at-most-one in every
geometric all-finite-region `SourceConvention` class, at arbitrary $q>0$,
$p\le1$. Source convention compatibility itself is already given by the
structure, while `IsSourceGeometry` enforces exactly the paper's merge-open-
paths/separate-when-at-least-one-finite conditions. The three classical source
exports return `SourceFKMeasures = {μ}` together with nonpercolation and
`SourceDLRMeasures Φ = {μ}` for every compatible $\Phi$: ordinary-upper
nonpercolation at bounded rates, zero one-root upper percolation probability
including ordinary criticality with $\theta=0$, and strict
$\max(p,p')<p_c$ at $p<1$. Hence the classical Theorem 1.9 is proved at its
source scope, without enhanced/AG inputs or arbitrary non-source setoids. See
[the completed source uniqueness guide](SOURCE-THEOREM-19.md).

## Translated cofinal exterior-wired rectangles

`FK.GridRectangleCofinal` constructs actual translated primal and dual
embeddings of the repaired finite model at arbitrary integer corners, with
injective vertex and cell-centre maps, including distinct exterior cells. Its
centred stages have $(2k+1)\times(2k+1)$ cells, preserve exterior wiring,
prove exact normalized primal-to-exterior-wired dual FK transport, and have
nested carriers for every vertex, grid bond and interior dual cell. Uniform
finite-subset cofinality and carrier unions equal to the whole grid are proved.
These are actual image-carrier inclusions, **not** projective maps between the
finite FK configuration spaces. Prescribed outside-configuration DLR equation
(12), weak-limit measures and enhanced phase/uniqueness remain missing. See
[the cofinal rectangle guide](GRID-RECTANGLE-COFINAL.md).

## Ordered bounded-range star enhancement on an interval

`FK.SquareLatticeStarInterval` verifies every star device on the actual grid
has finite support of cardinality at most four and genuine infinite double-ray
essentiality. The constructed `starCoupling p s` is a pushforward of the joint
independent bond/activation product; it has exact ordinary Bernoulli and
enhanced-star marginals and is pointwise ordered. An interior $0<s<1$ exists
so on the entire interval $0<p<1/4$, the first marginal gives zero root
percolation and the second gives strictly positive root percolation to the
identical event. A closed-interval $[1/16,1/8]$ form is included. These are
bounded-range Bernoulli/device enhancement results with nontrivial ordinary
parameters; no FK upper-path profile compatibility, stationarity or general
strict critical-window conclusion is asserted. See
[the star interval guide](SQUARE-LATTICE-STAR-INTERVAL.md).

## Further checked scoped components

`FK.TrifurcationBoxFolner` proves genuine finite enlargement of trifurcation
boxes, fixed-square selection from positive global mass, disjoint positive-mass
sparse translates, exact window containment and the Følner first-moment
reduction. The remaining input is the actual simultaneous disjoint-clump
count, not the old all-open patched marker; see
[the tile normalization guide](TRIFURCATION-BOX-FOLNER.md). The companion
`FK.BoxComponentContraction` constructs exact incidence-avoiding embedding and
last-exit attachments for arbitrary disconnected boxes, degree at least three
for every reachability-preserving subgraph and even an infinite acyclic
reachability-preserving forest. Its terminal finite-window/multiple-clump
bound remains genuinely separate; see
[the one-box contraction guide](BOX-COMPONENT-CONTRACTION.md).

`FK.QuasiTransitiveOrbitCover` proves finite edge-orbit star covers, bounded
line-graph range, self-covering activation-pivot transport and exact covariant
vertex-star finite-product pivot bounds. These are actual supporting estimates
for an enhancement proof, not an AG sphere argument, strict critical shift or
FK weak-limit derivation. See [the orbit-cover guide](QUASI-TRANSITIVE-ORBIT-COVER.md).

`FK.PositiveBlockPosterior` supplies exact finite-block likelihoods and
normalizers, DLR-averaged identities, normalized positive-event conditioning
and a two-law cross-multiplied ratio for genuinely different exterior weights.
The full-measure residual specialization is explicit, but fixed-box
stopped-stratum identification, tail-triviality and the selected cofinal
recovery remain unresolved. See [the posterior guide](POSITIVE-BLOCK-POSTERIOR.md).

`FK.NonexchangeableClosedFrontier` proves exact ordered product-join
marginals, local fibre-symmetric conditional equality and a genuine finite FK
model with free interior and different free/wired exterior laws. The source
swap fails globally. At positive closed stages, actual stopped conditionals
agree; a carefully calculated history has mass $4/27$ with numerator $1/9$,
giving exact conditional value $3/4$ for both candidates. Positive-mass open
exterior events meet explicit noncofinality, preventing a global tail or
Theorem 5.1 conclusion. See
[the nonexchangeable finite coupling guide](NONEXCHANGEABLE-CLOSED-FRONTIER.md).

## Finite external-configuration equation (12)

`FK.RectangleExternalDuality` now provides actual finite external PMF duality
rather than only the free primal spherical version. For any split
$e:I\oplus O\simeq\operatorname{Edge}(m,n)$, the certified rectangle is
reindexed to the ambient split, its Euler component identity transported, and
`planeBox_pmf_dualParameter` applied at the proper dual parameter. The exterior
components' setoids are genuinely computed from external configurations and
dualized precisely once. `rectangle_external_isDLR_map_cfgDual` additionally
transports genuine finite-label DLR measures along complementation, while
`stage_external_fkPMF_duality` supplies the same identity at every centred
stage and a `oneLabelSplit` has nonempty external coordinates. This still does
not identify cofinal projects or full-grid arbitrary primal DLR conventions:
finite-label DLR transport and carrier coverage are not weak/projective limits.
See [the external rectangle guide](RECTANGLE-EXTERNAL-DUALITY.md).

## Connected-core refinement and finite terminal counting

`FK.ConnectedTrifurcationCore` preserves replacement infinite roots along finite
enlargement, retains joins avoiding the original incidence, and constructs a
finite open-connected core using two genuine ambient open paths. It gives
nominated exterior/core link data but no uniform radius and no tile-boundary
estimate. `FK.TerminalForest` supplies the independent finite
minimum-edge/terminal-pruning theorem: marked degrees are at least three from
genuine separated terminal arms, leaves are terminal, and the finite marked
count is bounded by a terminal-cardinality bound. It also constructs a
simultaneous disjoint-clump lift with exact incidence avoidance. The actual
clump choices and affine perimeter bound remain missing. See
[the core guide](CONNECTED-TRIFURCATION-CORE.md) and
[the terminal forest guide](TERMINAL-FOREST.md).

## Complete closed-stratum reconstruction and exact normalizers

`FK.ClosedStratumReverse` identifies the previously omitted positive fourth
closed-history pair. Its two selected-history fibres have masses $4/27$ and
$1/54$, with posterior weights $8/9$ and $1/9$, and the full selected stratum
mass is $1/6$. Both source posteriors equal $2/3$, with the actual weighted
identity $(8/9)(3/4)+(1/9)0=2/3$; the masked $3/4$ is explicitly not a
marginal. Separate source closed-exterior normalizers $1/3$ and $1/2$ also
recover their original interior-open mass. `FK.ClosedFrontierLikelihoodLedger`
computes the same distinct normalizers and selected likelihoods, preserves
positive-stage history stability and decomposition, and proves the weighted
residual identity. Its noncofinal complement has mass $5/6$, so tail recovery
is explicitly still open: see [the reverse guide](CLOSED-STRATUM-REVERSE.md)
and [the ledger guide](CLOSED-FRONTIER-LIKELIHOOD.md).

## The exterior-forced planar interface and its remaining instantiation

`FK.ExteriorForcedCellularSealed` proves that an incident exterior cut forces
the named exterior into the complementary face region. Coverage is required
only at vertices avoiding that exterior, and genuine sealed regions and primal
cofinal global at-most-one follow from the supplied finite spherical windows.
Its `SplitDualRegionWindow` has a coherent interior face map with actual global
label endpoints, edge-dependent outside endpoints, internal adjacency lifting,
and closed-frontier transport. The final theorem meets the real metric dual-
closed exhaustion when each such split-region representation exists,
without the impossible old full spherical/global-cell-pair embedding. Square-
grid RotationSphere/split-window/exterior-avoiding coverage and strict-vertex
cofinality still have to be constructed, so this is conditional planar
geometry and not Theorem 1.11. See
[the exterior-forced guide](EXTERIOR-FORCED-CELLULAR-SEALED.md).

## Pair-closed reference derivatives and decreasing arm limits

`FK.QuasiTransitiveTrace` proves an exact pair-closed bond/activation pivotal
comparison for self-covered supports, with involutive reindexing and both actual
Margulis–Russo derivatives. Finite dependence identifies the trace probabilities
with those of the actual infinite product, and interior eventual equalities give
derivatives without differentiating through an infinite-volume limit. The
covering-support arm instance has a finite radius-dependent dependent window.
These are independent-product reference results, not FK/DLR comparisons,
non-self-covered AG rerouting, uniform-volume control or a strict critical shift.
See [the trace guide](QUASI-TRANSITIVE-TRACE.md).

`FK.ArmMassLimit` supplies continuity from above for arbitrary countable
inhomogeneous Bernoulli products, a finite metric support for every arm event,
decrement/increment convergence of arm masses to fixed-root percolation, and the
ordinary fixed-root subcritical baseline. Its strict-deactivation theorem still
requires all genuine local pivot maps and uniform support/likelihood/multiplicity
bounds. Its source weak-limit window separately requires the actual
`DeactivationShift` on `D.Scycle`. Thus the new module removes analytic inputs
but does not construct the geometric deactivation mechanism, prove root
uniformity, or finish general AG/Theorems 1.4, 1.10 or 1.11. See
[the arm-limit guide](ARM-MASS-LIMIT.md).

## Root-uniform source windows and complete finite residuals

`FK.RootUniformSource` transports actual `SourceEnhancementDevices` and their
inhomogeneous product upper laws along automorphisms, including exact rooted-
event pushforwards. It then takes a finite minimum of deactivation widths over
vertex-orbit representatives and proves one positive radius for every root and
for global percolation under every source weak limit at shared `p,q`. Every
representative still needs a genuine device-indexed `DeactivationShift`; this is
not a construction of local surgery, a source-DLR branch result or an
unconditional enhanced phase theorem. See
[the root-uniform guide](ROOT-UNIFORM-SOURCE.md).

`FK.GlobalClosedResidual` adds the previously omitted noncofinal term to the
finite two-component FK residual calculation. The two closed full-mask fibres
and the noncofinal event are an exhaustive disjoint partition. Arbitrary-event
masses for both actual source marginals are reconstructed with raw history
weights, genuine conditionals and the retained noncofinal posterior. The exact
identity is $(4/27)(3/4)+(1/54)0+(5/6)(2/3)=2/3$, and each noncofinal
contribution is proved positive. This finite total-probability identity neither
makes the distinct source laws equal nor supplies reverse limits, tail
triviality, cofinality or Theorem 5.1. See
[the global residual guide](GLOBAL-CLOSED-RESIDUAL.md).

## Finite split-window realizations on the square grid

`FK.GridSquareSplitWindow` constructs actual `SplitDualRegionWindow`s for every
integer translation of the existing one-cell spherical square and its two-cell
spherical domino. It proves exact whole-grid primal labels, crossed dual
endpoints with split exterior cells, bounded-face coherence and outside
exclusion. The domino's shared side is actual local edge `6`, with global
endpoints `a` and `a+(1,0)`, genuine internal adjacency lifting and two-cell
preconnectedness. Exterior-cut incidence and exterior-avoiding coverage are also
proved; closed-frontier saturation retains a genuine global `ClosedBoundary`
premise. Both one-row families have empty strict primal interiors, so there is
no strict-vertex cofinality or global cluster-uniqueness conclusion. Larger
spherical rectangles and their cofinal closed-boundary assembly are still
required. See [the split-window guide](GRID-SQUARE-SPLIT-WINDOW.md).

## Constructed deactivation shift on the explicit triangle cactus

`FK.CactusDeactivationShift` identifies `criticalProb graph o` with the exact
cactus branching threshold `pc0` and proves genuine fixed-root and global
`DeactivationShift` at that value, thinning exactly `Set.range baseEdge`. For
`pc0 ≤ b` and `ε=pc0*s/2`, the direct-bond comparison
`b(1-s) ≤ b-ε` dominates the deactivation profile by the exact two-rate penalty
profile; spokes are unchanged. The established strict penalty window and
product domination then prove zero for every measurable upper subevent of actual
percolation. This uses no bounded-radius cactus pivot surgery and assumes no
`R`, `candidate` or `T`. It remains specific to the explicit Husimi cactus. No
source weak-limit window, general quasi-transitive essential enhancement or
main theorem follows from that module alone. The separate
`FK.CactusSourceDevices` package now supplies the exact direct-bond device match;
see [the cactus deactivation guide](CACTUS-DEACTIVATION-SHIFT.md) and
[the source-device guide](CACTUS-SOURCE-DEVICES.md).

## Sparse-tile simultaneous counting and its remaining clump certificate

`FK.SparseTileAssembly` strengthens terminal-forest counting to injectivity on
marked indices only and contracts all disjoint open-preconnected clumps
simultaneously. Representative-class injectivity follows from disjointness;
paths through other clumps are handled by the actual `MultiClump` lift. Separate
first-exit theorems truncate real infinite incidence-avoiding arms at
`squareBoundary`, retaining terminals outside the clump and all three separated
ambient connections. An explicit `SparseTileClumpCertificate` at radius
`tileBound+1` then gives the actual tile count by the square boundary and by
$8\,\mathrm{tileBound}+12$, including the previously problematic `n=0` scale.
The existing Følner corollaries consume this with `C=8,D=12`. The certificate
has no probability or positive-mass premise, but is not constructed: pairwise-
disjoint finite clumps, arm terminals and global-to-finite packaging remain as
genuine geometric inputs. Thus the new theorem is not unconditional Burton–Keane
or `GlobalAtMostOne`. See [the sparse-tile guide](SPARSE-TILE-ASSEMBLY.md).

## Weighted selected-stage residual recovery

`FK.WeightedResidualReverse` proves the exact identity
$\mu(C)\mu[B\mid C]+\mu(B\setminus C)=\mu(B)$ and the estimate
$|\mu[B\mid C]-\mu(B)|\le2\mu(C^c)$, including null selected stages under the
standard conditional convention. Selected normalizers tending to one therefore
recover original masses, with no monotonicity needed for that convergence.
Two laws and their source joint marginals may use different stage families and
normalizers; equality follows only when each has full limiting selected mass
and their posterior deviation vanishes. Increasing exhaustion of an almost-
sure `jointTailSigma` event supplies the first input. A positive-stage wrapper
also expresses the selected law as the actual complete stopped-history kernel
mixture before adding the ordinary residual. The FK closed-stage/full-mass
exhaustion and model-specific vanishing posterior deviation remain genuine
unconstructed inputs, so this is not Theorem 5.1 or source-DLR uniqueness. See
[the residual recovery guide](WEIGHTED-RESIDUAL-REVERSE.md).

## Cofinal split assembly and constructed disjoint clumps

`FK.GridDualExteriorAssembly` contains valid split-window restriction,
extremal-rectangle and metric-exhaustion lemmas, but its exact rectangular
incidence interface is now **proved inconsistent**. Every lower-left rotation
identifies the bottom upper face with the left exterior, whereas
`rectanglePair` requires those faces to differ. Therefore its conditional
`GlobalAtMostOne` implication has no available instantiation and is not an
active planar-uniqueness route. `FK.RectangleRotationObstruction` establishes
this for every rectangle and rotation system; the problem is a primal/dual
orientation mismatch, not a counterexample to Theorem 1.11. A repaired
side-oriented interface and actual rectangular face-cycle/coverage construction
are still missing. See [the obstruction guide](RECTANGLE-ROTATION-OBSTRUCTION.md)
and [the delimited assembly guide](GRID-DUAL-EXTERIOR-ASSEMBLY.md).

`FK.DisjointTrifurcationClumps` constructs finite internally open-preconnected
genuine trifurcation hulls, fixed positive-mass clump witnesses, sparse pairwise-
disjoint translations and actual induced-window boundary arms, including
`FixedClumpTileData` and simultaneous terminal branching. Restricting first to an
ambient open cluster preserves all three incidence separations; first-exit
attachments avoid the original roots and retain finite support. This resolves
the previously missing finite connected-clump geometry. Its event is the fixed
`clumpTileEvent D`, not the earlier `squareTileTrifurcationEvent N`, and this
file does not perform the event-reindexed count or Følner normalization. Burton–
Keane was therefore still open at that handoff; the later
`FixedClumpMarkedCount`, `FixedClumpFolner` and `FixedClumpBurtonKeane` modules
now provide the event-reindexed count and probabilistic three-cluster
exclusion for the stated measure classes. Full at-most-one/count constancy and
measure-specific FK instantiation remain open.

## Constructed fixed-clump count adapter

`FK.FixedClumpMarkedCount` uses the real `FixedClumpTileData` to prove the
fixed `clumpTileEvent` marked count on `tileIndexWindow N n` is bounded by
`(squareBoundary (tileBound+1)).card` and by $8\,\mathrm{tileBound}+12$. The
centered form is counted directly on `squareWindow n` and transported through
`tileCenter_injective`; the two finite windows and the two terminal predicates
are not silently conflated. Only nonempty `D` contained in `squareWindow N` is
required. This supplies the configurationwise `hcount` for the fixed-clump
first-moment argument, but does not identify the event with
`squareTileTrifurcationEvent N` or prove its measure normalization/nullity.
See [the fixed-clump count guide](FIXED-CLUMP-MARKED-COUNT.md).

## Fixed-clump three-cluster exclusion and exact cactus device matching

`FK.FixedClumpFolner` normalizes the actual centered fixed-clump event directly
on `squareWindow n` using only translation invariance, expands the geometric
`tileBound` affinely, and applies the real Følner first-moment theorem.
`FK.FixedClumpBurtonKeane` discharges that count with the constructed clumps.
For every translation-invariant probability measure, it proves
`μ (TrifurcationBoxEvent gridGraph) = 0`; with
`FinitePatternInsertionTolerance` it also proves zero probability of
`ThreeInfiniteClusters`. This is a genuine three-cluster exclusion at those
explicit measure classes, not full cluster-count uniqueness, ergodicity, phase
existence or an FK instantiation. The exactly-two and count-constancy steps
remain separate. See [the fixed-clump Burton–Keane guide](FIXED-CLUMP-BURTON-KEANE.md).

`FK.CactusSourceDevices` constructs a genuine `SourceEnhancementDevices`
package on the Husimi cactus with definitionally `Scycle = Set.range baseEdge`
and `Dcycle = triangleDevice`, real star/cycle geometry, and the exact global
deactivation-set match. This closes the source-device compatibility gap for
that model. The upper-law/source weak-limit nonpercolation and uniqueness steps
remain separate; no general FK phase follows merely from matching devices.
See [the cactus source-device guide](CACTUS-SOURCE-DEVICES.md).

## Actual cactus source weak-limit window and external dual convergence

`FK.CactusSourceWindow` uses the exact canonical `Scycle = Set.range baseEdge`
to connect the proved global deactivation shift, the analytic upper-law window
and Proposition 4.2 domination. At shared interior `p,q` it proves a positive
`pc0 + δ'` window in which every cactus source weak limit has zero global
percolation and zero percolation at every root. This is a completed model-
specific weak-limit result, not an all-source-DLR, uniqueness, general graph or
full enhanced main-phase theorem. See
[the cactus source-window guide](CACTUS-SOURCE-WINDOW.md).

`FK.StageDualLimits` proves injective global rectangle labelling and constructs
a genuine `BoxExhaustion`, reindexes normalized free-primal/exterior-wired-dual
laws at the actual dual parameter, and transports arbitrary-exterior conditional
weak limits to the dual configuration. Strong uniqueness on that constructed
dual exhaustion does identify the primal limit, but is retained as an input.
The source does not assert finite-law projectivity, arbitrary boundary
conventions, strong dual uniqueness or Theorem 1.11. See
[the stage dual-limit guide](STAGE-DUAL-LIMITS.md).

## Signed planar coverage adapter

`FK.SignedRectangleCoverage` implements the edge-type-dependent orientation
suggested by the rectangular obstruction: horizontal dual source/target use
`false/true`, vertical uses `true/false`. It proves the exact equivalence
between avoiding the nominated exterior and strict local coordinates, then
covers every whole-grid neighbour of such a vertex by a literal local edge
with the correct subtype label. Coverage is nonvacuous at `m,n≥1` for supplied
compatible data, but the signed rotation/face family is not constructed. A
signed split-window/saturation/sealed assembly and actual dual nonpercolation
remain open, so this is not `GlobalAtMostOne` or Theorem 1.11. See
[the signed coverage guide](SIGNED-RECTANGLE-COVERAGE.md).

## Nondegenerate full-mass examples for residual recovery

`FK.FullMassClosedStages` constructs an actual one-edge finite FK/DLR example:
the source is exactly the interior marginal of a finiteVolumeLaw, its
exchangeable same-source product–join has measurable increasing full-mask stages
with proper initial mass $8/9$, universal positive stages and exact all-cylinder
selected equality under swap. `FK.FullMassTwoEdgeStages` separately uses the
actual distinct nonexchangeable finite sources with exact $1/6$ and retained
$5/6$ initial/complement masses, proving selected equality only for
`interiorOpenEvent`. Both instantiate the full-mass residual wrapper. The stage
families are universal from stage one, so neither provides an infinite adaptive
cofinality construction, all-regions source DLR law, distinct-source all-cylinder
theorem or Theorem 5.1. See [the full-mass examples guide](FULL-MASS-CLOSED-STAGES.md).

## A nonvacuous signed two-by-two rectangular rotation

`FK.SignedRectangleTwoByTwo` constructs a genuine `RotationSphere
(rectanglePrimal 1 1)`, with an explicit 24-dart rotation and inverse, local
same-cycle witnesses, orbit-invariant face labels, a five-face quotient and
Euler $5+9=12+2$. Its exact signed source/target formulas hold on every edge,
so the previously proved exterior-avoiding coverage theorem instantiates this
actual example at every integer translation. The elementary square/domino
vacuity is thereby bypassed, but only at this size. All-rectangle rotations,
signed split/sealed/cofinal windows, dual nonpercolation and global uniqueness
remain unconstructed. See
[the two-by-two rotation guide](SIGNED-RECTANGLE-TWO-BY-TWO.md).

## Classical Burton–Keane completion for interior Bernoulli percolation

`FK.ClassicalBurtonKeane` proves the exact equivalences between separated-root
events and the full $\mathbb N\cup\{\infty\}$ cluster count, including
`GlobalAtMostOne ↔ infiniteClusterCount ≤ 1`. Exactly-two and three-cluster
nullity therefore assemble a.s. at-most-one without any count-constancy input.
Under one ergodic automorphism, its constant value is additionally restricted to
`{0,1}`. On the square grid, finite-pattern insertion tolerance, lattice
translation invariance and one ergodic automorphism suffice; translation
invariance alone is not claimed to imply at-most-one. For actual interior-rate
Bernoulli bond percolation on $\mathbb Z^2$, all inputs are discharged,
establishing classical Burton–Keane at-most-one and full count constancy in
`{0,1}`. Phase selection, endpoints and `q≠1` FK instantiations remain outside.
See [the classical Burton–Keane guide](CLASSICAL-BURTON-KEANE.md).

## New strict left-spoke deactivation interval on the cactus

`FK.CactusLeftSpokeDevice` constructs genuine separated three-edge triangle
devices on the left-spoke family, distinct from direct/right spokes.
`FK.CactusLeftSpoke` proves the exact effective penalty
$\operatorname{tri}(p)-\varepsilon p(1-p)$ and derives a positive zero window
above `pc0` from the exact branching recursion, not from a general upper-rate
shortcut. Its one-sided product comparison yields actual fixed-root/global
`DeactivationShift`, and the final theorem gives an interval where homogeneous
percolation is positive while the left-spoke deactivated product has zero
percolation. This is a genuine new strict independent-bond AG interval on the
named cactus, not an FK/DLR phase, source package, BBR identity or general
quasi-transitive theorem. See [the left-spoke guide](CACTUS-LEFT-SPOKE.md).

## Repaired generic signed split/sealed assembly

`FK.SignedSplitAssembly` carries the geometric source/target darts explicitly and
converts to the sound old split interface by swapping structural endpoints
exactly on side=true. It transports restrictions, preconnectedness and closure
saturation, builds full rectangular split windows and right-exterior cuts, and
adds the southwest cell needed for all four signed strict-vertex cases. The
result is a genuine generic `GlobalAtMostOne` theorem from actual dual
nonpercolation and an all-rectangle signed `RotationSphere`/face-equivalence
family. Unlike the refuted unsigned wrapper, coverage is proved internally.
The subsequent `SignedRectangleGeneral` and `SignedGridGlobalUniqueness` modules
now supply that all-rectangle family and instantiate the theorem. Discrete FK
phase and exact-one/strong-uniqueness assembly remain, so Theorem 1.11 is still
not complete.

## Cactus DLR domination, proper residual stages, and source cluster windows

`FK.CactusEnhancedUniqueness` upgrades domination from all source weak limits to
all compatible source-DLR laws through extremal tail Choquet. On the cactus this
gives a common nonpercolating dominant for every source-FK law and membership in
every coherent source convention, with singletonness reduced exactly to any one
such class; that singleton remains unproved. See
[the cactus DLR bridge](CACTUS-DLR-DOMINATION.md).

`FK.ProperInfiniteResidual` constructs a genuinely infinite equal-source q=1
Bernoulli DLR family whose selected stages are proper at every finite index and
strictly grow at every successor. Their union is the whole space and exact
exchange gives zero posterior deviation. The all-closed branch is retained
despite an explicit non-regional-cofinality proof; full-mass and regional
cofinality are distinguished. No distinct-source uniqueness follows. See
[the proper residual guide](PROPER-INFINITE-RESIDUAL.md).

`FK.SourceClusterConsequences` keeps DLR insertion tolerance, translation
invariance and ergodicity separate in source at-most-one results. It also proves
strict subcritical at-most-one for the total source-FK family and constructs a
positive-rate window on every bounded-degree graph where the unique source law
is represented by an actual source weak limit, now including `q≠1`. The general
dynamical and enhanced-phase gaps remain. See
[the source cluster guide](SOURCE-CLUSTER-CONSEQUENCES.md).

## Dual-stage strong uniqueness at q=1 and the crossed source bridge

`FK.StageDualStrongUniqueness` proves that the actual exterior-wired dual
`FKLimitMeasures` and `FKFamily` classes are singleton throughout `q=1`, and
that every convergent arbitrary-exterior free-primal limit is the corresponding
Bernoulli law. At `3/4<p<1` the singleton dual law is nonpercolating from the
ordinary $1-p<1/4$ first-moment phase. It constructs genuine nested crossed
cell-centre data and source support, exact star/interior characterization,
and an `EdgeRelabel` transport for finite FK laws, exhaustions, growing boxes,
weak limits, Bernoulli products and stochastic domination.
For `q<1`, source schedules plus a prime-subcritical majorant are closed into the
canonical crossed free-DLR class and source-compatible arbitrary-exterior
identification. The final canonical free-DLR singleton remains a genuine input;
no all-arbitrary-boundary strong `q≠1` uniqueness follows, and fixed-exhaustion
closed-boundary frequency cannot be discarded. See
[the dual strong-uniqueness guide](STAGE-DUAL-STRONG-UNIQUENESS.md).

## Sharp class-edge deactivation on the two-class tree

`FK.TreeDeactivationShift` identifies the ordinary tree open-walk event with the
AG global percolation event and proves `criticalProb = 1/4`, including
nonpercolation at that endpoint. After thinning the class-`0` bonds, the actual
two-class independent law is exactly `(b(1-s),b)`, not a mean-rate comparison.
Using the exact branching criterion, every `0<s≤1` interval
`1/4 < b < 1/4+s/16` gives zero global percolation, with the homogeneous law
positive on every such nontrivial interval. Fixed-root and global
`DeactivationShift` are proved genuinely; no FK/DLR/source or general phase
claim follows. See [the tree deactivation guide](TREE-DEACTIVATION.md).

## Ordinary subcritical primal/source assembly with concrete q<1 instance

`FK.FSubcriticalPlanar` proves nonpercolation of the literal ordinary upper
product by the square-grid first-moment theorem and feeds exactly that input to
the all-parameter source uniqueness theorem. Whenever
`4 * upperRateNN q p < 1`, the total `SourceFKMeasures` and each compatible
source-DLR class are singleton with a.s. nonpercolation/on-at-most-one. For
interior `q<1` this becomes `4p'<1`; `q=1/2,p=1/16` yields `4p'=8/17` and is a
fully discharged interior example. For `4p<1`, primal stage `FKFamily` and global
source-FK are singleton Bernoulli-p. Arbitrary-exterior free-primal limits at
interior p are identified and nonpercolating too, using the q=1 dual singleton.
These are ordinary source windows; no threshold, supercritical exact-one,
enhanced general q<1 crossed-DLR singleton or all-rectangle assembly follows.
See [the subcritical planar assembly guide](SUBCRITICAL-PLANAR-ASSEMBLY.md).

## Ordinary exact-one and cactus critical-endpoint source uniqueness

`FK.CoarseBondSite` constructs exact outgoing two-bond blocks with independent
BBR-site law `p²` and injects any infinite coarse cluster into an ordinary bond
cluster. Peierls positivity therefore supplies actual positive ordinary root
percolation and `criticalProb<1`, complemented by `1/4≤criticalProb`.
Combined with zero-one existence and classical Burton–Keane, ordinary
`GlobalExactlyOne` follows above the actual threshold, with count zero below and
nonvacuous examples at concrete parameter classes. No identification of
`criticalProb=1/2` or enhanced FK phase is asserted. See
[the ordinary exact-one guide](ORDINARY-EXACT-ONE.md).

`FK.CactusCriticalSourceUniqueness` uses the established exact cactus critical
nonpercolation to obtain zero root percolation for every rate `≤pc0`, including
equality. The all-parameter source theorem then yields the complete SourceFK
singleton and every compatible source-DLR singleton whenever
`upperRateNN ≤ pc0` (prime-rate for q<1), including a concrete q=1,p=pc0 instance.
Above pc0, ordinary NonPercolating is null, so this is not an enhanced-window
singleton: a new fibre/likelihood identity is still needed for that range. See
[the cactus critical guide](CACTUS-CRITICAL-SOURCE-UNIQUENESS.md).

## Proper nonexchangeable residual recovery on the exterior tail

`FK.NonexchangeableInfiniteResidual` constructs independent doubled products
with genuinely distinct marginals, strict proper prefix stages exhausting a
full-probability residual event, and exact prefix/tail independence for every
exterior-tail event. Finite-coordinate modifications do not alter tail masses,
so selected first/second tail posteriors agree without swap invariance and
full-mass residual recovery holds. The concrete rates `1/2` versus `3/4` at
zero show genuinely distinct sources and nonexchangeability while every tail
mass agrees. Coordinate zero has nonvanishing deviation, proving that the
all-cylinder analogue fails; eventwise vanishing deviation is equivalent to the
original candidate masses agreeing. This does not place the finite modifications
in a fixed FK-DLR class or prove DLR uniqueness, regional cofinality or phase.
See [the nonexchangeable tail guide](NONEXCHANGEABLE-INFINITE-RESIDUAL.md).

## All-rectangle geometry and actual dual-to-primal GlobalAtMostOne

`FK.SignedRectangleGeneral` constructs the complete direct all-rectangle
counterclockwise rotation: local cycle and inverse calculations, complete
bounded/exterior face-path classification, exact cell-plus-exterior quotient,
Euler relation, signed incidence and whole-grid translated coverage. No
rectangle-family premise remains. `FK.SignedGridGlobalUniqueness` instantiates
the generic signed metric assembly with precisely that family and proves
**`GlobalAtMostOne gridGraph ω` from actual dual nonpercolation**, rather than a
finite containment or empty strict-interior result. This closes the planar
configurationwise uniqueness component. It does not complete discrete FK limit
uniqueness, primal exact-one, crossed free-DLR singleton, or Theorem 1.11, whose
phase arguments remain separate. See
[the all-rectangle/global uniqueness guide](SIGNED-GRID-GLOBAL-UNIQUENESS.md).

## Canonical crossed free-DLR singleton and arbitrary-exterior limits

`FK.CrossedFreeDLRUniqueness` proves full nonemptiness and uniqueness of
`DLRMeasures stageDualCrossFamily.exh stageDualCrossData.free` in the prime-
subcritical window. Weak orientation-aligned nested embeddings restrict crossed
free-DLR laws to every ordinary vertex exhaustion, identify extremal laws with
ordinary source limits and use Choquet for the whole class. Independently,
prime-dominated compactness supplies a member and restores all omitted stages.
The resulting `stageDualCrossLaw_spec` eliminates the former canonical DLR-
singleton premise and identifies arbitrary-exterior free-primal limits. The
first-moment interval `4p'<1` is proved using a strictly larger nonpercolating
parameter, so equality at the unknown critical point is not silently assumed.
This completes a genuine discrete uniqueness window, not the general enhanced
supercritical phase or overall Theorem 1.11. See
[the crossed-DLR uniqueness guide](CROSSED-FREE-DLR-UNIQUENESS.md).

## Quadrilateral attachment and one-column signed rotations

`FK.SignedCellAttachment` provides a separate inductive supplement to the
completed direct rectangle family. It constructs a quadrilateral attachment to
any non-loop edge with an explicit local dart permutation/inverse, exact
`Option R.Face` quotient via unchanged old-face lifts and a first-hit splice, and
Euler/connectedness preservation for `RotationSphere`. Flip-compatible graph
isomorphisms transport rotations, face quotients and spheres exactly.

On the real rectangular model, an explicit one-edge base and top-cell attachment
step reindex to `rectanglePrimal 0 (n+1)`. The complete source/target boundary
cases establish signed data for every one-cell-wide rectangle. This is a genuine
generic attachment and `m=0` result only. It does not claim a second all-`m,n`
family, strict-interior coverage, an infinite FK law, Theorem 1.11, or any AG or
enhanced phase step. Those obligations remain as listed above. See
[the attachment guide](SIGNED-CELL-ATTACHMENT.md).

## High-rate source-FK exact-one phase

`FK.HighParameterExactOne` specializes `Proposition42Source` to empty star and
cycle devices, proving ordinary Bernoulli-$p$ lower domination of every member
of `SourceFKMeasures` at interior $q<1$. For
$\operatorname{criticalProb}<p<1$ and $4(1-p)<1$, the lower product has
full-probability infinite primal clusters and its complementary uniform dual
product is first-moment nonpercolating. The unconditional all-rectangle signed
planar theorem supplies at-most-one. Combining these genuinely proves almost-
sure `ExactlyOneInfiniteCluster`, equivalently `infiniteClusterCount = 1`, for
every source weak limit and every compatible source-DLR law.

A high-rate parameter is constructed from the proved $\operatorname{criticalProb}
<1$ bound, and actual source-weak-limit existence supplies nonvacuous $q<1$
instances, including a parameter-free $q=1/2$ theorem. Exact-one does not imply
singleton or strong uniqueness; it gives at-most-one conversion among source
conventions, not equality of their laws. No threshold equality, enhanced AG
range, arbitrary-dominant argument or finished Theorem 1.11 is claimed. See
[the high-parameter phase guide](HIGH-PARAMETER-EXACT-ONE.md).

## Cellular independent-reference enhancement, not a general AG window

`FK.SquareCycleEnhancement` adds a genuinely distinct cell-cycle reference
model on the square grid. Four explicit boundary bonds are activated per cell.
Every device is finite-range and `DeviceEssential` through an actual horizontal
double ray. Open cell boundaries give graph paths for adjacent active cells,
while exact marginals identify the ordinary inhomogeneous product and the BBR
site process. The common joint source gives ordered ordinary/enhanced bond
marginals, with no claim of post-enhancement independence.

One proved interior activation bound gives ordinary zero root percolation for
every inhomogeneous $r\le p<1/4$ and positive enhanced root percolation for
every $a\ge s$. This is a nonvacuous strict comparison on the real grid, but no
FK profile has been coupled to this model: there is no `UpperWindow`, enhanced
critical value, DLR singleton, `hAG`, or general Aizenman–Grimmett strict shift.
See [the cell-cycle guide](SQUARE-CYCLE-ENHANCEMENT.md).

## Cactus enhanced uniqueness reduced to one exact unit-total input

`FK.CactusEnhancedUnitTotal` proves a general source-family/all-convention
singleton from a nonpercolating dominant with exact `HasUnitStratumTotals`,
plus all-convention source membership. Its cactus specialization supplies a
strict positive $\operatorname{pc0}+\delta'$ radius using the minimum of the
established upper-nonpercolation and common-dominant radii. The sole remaining
mathematical input there is unit totals for the **literal enhanced upper law**
at the same $q,p$; no ordinary subcritical theorem or compactness is substituted
for that premise. This is an adequacy implication, not a claimed equivalence.

Nonvacuity is proved for the literal upper law at $p=0$, and for the actual
cactus at $q=1,p=pc0$. The latter uses the computed $q=1$ upper-profile identity
and an explicit all-finite-region Bernoulli DLR proof with ordinary critical
nonpercolation. The positive-$q<1$ unit-total identity, adaptive likelihood
replacement, enhanced equation (9), and strict-window singleton remain open.
See [the cactus unit-total guide](CACTUS-ENHANCED-UNIT-TOTAL.md).

## Tail-to-DLR substitution

`FK.ResidualTailDLR` proves that two laws satisfying the same actual FK
specification are equal iff their exterior-tail trims are equal. The finite FK
conditional values for a fixed event form bounded exterior-measurable stages;
their liminf is tail measurable. Actual DLR reverse-martingale convergence,
dominated convergence and exact finite-box integration recover the original
finite-cylinder mass. Comparing this common specification integrand under the
equal trims therefore proves equality of the original laws, not merely equality
of their tail observables. The all-region source version uses one coherent
`SourceConvention` and an arbitrary vertex exhaustion for the filtration.

The doubled-product corollary retains exact finite-difference rate hypotheses,
a positive lower rate and **both** sources' common DLR membership. This is a
new reusable replacement after residual tail equality, not a proof of arbitrary
source-tail equality or noncofinal cylinder equality. General Theorem 5.1,
adaptive regions and source-FK singleton remain open. See
[the residual tail bridge guide](RESIDUAL-TAIL-DLR.md).

## Critical self-duality and the conditional Harris coexistence reduction

`FK.CriticalSelfDuality` transports ordinary Bernoulli $p$ under the actual face
cross equivalence to dual Bernoulli $\sigma p$, giving exact dual law self-
duality at $1/2$ on the shifted same graph. It transports ordinary Burton–Keane
into the complementary dual on the same sample and defines/proves measurable
the event that primal and complementary dual each have exactly one infinite
open cluster.

Positive root percolation at $1/2$ is equivalent to almost-sure coexistence;
root zero is equivalent to failure of coexistence. The package also proves
exact coexistence probability $0$/$1$ characterizations and the resulting
zero-or-one event mass. These are exact dichotomies of known facts, not a proof
of which critical case holds.

The theorem `half_le_criticalProb_of_not_ae_criticalCoexistence` retains the
whole non-coexistence premise. Excluding coexistence would give $1/2\le p_c$,
but the actual one-contact alternating arms, planar contradiction, Harris
critical nonpercolation and RSW/lower-supercritical Kesten argument remain
unproved. Criticality equality and all FK phase consequences remain separate.
See [the self-dual coexistence guide](CRITICAL-SELF-DUALITY.md).

## Self-dual crossing inequalities

`FK.SelfDualCrossing` constructs the concrete quarter-turn/complement Bernoulli
configuration map on the real square grid. Its dual honest cell walks transport
to primal open paths in matching boxes, and the public finite-box XOR plus exact
Bernoulli pushforward gives
$1\le P_p(\operatorname{Cross}_n)+P_{1-p}(\operatorname{Cross}_n)$ for every
$n>0$. At $1/2$, the primal crossing probability is at least $1/2$ and the honest
dual one at most $1/2$. Only one event inclusion is known: the reverse equality
is missing, as are aspect-ratio RSW/gluing, block supercriticality and Harris'
coexistence exclusion. This is a real finite-volume input, not $p_c=1/2$ or a
FK phase theorem. See [the self-dual crossing guide](SELF-DUAL-CROSSING.md).

## Adaptive-frontier quantitative defects

`FK.AdaptiveFrontierDefect` weakens the analytic joint-stopped criterion to
conditional-equality at one deterministic sufficient stage, proved by the tower
property. Independently it defines `totalDefect ρ T = 1 - Σ_s stratumTerm ρ T s`
after taking real values. Two finite-region canonical DLR laws under one common
arbitrary upper law differ on an enclosed cylinder by at most that defect.
This uses the exact DLR event/region expansion and unit lower totals; `ρ` itself
need not be DLR. Defects tending to zero at a fixed base or zero defects at all
bases imply the corresponding cylinder/law equality. The geometric source
wrapper correctly retains its named nonpercolation hypotheses.

The remaining problem is genuinely to construct zero- or vanishing-defect upper
replacements, or to establish actual joint stopped conditional agreement—not to
merely assume that it vanishes. General Theorem 5.1, arbitrary-dominant existence and
all-boundary uniqueness remain open. See
[the defect/replacement guide](ADAPTIVE-FRONTIER-DEFECT.md).

## Actual enhanced-phase theorem on the reduced-word tree, at restricted DLR scope

`FK.EmptyCutsetWindow` exploits the full FK gap from empty closed-cutset
certificates. On finite labelled forest boxes, the prime-rate Bernoulli product
is exactly the free FK law and hence a genuine constant-free DLR member. The
actual reduced-word tree is proved acyclic by descendant-prefix cuts. Its
shifted metric-box/constant-free DLR class is nonempty and every member is
nonpercolating when $q>1$ and $1/4<p<q/(q+3)$, since the exact prime parameter
is below the proved ordinary critical value $1/4$. This is an actual FK phase
window above the ordinary critical rate, using no AG invocation.

The scope is specifically the reduced-word tree with constant-free assignment
on the chosen metric exhaustion. It does not prove source/canonical exterior-
component class membership or equality, a singleton, a $q<1$ or square-grid
enhanced window, or general Aizenman–Grimmett enhancement. See
[the acyclic FK window guide](EMPTY-CUTSET-WINDOW.md).

## Arbitrary-rectangle rotated duality and one-sided non-square bounds

`FK.RectangleSelfDual` extends the rotated complement/path construction to all
public rectangle dimensions. It proves inverse subtype maps between
`BVert k n` and `DCell n k`, then transports
$1\le P_p(C_{n,k})+P_{1-p}(C_{k,n})$ for $k>0$ and its swapped sum bound at
$1/2$. This extension is mathematically useful because the planar construction
does not require equal width and height.

Separately, for $0<k\le n$, an ordinary square crossing embeds in the taller
rectangle, so its $1/2$ horizontal crossing bound gives the same bound for a
long rectangle, including $n=2k$. This is a nonsquare **inclusion** bound, not
RSW amplitude or a hard wide-orientation result. No reverse event identity,
percolation block construction, Kesten proof, FK phase or source uniqueness is
claimed. The coexistence exclusion and independent supercritical directions
remain exactly as before. See [the rectangle guide](RECTANGLE-SELF-DUAL.md).

## Exact zero upper-frontier defect on forests

`FK.ForestUpperZeroDefect` derives the missing upper-law stratum normalization
for prime Bernoulli products on acyclic graphs. At $0<q$ and $0<p<1$, a finite
region's free FK law is exactly the prime product through the labelled-forest
identity. Consequently `stratumTerm_primeLaw_eq_region` identifies each full
stratum term with the literal product probability of the corresponding random
region. For an almost-surely nonpercolating prime product, its finite-region
strata sum to one, so the actual adaptive-frontier `totalDefect` is zero at every
finite base. Neither arbitrary-boundary DLR membership nor unit totals is
assumed for the upper product.

The ordinary source upper comparison is identified exactly when $q<1$, and an
actual Ultra.G source weak-limit with its prime-product dominant is constructed
at $q=1/2$, $p=1/8$, $p'=2/9<1/4$, with ordinary root subcriticality proved. This
supplies a positive-$q<1$ zero-defect source pair, not source uniqueness. The
finite-free-FK/Bernoulli identity requires a forest: cyclic graphs, the enhanced
inhomogeneous cactus upper law, arbitrary upper laws and general Theorem 5.1
remain outside its scope. No new enhanced critical shift is claimed. See
[the forest-zero-defect guide](FOREST-UPPER-ZERO-DEFECT.md).

## High-rate free square-stage convergence and singleton

`FK.HighParameterStageUniqueness` proves a substantive restricted supercritical
DLR step at $0<q<1$ and $4(1-p)<1$: the exact dual parameter satisfies
$\operatorname{prime}(q,p_D)=1-p$. Arbitrary-exterior **free square-stage**
limits are identified along every strict stage subsequence. The selected primal
compactness law is obtained from the unique crossed free dual law via the actual
grid-edge relabelling/complement representation.

The reindexing proof places dual source-boundary limits into the original
changing-face crossed free-DLR class, restoring every omitted box via nested
free compatibility. Actual compactness plus uniqueness of map-cluster points
then proves that the entire arbitrary-exterior free-stage sequence converges to
the selected law. `StageFreePrimalLimitMeasures`, a direct definition of exactly
those limits, is consequently a **nonempty singleton**.

This statement remains restricted to `stageExhaustion` and free primal boundary
partitions. It does not claim arbitrary-exhaustion `SourceFKMeasures`, arbitrary
all-region source-DLR convention equality, canonical SCC class membership, AG
enhancement, or completed Theorem 1.11. For the fixed selected high-stage law,
actual `stagePrimalData` and empty devices give ordinary Bernoulli-$p$
domination; at the additional genuine condition $\operatorname{criticalProb}<p$,
primal existence plus dual nonpercolation yield exact-one/count one. Nonempty
simultaneous parameters are supplied at every $0<q<1$ from the proved pc<1
nonvacuity. See [the high-stage uniqueness guide](HIGH-PARAMETER-STAGE-UNIQUENESS.md).

## Cycles obstruct the empty-cutset shortcut

`FK.CycleCutsetObstruction` supplies the boundary between forest full-gap
comparisons and cyclic graphs. For any localized edge of a global cycle in an
embedded finite box, the complementary cycle walk witnesses the connection
event under every boundary partition. Hence no closed empty cutset can exist for
that edge, even under arbitrary enhanced sets. Edge exhaustions make this
eventual. If boxes of an embedded free exhaustion all have empty certificates,
the global graph must be acyclic, complementing the proved forest identity.

For every cactus triangle, a direct-bond localization eventually has no empty
certificate on the metric free boxes. This rules out the whole all-empty
shortcut on the cactus, but does not refute nonempty local devices or a proper
likelihood/unit-total argument. No stochastic dominant, source-DLR uniqueness,
enhanced rate or phase follows from that geometry by itself. See
[the cycle-cutset obstruction guide](CYCLE-CUTSET-OBSTRUCTION.md).

## A one-sided FK-upper/essential-BBR reference bridge

`FK.BBREssentialBridge` genuinely combines an independent inhomogeneous bond
product with the actual enhanced law of BBR's finite-range essential
`bridgeAtOrigin` enhancement. No independent-site substitute is used for that
enhanced site law. Taking the four-bond cell boundaries gives an ordered
ordinary/custom enhanced bond coupling with exact first/second marginals; its
ordinary marginal can be specialized to the literal `SourceWindow.upperLaw`.

The proof constructs positive BBR enhanced root probability from the upstream
essential-enhancement theorem and transports it through active-cell paths into
positive root bond percolation. This is a finite-to-infinite transport from one
specified model, not FK law identification. For p'<1/4, the literal FK upper
product has zero root percolation; selected cycle edges also have strictly lower
open mass than the ordinary p' reference. An exact q=1/2,p=1/16,L=4 cell example
computes p'=2/17, ε=15/1114112 and selected rate 131057/1114112, and gives a
nonvacuous ordinary-BBR-zero / FK-upper-root-zero / overlay-positive contrast.

The overlay is not claimed as an FK, source or DLR law, and the two ordinary BBR
and upper-FK nonpercolation statements concern distinct models. Strict selection
decrements and ordered stationary coupling do not themselves close FK enhanced
phase or Theorem 5.1. See
[the detailed bridge scope guide](FK-BBR-ESSENTIAL-BRIDGE.md).

## Positive literal-upper stratum totals can exceed one

`FK.LiteralUpperUnitTotalObstruction` computes the literal half-rate upper
product on the complete two-vertex graph at $q=p=1/2$, with empty star family,
universal cycle family and zero auxiliary length. Its root singleton stratum has
mass $1/2$, while its full two-vertex stratum has exterior mass one and exact
free-FK all-open mass $2/3$. The two other base regions are null. Therefore its
literal stratum total is $1/2+2/3=7/6$, not one, and `HasUnitStratumTotals` is
explicitly false.

This finite, positive-$q<1$ counterexample rules out a universal coefficient
normalization argument for arbitrary literal enhanced upper products, with no
surrogate generic law. It equally shows why domination and exact source-side
normalization must be kept precise. It does not decide the separate infinite
triangle-cactus positive-window hypothesis in `CactusEnhancedUnitTotal`, nor
refute source-FK uniqueness. No enhanced AG shift, class singleton,
or paper main theorem follows. See
[the literal upper-law counterexample](LITERAL-UPPER-UNIT-TOTAL-OBSTRUCTION.md).

## Robust primal/dual coexistence under every finite patch

`FK.RayCoexistenceObstruction` constructs a configuration whose open primal
edges are precisely a positive horizontal ray. It has exactly one infinite
primal cluster, and its complementary canonical dual is the slit square grid;
every dual vertex reaches a safe left column, hence exactly-one there as well.
The actual `CriticalCoexistence` predicate therefore holds.

The stronger theorem is that **every arbitrary finite Boolean coordinate patch**
preserves both exact-one statements. A strict finite coordinate bound makes the
far primal tail unchanged and proves one-endedness across any patch through
incidence-avoiding infinite descendants. For the dual, explicit vertical and
horizontal untouched paths bring every infinite component to a common far-left
anchor. Coordinatewise `dualPatch` transports the patch through
`gridCrossEquiv` with all assigned bits negated, and commutes with `dualConfig`.
Thus every patched primal/dual pair still satisfies `CriticalCoexistence`.

This is a real counterexample to a purely configurationwise finite-patch
exclusion approach, not to standard Harris/Zhang probabilistic arguments: this
one point is not a stationary law or a special positive-probability arm event.
No threshold bound, arm positivity, RSW or FK theorem follows. See
[the finite-patch robustness guide](RAY-COEXISTENCE-OBSTRUCTION.md).

## Actual alternating-contact collision, with robust arms still supplied

`FK.HarrisContactCollision` implements the finite geometric component of the
Zhang argument using actual primal/open and complementary-dual walks. Three
primal walks supply a left-to-right crossing; three complementary-dual walks
supply bottom-to-top closed connection after collapsing exterior cell rows.
The proof correctly erases horizontal steps along an exterior row, and the two
crossings contradict already-proved finite-box noncrossing duality.

The global theorem `not_criticalCoexistence_of_robustAlternatingArms` retains
coexistence plus two primal and two dual infinite-cluster predicates, and four
robust directional arms: from the named contact to the specified wall of each
integer rectangle that contains it. The two at-most-one statements give genuine
cluster connectors. Their finite support fixes a square in which the robust arm
prefixes and translated collision apply. No connector support assumption,
reverse square-crossing equation or all-box weak duality is introduced.

The same split-ray configuration has all four robust arm predicates at once, via
west/east primal rays and north/south complementary-dual rays, proving this is
not a vacuous local interface. It has two separated primal infinite clusters
and is not claimed as a CriticalCoexistence witness or positive-mass event. The
missing remaining input is a positive-probability construction of the robust
arms in the actual critical phase, so no Harris critical nonpercolation,
criticality equality, RSW or source-FK theorem is proved. See
[the Harris contact-collision guide](HARRIS-CONTACT-COLLISION.md).
[the Harris contact-collision guide](HARRIS-CONTACT-COLLISION.md).

## Full robust-contact event has critical measure zero

`FK.RobustContactNullity` defines the event with arbitrary primal and dual
infinite contacts and all four robust directional arms, on the actual `dualConfig`
of one sample. It does not assume CriticalCoexistence.
On the full-probability intersection of primal and complementary-dual
GlobalAtMostOne, every such sample supplies exact-one coexistence, so the proved
robust collision is impossible. Hence the full robust-contact event is a.s.
absent at Bernoulli $p=1/2$ and has exactly measure zero.

The crucial no-coexistence premise is not assumed. The event's possible emptiness
at nonpercolation means that no criticality bound follows, and the proof leaves
bounded, non-robust or positive-probability contact families untouched. Along
with the finite-patch coexistence obstruction it shows why a real stationary
bounds proof must use different quantitative event structure. See
[the robust-contact nullity guide](ROBUST-CONTACT-NULLITY.md).
[the robust-contact nullity guide](ROBUST-CONTACT-NULLITY.md).

## Explicit quantitative Peierls supercriticality

`FK.ExplicitPeierls` exposes the actual finite-shell numerical content of the
ordinary independent site model. It constructs finite shell cardinal families,
computes all-closed cylinder masses, and subtracts the convergent shell bound
from the probability the origin is open. For $d\ge2$ and shell ratio
$r=D^2(1-p)$ with $0\le r<\!1$, the proved lower bound has subtraction form
$p-r/(1-r)^2\le	heta_0(p)$. This supplies real numerical probability, not just
an existential $\operatorname{pcSite}<1$ statement.

The source transfers a nonzero lower numerical bound through the exact outgoing
two-bond block into the ordinary square-grid root percolation. At the explicit
internal ordinary bond rate $\sqrt{2703/2704}$, it proves a positive root lower
mass, $\operatorname{criticalProb}\le	ext{explicitBondRate}$, and ordinary
almost-surely exactly one infinite cluster through the already-established
Burton–Keane conclusion. The lower bound is genuinely computed, not just
nonvacuity of a general closed-shell premise.

The scope is a high-rate supercritical quantitative example, not the true
ordinary critical value, a sharpened near-$1/2$ packet, Harris nonpercolation,
RSW, or an FK enhanced window. Existing $1/4\le\operatorname{criticalProb}$
and $\operatorname{criticalProb}<1$ are not replaced by an equality. See
[the explicit Peierls guide](EXPLICIT-PEIERLS.md).

## Selected high primal law belongs to all compatible source-DLR classes

`FK.HighParameterSourceDLR` proves a substantive membership result, not another
fixed-stage identification. At $0<q<1$, actual $\operatorname{criticalProb}<p<1$
and $4(1-p)<1$, the selected `highPrimalStageLaw` is in
`SourceDLRMeasures Φ` for every `Φ` satisfying `IsSourceGeometry`, and therefore
in `SourceFKMeasures` through a genuine all-region DLR branch.

First, at closed exterior, injectivity makes the exterior-component free
assignment exactly the singleton free boundary. Second, any embedded finite
primal grid box weakly nests into sufficiently large square stages using the
actual carrier cofinality, and the large constant-free conditional law gives
small-box DLR eventually. Global finite-energy propagates at-most-one to closed
exteriors. The noncoherent finite-energy closure then puts the selected law into
`DLRMeasures E.exhaustion (assignment E Φ)` for **every** vertex exhaustion and
compatible convention. Actual at-most-one convention transport and an arbitrary
vertex exhaustion recover all-region membership.

The source does not identify the source class with changed-face free limits,
and the additional full-member instance is nonvacuous at every positive $q<1$.
No class singleton, all-branch strong uniqueness, arbitrary source weak-limit
law or enhanced/window equality is proved. The remaining dual obstruction is
specific: canonical exterior-component boundaries can differ from constant-free
rectangle boundaries exactly when distinct vertices have open exterior paths.
See [the high-parameter source-DLR guide](HIGH-PARAMETER-SOURCE-DLR.md).

## Literal robust left arms degenerate to straight rays and are null

`FK.RobustArmNull` uses height-zero integer rectangles to show that every
`RobustLeftArm ω u` supplies the full straight west coordinate ray. A
support-limited vertical-cut argument forces each unique horizontal bond,
without assuming path simplicity or monotonicity. The exact equivalence is
`RobustLeftArm ω u ↔ ∀N, IsOpenIn ω Set.univ (rayWalk .west u N)`.

Therefore the event at each contact has probability at most $p^N$ for all $N$,
hence zero for $p<1$. Countable union gives zero even for existence over all
integer contacts, so the all-four-robust-arm configuration is null at every
$p<1$, including $p=1/2$. This normal-route obstruction is independent of
Burton–Keane and of critical-coexistence input from m5's specialized nullity.
It does not refute weaker bounded/probabilistic arms or prove Harris/pc/RSW.
The deterministic split-ray witnesses and finite-patch coexistence stability
are unaffected. See [the robust-arm degeneration guide](ROBUST-ARM-NULL.md).

## Positive finite mixed-contact cylinder

`FK.FiniteContactCertificate` supplies an explicit finite Bernoulli-$1/2$
cylinder of mass exactly $1/64$ containing real alternating-contact geometry.
Three open positive-ray bonds yield a nonempty `PrimalAlternatingContact` in the
row-zero public grid box. Three separate horizontal bonds at $x=-1$ are closed,
yielding three open north steps in the actual complementary dual, packaged as
`ShiftedDualAlternatingContact (-2,-1) ω 1 2` in a separate positive-height
box. These different frames are not relabelled as one collision event.

The common event has exactly six distinct prescribed coordinates; arbitrary
Boolean patterns at half have product mass $(1/2)^{|F|}$. Its positivity and the
real path-support bounds are proved, not estimated via actual graph data. `rayConfig` belongs to it and is an actual CriticalCoexistence witness at
a point, not a conclusion that every member of the cylinder coexists or that
there is positive coexistence probability. Arbitrary finite patches also have
positive patched-ray cylinders with such existential witnesses, carrying no
positive-model stationarity requirement.

This is a useful finite contact computation, not a robust all-box arm, a
positive-mass root cluster event, a critical nonpercolation result, RSW, root
zero/one threshold conclusion or FK phase. It complements the precise robust-
straight-ray nullity: bounded contact can be positive even though full literal
robust arms are Bernoulli-null. See
[the finite mixed-contact guide](FINITE-CONTACT-CERTIFICATE.md).

## Constant maximum-rate refresh is not FK-invariant

`FK.MaxRateRefreshObstruction` computes the literal two-vertex/two-parallel-edge
free FK model at $q=p=1/2$. All-closed has weight $1/16$; each of the three
other configurations has weight $1/8$. Thus $Z=7/16$, and the distinguished
first edge has normalized open mass exactly $4/7$.

An unconditional refresh using public `Glauber.edgeUpdate` at
$p'=p/(p+q(1-p))=2/3$ produces marginal $2/3$, not $4/7$, with
$2/3-4/7=2/21$. Therefore it does not leave the exact normalized finite FK law
invariant. Independently the code proves the real conditional update rate is
$1/2$ when the auxiliary other parallel edge is open and $2/3$ when it is closed,
by explicitly solving the off-edge endpoint connection. Constant maximum-rate
replacement precisely deletes that state dependence.

This is a finite quantitative obstruction to a naive stationary enhanced-FK
construction: a BBR/generic max-rate outer rewrite need not respect the FK
stationary distribution. It does not contradict the proved
`Glauber.FKBridge.fk_modifiedJump_invariant` using exact off-edge conditionals,
give any source/singleton or phase, assert that an overlay is FK, or set a
critical value. See
[the max-rate refresh obstruction guide](MAX-RATE-REFRESH-OBSTRUCTION.md).

## Cyclic literal-upper stratum total below one

`FK.CyclicLiteralUpper` computes an explicit positive simple-cycle profile.
On the complete three-vertex graph at $q=p=1/2$, with direct edge in the cycle
family and path exponent two, the actual upper rates are $5/8$ on that edge and
$2/3$ on the other two. There is no surrogate homogeneous or unknown formula:
theorem `enhancedUpperLaw_eq_product` identifies the literal configured product.

At root base $\{0,1\}$, the singleton-pair frontier event is precisely both
auxiliary open-coordinate outsiders closed, whose product mass is $(1/3)^2=1/9$.
Nontrivial higher-box orientation is not ignored: arbitrary regional source/
target choices are transported by explicit unordered-join identities into a
canonical three-edge triangle. There, failure of the unique extra vertex to
attach to base $\{0,1\}$ happens precisely for the all-closed configuration
and the direct-edge-only configuration. Their weights total $3/64$ inside
$Z=23/64$, so the full attachment event has free FK mass $20/23$.

Only the two strata containing the base can contribute, hence the literal tsum is
$1/9+20/23=203/207=1-4/207$, not one. This is a non-vacuous cyclic below-unit
obstruction complementing the two-vertex over-unit 7/6 case, not the requested
positive cactus strict-window unit-total identity. It does not decide that
infinite-cactus hypothesis, prove source-class uniqueness, refute state-dependent
Glauber invariance, or establish any enhanced phase. See
[the cyclic literal-upper guide](CYCLIC-LITERAL-UPPER.md).

## Wide crossings, ordinary-product FKG and an actual primal box junction

`FK.WideCrossing` constructs the bottom open cylinder and its exact all-open
probability $(\operatorname{ofReal}p)^{k+1}$. At ordinary Bernoulli-$1/2$ this
shows $2^{-(2k+1)}\le P(\operatorname{Cross}_{2k,k})$ for every $k$,
strictly positive but explicitly scale-dependent. It does not supply a uniform
aspect-ratio amplitude.

`FK.WideCrossingSymmetry` proves integer-origin translation covariance and exact
primal transpose without complementary variables, dimension bookkeeping
requirements included. It also specializes the public q=1 association result to
literal ordinary percolation on increasing boxes, including horizontal/vertical
crossing events.

The main geometric theorem is that any two **open primal** walks, one
left-to-right and one bottom-to-top, share a vertex in the same public box.
The vertical simple path becomes a cell chain in the enlarged box. Horizontal
open edges are lifted by the support-only configuration rather than falsely
keeping unrelated open bonds. One artificial rightward step supplies the
closed-chain crossing. Seam-zero identities, the separate top cap and careful
disjoint-support mapping then contradict disjointness. This uses the public
separation engine, not a new continuous/topological axiom or placeholder a
uniform RSW proves.

Still unproved are the rightmost-crossing/reflection/probabilistic RSW estimate,
hard-aspect amplification, block supercriticality and Harris/Kesten threshold.
See [the wide-crossing guide](WIDE-CROSSING.md).

## Connected four-wall contact with critical mass at least one quarter

`FK.OrdinaryFourWallContact` packages a new connected event. One finite-box
vertex has open paths to left, right, bottom and top wall representatives.
Nonetheless it is *exactly* the conjunction of public horizontal and vertical
crossing: one direction composes the same component, and the other obtains `z`
from the proven enlarged `CellChain` junction and splits both walks using
`takeUntil`/`dropUntil`.

The exact equality permits genuine finite-cylinder measurability and monotonicity.
Ordinary-product FKG combines the actual half-mass horizontal and transposed-
vertical bounds. Under $0<k$, $1<n$, $k\le n\le k+2$, the common-contact mass
is at least $1/4$; in particular all squares $n\ge2$ qualify. Arbitrary integer
translates give the same bound by measure-preserving bond permutations.

The four paths are not required to be disjoint and the vertex is finite, so this
is not a robust four-arm event or proof of room wide-percolation. The remaining
rightmost-crossing/reflection/RSW and block criticality inputs stay separate; no
FK source or new threshold is claimed. See
[the four-wall contact guide](FOUR-WALL-CONTACT.md).

## Exact state-dependent parallel-edge enhancement

`FK.ParallelCutsetStateDependent` proves that only first-edge enhancement has
closed certificate exactly when the other parallel edge is closed. Auxiliary
openness supplies the remaining parallel connection. In a product reference
law this exact event has probability one minus the auxiliary rate, hence the
selected enhancement is $p+(p'-p)(1-p')$. For $p<p'<1$ this is strictly
inside $(p,p')$. At $q=p=1/2$ the certificate contribution is $1/18$ and the
selected rate is $5/9$.

The explicit IID ordered pair law uses $(5/9,2/3)$ on the enhanced edge and
$(1/2,2/3)$ on its auxiliary. It is proved equal to the lower closed-cutset
pair law and invariant for the actual certificate-dependent modified jump.
The actual FK off-edge conditional refresh is also proved invariant for the
normalized FK PMF with $Z=7/16$. This does not replace constant maximum-rate
rejection with renaming: local event and invariance inputs are exact.

Independently, the actual normalized FK open marginal is $4/7$ at that edge;
one-sided comparison gives $	ext{lowerEnhanced}\preceq	ext{FK}$, not equality.
The enhanced state law and the FK state law remain distinctly identified.
All conclusions are restricted to finite two-parallel-edge FK normalization,
leaving general critical-shift and infinite-volume AG open. See
[the state-dependent theorem guide](PARALLEL-CUTSET-STATE-DEPENDENT.md).

## Explicit enhanced nonpercolation interval on the triangle cactus

`FK.ExplicitCactusGate` gives a nondegenerate original-parameter interval in the
positive enhanced gate previously only shown existentially. At $q=1/2$, choose
$p\in[43/357,21501/178499]$. The exact direct length-three decrement and its
pointwise identity target the literal cactus upper weights, not a raw stationary
overlay. At the lower endpoint, the upper law is exactly the relevant `penaltyRates`
product and effective rate $8425063573/33703180000<1/4$.

The critical convention is important: `tri pc0 = 1/4` is the effective triangle
threshold, not the number $1/4$ as a direct-bond parameter. The displayed gate's
prime $43/200$ is proved above pc0 by strict monotonicity. Along the whole interval,
the direct expression has at least this fixed decrement, while the prime law is
bounded by $21501/100000$ and effective strictly below $1/4$. Oracle external
projection then gives zero percolation mass, and the exact source upper family
is nonpercolating by a separate direct comparison.

Every actual SourceFKMeasures member has literal upper domination, ae
NonPercolating, and every compatible geometric all-region SourceDLR membership
through the existing tail Choquet and source Prop 1.8(2). It does not show
source-family uniqueness: the unit-total input remains open. No general AG or
one-instance threshold equality follows. See
[the explicit cactus gate guide](EXPLICIT-CACTUS-GATE.md).

## Real exterior path changes the source boundary specification

`FK.HighParameterBoundaryObstruction` constructs the induced one-bond box on the
square grid, opens the three other sides of its unit square in the exterior,
and proves this exactly makes the canonical exterior-component partition wired.
The constant-free rectangle partition stays free. Normalizations compute
$Z_	ext{free}=pq+(1-p)q^2$ instead of $Z_	ext{wired}=q$.
The all-open probability is prime$(q,p)$ under constant-free versus $p$ under
the detoured source convention, with $p<p'$ for interior q<1.

Consequently actual fkPMFs, measures, and global conditionalLaw at **the same
exterior** differ whenever $0<q<1$ and $0<p<1$. The supplied instance sits in
the established high-parameter window while retaining the dual identity
$\operatorname{prime}(q,p_D)=1-p$. This blocks naive pointwise specification
identification, not DLR nonuniqueness or global/class equality. Exhaustion
replacement still requires handling that explicit detour-wire behavior rather
than erasing it. See
[the high-parameter boundary guide](HIGH-PARAMETER-BOUNDARY-OBSTRUCTION.md).

## Countably carried nonpercolating dominants yield genuine source uniqueness

`FK.CountablySupportedDominator` proves a nontrivial core uniqueness theorem:
if each one of a countable family supplies ordered DLR/Markov data, and almost
all dominant samples have frequent closed boundaries somewhere in that family,
the ordered-DLR candidates are equal. Intersecting all marginal reverse-
martingale good sets lets coupled points choose appropriate fixed exhaustions.
Closed subsequences match free FK conditional masses on the cylinder, then
their limits coincide. No unit total, fixed-stage averaging, random filtration,
tail triviality, Choquet or conditional independence is required.

With a countable full-mass nonpercolating carrier instead of a fixed Dirac point,
each carrier configuration supplies an adaptive exhaustion. Ordered coupling
uses the common dominance and boundary-closure propagation. Source Proposition 1.8(2)
converts genuine members of the geometric class only. Compactness adds actual
source weak-limit existence, giving a genuine common singleton with ae
nonpercolation and all compatible source-DLR unions. This extends the finite
fixed-configuration branch not only notationally, but a whole countable class,
without arbitrary non-atomic/uncountable dominant claim.

The remaining input is the general dominant with its required regularity:
unbounded adaptive-exhaustion selection still needs more than countable good-
set intersection even though the core ordered-cylinder argument is proved.
See [the countable-dominant guide](COUNTABLY-SUPPORTED-DOMINATOR.md).
[the four-wall contact guide](FOUR-WALL-CONTACT.md).
[the wide-crossing guide](WIDE-CROSSING.md).
(CYCLIC-LITERAL-UPPER.md).
[the max-rate refresh obstruction guide](MAX-RATE-REFRESH-OBSTRUCTION.md).
[the finite mixed-contact guide](FINITE-CONTACT-CERTIFICATE.md).
[the robust-arm degeneration guide](ROBUST-ARM-NULL.md).
(EXPLICIT-PEIERLS.md).
(LITERAL-UPPER-UNIT-TOTAL-OBSTRUCTION.md).


## Exact one-block defect on the actual infinite cactus

`FK.CactusTriangleBlock` constructs each induced cactus triangle over an edge
of the reduced-word tree and proves its finite box has exactly three bond
coordinates. Explicit graph transport gives free-FK attachment probability
$20/23$, while the actual literal upper law at $q=p=1/2$ has direct and
spoke rates $5/8$ and $2/3$, with independent attachment probability $8/9$.

Crucially, the exterior product remains present. If $F$ is its closed-frontier
mass, the theorem proves an explicit finite closed cylinder has positive
mass, $F>0$, and the exact identities
$$

 \operatorname{stratumTerm}=F\frac{20}{23},\qquad
 P(\operatorname{region}=T)=F\frac89,
$$

with correction $F(4/207)$. The strict single-block defect does not establish
any global stratum-total defect or unit total: larger strata are unknown.
The displayed parameters are not identified with the subcritical enhanced
window. No source singleton, FK DLR membership, or AG conclusion follows.
See [the triangle-block guide](CACTUS-TRIANGLE-BLOCK.md).

## Positive scale-dependent bounded alternating contacts

`FK.ScaleContactCertificate` defines four genuinely bounded arms in one
actual translated primal/cell rectangle. At every $N$, a finite explicit
cylinder forces two primal and two complementary-dual arms and has positive
critical mass. Translation/dual-coordinate support calculations give
$P_{1/2}(ScaleAlternatingArms\;N)\ge2^{-(4N+10)}$, with the ENNReal formula
using $\operatorname{ofReal}(1/2)$ raised to $4(N+2)+2$.

A finite patch of the public exact-one ray supplies a member satisfying
`CriticalCoexistence` and having both named primal contacts in its infinite
primal cluster and both dual contacts in infinite complementary-dual
clusters. This is compatibility at a witness, not positive probability of
`CriticalCoexistence`, and the four bounded arms in the other realizations
are not asserted to be infinite. The estimate decreases with scale and is
not uniform RSW, Harris, Kesten or $\operatorname{criticalProb}=1/2$.
See [the scale-contact guide](SCALE-CONTACT-CERTIFICATE.md).


## Full non-square rectangular free-limit convergence

`FK.WideRectangleGeometry` constructs the actual $2k\times4k$-cell exhaustion
based at $(-k,-2k)$. Global arbitrary-$m,n$ maps recover every represented
vertex and bond, proving nested/cofinal primal data and compatible face-centre
nesting. The exterior-wired dual boxes have genuine `NestedBox` endpoint
compatibility and source-supported external singleton boundary classes;
outward face steps witness non-star containment exactly.

Finite rectangle duality, prime-product domination and first-moment dual
nonpercolation yield the crossed wide free-DLR law. Crucially, every original
square crossed box is eventually weak-nested in a wide box with correct
cell-centre maps. This restriction holds after every strict reindexing, so
each wide cluster point is identified by the original square singleton.
Compactness then proves convergence of the **entire** arbitrary-exterior
constant-free sequence to `highPrimalStageLaw`, for $0<q<1$ and $0<p<1$ with
$4(1-p)<1$. The resulting limit class is a nonempty singleton, with optional
count-one from the separate ordinary supercritical premise.

This is not an arbitrary exhaustion, arbitrary source-boundary, or whole
`SourceFKMeasures` theorem. It does not bypass the source/free detour
obstruction, prove an AG window, infer general unit totals, or establish
Harris/Kesten. See [the wide-exhaustion guide](WIDE-RECTANGLE-GEOMETRY.md).


## Exact common high-parameter source specification

`FK.HighParameterSourceFamily` uses the all-source exact-one theorem at
$0<q<1$, $\operatorname{criticalProb}<p$ and $4(1-p)<1$ to give almost-sure
`GlobalAtMostOne` for **every** actual source-FK member. Source Proposition
1.8(2) thus puts every source law, including arbitrary source weak-limit
branches, in every compatible geometric all-region source-DLR class.

Together with the reverse union membership this establishes genuine set
equality
$$

 SourceFKMeasures=SourceDLRMeasures\;Φ,
$$

for every compatible $\Phi$, hence equality across all such conventions. The
fixed wide singleton law also belongs to their common class.

Within that framework, equality to `highPrimalStageLaw` is proved equivalent
to equality of exterior-tail trims, and source-family singleton is equivalent
to all source members sharing that trim with the selected law. These
equivalence results are not tail-agreement or uniqueness proofs. The finite
source/free detour obstruction is neither denied nor bypassed pointwise.
No enhanced window, full Theorem 1.10/1.11 or $\operatorname{criticalProb}=1/2$
follows. See [the common-class guide](HIGH-PARAMETER-SOURCE-FAMILY.md).


## Almost-sure recurrence of bounded alternating-contact blocks

`FK.RecurrentScaleContact` proves mutual independence for arbitrary pairwise
disjoint finite-support events under any independent infinite product of
probability measures. Coordinate restriction and finite-intersection
product identities establish the theorem without assuming independence of
the target arm predicates from a separate hypothesis.

On the real grid, translations spaced by twice the explicit support-column
bound make successive scale-contact supports pairwise disjoint. Every copied
finite cylinder has equal positive mass at Bernoulli `half` and forces the
same actual bounded two-primal/two-complementary-dual arms. Second
Borel--Cantelli gives almost-sure infinitely recurring controlling cylinders;
measure monotonicity transfers this to $ScaleAlternatingArms\;N$. A
countable intersection gives all scales simultaneously, in explicit
$\forall N\,\forall j\,\exists k\ge j$ form for some later translated block.

The bonds in the different bounded contacts are not asserted connected to
each other or to one fixed infinite cluster. This is not positive mass of
`CriticalCoexistence`, a fixed infinite arm, uniform RSW, Harris/Kesten or
$p_c=1/2$. See [the recurrent-contact guide](RECURRENT-SCALE-CONTACT.md).


## The exact detour-sensitive source/free bridge

`FK.SourceDetourBridge` proves that the canonical external-component
partition of a genuine embedded finite box is `freeBoundary` exactly iff no
`closeInside`-open path joins distinct box-vertex labels. The equivalence is
direct and permits infinitely many open exterior edges. The normalized global
conditional law is therefore exact free on that same exterior, and closing
edges preserves the condition.

Eventual detour-freeness yields equality of source and constant-free weak
limits and of limit existence; frequent detour-freeness selects a genuine
strictMono cofinal subsequence with exact pointwise law equality. These
consequences are obtained from explicit eventual/frequent geometric inputs,
not from nonpercolation or DLR membership. They do not discard omitted
cofinal stages gratuitously.

Independently, for $1\le q$ and $0<p<1$ the module gives full measurable
increasing-event free/source/wired sandwiches on the same exteriors and three
appropriately converging weak-limit sequences. No $q<1$ order is inferred,
and none of these limits is manufactured from nothing.

Genuine primal wide-rectangle source data are also constructed and used in
the exact bridge. On the actual one-bond unit-square grid, opening west and
east spokes leaves two open boundary edges but no southwestern/southeastern
detour. Hence a nonclosed source boundary still has exact free partition and
$\operatorname{prime}(q,p)$ all-open mass. This broadens, and does not repeat,
the prior three-sided detour obstruction. Arbitrary-source singleton and
full Theorem 5.1 remain unproved. See [the detour-bridge guide](SOURCE-DETOUR-BRIDGE.md).


## Positive-mass obstruction to naive wide-box gluing

`FK.WideCrossingJunctionObstruction` constructs for every $n>0$ a horizontal
crossing of the left half-square (on its bottom), one of the horizontally
translated right half-square (on its top), and a vertical crossing of the
whole wide box (on its far-right wall), but no wide horizontal crossing.
Full classification of open-bond endpoints and reachability from either kind
of left-wall point proves the non-inclusion exactly on actual grid bonds.

The imported planar horizontal/vertical junction is not contradicted: it has
specific cell-chain/separation structure absent from the naive three-event
premise. In particular, a vertical crossing somewhere in the wide box can
join only the right-hand segment, so it need not touch the selected left
component.

New support-local translation lemmas prove shifted crossing measurability
and monotonicity. Two applications of genuine ordinary-product FKG and three
public critical $1/2$ crossing bounds give premise mass $\ge1/8$ for
$n\ge2$. Hence this is a positive-probability geometric missing selection,
not a null exception or mass-escape argument. It rules out only the stated
naive inclusion; no rightmost/reflection/RSW/Harris/Kesten claim follows.
See [the wide-junction obstruction guide](WIDE-CROSSING-JUNCTION-OBSTRUCTION.md).


## Disagreement clusters and an explicit interchange interface

`FK.DisagreementClusters` opens exactly disagreements of a lower candidate
pair. These coordinates are open in any common upper configuration, so upper
nonpercolation makes every disagreement component finite, configurationwise
and in full ordered-triple AE form preserving all marginals and both orders.

For finite $R$, exact involutive candidate exchange on $R$ retains the upper
sample, orders and disagreement pattern. Event transport needs only support in
$R$. If this interchange is measure preserving, exact cylinder/marginal
identities follow; all-region invariance gives candidate equality by finitely
supported measure extension. An independent doubled Bernoulli product with
Boolean join realizes exact all-region preservation and genuine order.

This is not the missing FK closed-stratum invariance. Finite disagreement
clusters alone do not imply global bounded-region exchangeability, and the
independent-join example says nothing about FK/source DLR laws. General
Theorem 5.1 remains in need of the FK weight computation. See
[the disagreement guide](DISAGREEMENT-CLUSTERS.md).

## State-dependent dynamics on finite disjoint families

`FK.DisjointParallelStateDependent` supplies the missing exact component
locality: on actual sigma-disjoint sums of parallel pairs, only a device's own
auxiliary can complete its selected connection. The singleton own auxiliary
is therefore exactly the cutset certificate, with independent reference
mass $1-r_aux$, lower rate $p+(p'-p)(1-p')$ and strict interval improvement.

The actual state-dependent ordered product invariant holds for all $p\le p'$
on a nonempty finite family. The actual normalized FK law factors under
currying at all admissible parameters and is invariant under each honest FK
refresh. At half, simultaneous selected-open masses are $(5/9)^{|C|}$ and
$(4/7)^{|C|}$ under their **distinct** lower and FK measures, with
$25/81<16/49$ realized on two devices. Nonempty-family stochastic comparison
uses actual q<1 parameters. No lower=FK, infinite-connected-device, enhanced
cactus or AG conclusion is inferred. See
[the disjoint-device guide](DISJOINT-PARALLEL-STATE-DEPENDENT.md).

## Exact isometry transport and a new same-law wide exhaustion

`FK.TranslatedWideGeometry` carries arbitrary exteriors by an explicit
outside-equivalence and proves exact normalized `map_conditionalLaw` under a
global bond equivalence. Every fixed translated wide exhaustion converges to
the pushforward selected high law, without asserting untranslated invariance.

The fixed automorphism $R(x,y)=(1-y,x)$ preserves all square-stage bond
carriers. Exact local/global $Sym2$ endpoint computations account for reversed
vertical bond orientation, and genuine `Joins` transport identifies finite
free normalized FK measures. Consequently the selected high limit is fixed
by R. The R-image of the non-square wide exhaustion then converges, from
every exterior schedule, to that same law with a nonempty singleton; the
stage-one edge bottomEdge $(-2,0)$ proves this exhaustion differs from the
original. This does not cover arbitrary isometries/aspects, canonical source
families, enhanced windows or Harris/Kesten. See
[the translated-wide guide](TRANSLATED-WIDE-GEOMETRY.md).


## Literal enhanced cactus unit totals are false at the explicit interval

`FK.CactusMidpointDefect` first constructs an actual coherent source
exterior-component convention through the nested free DLR identity. Its
members therefore have genuine canonical finite-region specifications, with
no almost-everywhere substitution of constant-free partitions. A midpoint has
exactly its two auxiliary spokes as external frontier.

On each one-spoke box, finite insertion tolerance and the alternate two-edge
path give positive off-edge connection mass. Under $q<1$, this forces
$\mu(\text{right closed})>1-p'$. If the right spoke is closed, there is no
off-left path from the midpoint, so exact FK conditioning yields
$\mu(\text{both closed})=(1-p')\mu(\text{right closed})>(1-p')^2$. This is
computed from true FK conditional laws, not assumed independence.

The literal enhanced product realizes exactly $(1-p')^2$ on the same frontier.
At the singleton base, the upper stratum term is consequently strictly less
than every canonical DLR term. Termwise stochastic comparison and unique
sum-one DLR totals prove that the upper total is strictly below one. The
interval wrapper obtains a true source weak-limit member and discharges its
dominance, nonpercolation and source-DLR conditions from the public gate.

The new result settles a previously unproved branch negatively: the
cactus-enhancement literal unit-total hypothesis is impossible for every
original $p$ in $[43/357,21501/178499]$ at $q=1/2$. It is not a counterexample
to source uniqueness, general Theorem 5.1, or another upper replacement. Any
future enhanced singleton needs an alternative common upper or valid defect
cancellation/selection. See [the midpoint-defect guide](CACTUS-MIDPOINT-DEFECT.md).


## Ordinary supercritical two-point and finite-family collision lower bounds

`FK.OrdinaryTwoPoint` constructs true measurable increasing rooted-infinite
and open-connection events on the square grid. Product FKG controls
$\theta_x\theta_y$ by the joint rooted infinite-arm mass; almost-sure
`GlobalAtMostOne` then gives inclusion in actual `OpenConnected`. Exact
automorphism measure transport, specialized to lattice translation, proves
$\theta_x=\theta_0$, yielding a distance-free two-point lower bound.
Independence of the arm events is never assumed.

A genuine Finset induction repeats ordinary-product FKG on joint rooted
infinite arms to get $\prod_{x\in S}\theta_x$ as lower bound. Uniqueness turns
joint infinitude into all-pair open connectivity, and translation reduces the
left side to $\theta_0^{|S|}$. Burton--Keane provides the at-most-one input
above the actual root pc for interior $p$.

At the explicit outgoing-block Peierls rate, the previously verified
$564911/608400$ root bound therefore controls pairwise open connection by its
square and all-pair finite-family collision by its $|S|$ power. There is no
new threshold computation or statement at $1/2$: these are strict-supercritical
corollaries, not RSW, Harris, Kesten or enhanced/source uniqueness. See
[the ordinary two-point guide](ORDINARY-TWO-POINT.md).


## Upper strengthening cannot restore cactus unit totals

`FK.CactusProductDominantObstruction` extends the midpoint defect from the
literal enhanced upper product to any stronger probability law, of arbitrary
dependence. If it dominates the literal upper, the anti-monotone singleton
closed frontier has mass at most $(1-p')^2$. True canonical-DLR finite-energy
conditionals still give strictly greater mass. With actual source weak-limit
canonical membership and nonpercolation and one strict summand, its whole
midpoint stratum series is <1.

The headline implication is limited but broad: in the explicit q=1/2 window,
no rho simultaneously dominating the literal upper **and every actual**
SourceFKMeasures member has unit stratum totals. No product/independence
assumption is needed. Independent product versions with exact closed mass
$(1-r_L)(1-r_R)$ are also proved. An alternative must dominate the source
family without dominating the old upper too. Neither existence of such a
replacement nor source nonuniqueness follows. See
[the upper-strengthening obstruction guide](CACTUS-PRODUCT-DOMINANT-OBSTRUCTION.md).

## Concrete infinitely open canonical source schedule

`FK.PicketFenceSource` constructs north rays from every permitted top vertex of
the actual wide rectangles. It proves every ray bond exterior via finite-box
endpoint geometry and classifies arbitrary open walks as trivial or one-ray.
Hence canonical source components between distinct box vertices cannot occur.
Each source conditional law is therefore literally free at all positive q and
admissible p, and the high first-moment picket sequence converges to
highPrimalStageLaw using the already proved wide convergence theorem.

The schedule is exactly different from closedExterior. Its ray components
are infinite and distinct at columns 0 and 1, giving genuine disjoint
infinite branches at every finite stage. These finite-stage branches need not
persist as several clusters in the limit. No arbitrary-source or tail-trim
result is claimed. See [the picket-fence guide](PICKET-FENCE-SOURCE.md).

## Synchronized BBR reference separation

`FK.BBRCellCriticalWindow` defines $D_{b,c}(p)=b\min(p/c,1)$ so the seed
vanishes at zero and reaches b at the actual critical c. Its pullback of the
existing BBR enhancement interval has an explicit nonempty lower endpoint in
[0,c), retaining base seed zero and activated positivity throughout. The BBR
theorem is used with the constructed synchronized parameters as actual input.

For homogeneous bonds the ordinary first marginal has zero root mass below
actual grid criticalProb while cell-enhanced has positive root mass. For FK
upper profiles, nonnegative direct decrements give weights ≤p′ and root zero
when p′<actual grid criticalProb. Independently, the exact same upper-weight
profile has positive BBR-enhanced root mass. None of these enhanced marginal
laws is called FK/source/DLR, and no general hAG/phase or pc=1/2 claim follows.
See [the synchronized BBR-window guide](BBR-CELL-CRITICAL-WINDOW.md).


## Actual sealed FK fibre interchange and exact bypass failure

`FK.DisagreementFKFibres` shows that two ambient finite FK conditional fibres
coincide with free-region FK once boundary setoids are trivial on U and no
open external label touches U, even if the exteriors differ globally. Their
independent product and Boolean-join ordered triple are invariant under the
actual public region `swapInside`, with supported-event mass equality.

Imposing no seals is genuinely different: the free triangle's direct edge
has conditional rate 1/2 under the open bypass versus 2/3,1/3 for open,closed
under no bypass at q=p=1/2. Exact normalizers 1/8 and 3/64 move the paired
point mass 1/6 to 1/3 after interchange. This rules out a common arbitrary
unsealed exterior-product swap, but is not a general DLR uniqueness
counterexample or construction for random closed regions. See
[the FK fibre guide](DISAGREEMENT-FK-FIBRES.md).

## One-enhanced-edge parallel bank: exact normalization and dynamics

`FK.DependentParallelBank` computes all shared-auxiliary detours on a finite
parallel bank. Its certificate is the all-other-closed event, so lower rate
$p+(p'-p)(1-p')^{|E|-1}$. Actual FK has one component unless all bonds are
closed, hence
$Z=q(1-(1-p)^m)+q^2(1-p)^m$ and open edge probability
$p/[1-(1-p)^m+q(1-p)^m]$ at every positive q and admissible p, including
boundary cases.

Half-parameter formulas are $(3^m+1)/(2\cdot3^m)$ under lower enhancement
versus $2^m/(2^{m+1}-1)$ under true FK: equality at m=1, strict lower for m≥2,
and $14/27<8/15$ at m=3. Genuine state-dependent lower-modified jump and
correct actual FK conditional refresh are proved separately. This is finite
one-enhanced-edge geometry, not essential enhancement, infinite volume, or
multi-enhanced devices. See [the dependent-bank guide](DEPENDENT-PARALLEL-BANK.md).

## First-height crossing/dual selection, reflection and support machinery

`FK.FirstCrossingHeight` makes the Nat.find of actual same-width open crossing
minimal. Every top-avoiding left–right walk is projected into the predecessor,
proving top contact at first successor; `Walk.toPath` gives a simple crossing.
Positive predecessor dual follows genuine finite XOR. A concrete
`topTwoOnly` example has first height two and a dual at height one.

Involutive horizontal reflection gives exact finite graph automorphisms and
mass equality of whole first-height strata. Finite box support proves
measurability, and product independence applies only to events on disjoint
deterministic coordinates, not conditional independence given a random
region. Every crossing mass has exact additivity over its first-height
strata for **any** measure.

The predecessor dual is not shown adjacent to a primal contour, which is a
height rather than an open crossing path with designated faces. Consequently
this is not uniform RSW, Kesten or planar gluing yet. See
[the first-crossing guide](FIRST-CROSSING-HEIGHT.md).


## Selected high-primal law is genuinely translation invariant

`FK.TranslatedHighParameter` proves exact normalized free FK finite-box
transport through global-edge-set-preserving vertex equivalences, using $Sym2$
endpoints and `Joins` rather than fictitious directed edge symmetry. Induced
vertex exhaustions map with actual edge carrier and normalized laws, so every
interior-rate singleton `SourceFKMeasures` member is invariant under all graph
automorphisms via a compact free-source weak limit and transport.

For the high primal stage law, crossed-DLR singleton supplies the source
extremality required by `isSourceFKLimit_of_extremal_crossed`; the real q<1
prime-subcritical source uniqueness identifies it with the unique source
member. The graph general theorem therefore transports the crossed dual.
On actual `gridAdj` bonds, both dual coordinate functions commute with every
translation, hence face crossing, complementation and all map functors give
translation invariance at $0<q<1$, $0<p<1$, $4(1-p)<1$.

Every fixed translated wide free-limit now equals the original law as a
singleton, not merely a pushforward that needs a further symmetry premise.
This still does not prove tail trim agreement or source-family singleton,
any arbitrary isometry/exhaustion result, AG/pc/Harris/Kesten, or any
Theorem 5.1/1.11 assembly. See
[the high-translation guide](TRANSLATED-HIGH-PARAMETER.md).


## Cofinal and frequent detour-free canonical source convergence

`FK.DetourFreeSourceLimits` proves that every strict cofinal subsequence with
actual detour-free selected wide exteriors converges to highPrimalStageLaw.
It uses exact source/free normalized laws at those indices and the already
proved wide convergence theorem composed with `φ.tendsto_atTop`. The other
stages have no geometric restrictions.

A convergent full sequence with this property infinitely often has the same
limit by strict subsequence selection, not by unjustified subsequence
convergence manufacture. If the property holds eventually, the full source
and free sequences agree eventually, proving full convergence directly.

Its explicit frequent-detour-free limit class is exactly the nonempty
singleton of the high law: the always-detour-free picket-fence schedule is a
nonclosed witness with every main component already proved. Actual source-DLR
or source-FK membership for the singleton at additional pc<p is inherited
from high-law membership and not constructed as a rectangular-to-induced
exhaustion WeakLimit. No tail agreement or arbitrary exhaustion/pc result is
implied. See [the detour-free limit guide](DETOUR-FREE-SOURCE-LIMITS.md).


## Sharp non-subsingleton shared-bank enhancement collapse

`FK.ParallelMultiEnhancementObstruction` formalizes an abstract sole-open
connection lemma: if an enhanced a alone connects e and all other labels are
closed, a cutset for e required to avoid enhanced a cannot be entirely closed
on that witness. On the actual parallel bank, direct other-open lemmas make
this precise for any distinct enhanced e,a. Certificate event=∅,
probabilities/cut-weights=0, and the entire lower enhanced product collapses
to Bernoulli(p), not merely an unchanged polished rate estimate.

The actual normalized FK marginal at the same p stays >p by explicit
$0<1-(1-q)(1-p)^m<1$ for interior q<1,p and normalized open formula.
Parallel multi-enhancement lower is genuinely strictly deficient. Conversely,
a subsingleton A recovers the singleton formula and positive certificate
whenever p<p'<1. The negative statement therefore identifies the precise
absence of eligible cutsets, not a general failure of essential enhancement.
See [the multi-enhancement obstruction guide](PARALLEL-MULTI-ENHANCEMENT-OBSTRUCTION.md).


## Cluster completion preserves but does not repair the cactus defect

`FK.ClusterCompletionObstruction` opens an edge exactly when its endpoints
were already openly connected. Actual countable graph measurable
`OpenConnected` gives idempotent stochastic strengthening; completed paths
can always be replaced by already-existing paths, so connectivity remains
unchanged. Regions, closed frontier, global nonpercolation, actual stratum
masses and every term/total sum therefore stay the same.

The pushforward preserves order against the same lower law and retains
nonpercolation. It also preserves exact unit-total truth (and failure). A
two-edge triangle really does become all-open though no component merges, so
this is a nontrivial law change whose invariants are precisely identified. On
the explicit enhanced interval, completion is a genuine nonpercolating common
dominant of every SourceFK member, but still cannot satisfy normalization. No
new source-DLR/convention membership is generated. See
[the cluster-completion guide](CLUSTER-COMPLETION-OBSTRUCTION.md).

## Exact projective free-forest law and source uniqueness on a sharp tree

`FK.ForestProjective` uses genuine finite free-forest normalization to prove
eventual **literal cylinder equality** with the homogeneous prime product on
every labelled-forest exhaustion. On every acyclic locally finite simple
graph, any vertex exhaustion yields its real free SourceFKLimit and therefore
actual SourceFKMeasures membership for all interior q,p.

On Ultra.G, exact algebra identifies $p=q/(q+3)$ with $p'=1/4$. The same free
law is nonpercolating at/below including equality and has positive percolating
mass above. For $0<q\le1$ at/below, ordinary upper nonpercolation is already
proved, and classical source uniqueness gives the entire `SourceFKMeasures`
equal to this constructively witnessed free law. Above threshold/nonclassical
graphs there is no such claim. This is not a general Harris/Kesten or AG
inference. See [the forest projective guide](FOREST-PROJECTIVE.md).

## Ergodic selected high-primal law via a general wandering-tail engine

`FK.HighParameterErgodicity` proves on any BoxExhaustion: measure-preserving
wandering coordinate permutation plus zero-one finite-modification tail =>
Ergodic, with no independence assumption. Invariant-event cylinder errors
are summable geometrically; shifted supports avoid every finite exhaustion,
first Borel--Cantelli gives eventual agreement, and the resulting limsup is
tail-measurable and a.e. equal to the invariant event.

Singleton DLR yields extremality and actual tail zero-one; configuration
permutation and cfgDual transport it correctly. Crossed dual singleton uses
this to zeroize tail ambiguity for the selected law. Previously proved
translation measure preservation and nonzero-lattice wandering prove ergodicity
under every nonzero translation, not merely stationarity. A full ℕ∞ cluster
count is a.e.-constant, but its value need not be zero/finite/one as far as the
new theorem shows. No arbitrary-source ergodicity, tail agreement or
threshold/dlr-main-theorem inference is made. See
[the high-parameter ergodicity guide](HIGH-PARAMETER-ERGODICITY.md).

## Common contact and common-exit blocks converge to mass one

`FK.SupercriticalBlockLimit` proves that, as $s_n$ exhausts vertices, the
CommonInfiniteContacts(s_n,k) represent exactly the existence of an infinite
open cluster at any k. Infinite root clusters have cardinal-k subsets and
cofinality places each fixed subset in s_n eventually. Full existence mass
therefore gives block mass→1 in ENNReal and real forms. Continuity from below,
not independence or FKG, is used.

BlockClusterCertificate(s,S,k) adds one ordinary z outside finite S so that
all k+1 contacts have an open route to z in the same global cluster. It equals
CommonInfiniteContacts(s,k+1) exactly, by transitivity at r. Mass also tends
to one and complementary real mass to zero for arbitrary finite ambient
blocks S_n. Ordinary criticalProb<p uses ReferenceBaseline; actual centered
squareWindow cofinality is computed. These are not crossing RSW or critical pc
statements. See [the block limit guide](SUPERCRITICAL-BLOCK-LIMIT.md).


## Actual finite stopped-FK interchange and conditional assembly

`FK.StoppedFKAssembly` proves an exact global theorem for finite independent FK
product–join laws. If a selected region has no upper-open external label
incident with it and both boundary setoids are free inside, order passes seal
to both lower configurations. Actual FK weight factorization is own exterior
mass times common free-region weight; regional exchange permutes the two
common factors with own exteriors retained, so the normalized PMF and joint law are
invariant under adaptive `swapInside`. Canonical outer open cluster has the
required frontier, including arbitrary labelled multigraphs.

Because dominant and stopped masks are invariant, complete history restriction
has the same invariance. That yields the full historyCond law identity, not
only at null fibers but attained ones too. On cylinders inside the selected
region, second/first event swapping and normalized conditional mass equality
lead to actual joint condExp equality and the public
`CofinalJointStoppedAgreement` premise.

An increasing and almost-sure edge-cofinal family then gives equality of the
two finite FK sources by the public finite assembly theorem. The upper seal,
two free setoid assumptions, product–join independence and cofinality are not
weakened. A free/wired disjoint-sum realization is not exchangeable under full
source swap, though it admits the regional interchange, proving the new
conclusion really lives in stopped structure. No arbitrary nonpercolating
dominant, ordinary main-source inference, generic infinite-volume limit,
Theorem 5.1, or DLR singleton is claimed. See
[the stopped assembly guide](STOPPED-FK-ASSEMBLY.md).


## Actual attached primal/dual contour and refined first-height strata

`FK.FirstCrossingContour` proves the projection dichotomy: a top cut is present,
or every projected left/right walk vertex remains predecessor-left-reachable.
The latter would contradict firstness, so a real top dart at hCut appears.
Lifted collapsed cut walks correctly distinguish bottom-to-top from
 top-to-top arcs, using a remembered starting exterior row, not an invalid
common collapsed endpoint.

The first-height attachment contains a simple primal crossing, one of these
top darts and a closed-cell dual path ending exactly at dualLo of that dart,
with genuine finite-grid face incidence. The separately proved predecessor
DualBoxCrossing is not silently claimed to be that attached contour.

A finite maximizer picks a rightmost attachment column; maximality is built
into AttachedStratum so their disjointness is real, not just arbitrary
existence components having duplicate states. Sum of their mass for every
measure reconstructs the first-height total. Finite support yields ordinary
off-support product—again not random-region conditional independence.
Reflection regenerates the principle but is not called pathwise equivariance.
A concrete `topTwoOnly` case is provided. No RSW/Harris/Kesten/pc/DLR
conclusion is made. See [the attached-contour guide](FIRST-CROSSING-CONTOUR.md).


## Full-source exclusion and directed comparison obstruction for BBR overlay

`FK.BBRSourceObstruction` uses the upstream nonpercolation of exact upper
Bernoulli p' to force zero GLOBAL percolation for every actual SourceFKMeasures
member when 0<q<1, 0<p<1 and p'<criticalProb. The ordinary stochastic transfer does not require uniqueness or tail
agreement.

Independently, total-mass-one bbrEnhancedBondLaw has positive GLOBAL
percolation mass whenever genuine BBR theta at bridgeAtOrigin is positive,
because BBR root-event positivity transmits through inclusion. Positive
overlay therefore is NOT source FK at the same parameters. More strongly, an actual source-FK law cannot dominate the overlay on
increasing events: stochastic order would force positive percolation mass
below a measure-zero source member, a contradiction.

The synchronized interval has nonvanishing source weak-limit existence and
exact-prime base profile positivity simultaneously, excluding its own overlay
and all corresponding dominations. This makes normalized BBR distinctiveness a
mechanism membership/comparison result, not a proof that no mechanism can
produce enhanced FK percolation elsewhere. See
[the BBR source obstruction guide](BBR-SOURCE-OBSTRUCTION.md).


## Off-critical exact-one primal/complementary-dual coexistence

`FK.OffCriticalCoexistence` identifies full mass of `CriticalCoexistence`
with positive root probability at p on the primal and at sigma p on the
actual face-dual. Positive on both complements leads by separate positive-
root exact-one results and genuine dual product map to almost-sure joint
exact-one. Vanishing on either side makes coexistence null. Therefore each
interior mass is 0 or 1, characterized exactly by both root rates versus their
zero conditions.

For $p_c<\min(p,1-p)$, mass is one; if min<pc it is zero. These come from
ordinary criticalProb baseline, not from assuming ordinary pc=1/2. At any
non-centre interior p, full coexistence implies primal and dual roots positive,
hence pc≤p and pc≤compl p, which gives strict pc<1/2 because min<1/2.

The explicit x=(pc+1/2)/2 proves the converse, using separately checked
pc<x<1/2 and pc<1-x. Hence off-centre coexistence↔pc<1/2. Conditional
corollary: excluding all such positions proves 1/2≤pc. Boundary at p=half or
min=pc is left to the root characterization and not advertised settled. No
FK/source, RSW, Kesten or critical-not-percolating statement follows. See
[the off-critical coexistence guide](OFF-CRITICAL-COEXISTENCE.md).


## The projective free tree law has distinct infinite clusters in its supercritical phase

`FK.ForestSupercriticalClusters` gives rigorous two-child branches with parent
closed. Exact product factorization keeps closed-parent and descendant
and descendant supports are kept separate, while different first letters ensure
independent joint probabilities. Two-class subfixed survival bounds give every
forward vertex positivity above homogeneous 1/4, so both branches coexist with
positive product probability.

Common-ancestor paths in the root-reduced-word geometry must pass the root,
and consequently use the closed parent. Thus the derived infinite clusters
cannot be joined by any open path. This is the full ordinary `TwoInfiniteClusters`
event. It upgrades the previous positive percolation statement to a genuine
non-GlobalAtMostOne counterexample for that particular projective source law
when p'>1/4, equivalently p>q/(q+3), without asserting exact-two/constant
counts or uniqueness/nonexistence for other sources. The class belongs to actual
SourceFKMeasures constructively. See
[the separated tree cluster guide](FOREST-SUPERCRITICAL-CLUSTERS.md).

## Mandatory unenhanced edges allow positive nonparallel enhancement

`FK.NonparallelMultiEnhancement` develops exact bypass and mandatory-edge
certificates. With connection precisely ηf∧ηg and f enhanced but g not, any g-
open witness permits no eligible closed remaining cutset, so g-closed is both
necessary and sufficient. More generally if g is mandatory for failure on close
and all-open connects under A=allButGEnhanced, an attempted cutset lies in {g},
and if g is current open it must be empty, contradicting hKall.
Positive increment persists rather than collapsing on enhanced count.

At a real free triangle enhanced pair {0,1}, nonparallel endpoints have separate
right premises. Both off-connection events force the unenhanced third edge, so
at half both certificate probabilities are 1/3 and lower rates 5/9. Actual
direct finite-free FK enumeration gives open-edge masses 14/23, hence lower
5/9<14/23 and distinct laws. No general essential-window claim follows.
See [the nonparallel enhancement guide](NONPARALLEL-MULTI-ENHANCEMENT.md).

## Overlap junctions and additive critical crossing lower bounds

`FK.OverlapCrossingGluing` constructs horizontal crossings from two real
horizontal boxes and their common vertical overlap. Two planar box junctions
select vertices on that vertical path, concatenating with the horizontal
crossings once all supportive maps/traces are retained. Ordinary-product FKG
then bounds width three by $c^2/2$ from conditional width-two lower c, without
assuming independent sub-blocks.

The easier easy-orientation shared vertical estimate ≥1/2 at height<=width
gives unconditional two-column extensions $c^2/2$. In particular square c=1/2
gives 1/8 at square+2; iterating explicitly proves
P_half(Cross(n+2m,n)) ≥ (1/2)^(2^(m+1)-1) for every n≥2. This new additive
orthogonal family is valid at every parameter as soon as crossing lower h is
supplied; it is still not uniform multiplicative RSW because width change is
additive and the rate constants vary with m. Nonempty finite-coordinate event positivity
at genuine interior Bernoulli rates yields exact off-attachment conditioning
and off-support FKG, not conditional independence given random contours.
See [the overlap gluing guide](OVERLAP-CROSSING-GLUING.md).


## Anchored external arms on supercritical block certificates

`FK.AnchoredBlockLimit` constructs, from any infinite open cluster on a
locally finite graph and every k, a finite internally open-connected hull
containing k+1 chosen contacts, an open boundary attachment, and a last-exit
infinite suffix using no edge incident to the hull. Two independent monotone
cofinal contact/outer exhaustions make these certificates exactly exhaust
`HasInfiniteCluster`. Consequently their mass tends to one under full-mass
existence, and their real complement vanishes for a probability measure.

For each fixed hull and attachment, finite incidence-supported near-field and
complementary exterior-arm coordinates are disjoint, so ordinary Bernoulli
product measure gives exact factorization. Countable decomposition selects a
fixed positive-mass hull/attachment from positive existential mass; above the
existing ordinary threshold both factors are positive. This is not a product
formula after adaptive selection, a quantitative RSW bound, cluster uniqueness,
FK-source/DLR or critical-point statement. See
[the anchored block guide](ANCHORED-BLOCK-LIMIT.md).

## Selected high-primal at-most-one without primal supercriticality

`FK.HighParameterCountWindow` makes the selected crossed dual a genuine
source-FK member through extremal crossed-DLR, identifies it with the
classical prime-subcritical nonpercolating dual source, and proves the exact
dual pushforward of `highPrimalStageLaw`. The completed direct planar
implication therefore supplies a.e. primal `GlobalAtMostOne` using only
0<q<1, 0<p<1 and 4(1-p)<1, not ordinary criticalProb<p.

The old selected-law finite-energy DLR closure can now be replayed without
that supercritical premise. It yields the selected law's membership on every
supplied induced exhaustion and every compatible geometric source convention,
together with selected-law extremality from tail zero–one. Combining at-most-
one with the existing selected-law translation ergodicity forces its constant
infinite-cluster count into {0,1}. It does not choose between zero and one,
make other source laws extremal, identify arbitrary source tails, or prove a
source singleton/main paper theorem. See
[the high-parameter count-window guide](HIGH-PARAMETER-COUNT-WINDOW.md).

## Shared-latent dependent stopped mixtures

`FK.DependentStoppedMixture` proves that every PMF mixture inherits adaptive
regional interchange from its components, with the same latent index shared
by both candidates and no conditional-independence assumption. This gives
normalized complete stopped-history invariance, enclosed-cylinder candidate
agreement and the `CofinalJointStoppedAgreement` premise under the actual
measurable-selection and componentwise-invariance hypotheses.

A three-disconnected-one-edge FK model at q=p=1/2 realizes this beyond
independent product–join coupling: a shared latent middle boundary co-varies
between candidates, while left free and exterior free/wired conventions stay
fixed. Exact all-open marginal masses 7/27 and 7/36 give independent product–
join mass 49/972, whereas actual joint mass is 25/486, an excess of 1/972.
Full candidate exchange fails while sealed/free left interchange survives.
The model remains a finite mixture, not a single FK law, arbitrary dominant,
cofinal exhaustion construction or general Theorem 5.1 conclusion. See
[the dependent stopped-mixture guide](DEPENDENT-STOPPED-MIXTURE.md).


## The two-rate tree critical corner is decided

`FK.AGTree.TwoRateCorner` observes that at activation rate one every activation
coordinate is open after a countable almost-everywhere intersection. Alternating
the two activation letters gives a genuine reduced-word ray whose arbitrary
finite prefixes are `ChainOpen` from the root. Hence the root forward cluster
and the actual `Perc` event have probability exactly one, at arbitrary base
rate; in particular the formerly omitted critical point (b,s)=(0,1) is decided.

Combining this with the existing subcritical/supercritical and positive-base
critical results gives `percolation_pos_iff_two_rate`: positive open percolation
holds exactly for D>1 or D=1 and b=0, with D=2b+s+4bs. The full tree parameter
square is therefore decided. This removes one model-specific exception but does
not supply a new general enhancement, bounded-range hAG, FK/DLR, lattice or
paper-level result. See [the full-activation corner guide](AG-TWO-RATE-CORNER.md).


## Unequal-width gluing improves additive critical crossings

`FK.SquareExtensionGluing` removes the equal-width restriction in the actual
open-walk overlap junction. In its concrete square extension, the translated
vertical strip reaches the current wide box's right wall and the added square's
left wall. Two genuine planar path junctions therefore join ONE existing wide
horizontal, an added square and that vertical into Cross(k+2,n), with every
integer embedding bound checked.

Ordinary-product FKG supplies the two auxiliary factors 1/2 at criticality, so
a known lower bound c improves by c/4 after two added columns. The new bound is
P_half(Cross(n+2m,n))≥(1/2)^(2m+1) for n≥2, replacing the previous exponent
2^(m+1)-1. At n+4 it gives 1/32 rather than 1/128. At parameter aspect three it
gives (1/2)^(2n+1), which still vanishes with n and is not uniform RSW. No
random-contour independence, block supercriticality, pc=1/2 or FK/source
conclusion is used. See [the square-extension guide](SQUARE-EXTENSION-GLUING.md).


## General-source dual domination enlarges the high-primal window

`FK.GeneralSourceHighWindow` applies the empty-device source comparison to any
actual source-FK law μ and dualizes Ber(p)≼μ to dual(μ)≼Ber(1-p). The proof is
the general source comparison and complement order reversal, not an application
of the selected law's dual pushforward. When 0<q<1, 0<p<1 and 4(1-p)<1, first-
moment nonpercolation of the complementary product therefore makes every such
dual nonpercolating. The completed signed-grid geometry gives EVERY source law
a.e. primal GlobalAtMostOne, with no criticalProb<p input. Source compactness
provides an actual nonvacuity witness.

Source Proposition 1.8(2) then places every source law in every compatible
all-region source-DLR class. Hence the total source family equals each such
class, two compatible conventions have the same class, and equality with the
selected high law is equivalent to exterior-tail-trim equality on any supplied
induced exhaustion. Strong singleton uniqueness is equivalent to all source
laws sharing that trim, still unproved. Primal existence and the zero/one branch
outside p>criticalProb remain open; no arbitrary dual FK law is identified.
See [the general high-window guide](GENERAL-SOURCE-HIGH-WINDOW.md).


## Reversed square-grid planar global uniqueness

`FK.DualGlobalUniqueness` computes gridCrossEquiv² as translation (-1,-1) and
constructs general graph-automorphism invariance for nonpercolation and at-most-
one. Double complementation therefore returns only a translated copy, which is
handled explicitly rather than suppressed. Applying the signed-grid theorem to
the complementary configuration proves that primal NoInfiniteOpenCluster gives
complementary dual GlobalAtMostOne, and discharges the existing reversed-pairing
predicate. All-closed primal/all-open dual proves nonvacuity with an actual dual
infinite cluster. This is configurationwise reverse geometry, not existence,
coexistence, source uniqueness, pc evaluation or numbered-theorem completion.
See [the reverse uniqueness guide](DUAL-GLOBAL-UNIQUENESS.md).

## Forced-axis Peierls tails improve the explicit ordinary upper bound

`FK.PeierlsTail` replaces the full-shell subtraction by a geometric tail after
forcing axis 0..N open. The shell's distinguished positive-axis point proves
all shell cardinalities are >N. The exact tail T_N has ratio T_N/p^(N+1)→0 when
0≤r<p and ||r||<1, yielding positive site-root mass. At shell coefficient 169,
existing bond-site transport gives positive ordinary bond-root percolation at
sqrtRate s for s>169/170 and almost-sure GlobalExactlyOne for s<1. Taking the
open interval down to its boundary proves pc≤sqrt(169/170), strictly smaller
than sqrt(2703/2704)=old explicitBondRate. No positivity at the endpoint is
asserted, nor pc=1/2, critical nonpercolation, RSW or FK enhancement. See
[the forced-axis Peierls guide](PEIERLS-TAIL.md).

## Positive-mass anchored blocks recur spatially

`FK.AnchoredBlockRecurrence` proves recurrent orbit events measurable and exactly
invariant. Poincaré recurrence makes their mass positive and ergodicity makes it
one, with no independence between nonlocal visits. Exact automorphism covariance
covers connected contacts, the attachment and the exterior arm avoiding every
core-incident edge. A forward orbit visit is hence an inverse-power translated
anchored certificate. Above ordinary pc, positive seed selection and every
nonzero square-grid translation yield almost-sure arbitrarily late translates.
Different arms may overlap: no separation, positive density, joining, RSW or
coarse-grained percolation follows. See
[the anchored-block recurrence guide](ANCHORED-BLOCK-RECURRENCE.md).

## Nonbacktracking first moments give pc≥1/(d−1)

`FK.PcPred` proves that the predecessor is an already visited neighbour after
every nonempty self-avoiding prefix, so at most b extensions remain under a
b+1 degree bound. Walk lists satisfy (b+1)b^n and the arm mass is at most
p(b+1)(pb)^n, without pretending path events are independent. Geometric decay
for pb<1 yields 1/(d−1)≤pc and square-grid 1/3≤pc. The Bernoulli q=1 law is
nonpercolating for 3p<1. The existing upper-root source theorem extends to
3*upperRateNN<1 (prime for interior q<1), with actual source singleton and
nonpercolation at q=1/2,p=1/6 where prime=2/7. This is a first-moment estimate,
not sharp/exponential subcritical, pc=1/2, Harris/Kesten or AG. See
[the nonbacktracking guide](PC-PRED.md).


## Quantitative nonmonotone stopped-interchange reduction

`FK.QuantitativeStoppedMixture` shows the selected enclosure event is exactly
interchange-invariant and swaps second into first cylinder there. The remaining
outside masses are bounded by nonenclosure with coefficient one; if the swap is
only approximate, an additional enclosed pushforward defect is explicit and a
uniform TV error ε yields residual+ε. Exact interchange gives residual alone,
verified sharp by a one-bit Dirac example. Original-marginal versions are proved.

Residual and error tending to zero identify a fixed cylinder without monotone
regions or pointwise cofinality. Vanishing residual for every finite support and
zero/vanishing defect identify the full candidate measures. Shared-latent finite
PMF mixtures inherit this from componentwise invariance. This advances the
analytic target for adaptive FK region work, but does not construct those
regions, establish residual-vanishing, control a genuinely approximate defect,
or complete arbitrary-dominant Theorem 5.1 or any main paper theorem. See
[the quantitative stopped-mixture guide](QUANTITATIVE-STOPPED-MIXTURE.md).


## All-source dual exact-one in a controlled primal window

`FK.SourceDualExactWindow` reverses the source upper comparison to
Ber(1-upperRateNN)≼dual μ for every source law at 0<q<1 and interior p. Upper
primal nonpercolation makes dual(μ) at-most-one through the new reverse planar
theorem. Nonzero root probability for the complementary lower dual product
forces existence under dual μ, hence exact-one. This is not identification of
that pushforward with dual FK/DLR; it is a stochastic phase statement only.

The prime-rate window 3p'<1 and sqrt(169/170)<1-p' discharges both halves using
nonbacktracking and Peierls. At q=1/2,p=1/1000, p'=2/1001 and the dual rate is
999/1001, making the theorem fully explicit; source singleton and primal
nonpercolation there combine with dual exact-one. General singleton, coexistence,
criticality and Theorem 1.11 are not inferred. See
[the all-source dual-window guide](SOURCE-DUAL-EXACT-WINDOW.md).

## Axis-mass cancellation improves the Peierls upper estimate again

`FK.PeierlsScaledAxis` evaluates each forced-axis/all-closed-shell event exactly:
empty on intersection and product probability on disjoint coordinates. Thus the
bad mass is bounded by p^(N+1)T_N rather than T_N. Cancelling the common positive
axis probability gives theta0≥p^(N+1)(1-T_N), so convergence ||r||<1 alone
supplies positivity; no r<p comparison is needed.

At shell coefficient 169 this gives site positivity for 168/169<s, ordinary bond
root positivity and almost-sure GlobalExactlyOne on the corresponding open
sqrtRate window, and pc≤sqrt(168/169)<sqrt(169/170). This is a strict improvement
in the same coarse-shell route, not an endpoint or Harris/Kesten statement.
See [the scaled-axis guide](PEIERLS-SCALED-AXIS.md).


## Exterior first-height caps factor with exact p³ mass

`FK.FirstCrossingExteriorCap` constructs two exterior risers and one roof above
every selected column's top dart. All three bonds are distinct and outside the
whole attachment box, so actual Bernoulli support independence gives stratum cap
mass p³; capped rightmost-column strata remain disjoint and sum with the same
factor. The capped event is included in FirstCrossingHeight and has exact p³
conditional formulas on positive stratum or whole event. The top dart plus cap
is an actual length-four closed walk, not a claimed simple cycle. A patch of
topTwoOnly on those external coordinates proves nonvacuity. No arbitrary random
contour resampling, RSW, pc or FK theorem is inferred. See
[the exterior-cap guide](FIRST-CROSSING-EXTERIOR-CAP.md).

## Two-rate finite-level extinction is the least nonnegative fixed point

`FK.AGTree.TwoRateIteration` explicitates the actual class survival recursions
with offspring counts (2,2) and (3,1), and the root recursion with (3,2).
Extinction at level n is the nth iterate of the two-type offspring generating
map from zero. Monotone level limits recover actual extinction. Any nonnegative
fixed point dominates all finite iterates, so actual extinction is the least
nonnegative fixed point. Complementing gives greatest actual survival among
fixed points bounded above by one; supercritical all-extinct remains possible.
Root infinite-time equations are included. No closed-form survival, rate, FK or
grid theorem is claimed. See [the iteration guide](AG-TWO-RATE-ITERATION.md).


## Upper-frequency lower bound for anchored blocks

`FK.AnchoredBlockDensity` defines actual orbit visit card/n and its limsup in
ENNReal. Two Birkhoff-sum identities bound adjacent averages by one another plus
n⁻¹, giving exact invariance of upper frequency. Measure preservation makes each
nonzero finite-time average's integral μA; bounded reverse Fatou supplies
μA≤∫upperFrequency. A first-moment lemma gives this inequality on positive mass,
and ergodicity upgrades its invariant set to full measure. No pointwise limit is
assumed.

Every positive event consequently has positive upper orbit frequency almost
surely. Above ordinary pc, a deterministic anchored seed has upper translation
frequency lower-bounded by its actual positive Bernoulli mass along every nonzero
grid vector. This is not full density, separation, joining or coarse percolation.
See [the density guide](ANCHORED-BLOCK-DENSITY.md).


## Exact residual 1/9 for a random sealed/free FK region

`FK.OpenRegion` selects the entire left summand when dominant e0 is open and the
empty region otherwise. It proves sealing and freeness, with singleton enclosure
exactly at dominant e0 open. Actual disjoint-sum FK restriction and independent
product–join rectangles identify failed singleton enclosure with two closed left
coordinates.

At the existing q=p=1/2 shared-latent three-component model, componentwise
normalized FK factorization gives exact component and mixed interchange under
this new region. Both left closed masses are 1/3 in every latent regime, so the
component and mixed residuals are exactly 1/9. The resulting coefficient-one
left-open cylinder bound is explicit, global interchange defect is zero, and the
residual is nonzero. Hence this discharges a genuine finite instantiation but
does not satisfy residual-vanishing, identify full marginals, or prove general
Theorem 5.1. See [the open-region guide](OPEN-REGION.md).


## Four-block square closures sharpen the first-moment window

`FK.PcSquareFour` uniquely decomposes self-avoiding lists at every prefix by
`walkLists_add`. After any incoming grid direction there are 81 nonbacktracking
four-step codes, with six square closures filtered, yielding a kernel-checked 75.
The real extension maps into this finite family. Hence at most 4*75^k lists occur
at 4k+1, with arm bound 4p(75p^4)^k.

Consequently 75p^4<1 forces root nonpercolation, and grid pc≥339/1000>1/3. The
same zero-upper-root source theorem widens total source singleton/nonpercolation
and GlobalAtMostOne to 75*upperRate^4<1, with the prime form for q<1. At
q=1/2,p=169/831, prime=169/500 satisfies the new inequality and violates the
old 3prime<1, so full source singleton there is genuinely new. This remains a
block first-moment estimate, not connective constant, endpoint, sharp threshold
or main theorem. See [the four-block guide](PC-SQUARE-FOUR.md).


## Sharp two-period one-shot enhancement on an alternating tree

`FK.AlternatingOneShot` retains class-zero children at the root and the opposite
class elsewhere, building a genuinely new independent-product model on real
Ultra.G coordinates. Class zero has two class-one children and class one three
class-zero children. Actual disjoint-block failure products and class induction
give x=1-(1-sy)^2 and y=1-(1-px)^3.

Recursion and explicit sub-fixed point constructions show global AltPerc is
positive iff 6ps>1, including global zero at criticality. The all-open
configuration supplies an actual infinite component at every vertex, not global
connectedness. An actual independent bond/activation law puts mandatory
unenhanced rate p on class zero and independent per-edge OR activation on class
one, with exact map to law(p,p+(1-p)δ).

At p=1/3 the zero-activation mean 6p²=2/3 gives nonpercolation; δ=1/2 makes
effective class one 2/3 and the mean 4/3, giving positive percolation. This is a
new strict reference comparison without parallel banks, not original two-rate
substitution, FK/DLR, general hAG or a paper-level theorem. See
[the alternating one-shot guide](ALTERNATING-ONE-SHOT.md).


## Kolmogorov zero–one and fixed-vertex phases for the alternating tree

`FK.AlternatingZeroOne` proves that a finite ambient coordinate change leaves
AltPerc unchanged even after the deterministic KeepEdge mask. The reduced-word
Perc/HasInfiniteCluster bridge agrees exactly, so inhomogeneous finite-cylinder
independence gives a zero–one law. Positive supercritical mass is upgraded to
one: 6ps≤1 yields zero and 6ps>1 yields probability one, including the OR form.

The same explicit two class sub-fixed points give positive infinite-cluster
probability at each class representative, and class/root identification makes
that true at every fixed vertex with exactly the same threshold. No automorphism
or retained-forest transitivity is used. There is no fixed-point probability
formula, simultaneous all-vertex percolation, cluster uniqueness, FK or paper-
level conclusion. See [the zero–one guide](ALTERNATING-ZERO-ONE.md).


## First-height exterior caps are simple four-cycles

`FK.FirstCrossingExteriorSimpleCycle` unfolds the canonical cap detour and proves
all four vertices distinct, giving a genuine path rather than merely a walk. It
also exhausts unordered-edge equality cases to exclude the horizontal base from
all three exterior detour edges, with reverse orientation handled separately.
`Walk.cons_isCycle_iff` thus gives an actual IsCycle of length four at either
top-dart orientation, and every capped first-height realization contains one.
The previous p³ mass theorem is unchanged and no RSW, FK or criticality assertion
is added. See [the simple-cycle guide](FIRST-CROSSING-EXTERIOR-SIMPLE-CYCLE.md).


## Repeated open FK regions have vanishing residual

`FK.RepeatedOpenRegion` builds any-open/empty whole-left sealed/free regions.
Every left label is enclosed if any trigger opens, enclosing every nonempty
finite left support exactly as by a singleton. Failure of enclosure requires
both candidates to be all-left-closed. Actual sigmaDisjointSum FK factorization
gives each such mass (1/3)^n; independent joins and shared-latent averaging
leave exact residual (1/9)^n.

Normalized component interchange is proved and the shared mixture has zero
interchange defect. Enclosed masses agree exactly and every arbitrary left-
supported cylinder has discrepancy at most (1/9)^n, tending to zero. These
limits explicitly use growing finite graphs and labels; no fixed-space measure
equality, exterior cylinder, infinite-volume DLR or full Theorem 5.1 follows.
See [the repeated-region guide](REPEATED-OPEN-REGION.md).

## Scaled-axis Peierls bound transports into the all-source dual phase

`FK.SourceDualScaledAxisWindow` proves all-source dual exact-one with
3p'<1 and sqrt(168/169)<1-p', using the known upper nonpercolation and lower
existence decomposition. The separator sqrt(168/169)<338/339 makes the single
prime≤1/339 condition sufficient, including 3prime<1 automatically.

On q=1/2, prime=2p/(1+p), so every 0<p≤1/677 satisfies it. The package combines
the existing primal singleton/nonpercolation theorem with actual dual exact-one
across this closed range, including p=1/677 with prime=1/339; the old sqrt(169/170)
hypothesis is proved false there. No dual FK/DLR identification, sharp curve,
coexistence or main-theorem statement is added. See
[the scaled-axis source-dual guide](SOURCE-DUAL-SCALED-AXIS-WINDOW.md).


## Positive upper frequency of separated anchored pairs

`FK.AnchoredBlockSeparatedPairs` proves finite incidence supports are exactly
automorphism images and uses translation wandering to make a fixed core's support
disjoint from a remote inverse translate. Both complete anchored events are
measurable and increasing, so measure preservation and ordinary FKG give
μ(A)²≤μ(pair), positive for positive A. The general upper-frequency theorem
consequently gives almost-sure lower bound μ(A)² for their simultaneous pair.

Disjoint incidence supports also give exact Bernoulli product factorization of
the two finite near fields (contacts plus attachments), explicitly NOT of the
full infinite arms. Forward orbit visits map both certificates covariantly.
The supercritical deterministic seed wrapper is nonvacuous. This is no disjoint/
distinct arm, joining, frequency-limit, RSW, FK/DLR or coarse-block conclusion.
See [the separated-pair guide](ANCHORED-BLOCK-SEPARATED-PAIRS.md).


## Arbitrary finite capped riser towers with p^n mass

`FK.RiserTower` creates n fresh risers above the original cap, with injective
support disjoint from its attachment box and cap coordinates. Actual Bernoulli
independence therefore gives joint mass μ(C)p^n and exact p^n conditionals for
both the riser cylinder and enlarged joining event. Evidence positivity of the
capped denominator is discharged by a preserved patched public realization and
enlarged positive mass follows.

The vertical tower vertices are injective, yielding genuine IsPath with support
length n+1, length n, or length n+1 including the original riser, including n=0.
All bounds are finite-support only: p^n tends to zero, so no infinite arm,
uniform joining probability, RSW, FK/DLR or main-theorem implication is claimed.
See [the riser-tower guide](RISER-TOWER.md).


## Genuine selected dual/source-DLR identification

`FK.SourceDualDLRIdentification` gives a new phase membership step rather than
another comparison. For 0<q<1 and high r with 4(1-r)<1, assigning primal rate
p=dualParameter(q,r) makes the selected crossed law a real low source member and
low source family a singleton. Hence EVERY low source law actually equals that
crossed law. Dualizing forward twice yields the diagonal translation (-1,-1),
which is cancelled by the proved selected high law's translation invariance.
The map is therefore exactly highPrimalStageLaw.

Consequently every low primal source law's actual forward dual belongs to every
compatible high-rate SourceDLR class and the high source-FK family. Low source
compactness realizes the theorem. With extra sqrt(169/170)<r it has almost-sure
GlobalExactlyOne; q=1/2,r=999/1001 computes low p=1/1000 as an explicit combined
instance. This is only the selected low-primal singleton image, not arbitrary
high-source uniqueness or tail agreement, finite-rectangle assembly, general
strong planar uniqueness or Theorem 1.11. See
[the selected identification guide](SOURCE-DUAL-DLR-IDENTIFICATION.md).


## Six-block first moments reach pc≥350/1000

`FK.PcSquareSixCodes` uses 16 disjoint two-step prefixes, four incoming
orientations and separately kernel-evaluated 256-suffix families to obtain 543
valid six-displacement codes for every incoming direction. The filter captures
immediate reversals and all four-/six-edge closures, including those through the
predecessor.

`FK.PcSquareSix` proves actual six-step extensions are covered by whole-path
Nodup rather than only a presumed loop enumeration. Consequently
Arm_{6k+1}≤4p(543p^6)^k, root nonpercolation for 543p^6<1 and grid
pc≥350/1000, strictly above 339/1000. Actual source singleton/nonpercolation/
GlobalAtMostOne follows for 543*upperRate^6<1, with the prime form for q<1.

At q=1/2,p=7/33, prime is 7/20. The six-block mass 0.998178234375 is below one
while 75*prime^4 fails, establishing a new full-source singleton example. This
is not an evaluated connective constant, endpoint, pc=1/2, DLR or main-theorem
claim. See [the six-block guide](PC-SQUARE-SIX.md).


## Exact dual preimage determines a high singleton condition

`FK.HighSourceDualPreimage` strengthens the above selected identification into a
complete inverse-image computation. For any arbitrary high-side law whose
actual dual belongs to the low-primal source family, applying the low forward
identification twice and using translation injectivity forces it to be the
selected high law. The selected crossed law gives the reverse witness. Hence the
whole dual preimage is exactly {highPrimalStageLaw}, not merely its intersection
with source laws.

Intersecting with the high source family gives a genuine dual-compatible
singleton. Unrestricted high-family uniqueness is then equivalent to the precise
missing condition that every high source law has actual dual in the low source
family. That clause is still unresolved, and no arbitrary-high tail agreement or
bounded-rectangle transport is asserted. See
[the dual preimage guide](HIGH-SOURCE-DUAL-PREIMAGE.md).


## Scaled dual source-DLR identification and a cross-cap fork

`FK.SourceDualScaledDLRIdentification` combines exact low-prime singleton
nonpercolation with the actual selected dual identification. Under
4(1-r)<1 every low source law dualizes into both high source-DLR and source-FK;
scaled-axis Peierls also gives GlobalExactlyOne. At q=1/2,r=338/339 its low
primal is 1/677, adding DLR/FK to the old explicit phase endpoint while the
older sqrt(169/170) hypothesis is false. See
[the scaled identification guide](SOURCE-DUAL-SCALED-DLR-IDENTIFICATION.md).

`FK.CrossCapRiserFork` proves distinct fresh left/right riser supports,
including separation from complete capped support, with exact three-piece
mass p^(3+m+n) and conditional fork mass p^(m+n). The cross-branch event is
increasing and positive, and its support cardinalizes exactly. Reverse-left/roof/
right gives an actual IsPath between branch tips, with distinct vertical lines
and no duplicate roof point; the genuine four-cycle also remains. Only finite
supported joining, not increasing capped history, disjoint infinite arms, RSW
or normalized FK is claimed. See [the cross-cap guide](CROSS-CAP-RISER-FORK.md).


## Approximate shared-latent mixtures and full alternating fixed points

`FK.ApproximateStoppedMixture` expands PMF.bind real measures and bounds actual
pushforward/absolutely summable errors by latent-weighted defects. Its stopped
result is exact residual plus weighted interchange defect, without assuming
candidate independence or exact invariance. Bounded pointwise fibre defects tend
to zero by dominated convergence with fixed PMF weights and require no uniform
latent rate. Marginal equality still needs every finite-support residual to
vanish. A fair invariant/defective Dirac example makes discrepancy=weighted defect
=total bound 1/2 with zero residual, certifying sharpness without claiming an FK
model. See [the approximate-mixture guide](APPROXIMATE-STOPPED-MIXTURE.md).

`FK.AlternatingFixedPoint` proves actual extinction iterates and least/greatest
fixed points, then classifies the full unit-square survival fixed set. The scalar
eliminated generating map is strictly convex, via increasing strictly convex
powers and a chord rule from a putative smaller fixed point to one. Supercritical
unique nonzero survival follows, and any nonzero survival fixed point must be
supercritical. Hence its unit-square set is {0,actual survival}, two points if
6ps>1 and the singleton zero at/below. No closed form or FK/general hAG shortcut is
inferred. See [the fixed-point guide](ALTERNATING-FIXED-POINT.md).


## Eight-block DFS strengthens the ordinary lower bound to 0.3538

`FK.PcSquareEight` uses a depth-bounded self-avoiding-code DFS, whose state
rejects every new vertex already visited, to reject all collisions through eight
steps, including the predecessor. Each incoming direction has exactly 4067
accepted codes, evaluated with kernel decide at default options. Generic Nodup
containment transports actual eight-step walkExtensions into that family, proven
with predecessor and current endpoint mapped by subtraction.

Consequently Arm_{8k+1}≤4p(4067p^8)^k implies nonpercolation for 4067p^8<1,
and pc≥1769/5000=0.3538>350/1000. The Bernoulli law is globally nonpercolating
in the same window, and the actual source singleton theorem transfers to
4067*upperRate^8<1 with exact prime-rate form. At q=1/2,p=1769/8231,
prime=1769/5000 and the six-block criterion fails, so the full source family
singleton is genuinely new. No connective-constant, sharp pc, endpoint or longer-
block conclusion is claimed. See [the eight-block guide](PC-SQUARE-EIGHT.md).


## Six-block exponential connectivity and finite susceptibility

`FK.PcSquareSixExponent` first handles all residue classes: Arm_n≤4p*r^⌊(n-1)/6⌋
with r=543p^6. Writing n=6k+(j+1), j<6 gives a real sixth-root bound
Arm_n≤max(1,4p/r)*ρ^n with ρ=(543p^6)^(1/6). Distance zero and small-p nonuniformity
are explicitly allowed.

Level changes per unit edge force every origin-to-x connection into the arm at
its diamond level, giving pointwise Kρ^|x|. Two integer geometric series imply
finite summability and the explicit bound K(∑z ρ^|z|)^2. This is finite real
susceptibility, not a higher cluster moment or expectation theorem.

For any q>0 p<1 with 543*upperRate^6<1, every actual source-FK member inherits
these pointwise and aggregate conclusions via the literal upper comparison for
q≠1 and the exact Bernoulli identification q=1. No new source singleton, sharp pc,
correlation length, enhanced/RSW or main paper result is added. See
[the exponent guide](PC-SQUARE-SIX-EXPONENT.md).


## Fixed-space projective realization of repeated FK regions

`FK.RepeatedOpenProjective` constructs one probability measure on
Base×LeftInfinite: baseLaw carries the exact shared latent exterior conventions
and independentPi supplies symmetric normalized free one-edge pairs. Independent
splitting and cross-reassociation plus actual fkPMF factorization prove every
finite repeatedMixedLaw n is an exact marginal of this law, not a model merely
defined by comparisons.

The infinite left interchange is measure preserving, including gated anyOpen:
dominant openness is invariant and the right block stays fixed. Prefix residuals
are exactly (1/9)^n, antitone, null in intersection and convergent on the same point.
AnyOpen has full mass. Outside AnyOpen the two candidates coincide pointwise;
inside it the proved gated swap identifies left candidate cylinders, yielding
actual equality of two infinite LEFT pushforward laws. The right boundary
conventions are unchanged and no fixed/global pointwise interchange simulation,
infinite-volume DLR, exterior/tail equality, source singleton or Theorem 5.1 is
inferred. See [the projective realization guide](REPEATED-OPEN-PROJECTIVE.md).


## Projective FK has a strict phase gap against the classical singleton

`FK.ForestStrictQShift` discharges acyclicity fully and uses the actual
ForestProjective membership interface to make freeForestLaw a normalized source-FK
member. Fixing q/(q+3)<p<1/4 puts the effective open rate above 1/4 and gives that
member positive real global percolation mass. At the very same original p, the
proved source theorem identifies the q=1 family as the free-forest singleton with
almost-sure nonpercolation.

For every 0<q<1, the midpoint (5q+3)/(8(q+3)) supplies a nonempty interval. The
literal q=1/2,p=11/56 case has effective prime 22/67 and all source and phase facts
checked. Supercritical q<1 uniqueness remains unproved, and this is no cyclic,
hAG, square-grid or main-paper claim. See
[the strict q-shift guide](FOREST-STRICT-Q-SHIFT.md).


## All-region free DLR equals crossed DLR; high-source membership still missing

`FK.HighSourceDLRTransport` proves the parameter-global identification of the
canonical exterior-component free source-DLR class on every finite induced
square-dual region with the rectangular crossed free-DLR class. Cofinal nested
stages restrict to arbitrary regions; conversely each crossed stage embeds in
the induced box on its represented vertices. Source-FK membership follows from
the proved source geometry. No low-source singleton, extremality or tail
premise is used in these containments.

For high primal parameters with 4(1-r)<1, every actual high source law has an
a.s.-nonpercolating true face dual, directly via the arbitrary-law Bernoulli
bound and ordinary first moments. Consequently high-source singleton is proved
equivalent to putting each of those duals in the explicit crossed free class.
That class-membership premise is **not** supplied; arbitrary tail agreement and
high-source uniqueness stay open. The equality of classes is not a proof that
all high duals belong to them. See [the transport guide](HIGH-SOURCE-DLR-TRANSPORT.md).

## Projective exterior nonidentification and simultaneous stopped sharpness

`FK.ProjectiveExteriorObstruction` identifies both infinite candidate-left laws
in the fixed RepeatedOpenProjective construction as exact independent products
of the normalized one-edge FK law. An exterior-only sample exchange produces a
probability law with precisely the same two left products, yet first-exterior
all-open masses 7/24 instead of 7/18, difference 7/72. The example does not
preserve the repeated ordered FK stages by assertion, is not claimed as DLR or
source, and separates a finite cylinder rather than the tail. It demonstrates
nonidentification from the left marginal alone, not failure of uniqueness under
the paper's hypotheses. See [the exterior guide](PROJECTIVE-EXTERIOR-OBSTRUCTION.md).

`FK.ApproximateStoppedJointSharpness` constructs an actual normalized three-
Dirac-fibre PMF mixture for every latent law τ on Fin 3. First mass is one,
second is τ0, nonenclosure is τ2 and weighted defect is τ1. Both the stopped
mixture bound and the actual swapped-mixed singleton defect are attained.
The numerical residual 1/6 and defect 1/3 jointly give discrepancy 1/2.
No convergent normalized FK approximation, adaptive class uniqueness or general
Theorem 5.1 follows. See [the sharpness guide](APPROXIMATE-STOPPED-JOINT-SHARPNESS.md).

## Finite circuit block and stronger ordinary connectivity windows

`FK.CrossCapCircuitBlock` adds the cap base to form a genuine four-cycle and
extends it with two fresh risers, with exactly 4+m+n bonds, exact finite product
mass and the simultaneous simple cross-cap path. Half-rate gives cycle mass
1/16 and FKG intersection lower bound 2^(-(5+m+n)); independence is not
asserted. The old fork is separated by a base-closed witness. This finite
Bernoulli block is not uniform RSW, random-contour independence or an infinite
arm. See [the circuit guide](CROSS-CAP-CIRCUIT-BLOCK.md).

`FK.PcSquareEightExponent` uses the actual 4067-code arm bound, not six-block
renaming, to fill all residue classes. For r=4067p^8 and rho=r^(1/8), positive
distances obey Arm_n≤4p r^floor((n-1)/8), then an explicit K rho^n. Diamond
level inclusion and the exact Z-series yield finite real point-to-point
susceptibility bounded by K*((1+rho)/(1-rho))^2. Every actual source-FK member
inherits these at 4067 upperRate^8<1 by the established comparisons, including
the nonvacuous q=1/2,p=1769/8231 instance where six-block fails. See
[the eight-block exponent guide](PC-SQUARE-EIGHT-EXPONENT.md).

`FK.PcSquareNine` first proves depth-generic coverage by displacing real
self-avoiding grid chains through the existing local DFS; no collision shape
guess is used. Four separate kernel computations certify 11025 valid codes per
incoming direction. Arm_(9k+1)≤4p(11025p^9)^k and strict nonpercolation under
11025p^9<1 give pc≥711/2000=0.3555, with the older eight-block test failing at
that rate. Existing source subcritical assembly transfers singleton/nonpercolation
to 11025 upperRate^9<1, including q=1/2,p=711/3289. Neither these nor the
finite-block results supply all-distance nine-block exponents, a critical value,
endpoint theorem, RSW, Harris/Kesten, general DLR or numbered main theorems.
See [the nine-block guide](PC-SQUARE-NINE.md).


## Normalized stopped-history factorization and renewal

`FK.RepeatedOpenStoppedHistory` identifies finite history with an actual product
prefix and restart with the latent/right base and shifted future. Their joint
law on RepeatedOpenProjective.commonMeasure is exactly a product; conditioning
on a positive finite-history event leaves restart exactly unchanged. All-closed
histories are Dirac, without conditioning on the null limiting all-closed fibre.

The exact first-open mass is (1/9)^n*(8/9). Normalized histories consist of
closed point masses and a terminal normalized openPairLaw; the existing real
leftPairLaw candidate swap invariance proves equality of the two stopped-history
pushforwards. This is an actual normalized finite-stratum advance, not a general
adaptive-time kernel, null-fibre conditioning, right/exterior or full ordered-
triple identity, DLR/tail agreement, source singleton, or Theorem 5.1. See
[the stopped-history guide](REPEATED-OPEN-STOPPED-HISTORY.md).


## Nine-block exponential decay and explicit finite susceptibility

`FK.PcSquareNineExponent` derives all-residue bounds from the checked nine-block
Arm estimate, with r=11025p^9 and rho=r^(1/9). Its prefactor includes distance
zero; residues use the actual preceding nine-block and real rpow identity.
Actual origin-to-x connections are included in diamond-level arms, giving
pointwise K rho^lvl. Exact integer geometric summation gives finite real
susceptibility K((1+rho)/(1-rho))^2, not a higher cluster moment.

Every actual SourceFKMeasures member with 11025 upperRateNN^9<1 inherits the
bounds by established upper comparison/q=1 identification. The explicit q=1/2,
p=711/3289 case has rate 711/2000 and fails the eight-block test but passes the
new one. There is no endpoint argument, new pc lower bound, depth-10 kernel
proof, RSW, uniqueness or main-paper theorem. See [the exponent guide](PC-SQUARE-NINE-EXPONENT.md).


## Uniform selected square-crossing probability, not wide RSW

`FK.UpperLeftCrossing` selects actual horizontal crossings with left-wall
contact above or below the midpoint, proves their union and finite-coordinate
measurability/monotonicity, and constructs the exact reflected grid isomorphism
exchanging them. In the abstract equal-mass FKG estimate, the existing union
bound plus intersection≥a² gives (1−a)²≤1−P(A∪B), with the one-square-root step
correctly using 1−a≥0.

On every even square at p=1/2, both selected masses are consequently at least
1−sqrt(1/2) and at least 1/4, uniformly in m. This is not just a square-crossing
probability renamed as RSW, but a selected subevent input to its classical
lowest-crossing argument. No random-lowest-path normalized stratification,
vertical-join crossing identity, adaptive independence or fixed-aspect RSW has
been inferred. Harris/Kesten and all general main-paper gaps remain open. See
[the selected crossing guide](UPPER-LEFT-CROSSING.md).


## Quantitative high-source dual decay and the complete stopped mixture

`FK.HighSourceDualDecay` applies the actual arbitrary-source face-dual stochastic
bound to every increasing two-point and arm event. Since 4(1-r)<1 implies the
strict eight-block complementary first-moment test, every actual high source
dual has Krho^lvl pointwise decay, Krho^n arm decay with limit zero and finite
real susceptibility, with the closed geometric-square majorant. This does not
produce finite-box normalized DLR equations and therefore leaves crossed-class
membership and high uniqueness open. See [the dual-decay guide](HIGH-SOURCE-DUAL-DECAY.md).

`FK.RepeatedOpenGlobalMixture` sums the positive raw first-open strata into one
probability law on tagged padded-history/restart outputs. It proves the exact
(1/9)^n*(8/9) geometric weights, raw restrictions and normalized conditionals,
the common restart marginal, and complete/fibrewise stopped-left interchange.
Actual exterior pushforwards are not conflated: their all-open masses remain
7/18 and 7/24. The null all-closed fibre is not normalized. This is a complete
finite-family stopped-process construction but not arbitrary adaptive selection,
an ordered-right equality, tail-DLR/source singleton or Theorem 5.1. See
[the global mixture guide](REPEATED-OPEN-GLOBAL-MIXTURE.md).


## Positive-defect normalized residual replacement

`FK.NormalizedFrontierResidual` transports frontier mismatch through an exact
normalized posterior instead of requiring an upper unit-total identity or a
vanishing defect. Stochastic domination makes lower-minus-upper gaps nonnegative;
the lower DLR unit total divides them by positive d to sum one. Those weights
make a PMF on finite regions. Event gaps use the same denominator, yielding
conditional values in [0,1] and exact PMF-weighted posterior disintegration,
including a zero convention on null regions rather than invented positive mass.

At any enclosed cylinder, subtracting two lower decompositions gives exactly
defect·(posteriorμ−posteriorν). This is a new route: positive d need not tend
to zero if normalized residual deviation tends to zero. Canonical finite-region
and actual geometric all-region SourceDLR wrappers cover arbitrary common
nonpercolating non-DLR dominants, with source conversion supplied by domination.
No posterior convergence, upper sequence, selected stopped strata or family
singleton is derived. The upper event-series reference is expressly not called
an actual upper event probability. General Theorem 5.1 remains open. See
[the normalized-residue guide](NORMALIZED-FRONTIER-RESIDUAL.md).


## Coarse normalized stopped-fibre and tower interchange

`FK.CoarseStoppedFibre` shows that any adaptive interchange acting inside a
revealed stopped region leaves the whole history fibre unchanged. Given the
explicit global measure-preservation premise, the fibre restriction and its
original normalizer have the same pushforward identity. Hence the complete
normalized coarse conditional law is invariant, including its zero null-fibre
convention. Weighted reassembly exactly recovers the original finite law.

Disjoint exchange maps commute and equal their union, yielding both composite
law identities and exact history-weight residual formulas. Enclosed candidate
cylinders have equal conditional mass. Repeated stages supply the analogous
monotone tower. Genuine sealed-FK finite corollaries use normalized product–join
laws and actual proved stopped-swap invariance, not an invented independent-
stopped hypothesis or a Bernoulli-upper claim. These are finite coherence tools;
no common-limit, DLR singleton or Theorem 5.1 conclusion follows. See
[the coarse-fibre guide](COARSE-STOPPED-FIBRE.md).


## High-source finite-frontier collisions and exterior component conditionals

`FK.HighSourceFrontierCollision` bounds joint-infinite masses of every actual
high source law by the ordinary root-percolation product, proves positivity of
those normalizers, and uses exact-one to make their normalized pairwise-connected
probability one (including `Measure.real`). It does not assert independence of
the source arms, and no null fibre is conditioned on.

`FK.HighSourceExteriorFibre` uses actual compatible source-DLR disintegration and
positive finite-interior FK support to make all relevant glued configurations
exactly-one a.e. on every induced region. On those exterior fibres, each
compatible convention has canonical `sourceComponents` boundary and canonical
normalized conditional `ProbabilityMeasure`. This gives finite-region
conditional agreement but not equality of the potentially different exterior
marginals or tails. It is therefore not high-source singleton, strong 1.10/1.11 or
Theorem 5.1. See [the frontier guide](HIGH-SOURCE-FRONTIER-COLLISION.md).


## Genuine second raw open-cluster moment in the nine-block window

`FK.PcSquareNineSecondMoment` proves that the extended N² expectation of the
actual open origin cluster, defined by counting measure, equals the sum over all
ordered pairs of origin-connection probabilities. Counting measure, ENNReal
indicators and Tonelli deal with infinite clusters directly; no toReal-infinity
collapse enters the exact identity. Real pair summability therefore implies the
raw extended moment is not top.

For intersection probability, only monotonicity and min≤sqrt(ab) are used. The
nine-block prefactor square root and ordered-lattice product have exact sum
K((1+sqrt rho)/(1-sqrt rho))^4. Hence the actual raw second moment has summability,
real and ofReal bounds, including the q=1/2,p=711/3289 arbitrary-source instance.
No independence, negative association or FKG premise is added. This is not a high
moment, enhanced-phase, critical identity, source uniqueness or main theorem. See
[the second-moment guide](PC-SQUARE-NINE-SECOND-MOMENT.md).

## Current phase-two source completion and planar interface obstruction

`FK/SourceTheorem19Exact.lean` removes the redundant `p < 1` hypothesis from
the strict source Theorem 1.9: `p ≤ max(p,p') < pc ≤ 1` already supplies it.
`FK/SourceTheorem14.lean` now assembles Theorem 1.4 at the full source family
for every `q ≠ 1`, modulo exactly the AG activation/thinning inputs named for
that regime. It includes the deterministic endpoints and both full/zero phase
conclusions of actual inhomogeneous product comparators. No general AG
assertion or strong uniqueness result is being assumed.

`FK/Lemma21Stopped.lean` gives arbitrary-source nested stopped frontiers,
exact stop/resume conditionals and the same free interior FK law on both sides.
`FK/SourceUpperAssembly.lean` supplies the full-source upper comparisons and
source-DLR identifications throughout the named enhanced upper window. This is
a reduction of Theorem 1.10 to its remaining Theorem 5.1 uniqueness step, not
the missing step itself. `FK/AGSourceShift.lean` gives exact complemented
product laws and the 0–1 upgrade of positive-probability AG inputs. See
[the phase-two source guide](PHASE-2-SOURCE-ASSEMBLY.md).

`FK/ProperPlaneDualCounterexample.lean` proves the old
`ProperPlaneDualGraph` structure insufficient for `PlanarDualTopology`, using
properly realized but otherwise arbitrary edge paths on two disjoint rays.
This is an interface obstruction and not a refutation of the paper's planar
Theorem 1.11. See [the countermodel guide](PROPER-PLANE-DUAL-OBSTRUCTION.md).

`FK/CertifiedPlanarTransport.lean` proves the finite conditional exterior-
summation step of equation (12) from an actual `GraphicDualCertificate`,
transports it to nested global boxes, and constructs the cofinal free-boundary
identity from finite determining support. It does not construct separate global
primal/dual edge-label transport or a full Theorem 1.11. See [the certified
transport guide](CERTIFIED-PLANAR-TRANSPORT.md).

## Exact ordinary square-grid cluster window

`FK/SharpWindow.lean` replaces the prior complementary first-moment window
`4(1-p)<1` by the actual ordinary critical threshold for every source FK law at
`0<q<1`. From explicit Harris, percolation monotonicity and square-grid
separation, it proves `GlobalAtMostOne` for `p≥1/2`, including at criticality,
and therefore membership in every compatible geometric source-DLR convention.
From explicit Kesten and domain lower comparison it supplies the primal
infinite-cluster existence needed for `ExactlyOneInfiniteCluster` whenever
`1/2<p<1`. The actual complement dual is proved a.s. nonpercolating, and the
window is nonvacuous.

This is a strict strengthening of the classical cluster/DLR-convention window,
not a proof of strong uniqueness, the enhanced $\delta''$ phase, dual FK
identification, $q>1$, or a general plane theorem. See [the sharp-window
guide](SHARP-CLASSICAL-CLUSTER-WINDOW.md).

## Domination and finite changes cannot supply the one-cluster clause

`FK/ClusterCountMonotonicity.lean` verifies the corresponding delimitation on
the actual square lattice. Coordinatewise order shrinks open components, so
nonpercolation passes to dominated configurations and is invariant under one
changed edge. In contrast, open rows are genuine infinite components: two rows
violate `GlobalAtMostOne`, one row and all-open satisfy it, and adding one
vertical edge merges two formerly separate rows. Hence at-most-one is neither
increasing nor decreasing and is not a tail event. Arbitrarily many pairwise
disconnected infinite rows fit below the same all-open dominator.

A genuine Dirac `StochDom` example at measure level has an exactly-one
dominator and a dominated law failing at-most-one. This eliminates a tempting
shortcut from Proposition 4.2 to the cluster clause, not a source-FK theorem:
the paper's dual geometry or an independent Burton–Keane argument remains
required. See [the monotonicity guide](CLUSTER-COUNT-MONOTONICITY.md).

## Exact sealed-region defect and its lower obstruction

`FK/SealedRegionDefect.lean` takes the whole region as base and proves, for
canonically closed-region DLR laws, the exact factorization
$\mu(A\cap \mathrm{sealed})=\mu(\mathrm{sealed})\cdot\operatorname{free}(A)$.
The normalized real-valued defect from the free finite-box mass is bounded by
the unsealed mass. Two equally compared laws differ by at most the sum of
their defects, and any common dominant controls those at most twice its own
defect. The source version follows from nonpercolation and actual source-DLR
geometry, without any coupling or fixed ordered-fibre conditional law.

For every outgoing edge of a finite vertex region, that edge's open marginal is
at most the sealed defect. Hence a dominant with uniform lower bound $\sigma>0$
on every edge marginal has defect at least $\sigma$ for **every** finite
region; its deterministic defect can never vanish. This proves the marginal
sealed-region repair inapplicable to homogeneous positive Bernoulli dominants.
It does not prove or disprove adaptive dominated uniqueness: adaptive common
region/resampling structure remains necessary. See [the defect
guide](SEALED-REGION-DEFECT.md).
