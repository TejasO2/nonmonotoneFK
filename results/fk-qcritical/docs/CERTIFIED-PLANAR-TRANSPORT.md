# Direction E: certified conditional planar transport

## Outcome and scope

This is a **scoped, paper-internal advance for equation (12) in Theorem 1.11** of
Beffara–Faipeur–Oke (arXiv:2512.16486v1), not a proof of the full theorem.
The independently compiled module is
`CertifiedPlanarTransport.lean`; its complete build and raw-signature/axiom log is
`CertifiedPlanarTransport.log`.

The new arguments are not wrappers around `hfreeDual`, `heuler`, or
`hdualizable`. They prove:

1. configurationwise Euler duality from an actual `GraphicDualCertificate`;
2. the **conditional exterior-summation step** on an arbitrary sub-box;
3. transport of that conditional identity to actual nested global boxes;
4. finite determination of the source's free boundary at an exterior
   configuration with at most one infinite cluster, including a cofinal
   exhaustion form.

## Principal declarations

All declarations are in `FK.Planar.CertifiedTransport`.

### 1. Certified finite duality

- `euler_split` transports a graphic-dual certificate across an arbitrary
  interior/exterior split of the common finite edge type.
- `planeBox_pmf_dualParameter_of_graphicDual` gives the normalized finite
  exterior-conditioned equation (12) at the actual parameter `dualParameter q p`.
- `euler_split_of_cellularSphere` supplies the same Euler identity from a real
  `CellularSphere`.

### 2. Conditional exterior summation

For `P : LabelledDualPair`, arbitrary vertex regions `dom`, `domD`, a common
edge region `I`, and their endpoint-containment proofs, the principal theorem
`subBox_fkPMF_graphicDual_duality` states, for `0 < q` and `0 < p < 1`:

```lean
(subBox dom I hdom).fkPMF hq hp₁.le
    (exteriorPartition dom I P.primal.freeBoundary ξ) ζ =
  (subBox domD I hdomD).fkPMF hq (dualParameter_le_one hq hp₁.le)
    (exteriorPartition domD I P.faceDual.freeBoundary (fun e => !ξ e))
    (fun e => !ζ e)
```

The proof uses ambient duality for every interior configuration, sums those
identities over the interior to identify primal and dual exterior-fibre masses,
and cancels their strict positive finite masses in the public nested-mixture
factorizations. `fibreWeight_pos_ne_top` proves exactly the required positivity
and finiteness. `subBox_fkPMF_cellularSphere_duality` is the cellular-sphere
form. No DLR, measure, graph-exhaustion, or separate component-count hypothesis
appears in these declarations.

### 3. Actual nested global boxes

`boxDualPair C sC tC` packages a global finite box and its dual endpoints as an
actual `LabelledDualPair`. For nested boxes

```lean
N  : NestedBox B C
ND : NestedBox (dualBox B FD sB tB) (dualBox C FD sC tC)
```

`nestedBox_fkPMF_graphicDual_duality` proves

```lean
B.graph.fkPMF hq hp₁.le
    (inducedBoundary N C.graph.freeBoundary (extDual B η)) ω =
  (dualBox B FD sB tB).graph.fkPMF hq (dualParameter_le_one hq hp₁.le)
    (inducedBoundary ND (dualBox C FD sC tC).graph.freeBoundary η)
    (intDual B ω)
```

from `(boxDualPair C sC tC).GraphicDualCertificate`, again for `0 < q` and
`0 < p < 1`. The proof transports both region-level conditional laws back to
small-box coordinates and proves the exact annulus/complement compatibility.
`nestedBox_fkPMF_cellularSphere_duality` replaces the certificate by the actual
`CellularSphere` input. The corresponding boundary partitions are measurable by
the public `NestedFinDLR.measurable_inducedBoundary`; no unmeasurable `Σ` or
boundary choice is introduced.

### 4. At-most-one exterior finite determination

For an actual locally finite simple graph `G`, nested boxes `N : NestedBox B C`,
and compatible `SimpleGraphBoxData`, the theorem
`inducedBoundary_free_of_determiningSupport` states:

- if `closeInside B η` has at most one infinite exterior component on the image
  of the small boundary, in the precise `AtMostOneInfiniteCluster` sense; and
- if the explicit `determiningSupport` of that configuration is contained in
  `C.edges`;

then

```lean
inducedBoundary N C.graph.freeBoundary η = dataB.free.partition 0 η
```

The comparison configuration agrees with the original configuration inside
`C` and is closed outside `C`. The public nested free-boundary identity and
`openPathSetoid_eq_of_agree_determiningSupport` give the conclusion; no averaged
`lintegral_congr_ae`, tail-marginal substitution, DLR law, or probabilistic
hypothesis is used.

`exists_nested_inducedBoundary_free_of_atMostOne` strengthens this to:

```lean
∃ n, inducedBoundary (N n) (exh.box n).graph.freeBoundary η =
  dataB.free.partition 0 η
```

for every satisfying exterior `η`, using cofinality of the actual box
exhaustion.

## Integration meaning and remaining limitations

These declarations supply the two ingredients that were missing separately in
`PlanarAllBoxDuality`: the finite **conditioned** equation, and the pointwise
source-boundary identification at at-most-one exterior configurations. In a
family with compatible nested certified primal/dual extensions, they can be
used directly to discharge its free equation-(12) premise instead of assuming
`hfreeDual`.

The following are deliberately **not claimed**:

- no construction of compatible nested spherical certificates from an arbitrary
  `ProperPlaneDualGraph`;
- no general transport of the native-graph boundary theorem across a separate
  global primal/dual edge equivalence (the relabelling API remains integration
  work);
- no all-box almost-everywhere assembly of `hfreeDual`, dual strong uniqueness,
  exact-one-cluster geometry, or a complete Theorem 1.11;
- no Theorem 1.4, Lemma 2.1, Theorem 1.10, or Theorem 5.1 conclusion;
- no new literature input, `hAG`, `hgood`, `hseq`, `hmaps`, `heuler`,
  `hdualizable`, or `HasNetExteriorConvergence` premise.

The old standalone equation names are not re-declared as paper results: the new
sub-box proof performs the conditional summation, and the global-boundary proof
uses the actual finite determining support.

## Verification

Run from `results/fk-qcritical` with the repository's private Lean 4.35.0
installation:

```bash
export ELAN_HOME=/workspace/nucleus/work/projects/p-a57b611ad60a4cbc99162d56e011665d/repo/.scratch/elan
export PATH="$ELAN_HOME/bin:$PATH"
export TMPDIR=/workspace/nucleus/work/projects/p-a57b611ad60a4cbc99162d56e011665d/repo/.ultramath/smxdjhkjn/m4/.scratch
unset LEAN_PATH
nice -n 10 lake env lean \
  /workspace/nucleus/work/projects/p-a57b611ad60a4cbc99162d56e011665d/repo/.ultramath/smxdjhkjn/m4/CertifiedPlanarTransport.lean
```

The final command exited successfully with no warnings. The log contains fully
qualified `#print axioms` output for every principal conclusion, full raw
`#check` signatures, and `#print` output for `boxDualPair`,
`determiningSupport`, `exteriorPartition`, and `fibreWeight`. Every conclusion
uses only `propext`, `Classical.choice`, and `Quot.sound`. A source audit found
no `sorry`, `admit`, new `axiom`/`constant`, `unsafe`, `native_decide`,
`implemented_by`, or `set_option`.
