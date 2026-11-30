# Split rectangles with external FK configurations

`FK.RectangleExternalDuality` instantiates normalized equation (12) for every
finite split of the actual rectangular edges into interior and exterior
coordinates. It is a finite-label result, not a weak or projective limit.

## Euler through genuine reindexing

For $e:I\oplus O\simeq\operatorname{Edge}(m,n)$, split primal and spherical-
dual source/target maps are reindexings of the existing rectangle graph.
`ambientPrimal_eq_reindex` and `ambientDual_eq_reindex` reduce arbitrary
coordinate splits to that certified F2 complex, and `rectangleEuler_split`
transports component counts, open-edge counts and the complement bijection.
No Euler input is hidden in the external PMF wrapper.

The exact normalized identity `rectangle_external_fkPMF_duality` then applies
`planeBox_pmf_dualParameter`, for $q>0$, $0<p<1$:

- at primal `(q,p)` with its open-component boundary setoid induced by the
  external configuration after dualizing that exterior once;
- at spherical-dual `(q, dualParameter q p)` with the corresponding dual
  exterior-component setoid from the actual exterior configuration.

The complementary external coordinate conventions are genuinely evaluated at
external O-labels, not silently replaced with free primal boundary or with a
fixed exterior-wired repaired-cell law. Nor is a constant boundary condition
inserted across different split boxes.

`stage_external_fkPMF_duality` supplies the same external normalized identity
at every explicit centred cofinal stage. The actual lower-left translation
alters realization, not this finite relational FK calculation.

## Finite-label DLR implication and limitation

`rectangle_external_isDLR_map_cfgDual` transports any probability measure
satisfying the actual underlying split-box DLR input to the complementary dual
law at the same correct `dualParameter`. Its DLR input is explicit and remains
finite-label, since its configuration type is $I\oplus O$.

Those finite facts do not identify a projective limit between separately chosen
splits, a weak limit, a full-grid arbitrary primal-DLR convention or dual
uniqueness. The cofinal carriers themselves still provide no projective FK
restrictions. No full-grid Theorem 1.11, critical phase or general AG result
follows just from the finite normalized identity.

`oneLabelSplit` chooses a single interior label with everything else external;
vertical labels prove the exterior subtype nonempty. This gives a genuine
nontrivial split for applying the finite external theorem.
