# Sealed-region defect bounds for Theorem 5.1 (Beffara–Faipeur–Oke, arXiv:2512.16486v1)

Member `m1`, swarm `smxdl1srs`. Files:

| file | content |
|---|---|
| `SealedDefect.lean` | the whole development (505 lines), compiled against the public `FK` library |
| `SealedDefect.log` | exact compile log of `SealedDefect.lean` under the pinned Lean 4.35.0 toolchain; zero errors, `#print axioms` for every principal conclusion |
| `README.md` | this file |

Build (from `results/fk-qcritical`, public oleans already built):

```
ELAN_HOME=$ROOT/.scratch/elan PATH=$ROOT/.scratch/elan/bin:$PATH
unset LEAN_PATH
nice lake env lean $ROOT/.ultramath/smxdl1srs/m1/SealedDefect.lean
```

Nothing outside `.ultramath/smxdl1srs/m1/` was modified; no public file, import or gate is touched.

---

## 1. What is proved

Throughout, `G` is a countable, locally finite simple graph, `q > 0`, `p ≤ 1`, `Φ` a geometric
source convention, `SourceDLRMeasures Φ` the source DLR class, and
`CanonicalRegionDLR` the canonical all-region DLR form (the random closed region
`region G ω s =` open cluster of `s`) that any non-percolating source-DLR law satisfies
(public lemma `FK.ComparableNonpercolating.canonicalRegionDLR_of_sourceDLR_of_ae_nonPercolating`).

Write `sealed s := {ω | region G ω s = s}` — the event that *the finite vertex region `s` is
sealed*, equivalently that every ambient edge leaving `s` is closed
(`sealed_eq_ambientFrontier`). It is a lower set of configurations, and it is exactly the
event used by the frontier-mass route of `FK.RegionFrontierDetermination`, but here with the
base taken to be the **whole** region `s`.

**Theorem 1 (sealed-region identity, `sealed_inter_eq`, `exterior_real_eq_sealed_real`).**
For a source-DLR law `μ` in canonical form, a finite vertex set `s`, and any event `A` that
depends only on the edges with both endpoints in `s`,

$$\mu\big(A\cap \mathrm{sealed}\,s\big) \;=\; \mu(\mathrm{sealed}\,s)\cdot \mathrm{free}_s(A),$$

with `free_s` the free finite-volume FK kernel of `s` (the source convention's
`regionFreeMeasure`), and `μ(sealed s)` is the frontier-closed mass of `s`.
No "connect-the-base" cut-down appears: the base equals the region.

**Theorem 2 (defect bound, `abs_real_sub_le_defect`).** For the same data,

$$\big|\mu(A)-\mathrm{free}_s(A)\big| \;\le\; \mu\big((\mathrm{sealed}\,s)^{\mathsf c}\big).$$

**Theorem 3 (two laws, `abs_real_sub_le_dominant_defect`).** If `P` stochastically dominates
`μ₁` and `μ₂` (repo notion `FKLimit.StochasticallyDominates P μ`), then for every such `(s,A)`

$$\big|\mu_1(A)-\mu_2(A)\big| \;\le\; 2\,P\big((\mathrm{sealed}\,s)^{\mathsf c}\big),$$

using `sealed_mass_le_of_dominates`: a dominated law gives at least the dominant's mass to the
decreasing sealed event, hence at most the dominant's defect.

**Theorem 4 (uniqueness, `eq_of_vanishing_defect`, `eq_of_dominant_vanishing_defect`,
`source_eq_of_vanishing_defect`).** If every finitely supported event is carried by finite
vertex regions whose sealed defects (of the two laws, or of the common dominant `P`) are
arbitrarily small, then `μ₁ = μ₂`. The source-scope version takes two almost surely
non-percolating members of `SourceDLRMeasures Φ` and no domination hypothesis at all.

All four are unconditional theorems: no `sorry`, no new axiom, no `native_decide`, no
`set_option`, no heartbeat override; every principal conclusion reports exactly
`[propext, Classical.choice, Quot.sound]`.

## 2. What is refuted

The natural repair of the gap in the paper's proof of Theorem 5.1 is the **deterministic
sealed-region route**: compare the two laws at one *fixed* finite region whose boundary is
closed, using only marginal DLR information (which is what `RegionSeal` /
`fiberPMF_eq_region` and Theorem 1 supply, and which is *not* refuted by
`FK.CouplingSealCounterexample`, since that file only rules out the joint fibre statement for
arbitrary ordered couplings).

**Theorem 5 (obstruction, `not_defect_vanishing_of_uniform_marginal`, via
`subset_compl_sealed_of_crossing` and `uniform_marginal_defect_ge`).** Assume every finite
vertex set has an edge leaving it. If a probability `P` opens every edge with probability at
least `σ > 0`, then for **every** finite vertex set `s`

$$P\big((\mathrm{sealed}\,s)^{\mathsf c}\big)\;\ge\;\sigma .$$

An open crossing edge puts its far endpoint into the random region, so `sealed s` fails.
The sharp local form `edge_marginal_le_sealed_defect` needs no uniformity: for every edge
`e = {x,y}` with `x ∈ s ∉ y`, the marginal of `e` is at most the sealed defect of `s`.
Consequently the hypothesis of Theorem 4 can never be satisfied with `ε < σ`: the
deterministic sealed-region defect does **not** vanish, for any cofinal family of regions,
for any dominant with uniformly positive edge marginals — in particular for the Bernoulli
dominants produced by Theorem 1.4 and used in the proof of Theorem 1.10. Hence no
deterministic-region defect estimate can prove Theorem 5.1 in the paper's regime, and the
adaptive (configuration-dependent) exhaustion with a *shared* dominant is unavoidable.

This is the crisp content: the deterministic-sealed route is *quantitatively* dead, not
merely unformalised.

**Non-vacuity.** Theorem 4 is not vacuous: for a dominant `P` whose edge marginals decay,
sufficiently large regions with only low-marginal crossing edges do have small sealed defect,
and then Theorem 4 (or `abs_real_sub_le_dominant_defect`) gives agreement. What Theorem 5
excludes is exactly the homogeneous regime of the paper.

## 3. Honest scope: what is **not** proved

* **Full Theorem 5.1 for an arbitrary non-percolating dominant `P` is not proved here.**
  Theorem 4 requires a vanishing sealed defect, and Theorem 5 shows that this fails for the
  paper's Bernoulli dominants. Theorems 1–3 are the exact quantitative core of that route
  and its obstruction; they do not close Theorem 5.1.
* The paper's own proof step ("`μ_i(·|F_{S_n(ω_3)^c})(ω_i)` is the free boundary random
  cluster measure") is the joint conditional-law statement that
  `FK.CouplingSealCounterexample` refutes for *arbitrary* ordered couplings. That refutation
  was already public; this file neither repeats it nor repairs it. What is new here is that
  the *marginal-only* repair (which is not refuted by that counterexample) also cannot work.
* No statement about Theorem 1.10 or 1.11 is claimed.
* The graph-theoretic hypothesis of Theorem 5 ("every finite vertex set has an edge leaving
  it") is a hypothesis, not proved here; it holds for every infinite connected locally finite
  graph, in particular for the graphs of the paper.

## 4. Remaining obligation for full Theorem 5.1, in the form this file isolates

By Theorem 3 the difference of any two source-DLR laws dominated by `P` is bounded by the
`P`-mass of the complement of a *deterministic* sealed region. By Theorem 5 that quantity is
bounded below by the minimal edge marginal, for every region. So a proof of Theorem 5.1 for a
general `P` must use configuration-dependent regions, and by
`FK.CouplingSealCounterexample` it cannot do so through the joint conditional law of an
arbitrary ordered coupling. What is needed is precisely one of:

1. a *special* ordered coupling of `(μ₁, μ₂, P)` for which the interior of the dominant's
   adaptive sealed region is conditionally free given the exterior (a coupling with more
   structure than Strassen order, constructed from the DLR equations themselves); or
2. a bound on the `P`-mass of the complement of the *adaptive* sealed region that survives
   conditioning (i.e. a bound that uses only the marginals of `μ_i`).
