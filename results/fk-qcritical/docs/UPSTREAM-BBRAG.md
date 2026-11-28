# Verified upstream essential enhancements on $\mathbb Z^d$

The repository now includes the full 37-module `BBRAG.Summary` source closure
from Tejasvi Singh Tomar's CC-BY-4.0 essential-enhancement development,
[Zenodo record 23692474 v5](https://doi.org/10.5281/zenodo.23692474).
The archive checksum equals the official MD5
`261b4e3738c8ce510f58788beb4e6827`. Thirty-six selected files are verbatim;
`BBRAG/Shell.lean` supplies explicit set arguments to its `ContainsPath.mono`
application. Provenance and licence details are in `THIRD_PARTY.md` and
`licenses/CC-BY-4.0.txt`.

## Statements rebuilt and audited

The public audit checks

```lean
BBR.theorem_1_1_unconditional (hd : 2 ≤ d) (E0)
  (hE : BBR.IsEnhancement E0) (hess : BBR.IsEssential E0) :
  BBR.Conj1Conclusion E0
```

and

```lean
BBR.theorem_1_1_full (hd : 2 ≤ d) :
  0 < BBR.pcSite d ∧ BBR.pcSite d < 1 ∧
    ∀ E0, BBR.IsEnhancement E0 → BBR.IsEssential E0 →
      BBR.Conj1Conclusion E0
```

as well as `BBR.agStep (hd : 2 ≤ d) : BBR.AGStep d`.

Here `IsEnhancement E0` asserts some finite range bound and
`IsEssential E0` constructs an input with no doubly infinite path that becomes
an input with one after enhancement. `Conj1Conclusion E0` says, for every
activation rate $s>0$, there is $\pi(s)<p_c^{\mathrm{site}}(\mathbb Z^d)$ such
that the enhanced origin-cluster probability is strictly positive at every
ordinary site rate $\pi(s)<p<p_c^{\mathrm{site}}(\mathbb Z^d)$. `AGStep d`
contains the separate claim-5-to-probability implication; the full theorem
also proves `pcSite` positive and below one. All three axiom lists contain only
`propext`, `Classical.choice`, and `Quot.sound`.

The build also checks the BBR combinatorial proof and the AGM probabilistic
proof, not just an axiomated summary. There are no `sorry`, `admit`, custom
axioms, `unsafe`, `native_decide`, or heartbeat overrides in this closure. Two
upstream source declarations use only `set_option linter.unusedVariables false`.

## What this theorem does not prove for this paper

This is a theorem about **site** percolation on $\mathbb Z^d$ and on a
single translation-invariant local enhancement rule activated at that rule's
independent site variables. It is not a proof that the deterministic,
inhomogeneous profiles produced by the current FK Proposition 4.2 devices
already realize this model.

Swarm `smwzqefbz` recorded the important mismatch: `FK.Theorem14` currently
has bounded-distance product profiles on pivot images, not BBR's
translation-invariant rule. Proving the original paper's arbitrary
quasi-transitive claim still requires a genuine construction or another
essential enhancement theorem at compatible hypotheses. The fixed-base
bond-star example in `FK.SquareLatticeStar` also uses a different,
coarse-aggregated argument and should not be confused with this site theorem.

Consequently the existence of these audited upstream theorems is not a proof
of FK Theorems 1.4, 1.10 or 1.11, an FK/DLR `hAG`, or a strict FK critical
window. Any adapter must construct the enhancement/activation correspondence
and remains independently subject to the full project checks.

## Verification and history

The complete 37-module chain was rebuilt sequentially on this project's Lean
4.35 toolchain with default heartbeats, then audited. A preliminary reduced
Peierls-only adaptation did not make the full summary compile: it had dropped
`AGStep`, `Conj1Conclusion` and `theorem_1_1` from `BBR.Main`. That defect was
not retained. The public definitions are now the unmodified full upstream
versions, and both the reduced lattice proof and the full AG exports are
rebuilt by the same project gate.
