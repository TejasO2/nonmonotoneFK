# Vendored upstream sources

Only source modules on the import closure of `FK.lean` are copied. No upstream
comparator challenge or file containing a proof placeholder is imported.

| Namespace | Upstream repository | Commit | Included modules |
|---|---|---|---|
| `CurvatureVariance` | https://github.com/nitromannitol/FPP-variance (Scott Armstrong and Ahmed Bou-Rabee) | `cfe58d1d241d86bd831c2e1b3c61273200fb780b` | EfronStein/Coordinates and Percolation/{Product,Connections,Balls,Exploration,Critical} |
| `PercLib` | https://github.com/tomhutchcroft/perclib | `45309ab97e4f7ebd546b1d8485acc1ed421814ee` | Meta/Tag, Probability/ProdBernoulli, Probability/Coupling/Monotone |
| `OAI` | https://github.com/openai/math | `4eaee87548250b2682affda7d05d947c05554bae` | CriticalPercolation/Model, Entropy/Uniform01, ProductMeasure/{Density,BitMeasure,MonotoneBernoulli} |

The three projects above are Apache-2.0 licensed. The corresponding license and notice
files are in `licenses/`. Existing copyright and adaptation headers are retained
in the Lean sources.

## Essential-enhancement and Peierls sources on $\mathbb Z^d$

Tejasvi Singh Tomar, *Lean formalization for: Essential enhancements of site
percolation in every dimension and on periodic lattices*, Zenodo software record
23692474, version v5, 2026-10-27,
https://doi.org/10.5281/zenodo.23692474. The official software metadata declares
**CC-BY-4.0**. The complete upstream archive has size 2,707,999 bytes and MD5
`261b4e3738c8ce510f58788beb4e6827`, matching the verified local archive.

The full 37-module `BBRAG.Summary` import closure is included under `BBR/` and
`BBRAG/`. It provides the Peierls proof `BBR.pcSite_lt_one`, `BBR.agStep`, and
both main forms of the upstream $\mathbb Z^d$ essential-enhancement theorem.
This does not import BBRP or assert that these site results apply to the FK
device profiles; see `docs/UPSTREAM-BBRAG.md` for that boundary.

The only local source adaptation is an explicit set-argument application in
`BBRAG/Shell.lean`. The other 36 selected modules are verbatim. An earlier local
Peierls-only reduction was replaced by the full upstream `Defs` and `Measure`
definitions because it omitted the AG statement types required by the full
proof. Two upstream modules contain `set_option linter.unusedVariables false`;
there are no heartbeat/trust overrides. Sources were rebuilt against this
repository's Lean 4.35.0 and pinned Mathlib. The official license text is in
`licenses/CC-BY-4.0.txt`. This is attribution, not an endorsement by the author.

The project uses Lean 4.35.0 and Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in `lake-manifest.json`.
