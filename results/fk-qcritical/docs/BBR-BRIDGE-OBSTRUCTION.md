# Obstruction to a literal BBR/FK product bridge

The three modules `BBRProductBridgeObstruction`, `BBRProductOnePoint`, and
`BBRProductBridgeNoGo` prove that a finite-range BBR enhancement cannot have
an inhomogeneous product as its law, or even all of that product's one-point
marginals, whenever two rates differ. This is a statement about literal
representation, not a no-go for stochastic comparison or phase uniqueness.

## Covariance and stationarity of the enhanced law

`enhanced_jointTranslate` proves

$$E(\omega+v,\alpha+v)=E(\omega,\alpha)+v,$$

for every BBR rule $E_0$ and lattice vector $v$. The independent BBR base and
activation inputs are homogeneous. `map_translate_sitePerc` and
`map_jointTranslate_jointLaw` prove that their actual product laws are
invariant under the corresponding translations, not merely that their
crossing probabilities agree.

Finite-range measurability of the enhancement is established locally using
its defining ball. Consequently `map_translate_enhancedLaw` proves
stationarity of the entire enhanced pushforward
$(\omega,\alpha)\mapsto E(\omega,\alpha)$. `enhancedOnePoint_eq` then proves
that every site has the same probability of belonging to that enhanced set.
This uses no essentialness, positive density or bounded-distance hypothesis.

By contrast, an arbitrary product coordinate $x$ has exact one-point mass
$\operatorname{ofReal}(r_x)$. If $r_x\ne r_y$ at two sites, the equality of
all one-point marginals is impossible, so `enhancedLaw_ne_prodBernoulli_of_ne`
is a whole-law no-go theorem for **equality only**.

## Actual FK example

The module instantiates the branch $p\le p'$ with
$p=q=1/2$, exponent $m=1$, empty star selection, and cycle selection $\{0\}$
on `BBR.Site 2`. Here

$$p'=2/3,\qquad \varepsilon=(p'-p)p^{1}=1/12,$$

so the selected coordinate has rate $7/12$ and the unselected unit
coordinate `BBR.e1` has rate $2/3$. Both rates are computed by Lean from the
configured `FK.Phases.upperWeights`, not supplied informally.

The resulting independent product is therefore not equal to **any**
finite-range BBR enhanced law at any BBR parameters, since that would force
$7/12=2/3$. The stronger `exampleUpperRates_no_BBR_onePoint_match` rejects the
one-point equations themselves.

## Scope and unresolved work

The verified upstream $\mathbb Z^d$ site-enhancement theorems have a
translation-covariant enhancement and homogeneous independent inputs. The
obstruction above shows that a deterministic, nonconstant FK star/cycle
profile cannot be identified with that law just by asserting an isomorphism.

This does **not** exclude:

- one-sided stochastic domination by a different enhanced model;
- stationary mixtures, periodization, or explicitly inhomogeneous local
  enhancement constructions;
- duality-based or independent proofs of a deactivation phase shift;
- application of the ordinary upper/lower windows already proved in FK.

The current unresolved work is to construct one of those compatible objects
and prove its strict phase behaviour or provide a matching no-go. No
`ActivationShift`, `DeactivationShift`, `UpperWindow`, `LowerWindow`, FK/DLR
conclusion, Theorem 1.4 completion, or general impossibility theorem is
asserted by these files.

All 16 new principal declarations, plus the separate upstream AG theorem audit,
were freshly rebuilt sequentially with Lean 4.35/default heartbeats. They use
only `propext`, `Classical.choice`, and `Quot.sound`; the covariance lemma uses
only `propext` and `Quot.sound`.
