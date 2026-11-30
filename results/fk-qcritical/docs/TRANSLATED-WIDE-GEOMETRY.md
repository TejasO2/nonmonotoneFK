# Translated and aspect-reversed free-limit exhaustions

Public module: `FK.TranslatedWideGeometry`.

The first part gives exact transport of arbitrary-exterior finite-box
conditional FK laws through global edge relabelling. Fixed translations of the
wide rectangle exhaustion therefore converge to explicitly **translated**
laws. The second part proves actual quarter-turn invariance of the selected
high-primal law and obtains a distinct aspect-reversed exhaustion with the
same free limit.

## Exact law transport

`outsideEquiv` implements the exterior configuration equivalence induced by
a bond permutation. `map_conditionalLaw` identifies the pushforward of any
conditional FK law with the law on the relabelled finite box, at the transported
exterior and pulled-back boundary assignment. No closed-exterior assumption
is placed on the input.

Consequently convergence transports exactly through a global edge equivalence
and an arbitrary exterior schedule. For a fixed $a$, the translated actual
wide exhaustion has full-sequence convergence for every exterior schedule;
its free limit class is
$$

 \left\{(\operatorname{edgeTranslation}a)_*
   \operatorname{highPrimalStageLaw}\right\}.
$$

The selected law itself is not asserted translation invariant. Nonemptiness
comes from choosing a closed exterior on the translated boxes.

## Quarter-turn square symmetry

Let
$$

 R(x,y)=(1-y,x),
$$

a 90-degree rotation about $(1/2,1/2)$ preserving integer vertices. The module
constructs the corresponding actual square-grid automorphism and bond
permutation. Full coordinate arithmetic proves it preserves each centred
square-stage carrier.

The local vertex map is $(i,j)\mapsto(j.\mathrm{rev},i)$. After relabelling,
reversing a vertical edge changes its stored orientation; this is handled by
unordered `Sym2` endpoint equalities, not false source/target claims.
Transported graph `Joins` relations identify the normalized free FK measures,
and gluing with `closedExterior` proves invariance of every finite square-stage
free law.

Continuity of configuration permutation and uniqueness of limits then give
$\operatorname{highPrimalStageLaw}$ invariant under this specific quarter-turn
configuration permutation.

## A distinct aspect-reversed exhaustion

Taking the actual $R$-image of the $2k\times4k$ wide boxes gives an
aspect-reversed exhaustion. Full arbitrary-exterior convergence and its
nonempty singleton are proved:
$$

 \operatorname{QuarterTurnWideFreePrimalLimitMeasures}
 =\{\operatorname{highPrimalStageLaw}\}.
$$

This differs from the translated case because the final limit is the original
law; the preceding explicit rotation invariance supplies that identification.

At stage one, `bottomEdge (-2) 0` belongs to the rotated but not the original
wide carrier. This proves the two `BoxExhaustion`s and their bond sets are not
just equal under a name change.

## Scope

The results concern fixed translations and this fixed quarter turn. No
arbitrary varying aspect sequence, general isometry, arbitrary
`VertexExhaustion`, canonical-source bridge or source singleton follows.
There is no $p_c=1/2$, uniform RSW, Harris/Kesten or enhanced AG claim.
See [the original non-square exhaustion](WIDE-RECTANGLE-GEOMETRY.md) and
[the common high-parameter source specification](HIGH-PARAMETER-SOURCE-FAMILY.md).
