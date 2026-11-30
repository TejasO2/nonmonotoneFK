# Cofinal translated rectangular windows

`FK.GridRectangleCofinal` turns the arbitrary finite rectangular dual model
into a genuine nested carrier family on the whole square grid.

## Explicit translated embeddings

At any lower-left integer vector, translated primal vertices and primal bonds
use the actual rectangular grid endpoints. Dual cell centres translate with
them and their edge labels go through the real `gridCrossEquiv`. Every
translated primal vertex and cell centre is injective, including all distinct
exterior cells and corners. The existing exterior boundary setoid is unchanged
by this coordinate translation; it is not replaced by a free dual boundary.

At stage $k$, the lower-left corner is $(-k,-k)$ and `stageDim k = 2*k`. Thus
there are $(2k+1)\times(2k+1)$ genuine cells and represented primal vertices
exactly in $[-k,k+1]\times[-k,k+1]$.

## Actual nesting and cofinality, including dual interiors

The represented primal vertex carriers and primal bond carriers are proved
nested. Every global grid vertex and every actual horizontal or vertical grid
bond eventually occurs, and the same threshold works for any prescribed finite
set. Their unions are exactly the whole grid and its edge set. Every bond
carrier is finite.

Moreover, every global cell eventually occurs as an *interior* cell, with
nested again and full union, not just as an exterior wired cell. The global
embeddings at every stage preserve these represented carriers.

`stage_fkPMF_exterior_duality` maps the actual rectangular primal free FK PMF at
a dual parameter to the actual distinct-cell exterior-wired dual PMF, not only
to the intermediate spherical model. endpoint-inclusive `stageDualFK_apply`
and ambient component-count transport are also proved.

## Necessary next step

The carrier inclusions are between actual image sets on the whole grid, not
natural maps between differently indexed finite configuration spaces.
Consequently no projective consistency of FK laws, reverse/weak limit, or
external-DLR equation (12) follows merely from cofinality. One must still
construct compatible cylinder restrictions (or package appropriate genuine
`FiniteBox` volumes), identify the prescribed external convention, and derive
the limiting phase/uniqueness statement.

The explicit centred exhaustion is therefore a verified geometry/finite-law
tool for Theorem 1.11, not the theorem itself or an enhanced phase window.
