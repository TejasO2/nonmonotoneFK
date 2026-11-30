# Actual-grid boundary-specification obstruction

Public module: `FK.HighParameterBoundaryObstruction`.

This module computes an exact difference between the constant-free rectangular
specification and the canonical exterior-component source specification. The
two can differ at the **same fixed exterior configuration**, so they cannot be
identified by a pointwise finite-box identity. This is not an infinite-volume
DLR nonuniqueness theorem.

## The exterior detour

The primal box is induced by the single horizontal square-grid edge from
$(0,0)$ to $(1,0)$. Its interior contains precisely that edge. The other three
sides of the corresponding unit square are exterior edges:

- west from $(0,0)$ to $(0,1)$;
- north from $(0,1)$ to $(1,1)$;
- east from $(1,1)$ to $(1,0)$.

`detourConfig` opens these three edges and no others. They form a genuine open
exterior path between the two box vertices. Therefore the canonical partition
computed by `bondData.free.partition 0 detourExterior` is exactly the wired
boundary. The separately assigned constant-free boundary remains free.

This example uses the actual `gridGraph`, its actual finite box and the
project's global configuration restriction maps. It is not an abstract
counterexample whose embedding into the grid is assumed.

## Exact FK weights

The abstract one-edge graph is identified with this grid box by an explicit
edge equivalence. With free boundary the two configurations contribute $pq$
and $(1-p)q^2$; with wired boundary they contribute $pq$ and $(1-p)q$. Hence
$$

 Z_{\mathrm{free}}=pq+(1-p)q^2,\qquad Z_{\mathrm{wired}}=q.
$$

For $0<q$, the all-open probability is respectively
$$

 \frac{p}{p+q(1-p)}=\operatorname{prime}(q,p),\qquad p.
$$

If $0<q<1$ and $0<p<1$, these satisfy $p<\operatorname{prime}(q,p)$.
Consequently the FK PMFs, their induced measures, and the global
`conditionalLaw` kernels evaluated at `detourExterior` are strictly different
whenever $q\ne1$ and $0<p<1$.

The final existence theorem places such a $p$ simultaneously above the proved
ordinary critical bound and in the dual first-moment window $4(1-p)<1$. It
also retains the finite-duality identity
$\operatorname{prime}(q,p_D)=1-p$. The obstruction therefore persists at the
high primal parameters where the fixed free square-stage results apply.

## Scope

No $q<1$ monotonicity claim is used: the conclusion is an exact one-edge
normalization. The example does not show that either infinite-volume DLR class
is nonempty, different, or nonunique. Nor does it produce a family of source
weak limits with distinct laws.

Instead, it identifies a concrete missing step in exhaustion replacement:
closed exteriors may recover free boundary data in a selected setting, but a
general comparison must account for genuine detours that wire the canonical
exterior-component partition. Finite rectangular duality alone cannot erase
that distinction.

See [the selected high-law source-DLR theorem](HIGH-PARAMETER-SOURCE-DLR.md)
and [the fixed square-stage uniqueness result](HIGH-PARAMETER-STAGE-UNIQUENESS.md).
