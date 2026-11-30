# Wide ordinary crossings and a primal box junction

Public modules: `FK.WideCrossing` and `FK.WideCrossingSymmetry`.

These are concrete finite-energy and finite-topology inputs for ordinary square-
grid Bernoulli percolation. They are not a completed RSW, Harris/Kesten,
critical-threshold or FK phase argument.

## Exact bottom-row positive mass

For each width parameter $k$, the module enumerates $k+1$ distinct horizontal
bonds on the bottom row. In any public rectangle shipping with their endpoints,
opening those bonds gives a valid open left-to-right path. The finite independent
product calculation is exact:

$$P_p(\mathrm{BottomOpen}_k)=
 (\operatorname{ofReal}p)^{k+1}.$$

The bottom-open cylinder is trapped inside the actual public primal crossing
event, not an alternate definition of it. Substituting the hard wide rectangle
$(2k,k)$ and $p=1/2$ yields, for every $k$,

$$2^{-(2k+1)}
 \le P_{1/2}(\operatorname{PrimalOpenCrossing}\;(2k)\;k).$$

That probability is positive, but the bound goes to zero exponentially with
width. No uniform hard-aspect amplitude, RSW or critical threshold is being
surmised from positivity at each fixed box.

## Symmetry and real ordinary-product association

Integer translations preserve ordinary-product masses through exact lattice
automorphisms. `backPrimal` localization keeps the same configuration used in
the contact work, and measure preservation applies at any integer origin.

Coordinate transpose is a **no-complement** lattice automorphism swapping $x$
and $y$. `PrimalVerticalCrossing` is the real bottom-to-top open walk in the
public primal box. It maps to the horizontal crossing of the transposed box
under explicit adjacency and endpoint calculations. The vertical long-orientation
 inequality is quoted with its real side conditions $n>1$ and
$n-1\le k+1$, not silently generalized to every box.

The ordinary-product FKG theorem is applied in the literal `percolation`
measure to measurable increasing events such as horizontal and vertical
crossings. The conversion goes through the established q=1 family theorem,
not through FK or an unproved positive-association predicate.

## Deterministic primal box junction

The central result `exists_common_vertex_of_horizontal_vertical` says: whenever
one public finite box contains an open left-to-right walk and an open bottom-to-
top walk, there is a box vertex in both supports.

There is no continuous-Jordan invocation or extra general topological axiom.
Instead, the construction is explicit:

1. `Walk.toPath` makes a simple vertical path, and its vertices become an
   injective enlarged-box `verticalCellChain`.
2. `supportWalk` opens only a list of bonds known to be in the original
   horizontal walk. This avoids saying that all unrelated primal bonds remain
   open or intersecting.
3. One specified extra step extends the supported horizontal route one column
   to the right in the enlarged box. The enlarged rectangle can then invoke the
   actual `closed_chain_blocks` guarantee.
4. Horizontal and vertical seam precursors are made zero combinatorially. Every
   internal chain bond is handled generically; the top cap one row above the
   final cell gets a separate lemma rather than being incorrectly treated as an
   internal bond.
5. If no original box vertex is shared, each value assigned by the closing
   procedure either meets a cell lying in the original vertical walk or is the
   explicitly distinguished artificial right endpoint. Disjointness support-
   by-support excludes the desired separator unless the two paths meet.

## Remaining work

The rightmost-crossing/reflection argument, effective hard-aspect RSW estimate,
block amplification and threshold conclusions remain outside this package.
Even the junction does not give a probability estimate for prescribed arms. It
provides actual deterministic geometry needed for further rectangle gluing,
not that estimate itself.

For the weaker safe-orientation upper bound, see
[the arbitrary rectangle dualities](RECTANGLE-SELF-DUAL.md), and for the mixed
finite contact configuration see
[its positive cylinder](FINITE-CONTACT-CERTIFICATE.md).
