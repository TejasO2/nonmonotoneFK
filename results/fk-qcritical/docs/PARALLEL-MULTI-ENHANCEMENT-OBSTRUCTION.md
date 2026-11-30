# Parallel multi-enhancement obstruction

Public module: `FK.ParallelMultiEnhancementObstruction`.

This is an exact failure of the lower closed-cutset mechanism on a shared
parallel bank when two or more edges are enhanced. It is not a no-go for
essential enhancement on arbitrary graphs.

## Why the eligible cutset cannot exist

Suppose sole opening $a$ realizes the connection event $K_e$ while every other
coordinate is closed. If $a$ belongs to the enhanced set $A$, any permitted
certificate cutset for $K_e$ must avoid $a$, otherwise it is prohibiting the
already-open alternative. With that label open, the specification's closed-
cutset event can never be satisfied.

The abstract sole-open lemma uses the actual cutset exclusion, not a vague
combinatorial argument. On a genuine two-vertex parallel bank, let
$\omega$ open only the enhanced label $a$. For a distinct enhanced $e$, other-
open iff at least one auxiliary is open supplies the connection witness.
Thus the certificate event for $e$ is empty, and both certificate probability
and cutset weight are zero.

For an enhanced set $A$ that is **not subsingleton**, this occurs at every
enhanced coordinate. Unenhanced coordinates already retain $p$ by definition.
Therefore the entire lower enhanced profile is constantly $p$, and
$$

 \operatorname{lowerEnhancedLaw}(A,p,p')=
 \operatorname{bernoulliProduct}(p).
$$

No ordering between $p$ and $p'$ is needed to derive this rate identity; the
zero event kills the enhancement contribution. Any $p\le p'$ suffices to
state the lower-law equality.

## Actual normalized FK remains strictly enhanced

For the real normalized free FK bank the open mass was already computed as
$$

 \frac{p}{1-(1-p)^m+q(1-p)^m}.
$$

At $0<q<1$ and $0<p<1$, its denominator lies strictly between $0$ and $1$,
so the open marginal is strictly greater than $p$. The collapsed lower law
is therefore strictly below the genuine normalized FK marginal, not another
identification of the lower product and the FK law.

## Sharpness rather than general nonexistence

If $A$ is a subsingleton containing $e$, there cannot be a distinct enhanced
partner. The previous formula is recovered exactly:
$$

 p+(p'-p)(1-p')^{|E|-1}.
$$

For $p<p'$ and $p'<1$, the positive auxiliary cutoff makes the increment
strictly positive. Hence the theorem is about breakdown of this particular
multi-parallel cutset mechanism, not disappearance of all enhancement.

## Scope

The inputs are finite free-boundary parallel labels, all joining the same two
vertices, and the specified lower cutset definition. Additional detours or
infinite connectivity need new analysis. There is no general DLR, AG,
infinite-volume, Harris/Kesten, or Theorem 1.4/1.10/1.11/5.1 conclusion.

See [the exact one-enhanced-edge bank](DEPENDENT-PARALLEL-BANK.md) and
[the disjoint finite-pair families](DISJOINT-PARALLEL-STATE-DEPENDENT.md),
whose positive results are not contradicted.
