# Nonparallel multi-edge enhancement

Public module: `FK.NonparallelMultiEnhancement`.

Two different enhanced labels can have a positive closed-cutset enhancement
when their bypasses share a **mandatory unenhanced** edge. This avoids the
parallel-bank no-cutset theorem without weakening its observation.

## Two-edge bypass

Suppose at target $e$, the other-edge connection event is exactly
$K_e(\eta)\leftrightarrow \eta_f\wedge\eta_g$, with $f$ enhanced and prominent
unenhanced $g$ distinct from $e$. Eligible cutsets cannot contain enhanced $f$
or current $g$. If $g$ is open, constructing a config with precisely $f,g$ open
forces the cutset to close both, hence a connection violates it. Therefore
g-closed is forced. Conversely, closing g defeats $K_e$, and $\{g\}$ is itself
an eligible closed cutset.

Consequently the certificate reference mass is $1-r_g$, giving lower enhanced
rate
$$

 p+(p'-p)(1-r_g).
$$

The term parallel-bank witness 'sole enhanced edge open connects everything'
does not apply: here *both* bypass edges are needed.

## The all-but-one enhanced mandatory mechanism

The mandatory-edge mechanism applies whenever closing $g$ prevents $K_e$—but
g-open need not determine $K_e$ on its own—and the fully open
configuration does connect. Enhancing every edge except $g$ has two cases:

- eligible cutset $\chi\subseteq\{g\}$;
- if $g$ is current open, it cannot be in the closed cutset, so $\chi=\emptyset$.

The latter contradicts the fully open connection. Hence closure of $g$ is
exactly the certificate event. Even an arbitrarily large enhanced set need not
collapse under this coherent additional assumption. The reference mass and
lower rate take the same one-mandatory-coordinate formulas.

## Real nonparallel triangle and actual FK marginal

The simple free triangle enhances labels $0=01$ and $1=02$, whose unordered
endpoint pairs differ. So these are genuinely nonparallel and not a
subsingleton from the earlier calculation. Off-edge $0$ connectivity is
$\omega_1\wedge\omega_2$; off-edge $1$ connectivity is $\omega_0\wedge\omega_2$.
The **unenhanced** edge 2 supplies a successful certificate for both, having
mass $1/3$ and lower rate $5/9$ at public half parameters. The increment is
strict throughout $p<p'<1$.

The finite triangle's normalized FK law is directly enumerated using its true free
weight and partition $23/64$. On each enhanced edge:
$$

 \operatorname{tri.fkMeasure}(\text{that edge open})=14/23,
$$

strictly above lower-enhanced $5/9$. The lower enhanced product is therefore
not identified with `tri.fkMeasure`; the strict inequality is checked on the
same configuration space.

## Exact scope

This is a finite-device certificate and normalized-mass computation with
explicit structural hypotheses. The mandatory-edge result does not assume a
general form for every graph or provide infinite projective mutual dependence.
It proves neither essential enhancement’s full graph criterion, an infinite FK
source phase, nor Theorem 1.4/1.10/1.11/5.1, Harris/Kesten or $p_c=1/2$.

See [the known parallel-bank obstruction](PARALLEL-MULTI-ENHANCEMENT-OBSTRUCTION.md)
for the contrasting mechanism, and [the exact normalized single-bank calculation](DEPENDENT-PARALLEL-BANK.md).
