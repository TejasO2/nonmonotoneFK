# Literal robust arms degenerate to straight rays and are null

Public module: `FK.RobustArmNull`.

This proves an exact negative characterization of the literal robust-arm route:
under an ordinary nontrivial Bernoulli parameter, the event with robust arms
already has probability zero. It is not critical nonpercolation, and it is not
merely a reinterpretation of the earlier critical collision nullity.

## Height-zero rectangles force a straight ray

The target robustness definition quantifies over **every** integer rectangle
containing a contact, including a rectangle of height zero. Choose such a box
ending at a prescribed target $i$ steps west. Its open walk is confined to one
row. For a cut separating the $i$-th from the $(i+1)$-st ray bond, a
support-limited vertical-cut lemma proves that the unique crossing horizontal
bond is present in the walk.

The uniqueness of this crossing bond in the supported subgraph forces the walk's
coordinate labels, even if the walk backtracks. Thus

$$\operatorname{RobustLeftArm}(\omega,u)
 \iff \forall N,\,
 \operatorname{IsOpenIn}(\omega,\operatorname{rayWalk}(\text{west},u,N)).$$

The reverse implication remains the already-proved straight-ray construction;
the new forward assertion is the concrete geometric degeneration of robustness.

## Bernoulli mass exactly zero

At fixed contact $u$, select the first $N$ distinct forced straight-ray bonds.
The robust event lies in the corresponding finite all-open cylinder, so its
ordinary Bernoulli mass is at most $p^N$ for **every** $N$. Taking limits gives

$$P_p(\operatorname{RobustLeftArm}(u))=0 \qquad(p<1).$$

Since the set of integer contacts is countable, existence over all integer
contacts also has zero mass. The configuration containing all four robust arms
is contained in this event, so it too is null for every $p<1$. Specializing to
$p=1/2$ shows that the literal full four-arm event cannot furnish the intended
positive-probability random Harris input.

## Consequences and nonconsequences

Unlike m5's critical collision nullity, this uses no Burton–Keane,
CriticalCoexistence or percolation hypothesis, and works at every p<1. The
robust predicates themselves are therefore generically empty except on a null
set for any Bernoulli sample.

This does not refute weaker bounded arms, nonrobust/random box arms, finite
contact certificates, or a replacement random contact condition. The explicit
deterministic split-ray configuration remains configurationwise valid but null
as a Bernoulli event. It likewise shows no contradiction with robust finite-
patch coexistence: exact cluster coexistence and open-ray robust arms are not
interchanged.

No critical probability, RSW, FK phase or Harris/Kesten proof follows. For the
finite collision still available at the input level, see
[the alternating-contact module](HARRIS-CONTACT-COLLISION.md).
