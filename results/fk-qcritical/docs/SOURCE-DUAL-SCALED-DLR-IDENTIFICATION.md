# Scaled-axis identification of a dual source-DLR/FK phase

Public module: `FK.SourceDualScaledDLRIdentification`.

This combines the low-primal singleton/dual identification with scaled-axis
Peierls existence. The actual dual pushforward is simultaneously a genuine
high source-DLR/FK member and an almost-sure exact-one phase, including a new
explicit endpoint omitted by the older selected window.

## Low-primal singleton and actual high-class membership

Fix $0<q<1$, $0<r<1$, and $4(1-r)<1$, and assign the low primal parameter
$p=\operatorname{dualParameter}(q,r)$. The exact identity
$\operatorname{prime}(q,p)=1-r$ gives $3\,\operatorname{primeNN}<1$ via the
first-moment condition. The established source theorem therefore makes the
whole low-primal family a singleton with a.s. nonpercolation.

Every such low-primal source $\mu$, not just an existentially exhibited one,
has its actual face-dual pushforward in every supplied compatible high
`SourceDLRMeasures` class and the total high `SourceFKMeasures` family by the
previously proved selected identification and $(-1,-1)$ translation cancellation.

## Exact-one under scaled-axis Peierls

With the additional inequality $\sqrt{168/169}<r$, the same identified high law
has a.s. `GlobalExactlyOne`. The algebraic dual-parameter identity makes this
exactly the scaled-axis hypothesis $\sqrt{168/169}<1-\operatorname{primeNN}$.
The scaled-axis dual-phase theorem supplies existence; the selected
source-DLR/source-FK membership is not inferred from the cluster event but comes
from the actual identification.

The packaged low-primal theorem then gives a singleton nonpercolating source
family whose unique law's actual pushforward belongs to both high classes and
has one infinite cluster almost surely. This is nonvacuous at all displayed
parameters.

## New endpoint with the older hypothesis false

At $q=1/2$, $r=338/339$, exact arithmetic gives
$\operatorname{dualParameter}(q,r)=1/677$, and the scaled-axis inequalities both
hold. The package therefore adds genuine high source-DLR/FK membership to the
previous phase-only $1/677$ endpoint. It also proves
$\neg(\sqrt{169/170}<338/339)$, so the previous selected identification+exact-one
window genuinely does not justify this endpoint.

## Scope

The identification applies only to low-primal families at the literal dual
parameter and their selected high images. It does not prove arbitrary high-rate
source uniqueness, tail agreement, coexistence, sharp curves, RSW, Theorem 1.11,
general Theorem 5.1, or Harris–Kesten $p_c=1/2$. See the preceding
[selected identification](SOURCE-DUAL-DLR-IDENTIFICATION.md),
[dual preimage reduction](HIGH-SOURCE-DUAL-PREIMAGE.md), and
[scaled-axis dual window](SOURCE-DUAL-SCALED-AXIS-WINDOW.md).
