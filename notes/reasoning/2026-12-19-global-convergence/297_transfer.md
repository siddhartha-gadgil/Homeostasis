# Phosphotransfer binding alone must be detected

[Variation.last_transfer](lean/VariationTransferTest.lean) strengthens
[296](296_binding.md) at any last positive-growth failure. There is a
bounded entire adjoint detecting the association of phosphorylated EnvZ
with unphosphorylated OmpR at some time. The common probability measure
constructed using finite time shifts has full chemical support and
$$
\int (z(C-U))^2\,d\mu>0 .
$$
Here the vectors A,Z,T,H,C,U are as in [296](296_binding.md).
C−U consumes EnvZ-P and free OmpR and forms the transfer complex.
No conclusion for the removal direction alone follows from this proof.
The result is qualitative. It does not establish a measurable response
size, intervention outcome or the existence of any failure.

## Proof by a maximum of three squared differences

Write x for the base trajectory, z for the adjoint, D for
$m-d/dt$, and use zero-based Lean rate and species indices.
Suppose z(C−U) vanishes along a trajectory. Differentiating gives
$k_7 z(Z-U)=0$, so zZ equals zU. Differentiate again and use
$x_0>0$ to eliminate the remaining binding term. For
$$
 p=k_1 z(A-Z),\qquad q=k_2 z(Z-T),\qquad r=(k_2 k_4/k_3) zT,
$$
the [exact equations](lean/VariationTransfer.lean) are
$$
 Dp=-k_0 p+k_1(1+x_6/x_0)(q-p),\quad
 Dq=k_2(p-q)+k_3(r-q),\quad Dr=k_4(q-r).
$$
At any component s attaining $G=\max(p^2,q^2,r^2)$,
[the signs give](lean/VariationMaximum.lean) $sDs\le0$.
Thus the ordinary derivative of its square is at least $2mG$.
If all three components vanished, the two equalities and their
derivatives would imply that z kills every redistribution. Therefore
for a sensitive initial covector G starts positive. Its [value at
time one](lean/VariationGrowth.lean) must be strictly larger, since
otherwise its maximum on the unit interval could be attained before
the right endpoint, contradicting [strict increase to the right](lean/VariationRise.lean).
The compact lifted orbit closure now [rules out](lean/VariationDetect.lean)
permanent invisibility along the bounded adjoint constructed earlier.

For the measure argument the [finite time identity](lean/VariationForm.lean)
holds for every continuous degree-two functional of the restricted
covector, including G. If the transfer integral vanished, applying the
identity to the transfer square at each real time would give invisibility
at that time everywhere on the support by continuity. Consequently
G would grow strictly in unit time at every support point. Its integral
is unchanged, a [contradiction](lean/VariationChannel.lean). This uses
the stronger time identities available for the constructed measure.

[Variation.global_of_transfer](lean/VariationTransferTest.lean) now
requires strictness only on directions seeing transfer binding, with
nonnegativity still required on the whole candidate set. As before,
one must cover each growth at or above the target or already know
stability there.
