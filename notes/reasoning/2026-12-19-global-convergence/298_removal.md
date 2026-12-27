# Separate detection of removal binding under a rate comparison

[Variation.last_channels](lean/VariationTransferTest.lean) strengthens
[297](297_transfer.md). Suppose a failure occurs at positive growth m.
For the same adjoint orbit and the same measure at the greatest failing
growth M, the transfer direction always registers. In addition the removal
direction registers whenever
$$
                 J (O-A) < (A+M) O .
$$
Here A is ADP release, J is catalytic phosphotransfer, and O is catalytic
removal of phosphate. The inequality is automatic for all positive growth
if $A\ge JO/(J+O)$. It can also be checked at m since M is at least m.
The two detections need not occur at the same time. For the removal
direction, binding consumes ADP-bound EnvZ and free OmpR-P. These are
statements about a hypothetical obstruction. No measured response size
or in vivo rate comparison follows.

## Five differences

Use the adjoint coordinates $(u,v,w,d,e,f)$ of [153](153_periodic.md)
and write $D=M-d/dt$. Suppose $d=u$ throughout. The [first derivative](lean/VariationRelease.lean)
forces $Of=A(v-u)$. Set $c=\min(1,O/A)$, $\theta=1-cA/O$,
$$
 p=v-u,\quad l=w-v,\quad r=-w,\quad g=e-f,\quad s=u-e+cf.
$$
Then $v-e=s+\theta p$. With $a=k_5 x_4$ and $b=k_5 x_3$ in zero-based
Lean indices, the exact equations are
$$
\begin{aligned}
 Dp&=-(A+B)p+Cl,\\
 Dl&=Bp-(C+D_0)l+Fr,\\
 Dr&=D_0 l-Fr+ag,\\
 Dg&=J(s+\theta p)-(I+a+b)g,\\
 Ds&=(A-J\theta)p-Js+(I+cb)g .
\end{aligned}
$$
Here $D_0=k_3$ denotes ATP release. The sum of the coordinates is
$(c-1)f$ with sign opposite to p or zero. Thus the sum L of the
five absolute values is [at least twice](lean/VariationSigned.lean)
$|p|$. It is positive on every covector detecting a redistribution.

Pair the rows with their coordinate signs. Each positive transition
contributes at most zero and the excess loss $(1-c)b$ is harmless.
Only the coefficient $A-J\theta$ can spoil this bound. Its positive
contribution is at most $2\max(0,J\theta-A)|p|$, [strictly below](lean/VariationColumns.lean)
$ML$ under the rate comparison. Thus the fixed signed functional touching
L increases strictly to the right. The [unit-time increase](lean/VariationRemoval.lean)
of its squared norm contradicts compact maximality for the bounded
adjoint and the time-shift identity for the [measure](lean/VariationBoth.lean).

[Variation.global_of_channel](lean/VariationTransferTest.lean) allows
either direction as the strictness test where this rate comparison holds.
Outside it, the unconditional transfer test remains available.
