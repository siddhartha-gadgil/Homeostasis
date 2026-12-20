# The exchange law does not restore the frequency upper bound

Here is a strengthening of [the driven example](27_open_step.md).
In the closed model we can retain **every balance and kinetic law
except the transfer association law** and still have $Q>0$. Thus
the upper half of the frequency proof cannot be extended to arbitrary
amplitude using just those equations, even if the exchange current
obeys its original law. This does not disprove autonomous convergence.

Use [the normalized equations](15_four_stage.md) with all equilibrium
amounts and $d,i,n$ equal to one. Set $q=\kappa\omega$ for a fixed
large $\kappa>0$ and a small frequency $\omega>0$. Write $\tau=\omega t$
and dots for differentiation in $\tau$. Brackets denote ordinary
$2\pi$ period means in $\tau$. Write A for the ratio $A_1$.
The construction prescribes H as a convenient parameter, and produces
the external input U in place of PR. We keep $V=AY$ throughout.

## Choice of the slow signals

Put
\[
 f(\tau)=\sin\tau+\tfrac14\sin(2\tau),\qquad A_0=1+e f,
 \qquad H-\dot H/\kappa=A_0+\dot A_0/\kappa .
\]
Use the unique periodic H. In fact
\[
 H-A_0=\frac2\kappa\int_0^\infty e^{-s}\dot A_0(\tau+s/\kappa)\,ds .
\]
In particular $H=1+O(e)$ uniformly for $\kappa\ge1$, with the
same bound for any fixed number of derivatives of $H-1$.
We choose e sufficiently small and positive, then $\kappa$ sufficiently
large, so that
\[
                     [\dot A_0(H/A_0-1)^2]>0 .                 \tag{1}
\]
Indeed $[\dot f^3]=3/8$, so $[\dot A_0^3/A_0^2]>0$ for small e.
Multiplying the left side of (1) by $\kappa^2$ gives a limit of
$4[\dot A_0^3/A_0^2]$ by the integral formula.

## Exact periodic response

For a trial continuous periodic Z near H, solve
\[
 \dot A+\kappa A=\kappa Z-\dot H,\qquad
 V=H+\tfrac{\omega}{2}\dot H,\qquad Y=V/A.
\]
At $Z=H$ the periodic solution is $A_0$ by construction. On a fixed
small closed supremum ball about H the map $Z\mapsto A$ has norm
of differences at most one, by convolution from the past. A stays
positive and bounded away from zero. The maps to $\dot A$ and
$\dot Y=\dot V/A-V\dot A/A^2$ are bounded and Lipschitz there with
constants independent of $0<\omega\le1$ at fixed $e,\kappa$.

Set
\[
 D=q(A-Z),\qquad C_1=H+\omega(\dot Y+\dot H).
\]
Return the first component of the periodic solution of
\[
 \omega\dot Z_{\rm new}=C_1+D+T-2Z_{\rm new},\qquad
 \omega\dot T=2(Z_{\rm new}-T).
\]
This linear system has matrix with rows $(-2,1),(2,-2)$ before
time scaling. It is stable and its convolution kernels for the
scalar input are nonnegative of mass one (constant input one gives
both outputs one). Thus the return map has Lipschitz constant
$O(\omega)$, since the variable part of $C_1+D$ has this bound.
At the center its return differs from H by $O(\omega)$: the
forcing differs from H by that amount and the kernel first moment
is $O(\omega)$ by time scaling. The map is therefore a contraction
of the ball into itself for small $\omega$. At its fixed point
\[
 Z,T=H+O(\omega),\quad A=A_0+O(\omega),\quad
 \dot A=\dot A_0+O(\omega),\quad Y=H/A_0+O(\omega).
\]
All signals are smooth by the differential equations. In particular
$\dot Z=O(1)$ by the fixed point equation and the uniform estimates,
hence $\ddot A,\ddot Y,\dot C_1$ are bounded as $\omega\to0$.

Finally put
\[
 U=C_1+\tfrac{\omega}2\dot C_1,\qquad
 P=6-A-Z-T-C_1-H,\qquad R=4-C_1-Y-H.
\]
All species and U are $1+O(e)+O_{e,\kappa}(\omega)$ and positive.
The H and Y equations follow from V and $C_1$, the A equation
from $\omega(\dot A+\dot H)=-D$, and the Z and T equations hold
at the fixed point. The $C_1$ equation holds by definition of U.
Differentiating the two totals gives the P and R equations with
the very same U. Indeed in physical flux time
\[
 P'=D-(D+C_1-T)-2(U-C_1)=T+C_1-2U,\qquad
 R'=-(C_1-H)-2(U-C_1)=H+C_1-2U.
\]
Thus no second flux has been freed.

There is a direct check that $U=PR$ really fails. At $\tau=\pi/2$
take first $\omega\to0$ and then $\kappa\to\infty$. We get
$A,Z,T,C_1,H,U\to1+e$ and $Y\to1$, so
$U-PR\to1+e-(1-5e)(1-2e)=8e-10e^2>0$.
The choices of large $\kappa$ and small $\omega$ can meet this
strict sign and (1) simultaneously.

## Sign

In the [exact identity for Q](27_open_step.md) we now have
$C_1-H=O(\omega)$ and $H'=\omega\dot H$. Consequently
\[
 Q=\frac{\omega}{2}[\dot A_0(H/A_0-1)^2]+O_{e,\kappa}(\omega^2)>0 .
\]
This even permits arbitrarily small amplitude if the exchange rate
and frequency are allowed to shrink as well. The two different
one-law examples in this note and [the frequency proof](22_frequency.md)
rule out two separate proposed signs. Neither example is a trajectory
of the original autonomous model. In particular the present family
has small q, where [global convergence](07_reaction_coordinates.md)
already holds when the missing association law is imposed.

## Consequence for quadratic corrections

In this construction $D$, $C_1-H$ and all eight time derivatives
are uniformly $O(\omega)$ at fixed e and $\kappa$. For P and R
this follows from the totals. Thus changing the coefficient of
$[(C_1-H)^2]$ to any fixed number cannot restore the upper sign.
More generally, adding a quadratic form in these currents and
derivatives with coefficients uniformly bounded as $q\to0$ changes
the mean by only $O(\omega^2)$. The positive leading term survives.
This observation does not exclude coefficients singular in q, or
corrections that exploit the missing transfer law.
