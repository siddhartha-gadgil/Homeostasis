# A slow supply bound removes all abundance restrictions

**Theorem.** Normalize $F=1$. For some $\epsilon>0$ the conditions
\[
 \max_{G\in\{A,B,C,D,N,O\}}|G-1|\le\epsilon,\qquad
                         0<J\le1/300+\epsilon
\]
suffice for global convergence at every growth rate, for all
$I,b,k,E,R>0$. Use the closed convention of 04.

This gives an explicit range at seven equal rates, complementing
[144](144_quarter.md) at the other end and the qualitative result
of [78](78_uniform_transfer.md) over compact rate families. Slow
delivery need not mean small flux. The proof bounds the relative
rate of change of the supply $Jc+mE$ of free EnvZ, so the
concentrations may be arbitrarily large. It works even when a
transfer complex almost always delivers its phosphate and the
predicted output is far below the closed set point. The factor
300 is a sufficient separation with no claim of optimality.

## The supply on an invariant set

At the equal centre take $0<J\le1/300$, $0<m\le1/8$, allowing
$I=0$. Scale concentrations to set $k=1$, changing b accordingly.
On **any** compact interior invariant set we will prove
$\max y<2$. Use [147](147_block_area.md) directly for $E\le6/7$
(the strict peak estimate holds at equality). Assume $E>6/7$.
Write
\[
 j=Jc+mE,\quad q=j'/j,\quad P=p+c,\quad w=r+c,\quad
 g=br,\quad v=bp,\quad D_0=I+J+m .
\]
Here t denotes ATP-bound sensor. Then
\[
 P'=t-Jc-mP,\quad w'=h-Jc+m(y+h),\quad
 q'=J(gP'+vw')/j-(D_0+g+v+q)q .
\]
The last identity follows by differentiating $c'=bpr-D_0c$.
Since $q\ge-D_0$ and $P',w'\ge-j$, at a negative minimum of q
we get $q\ge-J$. Extrema throughout the proof are taken along
whole trajectories through extremizers.

Put $H=\max h/j$, $x=a+h$. We first show
\[
 x/j\le2.1+1.02H,\qquad z/j\le (1+2.1+1.02H)/1.48,
                    \qquad t/j\le0.51\max(z/j).
\]
In the order $x,x+z,x+z+t$ the normalized equations have matrix
\[
 C-(m+q)1,\qquad C=\begin{pmatrix}-2&1&0\\1&-2&1\\0&1&-1\end{pmatrix}
\]
and forcing $(h/j,1,1)^\top$. Compare from the infinite past with
$C+1/300$ (scalar shifts multiply the identity), a Hurwitz Metzler
matrix by the leading principal minors of its negative. The first
component at constant forcing $(H,1,1)^\top$ is
$(53910000+26730300H)/26461499$. The other two bounds follow at
maxima of $t/j$ and $z/j$ from $t'=z-(2+m)t$ and
$z'=a+t+j-(2+m)z$.

For the output side use
\[
 B=y+0.625h-1+0.15z+0.125t,\qquad M=\max B/j.
\]
All terminating decimals are exact. At a positive maximum,
\[
 0\le 1.15j+(0.15-0.375y)a-0.25h-0.175z-0.1t+B/300 .
\]
If $y\ge1$, the shifted bound of [06](06_logarithm.md) gives
$B\le1.5a+1.625h+1.15z+0.625t$. Thus
$(0.15-1/300)M\le1.15$. If $y<1$, use
$B\le0.625h+0.15z+0.125t$ and $a=x-h$ to obtain
\[
 0.397h+0.174z+0.099t\le(1.465+0.153H)j .
\]
Consequently $M\le\max(8,1.58(1.465+0.153H))$.

At a maximum of $h/j$ either $y\ge1$, giving $0.625H\le M$,
or $(2-1/300)H\le a/j\le 2.1+0.02H$. It follows that $H\le13$
and $M\le8$. In particular $t/j<6$, and
\[
 m(y+h)/j\le1/E+m(M+0.375H)<3 .
\]
At a positive maximum of q we now have $q\le16J$ by its equation.
Thus the input at past time $-\tau$ satisfies
\[
                       j(-\tau)\ge j(0)e^{-16J\tau}.
\]

## A backward test at the peak

Suppose $Y=\max y\ge2$, attained at time zero. In the order
$X=(a,z,t,h)^\top$ write the absolute balance as
\[
 X'=(S(y)-m)X+e_z j,\qquad
 S(y)X=(z-(1+y)a+2h,\ a+t-2z,\ z-2t,\ ya-2h)^\top .
\]
Use the two choices
\[
 (d,\rho)=
 \begin{cases}
 (1/16,1)&m\le1/120,\\
 (1/5,2/3)&m>1/120 .
 \end{cases}
\]
Then $d\ge m+16J$ and $Jc(0)/j(0)\le J/(J+m)\le\rho$.
The peak equation gives
\[
                   Ya(0)-h(0)\le\rho j(0).
\]
We will contradict this using a continuous piecewise smooth
column b on a past-time interval $[0,T]$ satisfying
\[
 b(0)\le (Y,0,0,-1)^\top,\quad
 b'\le(S(l)^\top-d)b\quad(0\le l\le Y),\quad
 b_z\ge0,\quad b(T)\ge0,\quad\int_0^T b_z\,d\tau>\rho .
\]
Indeed the derivative of $e^{(d-m)\tau} b(\tau)^\top X(-\tau)$
is at most $-e^{(d-m)\tau} b_z(\tau) j(-\tau)\le-b_z(\tau)j(0)$.
This gives the contradiction by integration. Downward jumps
of b are also allowed since X is nonnegative.

For $2\le Y\le32$ the [integer checker](computations/verify_peak.py)
constructs piecewise linear b on 16 intervals of peak values.
It starts with the lower endpoint as first entry and uses the
upper endpoint in the differential test. For a linear segment,
testing both ends suffices by affinity for each fixed l. The
componentwise minimum uses the upper endpoint only for the
term $-l(b_a-b_h)$ when $b_a>b_h$, otherwise zero.
The mesh is $1/800$ up to time one and $1/80$ up to time 18.
Integer arithmetic checks signs, slopes and the trapezoidal
integrals exactly. The least integrals are respectively
$16302085338314$ and $10679069149860$ divided by $16000000000000$.

## Arbitrarily large peaks

For $Y\ge32$ remove the discount by writing $b=e^{-d\tau}v$.
Start v at $(Y,0,0,-1)^\top$ and follow the componentwise
minimum adjoint until $T_0=3/(Y+1)$:
\[
 v_a'=v_z-v_a-Y(v_a-v_h)_+,\quad
 v_z'=v_a+v_t-2v_z,\quad v_t'=v_z-2v_t,\quad
 v_h'=2(v_a-v_h).
\]
As long as $v_a\ge0$, the middle two entries are nonnegative,
$v_h\ge-1$ and $v_a\ge(Y+1)e^{-(Y+1)\tau}-1$. This last lower
bound stays positive through $T_0$, so the estimates hold there.
Its integral is $1-e^{-3}-T_0$. Thus at $T_0$
\[
 v_z\ge e^{-2T_0}(1-e^{-3}-T_0),\qquad
 v_h\ge-1+2e^{-2T_0}(1-e^{-3}-T_0).
\]
Using $20<e^3<21$ and $T_0\le1/11$ allows a downward jump
to $(2/5,2/5,0,2/5)^\top$.

Continue with $l=0$. This gives the minimum adjoint since
$v_h\ge v_a$: first $v_z-v_t$ remains nonnegative by its
equation with forcing $v_a$, then $v_a-v_z$ by its equation
with forcing $v_z-v_t$, and finally $v_h-v_a$ by its equation
with forcing $v_a-v_z$. All entries stay nonnegative. Integrating
the three-state resolvent, the discounted z integral from this
jump to infinity is
\[
 e^{-dT_0}\frac{(2/5)(1+1/(1+d))}{2+d-1/(2+d)-1/(1+d)}>\rho ,
\]
using $e^{-dT_0}\ge1-d/11$ in both cases. Hence a finite T works.

## From the peak to uniform convergence

The peak bound gives the area contradiction in 147 for
$0<m\le1/8$. For $m>1/8$ use [112](112_growth_binding.md).
To pass to a neighbourhood suppose failures approach the stated
centre range. Normalize $E=F=1$. By [110](110_fast_complex.md)
extract limiting parameters with $0<J\le1/300$, positive finite
$b,k,R$ and finite nonnegative I and m. Growth tending to zero
is already excluded by 142.

At positive limiting growth up to and including $1/8$, every
Hausdorff limit of the compact invariant supports in 36 is
invariant and interior by the two production terms and the
balances, including at $I=0$. The strict peak estimate puts
all sufficiently late supports within $ky\le2$. The uniform
negative area bound of 147 persists under the vanishing matrix
perturbations from the six ratios, since the norm is fixed
and limiting dilution is positive. This contradicts 36.
Above $1/8$ the strict norm estimate of 112 persists in the
same way on deviations about the current equilibrium, using
$ky_*\le1$ at the limit. This proves uniformity.
