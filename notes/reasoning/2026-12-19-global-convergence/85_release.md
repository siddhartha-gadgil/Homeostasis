# Fast output binding with all transfer kinetics unrestricted

Use [84](84_output_only.md) with the following conditions on the
seven first-order rates in compact positive ranges:
\[
 (B+F)C+B^2\le B(D+F+BD/F),\qquad
               3(B+O)\ge4\max\{B+C,O\}.                       \tag{1}
\]
There exist finite K and positive $\epsilon$ depending only on
these ranges such that
\[
                  k\min(E,R)\ge K,\qquad 0\le m\le\epsilon
\]
guarantee global convergence for **all positive b,I,J**. Here b
binds unphosphorylated OmpR to phosphorylated EnvZ, I dissociates
the resulting complex and J releases OmpR-P. Neither abundance
ratio is restricted. Use the usual initial conditions and
closed classification in 84. For instance $B=C=D=F=1$, $O=2$
works for arbitrary fixed positive A and N.

The second condition implies $C\le O$. Thus by 84 the only
remaining case has finite positive limiting d and $\tau>0$,
where we no longer have a lower bound on I. We replace the
comparison of instantaneous derivatives there by a comparison
over an interval of rising release flux.

## An exponential response bound

Let $L,J>0$ be arbitrary. On $[0,T]$, $T>0$, suppose
$j'=J(v-j)$, $0\le j<v$ in the interior and v is continuous,
nonincreasing. Suppose $Q(0)\ge v(0)>0$ and while $Q\ge j$,
\[
                         Q'\ge(4L/3)j-LQ                       \tag{2}
\]
almost everywhere, with Q absolutely continuous. Then
$Q>j$ up to and including time T, provided $j(0)<v(0)$.

To prove this, take any candidate first contact time $t>0$.
Replace v on $[0,t]$ by its average b with weight $e^{Js}$.
The corresponding solution $j_b(s)=j(0)e^{-Js}+b(1-e^{-Js})$
has the same endpoint at t and is at most j on the whole
interval. Indeed the weighted average on every initial segment
is at least b. Also $Q(0)\ge b>0$ and $j(0)<b$ by strict
increase. The response lower bound in (2) with initial value b
and input $j_b$ is linear in the pair $j(0),b$. It therefore
suffices to treat normalized initial pairs $(1,1)$ and $(0,1)$.
For the first the input is constant one and the lower response
exceeds one at positive time.

For the second put $x=Lt,y=Jt$. The lower response minus the
input at time t equals
\[
 e^{-x}+\tfrac43\left(1-e^{-x}
       -x\frac{e^{-y}-e^{-x}}{x-y}\right)-1+e^{-y}.
\]
With $s=(x+y)/2$, $u=|x-y|/2$, multiplication by $3e^s$
gives
\[
                  e^s+2\cosh u-4s\,\frac{\sinh u}{u} .        \tag{3}
\]
Use continuous values at zero throughout. For $u\ge2$, the
derivative in s is positive for $s\ge u$ and the value at
$s=u$ is $3e^{-u}$. For $0\le u\le2$, the minimum over all
real s is positive if
\[
              \log(4\sinh(u)/u)-1-\tfrac12 u\coth u<0 .
\]
The left member is increasing, since its derivative times
$4u\sinh^2 u$ is
$u\sinh(2u)-2\cosh(2u)+2+2u^2$ with coefficients
$(n-2)2^{2n}/(2n)!$ at degree $2n$ for $n\ge3$ and no
lower terms. At $u=2$ the logarithm is strictly less than 2
and $\coth 2>1$. This proves (3) positive, excluding contact.
The [symbolic check](computations/verify_release.py) verifies
the reductions.

## Application to the limiting transfer reaction

Use the absolute limiting trajectories of 84, with
$Q=Oh+Bz,\ g=j-Q$ and net association flux v. Put
$L=\max(B+C,O)$. On $g\le0$ we have $h'\ge j-Oh$ and
$z'\ge j-(B+C)z$, so
\[
                Q'\ge (B+O)j-LQ\ge(4L/3)j-LQ .
\]
On $g>0$ use (3) of 84, giving $Q'\ge Bg$.
Suppose g takes a positive value. By translating to points
approaching its supremum and taking a subsequence, we have
a complete limiting trajectory with a positive maximum at
time zero. All balances persist by the integrated equations,
including $ay=0$ and the two continuous transfer equations.
Since $Q'\ge Bg$ locally and j is continuously differentiable,
$j'(0)\ge Bg(0)>0$ by the left difference quotient. Thus
$v(0)>j(0)>Q(0)$.

On the maximal preceding interval with $v>\max(j,Q)$, j is
strictly increasing and v is nonincreasing by the equations
of 84, since $Ft,Oh\le Q$. This uses only $I\ge0$. The interval
has a finite left endpoint since $v-j$ is bounded below there
by its positive final value, while j is bounded and nonnegative.
At the left endpoint $v=Q>j$. The exponential comparison now
gives $Q(0)>j(0)$, a contradiction.

This proves $g\le0$ on every complete trajectory. For the
last constant-output step of 84, if a backward limit has
constant positive y then $j=Q$ identically and $j'\ge D_0$
by (3) of 84. Here $D_0=B(O-C)z+BOh+B(Aa+Dt)$.
In particular $j'\ge0$. If $j'>0$ anywhere, then $v>j=Q$
there. On the maximal preceding interval of strict inequality,
v is nonincreasing and j increasing, again impossible because
$v-j$ stays bounded below by its positive final value. Thus
$j'=0$, forcing $D_0=0$. The same contradiction as in 84 gives
zero output. The normalized correlation argument of 83–84 now
finishes the proof.
