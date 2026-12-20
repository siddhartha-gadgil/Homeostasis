# Closed system at low effective phosphorylation with all transfer rates free

At zero dilution drop the relative condition in
[92](92_relative_turnover.md). Keep $A,B,N,O$ in compact positive
ranges, $D+F$ bounded below by a positive constant and $C/(D+F)$
bounded above. For sufficiently small $f=CF/(D+F)$ there is global
convergence in the [closed sense of 04](04_execution_trace.md)
for **all b,k,I,J,E,R positive**. In particular no comparison of
phosphorylation with the residence time of the transfer complex is
needed. The stationary boundary exception above threshold remains.

We use the idea of controlling products of individual reaction
maps in [polyhedral Lyapunov theory](https://giuliagiordano.dii.unitn.it/docs/papers/ConferenceProceedings/CP013_2015_CDC_polyhedral.pdf).
Here only one coordinate is tested after a product. Keeping the
exact evolution between resets gives a strict bound even when
three directions are slow. The resetting is a representation of
a linear equation along an actual solution, with no modification
of the kinetic model.

## Reduction to slow transfer turnover

Suppose failures occur with $f\to0$. By 04 and 92 take an interior
compact invariant set disjoint from the equilibrium above threshold
and assume
\[
                        I+J\le K f .
\]
Use stars for equilibrium values, include the equilibrium in absolute
estimates and allow K to increase. Use the notation of 90 with
$Z=a+h+z+t$, $u=y+h$, $j=Jc$, $L=D+F$, $r_0=C/L$.
Let $\Delta$ denote deviations from equilibrium and put
\[
 X=\Delta Z,\qquad U=\Delta u,\qquad H=\Delta h,\qquad
 C_1=\Delta c,\qquad G=X-U,\qquad D_1=X+C_1 .
\]
Write $M=\max(\|X\|_\infty,\|U\|_\infty)$ on the invariant set.
Indeed $|C_1|\le M$ by comparison from the past in
\[
 C_1'=-(I+J+g+v)C_1-gX-vU,\qquad g=br,\quad v=bp_* .
\]
If M vanishes then $U'=JC_1-OH$ gives $H=0$ and the stable
nucleotide equations in 90 force all deviations to vanish. Hence
$M>0$.

## The output complex is small even on the deviation scale

We prove
\[
                           \|H\|_\infty=o(M).                  \tag{1}
\]
First the stable rows of 90 with $x=\Delta(a+h),T=\Delta t/r_0$
and inputs X,H give
\[
             \|x\|_\infty+\|T\|_\infty+\|\Delta a\|_\infty
                         \le K(M+\|H\|_\infty).
\]
Use $Q=\max Z$ including the equilibrium. At $kQ\to0$ the
equation
\[
 H'=ka(U-H)+ky_*\Delta a-(N+O)H
\]
gives (1) directly because $ky_*=Af/(B\beta)$ with
$\beta=O/(N+O)$.

For $kQ$ bounded below we first prove $u=o(Q)$ uniformly.
By $Ft\le 2fZ$ and $j'\ge-(I+J)j$, integrating
$Z'=j-Ft$ over a future interval of length $1/f$ gives
$j\le K f Q$. The shifted estimate in 90 gives $u\le KQ$.
If $u\ge\epsilon Q$ at some time, then on the preceding interval
of length $1/\sqrt f$ it is at least $\epsilon Q/2$ by $u'\le j$.
On that interval both $\int h/Q$ and $\int kay/Q$ are bounded
by constants by the u and h equations. Thus $\int a/Q$ is
bounded as well. Indeed where $h<\epsilon Q/4$ use
$ky\ge k\epsilon Q/4$, and the complementary set has bounded
length. Integrating $(a+h)'=Bz-Aa$ and $t'=Cz-Lt$ gives
bounded integrals of $z/Q,t/Q$ as well. But the shifted weight
gives $y\le K(Z+f/k)$, contradicting the lower bound on the
integral of $u/Q$ as the interval grows. This proves the claim.

Thus (1) follows unless $M/Q\to0$ after extraction. In that
case $Z/Q\to1$ uniformly, $h/Q\to0$, and $a/Q$ is bounded below
away from zero. To see the last assertion use the uniform gain of
the two stable nucleotide rows with inputs $Z/Q,h/Q$ and the
constant response to $1,0$, whose a component is
$(B/A)/(1+B/A+r_0)$. Consequently $ka$ has a positive lower
bound, possibly no upper bound.

In this case the pair $(U,H)$ has uniformly bounded gain for
inputs $JC_1,ky_*\Delta a$. In coordinates $(U-H,H)$ its
homogeneous matrix is
\[
                    \begin{pmatrix}-ka&N\\ka&-N-O\end{pmatrix}.
\]
For nonnegative solutions the derivative of
$(U-H)+(1-\epsilon)H$ is
$-\epsilon ka(U-H)-[O-\epsilon(N+O)]H$. Choose a fixed
sufficiently small positive $\epsilon$. Positivity gives the
same decay estimate in weighted absolute norm for signed data.
Hence $\|H\|_\infty\le K f(M+\|H\|_\infty)$ by the nucleotide
bound, proving (1) in the remaining case.

## A scalar feedback estimate at the closed set point

With $\alpha=f/B$ and $\theta=D/L$, the [shifted weight](06_logarithm.md)
uses
\[
 L_1=(1+\alpha)a+z+\theta t+(\alpha+\beta)h,\quad
 V=L_1+y_*-y,\qquad V'=k\beta a(L_1-V).
\]
Since $V_*=L_{1*}$, comparison from the past gives
$\|\Delta V\|_\infty\le\|\Delta L_1\|_\infty$.
The coefficient $k\beta a$ has a positive minimum for each
individual compact interior set. By (1) and
$(1-\theta)\Delta t=(f/L)T$, we have
$\Delta L_1=X+o(M)$, $\Delta V=G+o(M)$ uniformly. Thus
\[
                  \|G\|_\infty\le\|X\|_\infty+o(M),\qquad
                  M\le2\|X\|_\infty+o(M).                    \tag{2}
\]
This uses zero dilution through the exact set point identity.

Also $X'=JC_1-fT=O(fM)$. Tracking the stationary nucleotide
response yields
\[
 T=\zeta X+o(M),\qquad \zeta=(1+B/A+r_0)^{-1}.
\]
Indeed subtract $((B/A)\zeta X,\zeta X)$ from $(x,T)$.
The error inputs are $AH$ in the first row and bounded multiples
of $X'$ in both. Apply the stable block estimate of 90.

## Resets of one row

Set $s=f\zeta$. Then with $e=o(sM)$ uniformly we have exactly
\[
 \begin{aligned}
 X'&=J(D_1-X)-sX+e,\\
 D_1'&=I(X-D_1)-sX+e-gD_1+v(G-D_1).
 \end{aligned}                                                 \tag{3}
\]
Fix a trajectory. Regard the coefficients and the functions e,G
as prescribed. Represent the last two terms by jumps resetting
$D_1$ to zero or G at rates g and v respectively, leaving X
unchanged. The expectation solves (3) by conditioning on the
next infinitesimal interval. Each rate is bounded for the fixed
system so only finitely many jumps occur almost surely on a
bounded interval.

Without jumps, the difference $D_1-X$ decays at rate $I+J$.
Over time h the new X is therefore
\[
 (e^{-sh}-B_h)X_{\rm old}+B_h D_{1,\rm old}
       +\int_0^h e^{-s(h-r)} e(t_{\rm old}+r)\,dr,\qquad
 B_h=\int_0^h J e^{-(I+J)r}e^{-s(h-r)}\,dr .
\]
Write $J/s\le K_0$. Choose a fixed small $\tau>0$ so
$e^{-\tau}-K_0\tau\ge1/2$. On every interval with $sh\le\tau$
both coefficients are nonnegative and sum to $e^{-sh}$.

For completeness, the initial $D_1$ on an arbitrary interval
need not be a reset value. Start the representation far in the
past, with the actual initial pair bounded by $2M$. At the first
jump, the value of X might exceed its deterministic supremum on
the invariant set. The following last-jump estimate avoids using
any such bound on random paths.


For all $h>0$ put $a_h=|e^{-sh}-B_h|$, $b_h=B_h$.
There are constants $c,C>0$ independent of the sequence such that
\[
 a_h+b_h\le1-c\min(sh,1),\qquad b_h\le C\min(sh,1).              \tag{4}
\]
For $sh\le\tau$ this follows from the preceding calculation.
For larger h the only extra case is $B_h>e^{-sh}$. The
exponential $e^{-s(h-r)}$ is convex increasing on $[0,h]$,
so it lies below its endpoint chord. Under the decreasing density
proportional to $e^{-(I+J)r}$ the mean of r is at most $h/2$
by pairing r with $h-r$. Consequently
\[
          2 B_h\le(1+e^{-sh})(1-e^{-Jh}).
\]
This gives a uniform strict gap for $\tau\le sh\le H_0$ at
any fixed $H_0$, since $Jh\le K_0 H_0$.
For $sh\ge H_0$ split the integral in half to get
$B_h\le e^{-sh/2}+2/(e_{\rm nat}sh)$, where $e_{\rm nat}=\exp(1)$,
using $\max_{J\ge0}J e^{-Jh/2}=2/(e_{\rm nat}h)$.
Take $H_0$ sufficiently large. This proves (4).

Take a trajectory with $|X(0)|=P_0=\|X\|_\infty$.
Start the jump representation at time $-T_0$. Conditional on
the last jump having age h and a specified type, the expected
pre-jump X is exactly the deterministic $X(-h)$. Indeed the
clocks have prescribed intensities independent of the random
state, and on the prefix before this jump averaging recovers
(3). Equivalently integrate the deterministic reset formula
against the last-event densities
$g(-h)\exp(-\int_{-h}^0(g+v))$ and the counterpart with v.
The jump sets the other row to zero or $G(-h)$.
Thus by (2) and (4) the absolute conditional mean at zero is
at most
\[
 a_h P_0+b_h(P_0+o(M))+\frac{\|e\|_\infty}{s}(1-e^{-sh})
       \le P_0-\tfrac c2 P_0\min(sh,1)
\]
for late members, uniformly over h. The probability of no jump
tends to zero as $T_0\to\infty$ for each fixed member since
$v=bp_*>0$, and the no-jump conditional value is bounded by
the explicit formula. The limiting last-event distribution is a
probability on positive ages, so the integrated right side is
strictly below $P_0$. This contradicts the deterministic mean at
zero and proves the theorem.
