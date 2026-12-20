# Fast exchange on the output side with unrestricted transfer dissociation

Fix compact positive ranges for $B/A,C/D,F,J,O$. In the
[physical notation](04_execution_trace.md) there is a common
finite threshold such that
\[
                        \min(A,D,N)
\]
above the threshold implies global convergence at zero dilution
for **all** $I,b,k,E,R>0$. At and below the closed threshold all
starts converge to the boundary. Above it all except the stationary
boundary point converge to the unique positive equilibrium.

The two nucleotide exchanges and dissociation of the complex of
ADP-bound EnvZ with OmpR-P may become fast at unrelated speeds.
In contrast with [63](63_copy.md), the transfer complex is allowed
to dissociate arbitrarily slowly. Neither of its two release rates
needs to be fast. There is no requirement on the fraction of OmpR-P
held in the output complex. The conclusion here is for fixed
protein totals in a closed system.

The [driven obstruction](97_driven_correlation.md) motivates
retaining part of the transfer law throughout the proof.
We track one linear combination of the two active pools and
control the difference of the pools at a maximum of the shifted
integrator. An exact derivative correction means the argument
does not require uniform tracking of instantaneous binding
equilibria.

## Slow pools and bounded deviations

Suppose failures with $A,D,N\to\infty$. Use the compact interior
omega sets of 04 disjoint from the positive equilibrium. Denote
deviations from that equilibrium by $\Delta$ and put
\[
 X=\Delta(a+h+z+t),\quad U=\Delta(y+h),\quad G=X-U,\qquad
 H=\Delta h,\quad x=\Delta(a+h),\quad T=-\Delta t,\quad P=\Delta c .
\]
Take $M=\max(\|X\|_\infty,\|U\|_\infty)$ on the set. We have
\[
 X'=JP+FT,\quad U'=JP-OH,\quad
 P'=-(I+J+g+v)P-gX-vU,\qquad g=br,\quad v=bp_* .
\]
In particular $|P|\le M$ by comparison from the past.

Write $K=N+O$, $\beta=O/K$, $w=ka$ and
\[
 (\pi_a,\pi_z,\pi_t)=
 \frac{(B/A,1,C/(D+F))}{B/A+1+C/(D+F)},\quad
 f=F\pi_t,\quad \gamma=\frac{ky_*}{K}=\frac{f}{O\pi_a}.
\]
The last equality uses the closed set point. The three other
equations are exactly
\[
 \begin{aligned}
 H'&=K(\gamma x-(1+\gamma)H)+w(U-H),\\
 x'&=AH-(A+B)x+BT+BX,\\
 T'&=Cx-(C+D+F)T-CX .
 \end{aligned}                                                  \tag{1}
\]
This is a cooperative linear system with the actual w as a given
coefficient. For its homogeneous matrix L and a sufficiently
small fixed $\epsilon>0$, the vector $d=(1,1+\epsilon,1)^\top$
satisfies
\[
 Ld\le -c_0(K+w,A+B,C+D+F)^\top
\]
for a uniform $c_0>0$. The entries on the left are
$K(\gamma\epsilon-1)-w,-(A+B)\epsilon,C\epsilon-D-F$.
Thus the homogeneous flow decays at least at rate
$c_1\min(A,D,K)$ in the weighted maximum norm. Comparing
with constant barriers $\pm c_2 M d$ and integrating from the
past bounds all three rows by uniform multiples of M. Hence
$M>0$ and $|X'|+|U'|\le c_3 M$. Divide all deviations by M
henceforth, keeping the same letters and leaving the actual
coefficients unchanged.

## A bound at a maximum of the shifted integrator

Set $\rho=f/(f+O)$. We claim
\[
                  \|G\|_\infty\le(1-\rho)\|X\|_\infty+o(1).
                                                               \tag{2}
\]
Indeed, use the normalized deviation V of the
[shifted weight](06_logarithm.md). In the current variables
\[
 V=G+\frac{CF}{B(D+F)}x+\frac{F}{D+F}T+\beta H,\qquad
 V'=\beta w(U-H).
\]
Thus $V=G+o(1)$ uniformly. At a maximum of $|V|$ on a complete
trajectory, $H=U$ since $w>0$. We show $U=\rho X+o(1)$
there, without any bound on w or its derivative.

Translate this point to time zero. If the assertion fails,
reverse signs of all deviations if needed, with w unchanged,
so that $\rho X(0)-U(0)$ stays above a fixed positive number.
Freeze X and U at $X_0,U_0$ there and consider the constant vector
\[
 d_0=(U_0,\ U_0+\pi_a(X_0-U_0),\ -\pi_t(X_0-U_0))^\top .
\]
In (1) the last two right sides vanish for these frozen inputs,
and the first equals
\[
                 K(1+f/O)(\rho X_0-U_0).
\]
Use the preceding interval of length
$\ell=\min(A,D,K)^{-1/2}$. The inputs vary there by $O(\ell)$.
Consequently $d_0-c_4\ell d$ is a constant lower solution for
the actual equations with a sufficiently large fixed $c_4$.
This follows from the strict row bounds on $Ld$, including
the term $-w$ which pays for $w(U-U_0)$. By positivity and
homogeneous decay the actual rows on the final half interval
are bounded below by $d_0-o(1)$ componentwise.

On this half interval whenever $H\le U$, the first equation
therefore gives $H'\ge c_5 K$ for a fixed positive $c_5$.
In particular $(H-U)'\ge c_5 K/2$ there. Since $K\ell\to\infty$
and $H-U$ is bounded, this forces $H(0)>U(0)$, a contradiction.
This proves the assertion and (2) by the choice of the maximum.

## Removing the nucleotide lag exactly

Define
\[
   \psi=f\left(\frac{x}{A}+\frac{1+B/A}{C}T\right).
\]
The last two equations of (1) give
\[
                   -FT=f(X-H)+\psi',\qquad \psi=o(1).
\]
Indeed $\Delta a=(B/A)\Delta z-x'/A$ and
$\Delta z=((D+F)\Delta t-T')/C$ in normalized deviations.
Put
\[
    W=X-\rho G+(1-\rho)\psi,\qquad s=f(1-\rho).
\]
Then
\[
          W'=JP-sW-s\rho G+s(1-\rho)\psi .
\]
The derivative of $\psi$ has cancelled. The quantities $\rho$
and $1-\rho$ are bounded away from zero. For $B_0=\|W\|_\infty$,
(2) gives
\[
 \|G\|_\infty\le r B_0+o(1),\qquad
 r=\frac{1-\rho}{1-\rho+\rho^2}.
\]
Here r denotes just this constant in the estimates below.
In particular $B_0$ stays bounded below since the normalized
maximum of $|X|,|U|$ is one.

## A reset bound allowing a continuing input

Use the [last-reset representation](93_closed_resets.md) on
the pair $W,W+P$. Prescribe the actual $g,v,G,\psi$ along the
trajectory. At rate g set $W+P$ to $-\rho G+(1-\rho)\psi$,
and at rate v set it to $(1-\rho)G+(1-\rho)\psi$.
Indeed the jumps in P are $-X-P$ and $-U-P$, respectively,
on taking expectations. Between resets let $P'=-(I+J)P$ and
keep the displayed W equation. Both rates are bounded for each
system. The expectation solves the required equations by
linearity. The two reset values have modulus at most
$k_0 B_0+o(1)$ where
\[
                  k_0=\max(\rho,1-\rho)r\le1 .
\]
The continuing input has modulus at most $s(d_1 B_0+o(1))$
with $d_1=\rho r\le1/3$ by $(1-2\rho)^2\ge0$.

Take a time of maximal absolute W and condition on a last
reset of age h before that time. As in 93 the pre-reset W has
conditional mean bounded by $B_0$, since the prescribed clocks
are independent of the random state. Write
\[
 E_h=e^{-sh},\qquad B_h=\int_0^h J e^{-(I+J)t} e^{-s(h-t)}\,dt .
\]
The conditional mean at the maximum has modulus at most
\[
 \left(|E_h-B_h|+k_0 B_h+d_1(1-E_h)\right)B_0
                  +o(1)(B_h+1-E_h).                           \tag{3}
\]
We check a uniform strict gap proportional to $1-E_h$.
For $B_h\le E_h$ the coefficient is at most
$1-(1-d_1)(1-E_h)$. Otherwise use the chord bound
\[
 B_h\le E_h(1-e^{-Jh})+(1-E_h)L(Jh),\qquad
 L(z)=\int_0^1 zv e^{-zv}\,dv .
\]
In fact $\sup_{z>0} L(z)<1/3$. The function tends to zero at
both ends and $L(z)<1/3$ is equivalent to
$(3-z)e^z<3(1+z)$. The derivative of the left side is bounded
above by $\exp(1)<3$, with equality of the functions at zero.
Thus the coefficient in the second case is at most
\[
         E_h+(2\sup L+1/3)(1-E_h).
\]
Since $B_h\le (J/s)(1-E_h)$ with bounded $J/s$, (3) is strictly
below $B_0$ for all positive ages for late members.
The no-reset probability tends to zero as the starting time
goes to the infinite past, since $v>0$. The contribution there
vanishes by bounded initial data and the same between-reset
formula. Averaging gives the contradiction and proves the theorem.
