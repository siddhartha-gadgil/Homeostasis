# Abundant OmpR at every growth rate with rapid nucleotide exchange

**Theorem.** In [physical notation](04_execution_trace.md) fix
positive compact ranges for $B/A,C/D,F,O$. Put
\[
             f_\infty=F\,\frac{C/D}{1+B/A+C/D}.
\]
For sufficiently large $\min(A,D)$ and sufficiently large $R/E$,
there is global convergence at every dilution rate if
\[
                    f_\infty(1-2N/O)\le78O .                  \tag{1}
\]
The thresholds are uniform in all remaining parameters, including
both association rates, both transfer exits and N subject to (1).
Use the usual closed boundary classification of 04.

This covers every removal branching probability if the averaged
phosphorylation rate is at most 78 times the bound removal rate.
It covers every such phosphorylation rate if at most two thirds
of removal encounters remove phosphate. Unlike the comparable
rates setting of [107](107_regulator_excess.md), the two
exchange speeds can diverge independently. The abundance direction
agrees with [Cai and Inouye](https://pubmed.ncbi.nlm.nih.gov/11973328/);
there is no claim that their measured ratio suffices.

## The remaining limit

Normalize $E=O=1$ and suppose failures along $A,D,R\to\infty$.
Use the compact invariant support of [36](36_transverse.md)
and adjoin the equilibrium for estimates. Take subsequences
freely and use the same letters for limits when clear.
By [123](123_uniform_slow.md) and [122](122_slow_exit.md),
J is bounded below and $I+J<1$. By [100](100_weighted_exchange.md)
and [65](65_catalytic.md), N and m are bounded. Write
$Z=a+z+t+h,\ u=y+h,\ Q_0=\max Z$. By
[125](125_uniform_axes.md), $kQ_0$ stays bounded below.
It is also bounded above by the divergent binding argument of
[116](116_overlap.md): that part only uses the bounds on
$J,N,I,m$ and the flux and shifted estimates, not the
area norm or the exit comparison. Thus
$u=O(Q_0)$ by the shifted bound, and $r/R\to1$ uniformly.

We have $bR$ bounded below by 123. The equilibrium flux gives
$c_*=O(Q_0)$ and $b r_*p_*=(I+J+m)c_*$, so $p_*=O(Q_0)$.
Consequently $Q_0$ stays bounded below by the sensor total
and k is bounded above and below.

Use deviations divided by
$M=\max(\|\Delta Z\|_\infty,\|\Delta u\|_\infty)$ where
$\Delta$ here denotes plain subtraction of equilibrium.
As in [121](121_rapid_growth.md), $M>0$ and all sensor and
free output deviations are $O(M)$. The normalized Z,u,h
deviations are uniformly Lipschitz since J and the removal
coefficients stay bounded. The two stable nucleotide rows
of 116 track the instantaneous fractions on both absolute
and normalized scales. In particular, writing x for $Z-h$,
\[
             a=\pi_a x+o(1),\qquad Ft=f x+o(1)
\]
and likewise on normalized deviations, where
$\pi_a=(B/A)/(1+B/A+C/D)$ and $f=f_\infty$ at the limit.
Extract complete limiting paths through a point attaining M.

If $bR\to g<\infty$ then $br\to g>0,\ bp_*\to0$. With
$P_1=p+c=1-Z$ the limiting equations are
\[
\begin{aligned}
 Z'&=Jc-fx+m(1-Z),& u'&=Jc-h-mu,\\
 h'&=\kappa xy-(K+m)h,& c'&=gP_1-(d+m)c,
\end{aligned}                                                   \tag{2}
\]
where $\kappa=k\pi_a>0,\ K=1+N,\ d=g+I+J$.
Here $y=u-h$. The same passage works on normalized deviations,
by expanding the transfer flux difference as
$br\Delta p+bp_*\Delta r$. If $bR\to\infty$, replace the last
equation by $c=P_1$. Indeed the p equation has damping $br+m$
and bounded input, also on deviations up to a term
$bp_*\Delta r/M=O(1/R)$ by the equilibrium flux. This gives
uniform convergence to zero of p and its normalized deviation.
If $M\to0$ the limiting deviation system is the linearization
at the limiting equilibrium. Otherwise the absolute limit
differs from that equilibrium at time zero.

## A sign from the nonlinear binding law

Consider any compact invariant set of (2) obtained in the
physical domain, including the instantaneous variant. The
free pool x is bounded below by a positive constant. Indeed
at a zero, $x'=Jc+m+K h$ forces $c=h=m=0$, which by the c
equation or constraint forces $P_1=0$, impossible. Thus h
and y are also positive: at a zero of y its derivative
forces $c=0$, whence $P_1=0$; at $P_1=0$ its derivative
is $fx>0$. At a zero of h use the binding input.
All arguments at extrema use complete trajectories.

Let brackets denote invariant averages, put $s=m+\partial_t$,
$j=gJ$, and define
\[
 B_1(s)=s^2+ds+j,\quad P(s)=B_1(s)+f(s+d),\quad
 Q(s)=(1+s)P(s)+fj .
\]
In the instantaneous case divide these polynomials and $s+d,j$
by g before taking $g\to\infty$, giving
$B_1=s+J,\ P=s+J+f,\ Q=(1+s)P+fJ$.
The transfer balances yield on actual amounts
\[
 P_1=f\frac{s+d}{B_1}x,\qquad Jc=\frac{fj}{B_1}x,\qquad
 x'+h'=-D_1,\quad D_1=P_1'=f(x-\mathcal L x),
\]
where
\[
                   \mathcal L=\frac{j+m(s+d)}{B_1}.
\]
Crucially this is a probability convolution **at all growth rates**.
Its gain at $s=m$ is one. Since $d^2\ge4j$, the inverse of
$B_1$ is a cascade of positive exponential kernels. The ratio
$(s+d)/B_1$ has nonnegative kernel too: subtract one pole
rate from d and cancel that factor in the corresponding term.
The shift by m multiplies kernels by $e^{-mt}$. The instantaneous
case gives $(J+m)/(s+J)$ directly.

Set $\eta=1/(K+m)$ and $Y=\kappa y/(K+m)$, so
$xY=h+\eta h'$. The [derivative identity](23_derivative.md)
applies with unit coefficients on $x',h'$:
\[
 [(x+\eta x')Y']=
 -[D_1\log x]-\frac\eta2[(h+xY)(x'/x)^2]
 -\eta^2[(D_1'-D_1x'/(2x))x'/x]\le0.                        \tag{3}
\]
Indeed the first bracket is nonnegative by convexity of
$x\log x$. Twice the last bracket divided by f is the mean of
\[
 (x')^2/x-(z_1')^2/z_1+z_1(x'/x-z_1'/z_1)^2,\qquad
                         z_1=\mathcal L x .
\]
This is nonnegative by Jensen for the quadratic perspective
and invariance. Thus $[(x+\eta x')y']\le0$.

## A strict opposite sign

On nonzero frequencies, the sensor total and output balance give
\[
                  h=-\frac P{B_1}x,\qquad s y=\frac Q{B_1}x .
\]
In particular the phase test is independent of the concentrations.
At frequency $\omega>0$ write $s=m+i\omega,\ v=\omega^2$ and put
\[
 T_m(v)=\frac1v\Re\left((K+s)B_1(s)s\,(-i\omega)\overline{Q(s)}\right).
\]
It suffices that this is positive: the contribution per unit of
spectral mass of x to $[(x+\eta x')y']$ is
$v T_m(v)/((K+m)|s B_1(s)|^2)$. Use the spectral theorem as
in [76](76_cubic.md), omitting the zero frequency where the
derivative vanishes.

For finite g the [checker](computations/verify_abundant_phase.py)
expands $T_m-T_0$ after $d=2\sqrt j+z$. All 108 terms have
positive coefficients in $m,\sqrt j,z,N,f,v$. Moreover
\[
\begin{aligned}
 T_0(v)={}&Kj(df+fj+j)\\
 &+\{K(d^2-2j)+f[N(d^2-2j)-j]+j^2\}v\\
 &+(d^2-2j+fN+K)v^2+v^3 .
\end{aligned}
\]
A lower bound is the same polynomial at $K=1,N=0,d=2\sqrt j$
and $f$ replaced by $p=f\max(1-2N,0)$, since $d^2-2j\ge2j$.
By (1), $0\le p\le78$. The lower bound is affine in p
and positive at zero. At 78 set $v=jX,\ y_1=\sqrt j$.
After division by $j^2$ it becomes
\[
 y_1^2 X(1+X)^2+2p/y_1+X^2+(2-p)X+p+1 .
\]
By AM–GM the first two terms are at least
$3(p^2 X(1+X)^2)^{1/3}$. The checker counts no nonnegative
roots of
\[
       (X^2+(2-p)X+p+1)^3+27p^2 X(1+X)^2
\]
and verifies positivity at zero. This proves the strict sign.
For instantaneous capture divide $T_m$ by $g^2$ and take the
limit using the actual $T_0$ above. Its constant term alone
gives a positive lower bound $KJ(f+fJ+J)$.

Thus (3) forces x constant along almost every orbit of every
invariant probability. The stable transfer filters then force
constant $P_1,c$, the total gives constant h, and binding gives
constant y.

## Equilibrium and collapse

There is at most one equilibrium of (2) in the physical domain.
Indeed $P_1$ is a positive multiple of x, so h is strictly
decreasing in x and $y=(K+m)h/(\kappa x)$ likewise.
The equation $Jc=(1+m)h+my$ equates a strictly increasing and
a decreasing quantity. Existence follows from the original
equilibria by passage to the limit.

The linearization is Hurwitz. To see this, allow arbitrary
positive coefficients $c_1,c_2$ in
$H'+(K+m)H=c_1 X+c_2 Y_1$ on deviations of $h,x,y$.
For any nonzero imaginary mode, average its real solution
over a period. The same frequency test forces
$[(X+\eta X')Y_1']>0$ unless X vanishes, which would kill
every row. But multiplying by $c_2/(K+m)$ gives
\[
 [(X+\eta X')(H'+\eta H'')]
       =-[X D_1]-\eta^2[X'D_1']\le0
\]
with $D_1=f(1-\mathcal L)X$, by contraction of the probability
filter. A zero mode is impossible by the same increasing and
decreasing relations used for equilibrium, now linear with
$Y_1=((K+m)H-c_1 X)/c_2$. Finally changing m with $c_1,c_2$
fixed simply subtracts m times the identity. The system is
Hurwitz for large m and cannot cross the imaginary axis.

This excludes nonzero bounded complete linearized deviations.
In the noncollapsed case take a probability on the backward
limit set. It must be supported on the unique equilibrium
by (3) and the phase test. Local stability therefore forces
the whole complete path to be the equilibrium, since the
path approaches it along a sequence tending to minus infinity.
Both alternatives contradict the normalized maximum at zero.
This proves the theorem.
