# Weak removal binding with independent fast reactions

**Theorem.** In [physical notation](04_execution_trace.md), fix compact
positive ranges for $B/A,C/D,F,O$ and positive lower bounds for $A,D$.
For some common $\epsilon>0$,
\[
                    \frac{k\min(E,R)}{N+O}<\epsilon
\]
implies global convergence, uniformly in all remaining rates,
totals and growth. Keep the closed classification of 04.

In the small sensor test one may even replace E by the maximum Q
of $Z=h+a+z+t$ on the putative invariant support of
[36](36_transverse.md) together with equilibrium. Precisely, if
global convergence fails, on **every** such support this Q
satisfies $kQ/(N+O)\ge\epsilon$.

Thus a small dimensionless association rate relative to chemical
exit on either protein scale suffices. For example, a very large
OmpR pool cannot compensate for too little EnvZ in sustaining
recurrence. The test is uniform even if exit is dominated by
unproductive dissociation. It gives no numerical estimate of
occupancy or of the threshold in a cell.

We extend [70](70_frozen_copy.md) and [71](71_small_pools.md).
Uniformity of copying will come from backward paths meeting in
the reversible chain. Uniformity of the return to concentrations
requires a separate estimate, since the linear change from
cumulative to physical variables can have arbitrarily large norm.

## Preparations

Suppose failures with the displayed quantity tending to zero, or
with $kQ/(N+O)\to0$. Work in units $O=1,k=K=N+1$ as in
[123](123_uniform_slow.md). Take subsequences freely.
By 123 assume $J\ge J_0>0$. Use the support above with its
complete trajectories. In these units either $Q\to0$ or
$R\to0$. Thus y stays bounded, by the shifted bound
$y\le s+C_0 Q$ in the first case, where
$s=ACF/(B(D+F))$, and by $y\le R$ in the second.

Dilution m is bounded. Indeed on deviations from equilibrium
normalized by the maximum absolute deviations in $Z,u=y+h$,
the three-row comparison of [98](98_fast_output_exchange.md)
applies with $\gamma=Ky_* /(K+m)$ bounded. Thus the individual
sensor deviations are bounded in these units of variation, and
the normalizing maximum is positive. Now (1) of
[121](121_rapid_growth.md) excludes divergent m, independently
of J. In particular $mE\le (F+m)Q$ at equilibrium.
The flux bounds of 121 apply since $mc\le mE$; in detail at
maximum $u-Z$ we have $mu=O(Q)$ there, so $mu=O(Q)$ everywhere,
and then the joint maximum of $Jc$ and $bpr-Ic$ bounds both
by $O(Q)$. Thus $u'=O(Q)$.

## The core copying estimate

First assume $Q\to0$. We take an area record in physical
coordinates as in [116](116_overlap.md), using the maximum
absolute pair determinant and a positive exponential weight
with exponent tending to zero. Use sensor variations
$X=(\delta a,\delta z,\delta t,\delta h)$ and
$U=\delta u,\ C_1=\delta c$. All weighted pairs have modulus
at most one on expanding past intervals, and some pair attains
one at zero. By $u'=O(Q)$ and $h\le Q$, y tends to a constant
on each compact past interval after extraction. Freeze it at
$Y=\theta s$ where $\theta=\lim y(0)/s\in[0,1]$ and s uses
the current rates. Thus $y-Y=o(1)$ there.

In the frozen equations omit dilution for now. Use the matrix
L of 70 with the two rates between a and h now $KY,K$.
By [123](123_uniform_slow.md) it has uniformly decaying
propagator. Write
\[
 d=-L^{-1}e_z=(1/s,(D+F)/(CF),1/F,\theta)^\top .
\]
Use cumulative variables $w,q_1,q_2,D_0$ as follows:
\[
 X=Lw+e_z q_1,\qquad U=q_1-w_h+D_0,\qquad C_1=q_2-q_1 .
\]
The frozen system is the projection of
\[
\begin{aligned}
 w'&=Lw+e_z q_1,\qquad q_1'=J(q_2-q_1),\qquad D_0'=0,\\
 q_2'&=g(Fw_t-q_2)+v(w_h-D_0-q_2)+I(q_1-q_2),               \tag{1}
\end{aligned}
\]
where $g=br,v=bp$ are actual, time-dependent rates. This uses
$\mathbf1^\top X=q_1-Fw_t$ and the equations of 70. For
$\theta<1$ use $D_0=0$. For $\theta=1$ work modulo the direction
$(d,1,1,0)$, keeping $D_0$.

For positive $\theta$ divide w componentwise by d. With $D_0=0$
these four core rows copy neighbours. The backward paths on
$h,a,z,t$ in these scaled rows have rates
\[
 h\to a: K,\quad a\to h: KY,\quad a\to z: A,\quad
 z\to a: B,\quad z\to t: CD/(D+F),\quad t\to z: D+F .
\]
There is also the read $z\gets q_1$ at rate $1/d_z$ in a
compact positive range. The two other rows copy as in 70,
with multiplier $\theta$ when $q_2$ reads the scaled h row.
For $\theta=0$ first omit h, set $w_h=0$, and assign a read
of it the z label with zero multiplier.

Here is a uniform replacement for prescribing individual
internal core clocks in 70. Suppress $z\gets q_1$. The remaining
backward chain has stationary mass at z bounded below, by
detailed balance and the displayed ratios. Its probability
of being at z at time t starting there is at least that mass,
by spectral decomposition of the reversible chain. From any
other state the expected time of hitting z is uniformly bounded:
from t it is $1/(D+F)$, from a it is $(1+Y)/A$ and from h
add $1/K$ to this last time. Thus for a fixed sufficiently
long interval every core path ends at z with probability at
least $\delta_0>0$.

In the common clock construction all the paths can be required
to end at z simultaneously with a uniform positive probability.
Indeed independent paths run until meeting, when one continues
for both, have the common clock law since clocks are attached
to recipient rows. Start an independent trajectory from each
row and at each meeting retain the lower indexed surviving
trajectory. If all original trajectories end at z, so do all
coalesced ones. The probability is at least $\delta_0^4$.

Apply the four-interval argument of 70, with intervals long
enough for this event and with half the third interval also
long enough. In the first interval suppress the external read
and make every core label descend from initial z. Subsequent
suppression of the external read preserves agreement inside
the core regardless of all internal clocks. Require a
$q_1\gets q_2$ event in each of intervals two and four.
Condition on the pair clocks. If keeping the external read
suppressed throughout gives agreement of all labels, use this
choice. Otherwise, as in 70, $q_1$ keeps a single noncore
label from the end of interval two through interval four.
Indeed after the first required copy the two pair labels
agree or $q_2$ has the core mark. Once $q_1$ acquires that
mark both have it forever. In this second case allow exactly
one external read in the first half of interval three and
require every core path from the end of interval three to
be at z at the read time, just after the read in forward time.
Conditional on the time this has the uniform lower probability
above. The ancestry of $q_1$ cannot run through a read of
the core during these intervals since in the suppressed trial
that would have given it the mark. Thus this change makes the
core agree with $q_1$, and interval four completes agreement.

The external read has rate bounded above and below, and $J\ge J_0$,
so these prescriptions have uniformly positive probability. They
kill all areas on the six copying rows, or five when h was
omitted, since the product has rank at most one. Every update
is nonexpanding on pair determinants. The rank-one difference
identity of [63](63_copy.md) gives uniform exponential decay of
the deterministic exterior square by taking expectations and
iterating. With unit multipliers the same event contracts the
diameter modulo translations.

## Projection and reconstruction

When $\theta=0$, restore $w_h$ with $w_h'=-K w_h$.
Its forcing of the scaled a row has integral bounded by
$|w_h(0)|/d_a$ over any forward interval starting at zero.
The read $q_2\gets w_h$ can only raise the absolute maximum
to the larger of its previous value and $|w_h(0)|$.
Thus the off-diagonal block over any unit interval is
bounded, independent of K and v. When $\theta=1$, on the
quotient by translations the response over a unit interval
to $D_0$ is likewise uniformly bounded: an ancestry must
use $z\gets q_1$ between successive reads subtracting $D_0$,
so its expected cost is at most $(1+1/d_z)|D_0|$.
In either triangular extension, the two diagonal area blocks
decay uniformly exponentially. For zero $\theta$ these are
the five-row areas and the bounded five-row flow times the
decay of $w_h$. For unit $\theta$ these are the quotient areas
and the contracting quotient flow times the constant row.
Iteration over unit intervals as in 70 proves the full lifted
area estimate. All norms used here are uniformly equivalent
to ordinary coordinate norms, taking differences to $q_1$
on the translation quotient, since $\theta$ is fixed.

The map from physical to lifted variables is uniformly bounded.
Indeed $w=L^{-1}X+d q_1$ and
$U=(1-\theta)q_1-(L^{-1}X)_h+D_0$. Use $D_0=0$ below one
and the representative $q_1=0$ at one. The inverse matrix
$L^{-1}$ is bounded by uniform decay. The actual perturbation
beyond the frozen equations in physical coordinates is
\[
 K(e_h-e_a)\rho,\qquad
             \rho=(y-Y)X_a+a(U-X_h)
\]
in X alone. In lifted coordinates it has uniformly small
coefficients on **physical** rows. Indeed
$L e_h=-K(e_h-e_a)$, so add $-e_h\rho$ to the w equation
and $-\rho$ to the $D_0$ equation. For $\theta<1$ restore
$D_0=0$ by adding $-\rho/(1-\theta)$ times the kernel vector
$(d,1,1,\theta-1)$ to the lifted derivative. The common loss
m just adds diagonal damping throughout.

Consequently on lifted areas the perturbation is $o(1)$ in
absolute value on every compact past interval: it pairs a
small multiple of physical rows with a bounded linear
combination of physical rows, and physical weighted pairs
are bounded. The lifted areas themselves are bounded by
the same argument. Propagating from an earlier time by (1)
and then increasing the preceding length forces all lifted
areas to vanish uniformly on compact past intervals. This
includes all pairs among
\[
             X_0=\delta Z=q_1-Fw_t,\qquad U,\qquad C_1 ,
\]
which are bounded linear combinations in the reverse direction
even on the quotient. We cannot apply that conclusion to Lw
directly because of the large exchange rates.

Use instead $D_1=X_0+C_1,\ G=X_0-U$ and the internal rows
$H=X_h,x=X_a+H,T=-X_t$. The internal equations are (3)
of [121](121_rapid_growth.md) with $X=X_0$. Their homogeneous
block has strict weighted comparison margins proportional
to $K,A+B,C+D+F$ respectively by 98, since y is bounded.
The inputs from $X_0,G$ are at most a fixed multiple of
the row speeds.

Pair the internal rows first with **lifted** rows. The
homogeneous propagator on this rectangular array is the
tensor product of the internal propagator and the frozen
lifted first variation. The latter grows at most linearly
in elapsed time uniformly, by copying and the triangular
estimates above. The former decays exponentially, with the
same integral control for inputs multiplied by row speeds.
In detail, if B is its Metzler matrix and $Bv_0\le-c_1 r$
for fixed positive weights and vector r of row speeds, then
$(B+\lambda\mathrm{Id})v_0\le-c_1 r/2$ for small fixed
$\lambda>0$ by the lower bounds on speeds. Integration gives
\[
 \int_s^t e^{\lambda(t-u)}\Phi_B(t,u)r\,du\le 2v_0/c_1 .
\]
This absorbs the linear factor and vanishing record exponent.
Inhomogeneous terms from internal inputs are row speeds times
vanishing lifted pairs. Those from the lift perturbation are
$o(1)$ by the physical pair bounds. Hence the mixed pairs
vanish by integration on successively longer past intervals.
Finally for internal pairs use the exterior propagator of
the internal block. The forcing consists of mixed pairs
times the corresponding row speeds. The same integral estimate
applies by propagating the forced factor and the bounded second
factor separately. Equivalently the pair comparison uses product
weights with margins proportional to the sum of the two speeds.
Thus all physical areas vanish at zero, a contradiction.

## Small regulator scale

It remains to take $R\to0$ and E bounded below. Use the
[filter proof of 71](71_small_pools.md). We detail the changes
which give uniformity. Let $M_0$ be the free sensor matrix of
123, and write $x=(a+h,z,t)^\top$. Then
\[
 (x-e_z u)'=(M_0-m\mathrm{Id})(x-e_z u)
        +(-M_0e_a+e_z)h+M_0e_z u+e_z mE .
\]
Both the propagator and its convolution against $M_0$ have
uniformly bounded integral norms by the diagonal symmetrization
and total variation estimate of 123. Thus the two inequalities
(1) of 71 hold in invariant root mean square norm, and the
original x equation yields
$\|\Delta a\|\le C_2(\|\Delta h\|+J\|\Delta c\|)$.
Also $p_*\ge c_2 E$ for a fixed positive constant. Otherwise
along a subsequence $Ft_*=Jc_*+m(p_*+c_*)=o(E)$ by
$Jc_*=h_*+mu_*=O(R)$ and bounded m. Then $z_*,a_*=o(E)$
by the equilibrium ratios, violating the sensor total.

Use $U,H,C_1$ now for deviations of $u,h,c$ respectively.
The exact equations are
\[
 \begin{aligned}
 C_1'+L_c C_1&=bp_*(-U+\rho), &\rho&=r\Delta p/p_*,\\
 H'+L_h H&=K(a_* U+y\Delta a),\\
 U'+mU&=JC_1-H ,
 \end{aligned}
\]
where $L_c=bp_*+I+J+m,\ L_h=K(1+a_*)+m$.
Set $\lambda=Jbp_*/L_c,\ \nu=Ka_*/L_h$.
As $K/L_h\le1$, the first estimates and $y\le R$ give
$\|H\|\le C_3\|U\|$ by absorption. Since
$\|C_1\|\le\|U\|+\|\rho\|$ the other estimate gives
$\|\rho\|\le C_4(R/E)\|U\|$. Thus $J\|C_1\|\le C_5\lambda\|U\|$.
Substitute $\|H\|\le\nu\|U\|+R\|\Delta a\|$ in the original
x estimate to obtain $\|\Delta a\|\le C_6(\lambda+\nu)\|U\|$.

Now $\lambda/L_c+\nu/L_h\le1/2$ by AM–GM and $K\ge1$.
As in 71 each exponential filter of rate L changes U in norm
by at most $\|U'\|/L$. Hence
\[
 \|U'+(m+\lambda+\nu)U\|\le
 \tfrac12\|U'\|+C_7(R/E+R)(\lambda+\nu)\|U\| .
\]
Squaring the left norm gives the sum of squares by invariance,
forcing U and then all deviations to vanish for late systems.
This contradicts the choice of invariant support and completes
the proof.

The [symbolic checks](computations/verify_uniform_axes.py)
verify the change of variables, perturbation, internal detailed
balance and hitting times. The uniform common ancestry and
reconstruction arguments are analytical.
