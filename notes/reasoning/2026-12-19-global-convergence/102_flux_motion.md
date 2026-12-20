# A uniform lower bound on catalytic motion in the closed circuit

**Theorem.** In the closed model fix compact positive ranges for
$B/A,C/D,J/F,O/F$ and positive lower bounds on $A/F,D/F$.
There is a common $\delta_0>0$ with the following property.
Take any compact interior invariant set on a fixed class with
a positive equilibrium, and put
\[
 q=J(c-c_*),\qquad d=O(h-h_*),\qquad M=\max(|q|,|d|)
\]
where the maximum includes all points of the set. The equilibrium
need not belong to the set. If $M>0$, on some trajectory in the set
and for some $0\le s\le1/F$,
\[
      \max(|q(s)-q(0)|,|d(s)-d(0)|)\ge\delta_0 M .             \tag{1}
\]
If $M=0$ the set consists of the equilibrium. Both protein totals
and **all four** positive constants $b,k,I,N$ are unrestricted.

In particular at failure above threshold, apply (1) to the omega
set from [04](04_execution_trace.md). Windows with at least half
the stated excursion recur arbitrarily late on the original
trajectory by continuous dependence. These are production of
OmpR-P by catalytic transfer and its removal by the output
complex. The theorem precludes uniformly slow drift of both
fluxes relative to their largest departure from steady state.
It allows long quiet intervals and gives no upper bound on a
period. Unlike the [compact parameter gap](35_gap.md), the
estimate includes singular binding and abundance regimes.

## A uniform nucleotide estimate

Scale time by F and divide fluxes by F, so $F=1$. Use the same
letters for the rescaled rates. Suppose along a sequence of sets
with $M>0$ the left side of (1) divided by M tends uniformly to
zero. Divide flux deviations and all concentration deviations by
M from now on. Thus $\max(|q|,|d|)=1$ and write $\eta\to0$ for
the largest change in either normalized flux over intervals of
length at most one. Changes over any length t are at most
$(1+t)\eta$ by subdivision.

Let $n=(\Delta a,\Delta z,\Delta t)^\top$ denote normalized
deviations. With coordinate vectors $e_i$,
\[
 n'=Ln+e_2 q-e_1 d'/O,\qquad
 L=\begin{pmatrix}-A&B&0\\ A&-B-C&D\\0&C&-D-1\end{pmatrix}.
\]
There are uniform bounds on
$\int_0^\infty (1+t)(\|\exp(Lt)\|+\|L\exp(Lt)\|)\,dt$.
Indeed the diagonal similarity using the square roots of
$(B/A,1,C/D)$ turns $-L$ into a symmetric matrix with form
\[
 (\sqrt A\,v_1-\sqrt B\,v_2)^2+
 (\sqrt C\,v_2-\sqrt D\,v_3)^2+v_3^2 .
\]
Its smallest eigenvalue stays positive uniformly by the assumed
bounds, solving successively for $v_3,v_2,v_1$. Each eigenvalue
$\lambda$ contributes integrals of $e^{-\lambda t}$ and
$\lambda e^{-\lambda t}$ with the displayed weight. The condition
number of the similarity is bounded.

On each complete trajectory integrate from the past and integrate
the $d'$ input by parts, subtracting d at the observation time
before doing so. Hence uniformly
\[
 n=\xi q+O(\eta),\qquad
 \xi=-L^{-1}e_2=\left(\frac{B(D+1)}{AC},\frac{D+1}{C},1\right)^\top .
                                                               \tag{2}
\]
The estimate for the derivative input uses the integral with
$L\exp(Lt)$, so arbitrarily steep small changes are allowed.
For $M=0$ the unnormalized homogeneous equation already forces
$n=0$, and the h balance fixes y since $a>0$. Totals then fix
both remaining species.

## The shifted weight bounds the free output

Use $\alpha,\beta,\tau$ of 04 and the normalized rows
\[
 Y=\Delta y,\qquad
 L_1=(1+\alpha)n_1+n_2+\tau n_3+(\alpha+\beta)d/O,\quad
 V=L_1-Y .
\]
By [06](06_logarithm.md), $V'=k\beta a(L_1-V)$ with the actual
a. Consequently V lies between the extrema of $L_1$ by evaluating
at its extrema. There is no need for a uniform lower bound on the
coefficient. Since $\alpha$ is bounded and $\beta,\tau\le1$,
(2) bounds $L_1,V,Y$ uniformly. In particular $U=Y+d/O$ is
bounded and satisfies $U'=q-d$. On any interval of length T
starting at a given point,
\[
       |q-d|\le 2\|U\|_\infty/T+2(1+T)\eta
\]
at that point. First taking the sequence limit and then letting T
grow proves $d=q+o(1)$ uniformly. Therefore
\[
 L_1=\ell q+o(1),\qquad
 \ell=(1+\alpha)\xi_1+\xi_2+\tau\xi_3+(\alpha+\beta)/O>0.
\]

## The transfer peak has incompatible signs

Choose a point maximizing $|q|$ and write $\sigma$ for its sign.
Here $|q|=1+o(1)$, and $\sigma Y\ge-o(1)$ because
$\sigma V\le\max\sigma L_1$. The two totals now give
\[
 \sigma\Delta p=-\sum_i \xi_i-1/O-1/J+o(1),\qquad
 \sigma\Delta r\le-1/O-1/J+o(1).
\]
Both are strictly negative. Thus the two free reactants are
simultaneously below equilibrium at a positive peak or above it
at a negative peak. But $c'=0$ there, so
$b(pr-p_*r_*)=(I+J)(c-c_*)$ has sign $\sigma$, a contradiction.
This proves (1).

The [harmonic obstruction](101_mean_sectors.md) can use arbitrarily
small frequency relative to F. The peak argument exploits the exact
transfer law at the extremum and the output law at extrema of a
different variable. It explains why the mean relaxation misses this
uniform restriction.
