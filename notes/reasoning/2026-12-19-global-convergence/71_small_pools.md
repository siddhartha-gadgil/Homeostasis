# A convergence neighbourhood of both abundance axes

Keep the seven first-order rates $A,B,C,D,F,N,O$ in compact
positive ranges as in [70](70_frozen_copy.md). There is a common
$\epsilon>0$ such that
\[
                        k\min(E,R)<\epsilon
\]
implies global convergence for all $b,I,J>0$ and every $m\ge0$.
There is no upper bound on the larger total. Here R is total
regulator, k binds output to ADP-bound sensor, and b binds
unphosphorylated regulator to phosphorylated sensor. Use the usual
[closed boundary classification](04_execution_trace.md) at zero
dilution and arbitrary nonnegative starts otherwise.

In particular an arbitrarily high concentration of one protein
cannot by itself compensate for sufficiently little of the other
to sustain oscillations. This is a qualitative exclusion for the
model. It gives no estimate of the concentrations in living cells.

## The remaining axis

Scale concentrations by k, replacing b by $b/k$. Thus $k=1$.
The small-E case is [70](70_frozen_copy.md). Suppose instead
failures occur with $R\to0$ and E bounded below by a positive
constant. By [40](40_diameter.md) dilution is bounded above.
Use complete trajectories on a compact interior omega set disjoint
from the positive equilibrium. In the closed case there are already
no failures for R below the closed set point, uniformly positive
under the hypotheses. The estimates below allow m to approach zero
at any speed.

Write $u=y+h$, $x=(a+h,z,t)^\top$. In the
[physical notation](04_execution_trace.md)
\[
 M=\begin{pmatrix}-A&B&0\\ A&-B-C&D\\ 0&C&-D-F\end{pmatrix},
 \qquad d=(A,-A,0)^\top,\qquad e=(0,1,0)^\top ,
\]
\[
 x'=(M-m\,\mathrm{Id})x+d h+e(Jc+mE),\qquad u'=Jc-Oh-mu .
\]
The transient matrix M has uniform exponential decay by the exit
from t. Subtracting e times the second equation cancels even an
unbounded catalytic flux:
\[
 (x-eu)'=(M-m\,\mathrm{Id})(x-eu)+(d+Oe)h+Me\,u+emE .
\]
In particular $x=x_0+O(R)$ pointwise on the sets and at equilibrium,
where $x_0=(m\,\mathrm{Id}-M)^{-1}emE$. The sensor total gives
\[
 p=E-\mathbf1^\top x_0+O(R),\qquad
 E-\mathbf1^\top x_0=E F\big((m\,\mathrm{Id}-M)^{-1}e\big)_t
 \ge \kappa E
\]
for a uniform $\kappa>0$, by the positive path from z to t and
compactness. Thus free p stays comparable to E, including when
the transfer rates diverge.

## The two complex equations

Use stars for the equilibrium. Write $U,H,C_1,\Delta p,\Delta a$
for deviations in $u,h,c,p,a$, respectively, in absolute amounts.
Use the root mean square norm of an invariant probability on the
set. Integration of derivatives gives zero in this average.
Each stable linear estimate used below follows by integration
from the past and invariance. For example
\[
 \|\Delta x\|+\|\Delta a\|\le K(\|U\|+\|H\|),\qquad
 \|\Delta p\|\le K(\|U\|+\|H\|+\|C_1\|)                         \tag{1}
\]
by the subtracted equation and the sensor total. K may change
from line to line, uniformly along the sequence.

Define
\[
 L_c=bp_*+I+J+m,\qquad L_h=a_*+N+O+m,\qquad
 \lambda=Jbp_*/L_c,\qquad \nu=Oa_*/L_h .
\]
Exactly,
\[
 \begin{aligned}
 C_1'+L_c C_1 &=bp_*(-U+\rho), &\rho&=r\Delta p/p_*,\\
 H'+L_h H &=a_*U+y\Delta a,\\
 U'+mU &= JC_1-OH .
 \end{aligned}                                                   \tag{2}
\]
The free concentrations r,y multiplying deviations are actual,
not equilibrium, values. Both are bounded by R. From (1) and the
second equation of (2), absorbing the term with $R\|H\|$, we have
$\|H\|\le K\|U\|$. Likewise
$\|C_1\|\le\|U\|+\|\rho\|$ and
$\|\rho\|\le K(R/E)(\|U\|+\|C_1\|)$, so that
\[
              \|\rho\|\le K(R/E)\|U\|,\qquad
              J\|C_1\|\le K\lambda\|U\| .
\]
For small $\lambda+\nu$ the estimate on $\Delta a$ needs to
retain the small gains. Use the original x equation to get
$\|\Delta a\|\le K(\|H\|+\lambda\|U\|)$. The H balance gives
$\|H\|\le(\nu/O)\|U\|+(R/L_h)\|\Delta a\|$. Absorb again to get
\[
                   \|\Delta a\|\le K(\lambda+\nu)\|U\| .        \tag{3}
\]

## A scalar estimate uniform in the filter speeds

Let $P_L=L/(\partial+L)$ denote convolution with the probability
density $Le^{-Lt}$ on the past. Then (2) implies
\[
 U'+mU+\lambda P_{L_c} U+\nu P_{L_h}U=f,\qquad
 f=\lambda P_{L_c}\rho-\frac{O}{L_h} P_{L_h}(y\Delta a).
\]
By (3), $\|f\|\le K(R/E+R)(\lambda+\nu)\|U\|$.
Each filter contracts the norm, and
$\|U-P_L U\|\le\|U'\|/L$. Crucially
\[
 \frac{\lambda}{L_c}+\frac{\nu}{L_h}
 =\frac{Jbp_*}{L_c^2}+\frac{Oa_*}{L_h^2}\le\frac12
\]
by AM–GM twice. Thus, writing $D=m+\lambda+\nu$,
\[
 \sqrt{\|U'\|^2+D^2\|U\|^2}=\|U'+DU\|
                \le \|f\|+\tfrac12\|U'\| .
\]
It follows that $D\|U\|\le2\|f\|$, which forces U to vanish in
norm for late members since $R/E+R\to0$. All other deviations
vanish by (1), (2) and conservation. The invariant probability
would have to be supported at equilibrium, a contradiction.

The argument for this axis uses only linear filtering, the two
mass-action product identities and the two conserved totals on
the limiting set. The restriction to small R enters through the
forcing term f and the uniform estimate on free p.
