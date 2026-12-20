# Two large protein pools with separated abundances

**Theorem.** On any compact set of positive kinetic rates there are
finite constants $T,K$ such that if
\[
             \min(E,R)\ge T,\qquad \max(E/R,R/E)\ge K ,
\]
global convergence holds for every dilution rate. At zero growth exclude
the stationary boundary start as in [04](04_execution_trace.md).
Here R is total regulator. The constants are existential.

Suppose instead that both totals tend to infinity along a sequence of
failures. By [40](40_diameter.md) dilution is bounded. Pass to convergent
subsequences of rates and dilution. Use [04](04_execution_trace.md) and
local attraction to take compact interior omega sets disjoint from the
positive equilibrium, and put
\[
 M=\max_{\text{set, species}}|x-x_*|>0 .
\]
All order estimates are uniform on these sets. We use the physical
notation of 04. On each set
\[
 V=W-R+S=S+L-y,\quad L=(1+\alpha)a+z+\tau t+(\alpha+\beta)h,
 \quad V'=k\beta a(L-V)+m(E+S-V)
\]
implies $V>0$ at its minimum. Thus $W\ge R-S$ and
$y\le S+C_0(E-p)$ for a uniform constant $C_0$.

## Why the two binding steps become static

Both $c_*,h_*$ tend to infinity. Indeed when $m\to0$, $y_*$ is bounded
by solving the steady balances
\[
 z_*=\{(A+m)a_*+mh_*\}/B,\quad
 Ft_*=\frac{FCz_*}{D+F+m}=(J+m)c_*+mp_*,\quad
 Jc_*=(O+m)h_*+my_*,\quad h_*=\frac{k a_* y_*}{N+O+m}.
\]
After substitution the coefficient of $h_*$ on the right less its
coefficient on the left tends to O, uniformly positive. Thus
$h_*=O(a_*)$ and $y_*=O(1)$.
If $c_*$ stays bounded on a subsequence so does $h_*$, and $y_*$
is bounded also when dilution stays positive by the third balance.
Then $r_*\to\infty$, $p_*r_*=O(1)$, hence $p_*\to0$, bounding
$t_*,z_*,a_*$ and contradicting the enzyme total. If only $h_*$
stays bounded then $my_*\to\infty$, forcing $a_*\to0$ and again
bounding $z_*,t_*,c_*$. Consequently $p_*r_*,a_*y_*\to\infty$.

For either pair $(u,v)=(p,r),(a,y)$ let $D_1=u-v$ and let
$\kappa=b,k$ respectively. Write $u'=G-mu-\kappa uv$ with
$G=Ft+Ic$ or $Bz-Aa+(N+O)h$. The binding flux cancels from
$D_1'$, so $|D_1'|+|G-G_*|=O(M)$. Define
\[
 \phi(d)=\tfrac12(d+\sqrt{d^2+4u_*v_*}),\qquad e=u-\phi(D_1).
\]
Then $0\le\phi'\le1$ and
\[
 e'=-\kappa(v+\phi)e+G-G_*-m(u-u_*)-\phi'(D_1)D_1'.
\]
Since $v+\phi\ge\max(\phi,\phi-D_1)\ge\sqrt{u_*v_*}$, integration
from the infinite past gives $e=o(M)$. This relative estimate works
even if M tends to zero.

The functions $(\phi(D_{1*}+Mx)-u_*)/M$ vanish at zero and have slopes
in $[0,1]$. Take locally uniform subsequential limits for both pairs.
On complete trajectories all deviations divided by M are bounded by one.
Those of $z,t,a+h,p+c,y+h$ and both differences have uniformly bounded
derivatives. By compactness on finite intervals and diagonal extraction
they converge locally uniformly along a subsequence. The two graphs
recover all other coordinates with vanishing error. The resulting
Lipschitz signals solve (1) of [44](44_fast_limits.md) by integration,
with its R now denoted by $R_f$. Choose time zero at a maximizer so
the limit is nonzero. A limit of translates of this limit can itself
be obtained by a diagonal choice of original trajectories, with the
same scales and graphs.

## Two necessary fluctuations

Neither $\sup|y-y_*|$ nor $\sup|p-p_*|$ can be $o(M)$ on a subsequence.
For y this follows immediately from the first row of 44. For p use its
second row. Any constant translate limit with $P=0$ has $A=Z=T=C=H=0$.
Indeed $q A=VC$ and $hH=-aA-XC$ in the notation of 44, with positive
coefficients at real $s=m$. For nonzero C the equation $mY=C-(1+mh)H$
is impossible at zero dilution and violates $AY\le0$ at positive
dilution. Positive limiting dilution now gives $Y=R_f=0$.

For limiting dilution zero the steady balances above imply
$E-p_*=O(a_*)$, $y_*=O(1)$ and $a_*\to\infty$. Since
$\sup|p-p_*|=o(M)$, the enzyme total bounds each other enzyme species
by $O(a_*)+o(M)$. The bound on y and the regulator total then give
$M=O(a_*)$. At a constant translate limit $a-a_*=o(M)$, hence
$\phi=a_*+o(M)\ge a_*/2$ for the second pair. The identity
\[
           |(\phi-D_1)-y_*|=y_*|\phi-a_*|/\phi
\]
gives $Y=0$, hence $R_f=0$. Thus all constant translate limits vanish,
which by 44 contradicts the nonzero limit.

## Excluding both extreme ratios

If $R/E\to\infty$, then $r\ge R-O(E)$ by the y bound. In the p
deviation equation the damping is $br+m$ and the forcing is bounded
by $O((1+p_*)M)$. Integration from the past gives $p-p_*=o(M)$,
a contradiction.

Suppose $E/R\to\infty$. If $mE/R\to\infty$, successive lower bounds
at minima of $z,a+h$ give $z\ge mE/(B+C+m)$ and
$a+h\ge B\min z/(A+m)$. Hence $\min a/R\to\infty$.
The y equation has damping $ka+m$ and deviation forcing
$J(c-c_*)+N(h-h_*)-ky_*(a-a_*)$. Since $y_*\le R$ this again
contradicts the necessary fluctuation.

Otherwise pass to $mE=O(R)$, hence $m\to0$. The stable linear block
for $a+h,z,t$ in [12](12_large_enzyme.md) gives all three $O(R+mE)$
also at equilibrium. Thus $p=E-O(R)$, $M=O(R)$, $r_*=O(R/E)$.
The r equation with damping $bp+m$ and deviation forcing
$I(c-c_*)+O(h-h_*)-br_*(p-p_*)$ gives $R_f=0$ in the limit
(here O multiplying the h deviation is the catalytic rate).
Use row three of 44. At a constant translate limit
$A=Z=T=C=H$ in its flux coordinates, $Y=-(c+h)C$, so a nonzero
constant requires $Y\ne0$. At every fixed time this forces $a/R\to0$,
since otherwise $\phi$ is bounded below by a positive multiple of R
on a subsequence and the preceding product identity gives $Y=0$.

Pass also to limits of $M/R,mE/R$ and the equilibrium concentrations
divided by R except for p. Thus all actual concentrations except p
divided by R have constant limits on compact intervals. In the integrated
balances divided by R, the $a+h$ equation gives $z/R\to0$, hence
$t/R\to0$. The z equation gives $(Jc+mE)/R\to0$, hence $c/R\to0$,
and the $y+h$ equation gives $h/R\to0$. Also $r/R\to0$. This
contradicts $W/R\ge1-S/R$. Row three therefore excludes a nonzero
trajectory. Taking both the minimum total and the ratio to infinity
would force one of the two contradictions, proving the theorem.

## Remaining comparable pools at slow growth

If instead $E,R$ are comparable and $m\to0$, then $a_*$ is bounded
below by a positive multiple of E. Otherwise $E-p_*=O(a_*)$ and
$y_*=O(1)$ give $p_*\sim E,r_*\sim R$, impossible since
$p_*r_*=O(E)$. The y damping estimate excludes $\min a\to\infty$
on any subsequence. Thus $M$ is of order E and both y and p have
deviations of that order. Dividing concentrations by E gives, along
subsequences, a limiting system with $ay=pr=0$ since the equilibrium
products are $O(E)$ and the graph errors are $o(E)$. For example
$a=(a-y)_+$ and $y=(y-a)_+$ in these scaled variables. The slow
balances with these substitutions are piecewise linear. Excluding
all such limiting excursions is a separate question.
