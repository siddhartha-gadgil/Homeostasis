# A two-dimensional quadratic test from both association laws

Use the physical rates of [04](04_execution_trace.md), prescribed
totals E and R, and a positive equilibrium denoted by stars.
Write $M$ for the free sensor chain on $(a,z,t)$:
\[
 M=\begin{pmatrix}-A&B&0\\ A&-B-C&D\\0&C&-D-F\end{pmatrix},
 \qquad Q=(m\,\mathrm{Id}-M)^{-1}.
\]
Put $g=J Q_{az},\ u=J\mathbf 1^\top Qe_z,\ v=F Q_{ta}$.
Let Y be the upper bound on free output specified below.

**Theorem.** At any $m\ge0$ global convergence follows if the
following quadratic form in two real variables is positive definite:
\[
 J(1+r_*/c_*)d^2+O(1+y_*/h_*)e^2
 -\frac{JR}{4p_*}(u d+v e)^2
 -\frac{OY}{a_*}(g d e+e^2/8).                              \tag{1}
\]
Use the boundary convention of 04. At zero growth without a
positive equilibrium use the classification there directly.
The test uses a three-state linear response and equilibrium
concentrations. In the closed case it has a particularly simple
form involving the amounts held in the two complexes.

## Output bound

Use $\alpha=CF/(B(D+F))$, $\beta=O/(N+O)$, $\theta=D/(D+F)$
and $S=A\alpha/(k\beta)$. One may always take $Y=R$.
To improve it set $j=J\min(E,R)+mE$ and
\[
 a_b=\frac{j}{A\alpha},\qquad z_b=\frac{j}{B\alpha},
 \qquad t_b=\frac jF,\qquad
 M_0=S+(1+\alpha)a_b+z_b+\theta t_b,\quad
 M_1=\frac{(1+\alpha)ka_b}{N+O}.
\]
If $M_1<1$ take $Y=\min(R,M_0/(1-M_1))$.

Indeed on a compact interior invariant set let $Y_0=\max y$.
The cumulative states $(h,h+a,h+a+z,h+a+z+t)$ satisfy an
upper linear comparison obtained by dropping dilution losses,
replacing $ky$ by $kY_0$ and $Jc+mE$ by j. Its four right sides are
\[
 kY_0 a-(N+O)h,\quad Bz-Aa,\quad Dt-Cz+j,\quad -Ft+j .
\]
In cumulative coordinates the matrix is irreducible Metzler
with nonpositive row sums and a strict first row, hence stable.
Comparison from the past gives the steady cumulative bounds with
individual entries $h_b=kY_0 a_b/(N+O),a_b,z_b,t_b$ before
taking partial sums. By [06](06_logarithm.md)
$y<S+(1+\alpha)a+z+\theta t+(\alpha+\beta)h$.
Increase the h coefficient to $1+\alpha$, giving a nonnegative
combination of cumulative states. Hence $Y_0\le M_0+M_1 Y_0$.

## Proof of the test

Suppose convergence fails and average on a compact interior invariant
set disjoint from equilibria. Use $\Delta$ for deviations from the
positive equilibrium, $P=\Delta c,\ H=\Delta h,\ W=\Delta(r+c)$,
$d=\|P\|,\ e=\|H\|$ with quadratic mean norms. From
$(\partial+m)W=OH-JP$ and the two binding balances one gets exactly
\[
 m\|W\|^2+J(1+r_*/c_*)d^2+O(1+y_*/h_*)e^2
   =\frac J{p_*}[r P\,\Delta p]+\frac O{a_*}[y H\,\Delta a]. \tag{2}
\]
Indeed multiply the c equation by P and the h equation by H,
using $pr-p_*r_*=r\Delta p+p_*\Delta r$ and
$ay-a_*y_*=y\Delta a+a_*\Delta y$. Then use
$\Delta r=W-P,\ \Delta y=-W-H$ and the equilibrium balances.

Write $s=\partial+m$, $\mathcal Q=(s\,\mathrm{Id}-M)^{-1}$ for
the causal convolution. Its kernels are nonnegative with masses Q
because M is the stable column generator of a chain killed at t.
For $n=\Delta(a,z,t)^\top$ the exact balance is
\[
 n=\mathcal Q(JP e_z-sH e_a).
\]
Consequently
\[
 \Delta p=-P-D,\qquad
 D=J\mathbf1^\top\mathcal Qe_z P+F\mathcal Q_{ta}H,
 \qquad \Delta a=J\mathcal Q_{az}P-V,\quad V=s\mathcal Q_{aa}H.
\]
The first identity uses the sensor total and
$\mathbf1^\top M=-F e_t^\top$. Thus $\|D\|\le ud+ve$, and
$rP\Delta p\le R D^2/4$ pointwise by completing a square.

Positive diagonal similarity symmetrizes M, so the diagonal
resolvent $\mathcal Q_{aa}$ is a convex mixture of
$1/(s+\lambda)$ with $\lambda>0$. Each output
$V_\lambda=sH/(s+\lambda)$ satisfies
$[H V_\lambda]\ge\|V_\lambda\|^2$ by writing
$H=V_\lambda+\lambda H/(s+\lambda)$ and averaging a derivative.
Convexity gives $[HV]\ge\|V\|^2$. Hence
\[
 -[yHV]\le (Y/2)(e\|V\|-\|V\|^2)\le Ye^2/8 .
\]
The other part costs at most $Ygde$ by Cauchy-Schwarz. Substitution
in (2) contradicts (1) unless $d=e=0$. Then n vanishes by the
filter equation and all deviations vanish by the balances and
positivity, impossible on the chosen set.

## Closed form and example

At zero growth write lower case letters for equilibrium amounts.
Substitute $d=cD_1,e=hH_1$ and divide by $Jc=Oh$.
Since $gc=a$, $uc=a+z+t$ and $v=1$, the form is
\[
 (r+c)D_1^2+(y+h)H_1^2
 -\frac{R}{4pc}\big((a+z+t)D_1+hH_1\big)^2
 -Y\big(D_1H_1+hH_1^2/(8a)\big).                            \tag{3}
\]
As an illustration take $a=z=t=r=1$, $p=h=1/10$,
$c=y=100$, and $\alpha\le1$. The additional peak estimate
permits $Y=110$ since $j/(Jc)\le R/c=2.011$,
$M_0\le100+2.011(2+1+1)$ and $M_1\le 2.011(2h/y)$.
The diagonal coefficients in (3) exceed 55 and 98, respectively,
and the mixed coefficient has modulus below 114, so the test passes.
At fixed common flux these data allow the reverse ATP exchange
and both dissociation rates to vary independently over all
positive values, adjusting the forward rates to preserve the
equilibrium. The example describes substantial sequestration of
both proteins in the transfer complex. It is not a calibration.
