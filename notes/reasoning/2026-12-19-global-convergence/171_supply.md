# Dilution compared with supply and phosphate removal

In the physical notation of 04 put
\[
 q=\frac{FC}{D+F+m},\qquad q_0=\frac{FC}{D+F+C+m}.
\]

**Theorem.** Global convergence from every nonnegative start follows if
\[
              m\ge O+q_0,\qquad m(m+O)\ge 2q(O+q_0).          \tag{1}
\]
In particular $m\ge O+\sqrt2\,CF/(D+F)$ suffices. No conditions
are imposed on either protein complex's binding or dissociation
rates, on J, on A or B, or on the totals. This removes the
exchange restrictions of [158](158_phosphate_supply.md) and
[159](159_three_modes.md) when growth also dominates removal.
The conclusion only needs the specified upper bounds on effective
supply and removal, without inferring that such rapid growth is
typical. For example $C=F=1,D=999,O=1/1000$ allows $m=1/500$
in (1), even for arbitrarily large ADP release or slow ADP binding.

## Bounding total output by the removal complex

Use deviations from equilibrium on the compact omega set,
$s=\partial+m$, $H=\Delta h$, $v=\Delta(y+h)$.
We first show
\[
                 \|v\|_\infty\le (O+q_0)\|H\|_\infty/m .       \tag{2}
\]
Use the last three rows of (1) of [168](168_single_input.md).
They are a stable positive system driven by $-H$ with nonnegative
coefficients of that input. Their coefficients $g,j$ may depend
on time. In the following comparison keep them fixed along the
given orbit. For constant $H=-1$ choose nonnegative stationary
comparison values satisfying the w and v equations and $Fw_t=d$.
The d equation is then an upper inequality: its right side is
$-jd+I(v-d)+O\le O$ if $d\ge v$, while $md\ge mv\ge O$.

To construct the values, let $Q=(m\,\mathrm{Id}-M)^{-1}$ from 161,
$u=J\mathbf1^\top Qe_z$, $\nu=FQ_{ta}$. Take
\[
 \Delta c=\nu/(1+u),\quad v=(O+J\Delta c)/m,\quad
 d=v+\Delta c,\quad w=Q(e_z v+e_a-O M^{-1}e_z).
\]
All are nonnegative. The condition $Fw_t=d$ is precisely
$\Delta p=0$: at stationarity 161 gives
$\Delta p=-(1+u)\Delta c-\nu H$.
Now $Q_{ta}=A Q_{tz}/(m+A)$ from the first column of
$Q(m\,\mathrm{Id}-M)=\mathrm{Id}$ and
$Q_{tz}=C Q_{zz}/(D+F+m)$. Thus
\[
 \frac{J\nu}{1+u}<\frac{FQ_{tz}}{Q_{zz}+Q_{tz}}=q_0.
\]
Positive comparison from the infinite past with these values
scaled by $\|H\|_\infty$ on both signs gives (2).

## The output reaction at a peak

If H vanishes identically, all deviations vanish by 168.
Otherwise normalize by its sup norm and orient all differences
so H reaches one. The coefficients of the secant equations
are still evaluated at the original concentrations.
Use $\mathcal Q=(s\,\mathrm{Id}-M)^{-1}$ for the convolution.
From 161 and $J\Delta c=sv+OH$ we have
\[
          \Delta a=O\mathcal Q_{az}H+s\mathcal Q_{az}v
                                  -s\mathcal Q_{aa}H .
\]
At the peak $s\mathcal Q_{aa}H\ge m Q_{aa}$ since the diagonal
resolvent is a convex mixture of $1/(s+\lambda)$, $\lambda>0$.
Also $\mathcal Q_{az}=B\mathcal Q_{zz}/(s+A)$. Applying the same
mixture representation to the z entry and using
$s/(s+\lambda)=1-\lambda/(s+\lambda)$ yields
\[
 \|s\mathcal Q_{az}\|_{\infty\to\infty}
       \le 2B/(m+A)-mQ_{az}.
\]
Consequently at this point, with $V=(O+q_0)/m\le1$,
\[
             \Delta a < 2BV/(m+A)-mQ_{aa},
\]
because the coefficient of $Q_{az}$ after combining is
$O-mV=-q_0<0$.

Put $L=N+O+m$. The h equation at the peak gives
$L=ky_*\Delta a+ka(v-H)\le ky_*\Delta a$.
Using $ky_*=Lh_*/a_*$, $Q_{aa}\ge1/(m+A)$ and the equilibrium
balances now gives
\[
 B z_*=(A+m)a_*+mh_*< 2BV h_*,
 \qquad (m+O)h_*\le Ft_*=qz_* .
\]
Thus $m+O<2Vq$, contradicting (1). The simpler sufficient
condition follows from $q_0\le q\le CF/(D+F)$ by expansion.
