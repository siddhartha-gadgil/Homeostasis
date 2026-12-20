# Explicit abundance ratios for large protein pools

Use the physical notation of [45](45_two_pools.md). Define
\[
 \delta=F/(D+F),\quad \alpha=C\delta/B,\quad
 K_R=1+\alpha-\frac OB\log(1+B\alpha/O),
\]
\[
 m_0=\max(B,C,O,O+C-B),\quad
 L_0=(A+m_0)(B+C+m_0)/B,\qquad
 K_E=2+\left(1+B/A+C/(D+F)\right)\frac{A+J+L_0}{C\delta}.
\]
For rates in a compact positive set and any $\epsilon>0$ there is a
threshold on the smaller total above which global convergence holds
for every dilution if either
\[
                   R/E\ge K_R+\epsilon
             \quad\text{or}\quad E/R\ge K_E+\epsilon .
\]
The standard closed boundary exception applies. The ratios are explicit,
the minimum total threshold is not. For example at $B=C=D=F=O=1$
the first cutoff is $1.5-\log(1.5)$, about 1.095, independently of
the other six fixed rates.

Suppose failures occur along a sequence with both totals diverging.
They have comparable totals by 45. Pass to convergent subsequences of
rates and dilution, and write $\rho=\lim R/E$. Scale absolute amounts
by E and use the same letters for limiting concentrations.
As in [46](46_fluctuations.md), extract complete trajectories through
any selected points. In the limit $ay=pr=0$ by the graph estimate of
45 since the products at equilibrium are $O(E)$. The slow linear
balances hold without error and the totals are $1,\rho$.
By 46 there are points in these limits with each of $a,p,r$ zero,
possibly on different trajectories.

## An upper bound on sequestered and phosphorylated regulator

Set
\[
 Q=y+h+c+p+\delta t-\alpha(a+h).
\]
The slow equations give $Q'=\alpha Aa-Oh-m Q$ because
$\delta C=\alpha B$. The choice of coefficient cancels the input
from free EnvZ. When $y=0$, the enzyme total gives $Q\le1-\alpha h$.
When $y>0$, $a=0$ throughout that open interval, hence
$h'=Bz-mh\le B(1-h)-mh$.

Define a continuously differentiable function $\psi$ by $\psi(0)=0$
and
\[
 \psi'(v)=\min\left(\alpha,\frac{Ov}{B(1-v)}\right)
 \quad (0\le v<1),\qquad \psi'(1)=\alpha.
\]
It is convex and $0\le\psi(v)\le\alpha v$. Then
$Q+\psi(h)\le1$ when $y=0$, while on $y>0$
\[
       (Q+\psi(h))'\le -m(Q+h\psi'(h))\le -m(Q+\psi(h)).
\]
Thus the same bound holds at every time following a zero of y, and
also on a past half-line of positive y when $m>0$ by boundedness.
For $m=0$ such a half-line is impossible. Indeed $h'=Bz\ge0$ there,
and boundedness of Q with $Q'=-Oh$ forces $h\to0$ in the past.
Any limit of translates to the past has $a=h=0$ everywhere, hence
$z=t=c=0$ by the linear balances. Thus $p=1,r=0$, violating the
scaled inequality $W\ge\rho$ of 45.

Now when $y>0$ we have
\[
 y+h+c\le 1+\alpha h-\psi(h)\le
 1+\int_0^{B\alpha/(O+B\alpha)}
                \left(\alpha-\frac{Ov}{B(1-v)}\right)\,dv=K_R .
\]
For $y=0$ the bound follows immediately from the enzyme total.
Choose a limiting trajectory through a point with $r=0$ to get
$\rho\le K_R$.

## The other direction

Put $X=a+h$. From the z and X equations on complete trajectories,
\[
 z\ge m/(B+C+m),\quad X\ge Bm/((A+m)(B+C+m)).
\]
At a point with $a=0$ we have $X\le\rho$, giving $m\le L_0\rho$
by [40](40_diameter.md). For any such limiting trajectory denote
time suprema by bars. Integration from the infinite past gives
\[
 \bar X\le B\bar z/A+\rho,\qquad
 \bar t\le C\bar z/(D+F),\qquad
 (B+C)\bar z\le A\bar X+D\bar t+J\rho+m .
\]
Consequently $C\delta\bar z\le(A+J+L_0)\rho$.
At a point with $p=0$ the enzyme total gives
$1=X+z+t+c\le K_E\rho$. The two necessary bounds on $\rho$ contradict
either proposed strict margin by continuity.
