# Free OmpR and capture of phosphorylated EnvZ

Use [130](130_transfer_success.md) with $I>0$ arbitrary and
$J\le O/2$. Write
\[
 \delta=2F/(D+F-J),\qquad G=\max(O,2J+C\delta).
\]
At a positive equilibrium suppose $g=b r_*\ge G$. Then the global
convergence and prescribed-total exponential estimate of
[129](129_nine_rays.md) hold, with its closed boundary convention.
In particular $b(R-E-L_0/k)\ge G$ suffices at every growth rate
since $y_*\le L_0/k$ and $c_*+h_*\le E$.

## Proof

In 129 use the exact transfer difference $g p+b p^{\rm abs}r$
in error variables. Thus the base generator now has last row
\[
 c'=-(I+J)c-g(X+c),\qquad X=a+z+t+h.
\]
The other rows, W drift and H step are unchanged. Only the Q
replacement is needed for transfer. Put
\[
 d=K/D,\quad \gamma=2J/(B-4K/3),\quad
 \sigma=C\gamma/(D+F-K).
\]
Here $0<\delta<1$, $d\le2/5$, $B(1-d)\ge K$, $Fd\le O$,
$L_0\le K/5$, and $(1-d)\max(C/d,L_0)\le D+F-K$.
Also $B\gamma\le30J/11<K$, $\gamma\le3\beta/11$,
$\sigma\le\gamma/3$, hence $2(\gamma+\theta\sigma)\le\beta$.

Replace the lift interval on the five base rays by
\[
                   -2X+\delta t\le c\le w.
\]
Keep $[0,1]$ on the trapezoid. Q still sets c to w. For H on
the tilted ray use the same signed decomposition as in 129.
Choosing all three lower endpoints realizes
$-2+2\gamma+(2-\delta)\sigma$ exactly, and all zero realizes
the other endpoint.

In the base cone the zero coefficients have nonnegative derivative
as before, using $A\ge2J$ and $D\ge(2-\delta)J$. At the tilted
ray the new lower bound for the derivative of $z+\gamma h$ is
\[
 (B+C+2J-K)\gamma-(D-(2-\delta)J)\sigma-2J\ge0
\]
by $D\sigma-C\gamma\le K\sigma\le K\gamma/3$.
At $c=w$, $w'-c'=Oh+Ic+g(X+c)\ge0$. At the lower endpoint
use $X'=Jc-Ft$ to obtain
\[
 (c+2X-\delta t)'=(g-2J)(X-\delta t)+I(2X-\delta t)-\delta Cz .
\]
This is nonnegative on every base ray, using $g-2J\ge C\delta$
at the z ray and $z,t<0<X$ at the tilted ray. Thus the stepped
vector has a feasible lift and the W cost cannot increase.

On the trapezoid $X=0$, so only the upper lift check changes,
replacing $I\ge O$ by $I+g\ge O$. The signed contributions in
129 use only zero on the z ray and one on the w ray, both still
available. The face proof there applies unchanged since the new
transfer kernel equation $gp+b p^{\rm abs}r=(I+J)c$ has the same
sign contradiction.

## Combining both sides of the transfer reaction

With $V_0,T_m$ from [132](132_chemical_coefficient.md) and
$m_0=(J+O)/4$, it suffices for global convergence that
\[
 bE\ge V_0[1+T_{m_0}(m_0+G)+(1+J/O)G/J].
\]
This is independent of $R,I,k,m$. Above the cutoff use
[65](65_catalytic.md) without claiming a norm estimate.
Otherwise if both tests fail then $v=bp_*<V_0$ and $g<G$.
Now $bc_*=gv/(I+J+m)$, $Ft_*=(J+m)c_*+mp_*$,
$h_*\le Jc_*/O$ and $a_*+z_*+t_*\le T_m Ft_*$ as in 132.
Adding contradicts the displayed bound.

For $N=O=C=F=1$, $A=2,B=10,D=5,J=1/2$ we have
$G=15/11$, $V_0=1/4$, $T_{m_0}=39.25$, so $bE\ge19$ works.
Alternatively take $E=b=1,R=35,k=1/120$. The free regulator test
alone works since $L_0/k=8$ and $26>G$. At the closed positive
equilibrium the phosphorylated fraction including bound output
lies between $8/35$ and $8.025/35$ since $p_*=1-20c_*$
and $h_*=c_*/2$. This illustrates the abundance ratio measured by
[Cai and Inouye](https://pubmed.ncbi.nlm.nih.gov/11973328/)
with model rates, without fitting cellular phosphorylation data.

## Lean verification and a lower combined threshold

[The regulator criterion and decay estimate](lean/RegulatorGlobal.lean)
use the exact transfer factorization with the regulator frozen at
equilibrium, verified in [NineSecant](lean/NineSecant.lean).
The lifted cone and base estimates are in [RegulatorCone](lean/RegulatorCone.lean)
and [RegulatorBase](lean/RegulatorBase.lean). The closed argument
allows either transfer coefficient to vanish in the kernel calculation.
The [total comparison and 35 to 1 example](lean/RegulatorTotals.lean)
allow any positive dissociation rate.

The [combined test](lean/RegulatorCombined.lean) uses the
[improved growth cutoff](132_chemical_coefficient.md).
Set $W=(V_0-I)_+$ and $M=(1+F/D)W$. The sufficient comparison becomes
\[
 bE\ge W[1+T_M(M+G)+(1+J/O)G/J].
\]
At $m\le M$ the sensor balance bounds $bE$ by the bracket at
$(m,g)$ times $bp_*$. If $g<G$, monotonicity therefore forces
$bp_*\ge W$. For $m>M$ the growth estimate applies.
For the sample rates one can use $W\le1/4$ and $M\le3/10$,
giving $bE\ge17.41$ uniformly over $I,k,R,m$ with the closed
threshold convention.

Run `bash lean/check_chemical.sh` after building LeanTheory.
