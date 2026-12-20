# A flux bound with finite transfer residence time

Use the physical notation of [81](81_switch_barrier.md).
Keep $A,B,C,D,F,J,N,O$ in compact positive ranges. Suppose
\[
 \boxed{\quad JF\le BD,\qquad C\le J+O,\qquad
               m(J-B)(1+O/J)\le BO .\quad}                    \tag{1}
\]
There is K depending only on the compact ranges such that
global convergence holds when
\[
             \min\{k,\ bJ/(I+J)\}\min(E,R)\ge K .              \tag{2}
\]
Use the initial conditions and closed classification in 81.
There is no bound on transfer dissociation I, and no comparison
of the two binding speeds or the two abundances. When $J\le B$
the growth condition is automatic. For instance one may take
$J=B=D=F=1$, $C=1+O$ and arbitrary fixed positive A,N,O at
every growth rate.

The transfer complex persists in the limit. The release flux is
continuous, which allows a single differential inequality in
place of the two velocity bounds in 81.

## Passage to the limiting system

Take failures with the left side of (2) diverging. Use [40](40_diameter.md)
to bound dilution. Pass to convergent subsequences of the eight rates
and m. Use E as concentration unit, scaling b,k accordingly. As
in 81, [74](74_output_graph.md) excludes $E/R\to\infty$.
Thus R stays bounded below but may diverge. Use compact interior
omega sets disjoint from equilibrium, with stars for the equilibrium.
The shifted bound of 81 bounds y uniformly. Take limits at equilibrium
of all concentrations except possibly r. We have $a_*y_*\to0$ and
$p_*r_*\to0$ by (2) and the complex balances.

At equilibrium z has positive limit. Otherwise t,a vanish in
the limit and $Ft=(J+m)c+mp$ forces $c=0$. Then $h=0$, $p=E$,
$r=0$ and $y=R$, violating the shifted bound. Hence $t>0$.
If $c=0$ then $h=0$, $a>0$ by $Bz=(A+m)a+mh$, and $y=0$.
Thus r stays positive, so $p=0$, contradicting $Ft>0$.
Consequently c has positive limit. Also $h>0$, since otherwise
$a>0$, $y=0$ and $Jc=(O+m)h+my$ fails.

Let M denote the maximum absolute deviation of any species from
equilibrium on the set. It is bounded even for diverging R by
the regulator total and the boundedness of the other species.
Use the two equilibrium product projections of [45](45_two_pools.md).
For the p,r pair the free difference d has bounded derivative
of order M. The projection error $e=p-\phi(d)$ satisfies
\[
        e'=-(m+\sigma)e+F\Delta t+I\Delta c
                 -m(\phi(d)-p_*)-\phi'(d)d',
 \qquad \sigma\ge\sqrt{b(I+J+m)c_*}.
\]
The forcing is $O((1+I)M)$ and
$\sigma/(1+I)\to\infty$ uniformly by (2). Thus $e=o(M)$
by comparison from the past. For the a,y pair the forcing is
$O(M)$ and damping at least $\sqrt{k(N+O+m)h_*}$ by 45.
So this error is also $o(M)$.

It follows as in 45 that deviations divided by M, through
maximizers at time zero, have a subsequence converging on
compact intervals to a nonzero bounded Lipschitz solution of
the linear balances and static graphs in [44](44_fast_limits.md).
In particular $p+c,r+c,a+h,y+h,z,t$ have derivatives of
order M independently of I. We will show the normalized
free output deviation vanishes, contradicting the first row
of 44.

## Differential inequality

Consider absolute limiting trajectories, including equilibrium.
They exist by the same compactness argument. If R diverges then
$r\to\infty$ uniformly and $p\to0$ by the projection. For finite
limiting R one has $pr=0$. In either case $ay=0$. Put
\[
 j=Jc,\qquad g=j-Oh-Bz-my .
\]
The linear balances pass to the limit. Almost everywhere on
$p=0$ the derivative of p vanishes and
$j'=JFt-(J+m)j$ by the $p+c$ balance. On $r=0$ one has
$j'=J(Oh+m(y+h)-j)$ by the $r+c$ balance and regulator total.
Use the latter case only for finite R. The two expressions
agree almost everywhere on an overlap.

At $y>0$ one has $a=0$, $h'=Bz-mh$ and $y'=g$ almost
everywhere. At $y=0$ one has almost everywhere $y'=0$ and
$h'=Bz-mh+g$. Hence wherever $g\ge0$,
\[
                g'\le j'-O(Bz-mh)-Bz' .
\]
Write $D_0=BO-m(J-B)(1+O/J)$. Substituting
$z'=Aa+Dt+j-(B+C+m)z+mE$ gives on $p=0$
\[
 \begin{aligned}
 g'\le{}&-(J+m+B)g-(BD-JF)t-B(J+O-C)z\\
        &-(J+B)Oh-(J+B+m)my-B(Aa+mE).
 \end{aligned}
\]
On $r=0$ it gives
\[
 \begin{aligned}
 g'\le{}&-(J+B+Bm/J)g-B(J+O-C)z-D_0h-B(Aa+Dt)\\
        &-Bm(E-z-h-c)-Bmy(1+m/J)-B^2mz/J .
 \end{aligned}
\]
The [symbolic check](computations/verify_residence.py) verifies
both expansions. The term $E-z-h-c=a+t+p$ is nonnegative.
By (1), $g_+' \le -(J+B)g_+$ almost everywhere, so boundedness
on the whole line gives $g\le0$. Thus y is nonincreasing.

At equilibrium $a=0$ would imply $g=0$ by the $a+h,y+h$
balances. This is impossible by the strict loss from h on
$p=0$ or t on $r=0$. Thus $a_*$ stays bounded away from zero
and $y_*\to0$.

The backward limit of any absolute trajectory has constant y.
If this value is positive then $a=0$, $g=0$. On $p=0$ the
first inequality forces $m=h=0$ almost everywhere there.
Then $h'=Bz$ gives $z=0$, and $g=0$ gives $c=0$.
Since $z'=Dt$ there, t vanishes too, violating the enzyme total.
On $r=0$ the second inequality forces $t=0$ and $m=0$ almost
everywhere there. The t and z equations force $z=c=0$, and
$g=0$ forces $h=0$. The shifted bound now rules out positive y.
This reasoning uses vanishing derivatives almost everywhere
on level sets, as in 81. Therefore y is identically zero on
every absolute limiting trajectory.

If M stays bounded below this settles the normalized output.
When $M\to0$, use $a_*$ bounded below and the projected product
as in 81 to get $y-y_*=o(M)$. This completes the contradiction
by 44.
