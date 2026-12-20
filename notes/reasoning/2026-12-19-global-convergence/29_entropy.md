# An exact two-state obstruction to weighted relative entropy

This tests a route that uses **both** association laws simultaneously.
In contrast with the [driven sign tests](28_exchange_obstruction.md),
all states in the test are admissible initial data for one autonomous
system. They are not claimed to lie on a recurrent trajectory.

## Joint identity

Use [closed ratios](15_four_stage.md), abbreviating $A_1,C_1$ to A,C.
Write $U=PR$, $V=AY$, $D=q(A-Z)$ and define
\[
 \begin{aligned}
 L={}&D\log(A/Z)+d(Z-T)\log(Z/T)+i(U-C)\log(U/C)\\
     &+ Z\log(Z/T)+T\log(T/U)+U\log(U/C)+C\log(C/Z),\\
 M={}&(1+n)(V-H)\log(V/H).
 \end{aligned}
\]
Both are nonnegative. For the last four summands in L use
$x\log(x/y)\ge x-y$ and telescope. Their simultaneous vanishing
requires $A=Z=T=U=C$ and $V=H$. On any compact interior invariant
measure, with brackets denoting its expectation,
\[
            [L+M]=[hH'\log Y-pP'\log R]
                 =[(C-H)\log Y-(T-H)\log R].                  \tag{1}
\]
Indeed expanding L gives
$D\log A-zZ'\log Z-tT'\log T-pP'\log U-cC'\log C$.
Use $D=-aA'-hH'$ and $M=hH'\log(V/H)$, then integrate
each single-variable derivative. The second equality uses
$hH'+yY'=C-H$ and $pP'-rR'=T-H$.

Nonpositivity of the right side of (1) would force stationarity.
On the invariant support with $L=M=0$, all the enzyme derivatives
are zero. Thus U is constant and $P>0$ constant makes R constant,
so $T=H$. Similarly Y is constant. Uniqueness then applies.

## Why a direct entropy argument fails

For positive equilibrium amounts $x_j^*$, ratios $X_j=x_j/x_j^*$
and constant nonnegative weights $w_j$, consider
\[
        S_w=\sum_j w_j x_j^*(X_j\log X_j-X_j+1).
\]
The unweighted derivative is the last integrand of (1) minus $L+M$.
Even allowing the weights to depend on the parameters, no nonzero
such vector gives $S_w'\le0$ throughout every positive class.

Take $q=1/1000$, $d=i=n=1$ and equilibrium amounts
$(12,1,1,1,4,1,1,1)$ in the order $(a,z,t,p,r,c,y,h)$.
Use the following two ratio vectors:
\[
 X_0=(1/2,2,2,4,1/2,2,2,1),\qquad
 X_1=(29/30,9/10,99/100,2,1/5,1/2,469/100,101/100).
\]
Their enzyme and regulator totals are 17 and 7 as required.
Write $G_j=x_j^* X_j'\log X_j$. We claim the componentwise strict sign
\[
                         25G(X_0)+G(X_1)>0 .                    \tag{2}
\]
At the first point $G/\log 2=(3/2000,-3/2000,0,0,1,0,1,0)$.
At the second, $D=1/15000$, $U=2/5$, $V=(29/30)(469/100)$.
The eight amount derivatives are
\[
 -D+2(H-V),\quad D-31/100,\quad-18/100,\quad69/100,\quad
 71/100,\quad-1/5,\quad151/100-2V,\quad2(V-H).
\]
Thus every component of G there is strictly positive except r and y.
The r loss is below $3\log2$ since $5<8$. The y loss is below
$24\log2$ since $2V-151/100<8$ and $469/100<8$.
The Z gain is greater than $3/100$ using $\log(10/9)\ge1/10$.
This exceeds the first point's weighted Z loss
$(75/2000)\log2$ since $\log 2<3/4$ (integrate the secant upper
bound for $1/x$ on $[1,2]$). This proves (2).

Dotting (2) with the proposed weights shows that at least one
of the two initial derivatives is positive. The strict inequalities
persist under small changes of parameters and sufficiently small
positive dilution. For example hold the equilibrium amounts and
the flux ratios q,d,i,n fixed and use the rate formulas of
[the growth normalization](21_growth_filter.md). The two initial
points then still have the required totals and the derivatives
vary continuously.

The test rules out this family of separable Lyapunov functions.
The two-point weights in (2) do not constitute an invariant measure.
For example the averaged derivative of the transfer complex amount
under those weights is strictly negative. The sign on actual invariant
measures in (1) is still unresolved.
