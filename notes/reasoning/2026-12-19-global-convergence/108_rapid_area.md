# Rapid phosphotransfer at arbitrary regulator supply by area contraction

**Theorem.** Use [physical rate order](04_execution_trace.md).
Fix a compact positive range for $N/F$. For some $\epsilon>0$
and $K<\infty$, global convergence holds if $A/F,B/F,C/F,D/F,O/F$
are within $\epsilon$ of one and
\[
       \min\{J/F,\ b\min(E,R)J/((I+J)F)\}\ge K .
\]
Allow all $k>0$ and $m\ge0$, with the closed boundary convention of 04.

Thus neither a regulator reserve as in [80](80_rapid_growth.md)
nor rapid binding of OmpR-P as in [81](81_switch_barrier.md)
is needed in this neighbourhood. When phosphate transfer is fast,
either free reactant can run out. We control changes in the limiting
reactant by a common area norm. We also have to justify this reduction
for perturbations of the circuit, including near simultaneous depletion.

## Reduction

Suppose failures with the five ratios tending to one and the minimum
diverging. Scale to $F=E=1$. By [107](107_regulator_excess.md)
and [40](40_diameter.md), R and k stay in compact positive ranges
and m stays bounded. In particular $J,bJ/(I+J)\to\infty$.
By [36](36_transverse.md) a failure gives a compact interior invariant
set on the prescribed totals on which the variational flow cannot
contract area uniformly exponentially. Indeed the flow vector there
is bounded above and away from zero, and its wedge with a variation
measures transverse growth up to this bounded factor.

Work uniformly on complete trajectories in those sets. Write
\[
 P=p+c,\quad W=r+c,\quad d=P-W,\quad X=z+W,\quad j=Jc .
\]
Use t for ATP-bound sensor. The balances are
\[
 P'=t-j-mP,\quad W'=Oh+mR-j-mW,\quad
 c'=bpr-(I+J+m)c.
\]
On any unit interval the integral of j is uniformly bounded. Thus
the integrals of c and of $pr$ tend uniformly to zero by the third
balance. So does the integral of $\min(P,W)\le c+\sqrt{pr}$.
Since both P and W have uniformly bounded upward speeds, this gives
\[
                    \sup\min(P,W)\longrightarrow0.             \tag{1}
\]
The slow coordinates $(d,X,t,h)$ have bounded derivatives since j
cancels, and $a=1-X-d-t-h,\ y=R-W-h$. Hence on any fixed interval
we can extract uniform limits, with $P=d_+$ and $W=(-d)_+$ in
the limit by (1).

## Fast perturbations at a change of supply

Use tangent coordinates $(\delta P,\delta p)$ in addition to the
four slow variations. Omitting a common diagonal loss m, their rows
are
\[
 \delta P'=J(\delta p-\delta P)+\delta t,\qquad
 \delta p'=I(\delta P-\delta p)-b(p+r)\delta p+bp\,\delta d+\delta t .
\]
Here the input $\delta t$ enters both rows since free p is produced
from t. The homogeneous pair with both inputs zero is positive and
nonexpanding in maximum norm. We claim its propagator tends to zero
uniformly over every fixed positive duration T, even omitting m.

Start both entries at one and call them U,V. With $L=U-V$,
\[
       U'=-JL,\qquad L'=b(p+r)V-(I+J)L .
\]
Thus $0\le V\le U\le1$. Suppose $U(T)\ge e>0$ along a subsequence.
For any fixed $H>0$, whenever $L\le Hc$ we have $V\ge e/2$ eventually
by (1), so $b(p+r)V\ge Hbpr$ by (1). Comparison gives
\[
 L(u)\ge Hc(u)-Hc(0)e^{-(I+J)u}\qquad (0\le u\le T).
\]
Integrating and using $\int JL\le1$ gives $\limsup\int j\le1/H$.
Thus the transfer integral tends to zero.

Moreover d must have identically zero limit. Otherwise on some fixed
subinterval $p+r\ge |d|\ge\eta>0$, and there
$L'\ge b\eta e-(I+J+b\eta)L$.
This contradicts $\int JL\le1$ since $Jb\eta/(I+J+b\eta)\to\infty$.
So both P and W vanish in the limit. Their integrated equations give
$t=h=m=0$ on this interval (use $R>0$). Then $t'=Cz-(D+1+m)t$
forces $z=0$, while the integrated z equation forces $a=0$,
contradicting the sensor total. This proves the propagator claim.

## Slow tangent flow

On a fixed time interval $[0,T]$ take any unit initial variation.
Restore m. Let $\sigma,\rho$ solve the fast pair from zero with
$\delta d=1,\delta t=0$. Both lie in $[0,1]$ by comparison with
the constant pair of ones. All tangent entries are uniformly bounded
on this interval. Indeed the response to $\delta d$ is bounded by
its running supremum by positivity, and that to $\delta t$ by its
absolute integral. The slow equations have uniformly bounded
coefficients, so Gronwall applies to the running slow supremum.
In particular the slow derivatives are bounded.

Subtract $(\sigma,\rho)\delta d$ from the fast entries.
The remaining forcing is bounded by $|\delta t|+|\delta d'|$
in maximum norm. By the propagator claim the remainder tends
uniformly to zero on $[\eta,T]$ for each $\eta>0$ and in integral
on $[0,T]$. Indeed split the convolution at any small fixed lag
and then let the lag decrease. Crucially the same pair of
coefficients works for every tangent vector.

Consequently the slow propagator differs by $o(1)$ in operator norm
from that obtained by putting $\delta P=\sigma\delta d$ and taking
$A=B=C=D=F=O=1$ in its coefficients, retaining the actual a,y,k,N,m.
This follows by integration and Gronwall. In order $(d,X,t,h)$ the
resulting generator is $M_r-m\,{\rm Id}$ plus three last-row
terms, where $r=1-\sigma$ here denotes a fraction,
\[
 M_r=\begin{pmatrix}
 0&0&1&-1\\ -1-2r&-3&0&0\\ r&1&-2&0\\ 0&0&0&-1
 \end{pmatrix}.
\]
Indeed at equal rates $X'=1+ mR+2P-3d-(3+m)X$,
$t'=X+d-P-(2+m)t$ and $d'=t-h-mR-md$.
The extra terms are $ky(S_1-{\rm Id}),ka(S_2-{\rm Id}),
N(S_3-{\rm Id})$, with $S_i$ replacing just h by respectively
$-d-X-t,rd,0$ in tangent coordinates.

## A common area estimate

In lexicographic pair coordinates use the symmetric convex hull
of the 22 columns and their negatives in the
[exact checker](computations/verify_rapid_area.py) as norm ball.
It has full dimension. For $r=0,1$ the checker verifies invariance
under
\[
 {\rm Id}+\tfrac15(M_r^{[2]}+\tfrac1{10}{\rm Id}),
 \qquad \wedge^2 S_i\quad(i=1,2,3).
\]
It uses numerical linear programming only to suggest supports.
Each convex combination allowing zero is solved and checked over
the rationals. The checks extend by affinity to all r since only
one row of each reset varies. As $S_i-{\rm Id}$ has rank one,
its additive compound is $\wedge^2 S_i-{\rm Id}$. The logarithmic
norm of the area generator is therefore at most $-1/10-2m$,
by convexity of the norm ball for small forward steps.

At time T the full tangent map is thus within $o(1)$ of projection
onto the four slow entries, followed by their reduced evolution
and then adjoining $(\sigma(T),\rho(T))\delta d(T)$. The end maps
are bounded independently of T. In Euclidean area norm the full
map on wedges consequently has norm at most
$C e^{-T/10}+o(1)$ with C independent of T, and error tending
to zero for each fixed T. Choose T first and then go sufficiently
far in the sequence to obtain a uniform factor below one.
Iteration gives the forbidden exponential contraction, proving
the theorem.
