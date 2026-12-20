# Low effective phosphorylation, including arbitrarily fast ATP exchange

Fix compact positive ranges for $A,B,I,J,N,O$, a positive lower
bound on $L=D+F$ and a finite upper bound on $r_0=C/L$. There
is a common $\delta>0$ such that
\[
                  f=\frac{CF}{D+F}<\delta
\]
implies [global convergence as in 89](89_active_scale.md) for all
positive association rates and totals and every dilution rate.
The same closed boundary classification and exception apply.

Here f is the rate of ATP binding from free EnvZ multiplied by
the probability of phosphorylation before ATP release in the
isolated competing reactions. In particular slow ATP binding
alone suffices at fixed D,F. Also D can increase without bound
at fixed C,F. Even all three rates can diverge, for example
$C=F=n,D=n^3$. Thus the slow quantity need not be any elementary
rate. This is a sufficient condition and gives no numerical cutoff.

We detail the changes to [89](89_active_scale.md) and the area
record proof of [88](88_transfer_records.md). Work directly with
arbitrary b and k throughout, including sequences tending to zero.
Use [65](65_catalytic.md) to bound m independently of C.
Pass to limits of the bounded parameters and of L in the extended
half-line, and take $f\to0$.

## Active scale

The key replacements for the two initial estimates of 89 are
\[
                  Ft\le 2 f Z,\qquad q\le K(f+kZ).
\]
The second follows from $\alpha=f/B$ and $0<\theta\le1$.
For $r_0\ge1/2$ the first follows from $F\le2f$.
Otherwise $V=Z-t$ satisfies $V'\ge-CV$ since
$V'=Jc+mP-Cz+(D+m)t$. Integrating $t'=Cz-(L+m)t$
from the past gives $t\le C V/(L-C)\le2r_0 Z$.

Use (1) of 89 with $2f$ replacing F. The alternative $kl=O(f)$
again gives $q,w=O_T(f)$. Otherwise take $kl/f\to\infty$.
The transfer compactness proof of 89 uses only the integral
estimate, bounded m and the shifted bound. In particular
$\widehat c$ remains locally bounded and the same limiting
transfer equations hold. To obtain compactness on the nucleotide
side first use
\[
  X=a+h,\quad X'=Bz-Aa-mX,\qquad
  t'=L\{r_0(Z-X)-(1+r_0)t\}-mt .
\]
The scaled X and Z have locally bounded derivatives. At bounded
L the scaled t does too. At infinite limiting L the stable
scalar filter yields
$\widehat t-r_0(\widehat Z-\widehat X)/(1+r_0)\to0$
locally uniformly by integration on slightly longer intervals.
Thus scaled z and t have locally uniform limits, and the h
argument of 89 applies unchanged.

For clarity there is one extra possibility in the past rigidity
argument. With positive limiting l, k need no longer diverge.
For $kl$ tending to a positive value or infinity the argument for
zero past output remains valid. In fact if $\widehat a=\widehat h=0$
on a translated past limit then $\widehat z=0$ by the X equation
and $\widehat t=0$ by its stable equation or its limiting algebraic
relation. If $kl\to0$, limiting h vanishes and u is nondecreasing
at zero limiting dilution. For finite limiting R and positive
or infinite limiting b the past limit of c is zero, hence either
P starts at zero or u starts at R. The former forces P to stay
zero and the latter forces u to stay R, with c zero in both
cases. The other transfer cases in 89 are independent of the past
value of u. Positive limiting dilution gives $P=u=0$ when l
has positive limit, as before.

Thus $\widehat Z=1,\widehat h=0$ in the limit. The bounded
nucleotide solution is stationary with $\widehat a$ strictly
positive. For finite limiting L this follows from the stable
two-row matrix below (or the equations for X,t without scaling t),
with $z=1-X-t$ and $X=a$. For infinite limiting L use
$z=(1-X)/(1+r_0)$ and $X'=Bz-(A+m)X$ in the limit.
In particular (4) and the two alternatives for w in 89 hold,
with endpoint bound $q(0)\le K(f+w(0))$ in the bounded case.

## Fast rows in the tangent equation

Replace $t_1$ of 88 by $T=t_1/r_0$. The common subtraction
in the four core equations is now $-fT$. Apart from dilution
the two fast equations read
\[
 x'=B(d_4-x-r_0 T)-A(x-d_5+d_6),\qquad
 T'=L(d_4-x-(1+r_0)T).
\]
Use area weight $\exp(f^2 t)$. The homogeneous fast block decays
uniformly exponentially. Indeed for bounded L its trace is
negative and determinant $L(A(1+r_0)+B)$ positive including at
$r_0=0$. For large L the change $U=T+x/(1+r_0)$ gives
\[
 x'=-(A+B/(1+r_0))x-Br_0 U,\qquad
 U'=-L(1+r_0)U+x'/(1+r_0)
\]
in the homogeneous equation. Scalar integration in exponentially
weighted supremum norms gives the bound by absorbing a term of
order $1/L$. The same estimate gives uniformly bounded gain
from bounded core rows on any interval, since the extra input
$L d_4$ to U integrates against the fast exponential.

Consequently the fixed-interval propagator comparison in 89 still
holds. In its difference estimate for the fast rows use the
bounded gain just shown. For the unperturbed triangular system
the area block on mixed and fast determinants still decays
uniformly exponentially. Indeed the vector propagator in core and
fast order has diagonal blocks bounded by a constant and by
$K e^{-\gamma t}$ respectively, with lower left block uniformly
bounded by the gain estimate. Every minor multiplying an initial
mixed or fast determinant contains a factor from the decaying
block. This proves the required bound without using an upper
bound on L in the additive compound. The comparison, first
records and exclusion of a fast fifth row now follow as in 89.

## Endpoint sign

In the bounded w case use the propagation of equality in 88 with
$fT$ in place of $Ft_1$. It gives exactly the same integral
conclusions on the open past, including $m\to0$. In the limiting
core shape write $d_3=d_4=H$, $d_5=d_6=M$, $H\wedge M=1$.
The stationary fast rows for these inputs are
\[
             T=\zeta H,\qquad x=(B/A)\zeta H,\qquad
             \zeta=(1+B/A+r_0)^{-1}>0 .
\]
Here use limiting parameters. We justify evaluation of the mixed
entries even at the endpoint when L diverges.

On each compact interval in the open past the full vector
propagator differs by $o(1)$ from the one with $g,v,w,m,q,f$
set to zero in the tangent equations, retaining the actual L
and $r_0$. This follows by variation of constants from the bounded
triangular propagator and the small integrals in 88. Its exterior
square has the same closeness. Starting at a fixed earlier time
with the limiting core determinants, the latter triangular
propagator sends the stationary lift just displayed (with current
parameters) to itself. All discrepancies in mixed or fast initial
entries decay uniformly exponentially. Taking the earlier time
arbitrarily far back proves the claimed stationary values on
the open past.

For extension to the endpoint, all entries formed from
$d_4,d_5,d_6,x$ have bounded derivatives. Include $d_3$ too if
the record uses it, since the additional terms then have vanishing
integral through zero. For each such core row $d_i$ the weighted
determinant $T\wedge d_i$ solves a scalar equation with damping
$L(1+r_0)$ and input $L(d_4-x)\wedge d_i$ plus terms bounded
in absolute value by $K(1+{\bf1}_{i=3}(g+v))$. These latter terms
have arbitrarily small integral on sufficiently short final
intervals for late members. Scalar integration therefore extends
the stationary values to zero as well. This also covers finite L.

The record derivative is consequently at most
\[
 f^2-2m-f(\zeta+o(1))-{\bf1}_{j=5}w(0)(1+o(1))<0 .
\]
The contradiction completes the proof.
