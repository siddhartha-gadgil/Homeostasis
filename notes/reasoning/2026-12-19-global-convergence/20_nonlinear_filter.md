# Large dephosphorylation complex alone suffices

The four-step chain inequality for the specific test function below
is checked in Lean by [envZChain](lean/Filters.lean#L136).

Use the positive closed equilibrium scaling of the
[four-stage theorem](15_four_stage.md). Fix compact positive ranges for
$a,z,t,p,c,y,d,i,n$ and a positive lower bound for r. Then above a
sufficiently large value of h, convergence to the positive equilibrium
holds in the class except at the stationary boundary point, **uniformly
in $q>0$ and with no upper bound on r**. The main device is an inequality
for a chain of nonlinear filters which allows the phosphotransfer
binding flux to replace a linear approximation to it.

Assume failures along $h\to\infty$. By
[slow exchange](18_exchange.md) and [two large pools](19_two_large_pools.md)
we need only treat $q\ge q_0>0$ with r in a compact positive range.
We use the same normalized averages. Write $U=PR$, $X=rR+c C_1$.
The proof of the uniform active-pool bound in the two-large-pools
argument still applies, since when $pP\ge M-o(M)$ the shifted
weight gives $rR\ge r+M-o(M)$ there. Thus the eight ratios are uniformly
bounded by that argument and the totals. Also $\widetilde H=O(1/h)$
pointwise and in norm and $\|\widetilde Y\|,\|\widetilde R\|$ are bounded
by the Y estimate and totals. Hence $\|\widetilde U\|=O(1)$.
The equation
\[
 rR'=H+iC_1-(1+i)U
\]
gives a positive uniform lower bound on R. At the minimum of X,
$X'=H-C_1=0$, so $X\ge c+\rho$ uniformly for some $\rho>0$.

## The nonlinear stage

For every fixed nondecreasing Lipschitz g with $g(1)=0$ we claim
\[
                         [(T-U)g(U)]\ge-o(1).
\]
The term $i[(U-C_1)g(U)]$ is nonnegative by monotonicity and
$c C_1'=(1+i)(U-C_1)$. It remains to treat
$p[P'g(U)]$ by the P equation. Set
\[
 G(v)=\int_1^v g(s)\,ds,\qquad \Psi(v)=v g(v)-G(v).
\]
Then $\Psi(1)=0$ and $\Psi$ is nondecreasing on nonnegative arguments.
Integration by parts with $P=U/R$ gives
\[
 [P'g(U)]=-[R'\Psi(U)/R^2].
\]
Put $B=(1+i)U-i C_1$, so $rR'=H-B$.
For $U_0=(1+iC_1)/(1+i)$, the product
$(B-1)(\Psi(U)-\Psi(U_0))$ is nonnegative. Replacing one by H
costs only $o(1)$ by the norm bound on $\widetilde H$.
It follows that
\[
 -[R'\Psi(U)/R^2]\ge -[R'\Psi(U_0)/R^2]-o(1)
                    =-[J'(C_1)C_1'/R]-o(1),
 \qquad J(v)=\Psi((1+iv)/(1+i)).
\]
For the last sign use the primitive
$F(X,u)=\int_1^u r J'(v)/(X-cv)\,dv$.
All denominators are bounded below since $X-c C_1=rR$
and $X-c\ge\rho$. Thus
\[
 [J'(C_1)C_1'/R]=
 \left[(H-C_1)\int_1^{C_1}\frac{rJ'(v)}{(X-cv)^2}\,dv\right]\le o(1).
\]
Here $1-C_1$ gives a nonpositive term and the remaining factor paired
with $H-1$ has bounded norm. This proves the claim. One may first
smooth g by monotone convolution and subtract its value at one,
then pass to the limit for each set. The errors are uniform in the
Lipschitz bound.

Consequently the chain $Z,T,U,C_1$ satisfies for each successive
input X and output Y the inequality $[(X-Y)g(Y)]\ge-o(1)$.
For the two other steps it is just the integral of a derivative.
In particular
\[
 \|\widetilde Z\|^2-\|\widetilde C_1\|^2
    \ge \tfrac13\|Z-C_1\|^2-o(1),\qquad
 [\widetilde Z_-^2-\widetilde C_{1-}^2]\ge-o(1)
\]
where the negative part applies to the deviation in both terms.
Use $g(v)=v-1$ and telescope squared norms for the first.
For the second use the supporting line inequality for the convex
function $(v-1)_-^2$ and its nondecreasing derivative.

## A chain estimate for the current

Adjoin the input $W=C_1+D$ to the previous chain. It need not be
positive. For a nondecreasing Lipschitz g on the real line vanishing
at one we have
\[
 [(W-Z)g(Z)]=d[(Z-T)g(Z)]\ge0.
\]
Indeed $W-Z=zZ'+d(Z-T)$, and the derivative integrates to zero.
Also $[(Z-T)g(T)]=0$ by the T equation, so the last product can
be written with $g(Z)-g(T)$ in place of $g(Z)$ and has the stated
sign. In the growth extension the Z equation holds up to an error
of vanishing norm, which costs $o(1)$ since $g(Z)$ has bounded norm.

For any real list $x_0,\ldots,x_k$ and nondecreasing function g of
Lipschitz constant L,
\[
 \sum_{j=1}^k (x_{j-1}-x_j)g(x_j)
 \le (x_0-x_k)g(x_k)+\frac{L(k-1)}{2k}(x_0-x_k)^2 .
\]
Indeed removing a local extremum b between a and c increases the sum
by $(a-b)(g(c)-g(b))\ge0$. Repeat until the list is monotone.
Then the difference from the endpoint term is bounded by L times
the sum of pairwise products of absolute successive differences,
giving the claim by Cauchy–Schwarz. Removing repeated values is harmless.

Apply this pointwise to $W,Z,T,U,C_1$ with
$g(x)=\min(4x/3,\sqrt x)-1$ on $x\ge0$, extended linearly to the left
with slope $4/3$. The four averaged terms are nonnegative up to
vanishing errors. Since $W-C_1=D$, we obtain
\[
                   \|D\|^2+2[Dg(C_1)]\ge-o(1).
\]

## Conclusion

Use the reciprocal inequality of [the preceding proof](19_two_large_pools.md)
directly on $C_1$, with no filter replacement. It gives
\[
 [\widetilde Z^2-Z\varphi(C_1)]+d[\widetilde Z(Z-T)]
 +q^{-1}(\|D\|^2+2[Dg(C_1)])\le o(1).
\]
Here $[Z-C_1]=0$ by the T and $pP+c C_1$ equations.
The chain bounds are exactly those needed for the scalar inequality
and its equality cases in the preceding proof. Therefore
$\|\widetilde Z\|,\|\widetilde C_1\|\to0$. Telescoping the three
squared-norm differences also gives vanishing deviations for T and U,
and the Z equation paired with $\widetilde A_1/q$ gives the same
for $A_1$ as before. Finally the P equation gives $\|P'\|\to0$.
From $rR'=H+iC_1-(1+i)U$ and $U=PR$, vanishing deviations of U
alone do not determine P. To recover it, use the exact Y equation
\[
 y\widetilde Y'=\widetilde C_1+n\widetilde H-
                    (1+n)(\widetilde Y+Y\widetilde A_1).
\]
Pairing with $\widetilde Y$ gives $\|\widetilde Y\|\to0$.
By the regulator total and enzyme total,
$r\widetilde R=p\widetilde P+o(1)$ in norm. Then
$\widetilde U=R\widetilde P+\widetilde R=(R+p/r)\widetilde P+o(1)$
and the positive lower bound forces $\|\widetilde P\|\to0$,
contradicting normalization.
