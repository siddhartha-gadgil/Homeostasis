# A quantitative regulator abundance test at every growth rate

**Theorem.** Choose a time unit in which the nine first-order
rates $A,B,C,D,F,I,J,N,O$ of [04](04_execution_trace.md) lie
independently in $[1,5/4]$. Assume
\[
                         kE\le1,\qquad kR\ge26 .
\]
Then there is global convergence for every $b>0$ and $m\ge0$
with the closed boundary convention of 04. Here E and R are
the sensor and regulator totals and k is the association rate
of ADP-bound EnvZ with free OmpR-P.

At the approximately 35-fold abundance ratio measured for MC4100
in L-broth by [Cai and Inouye](https://pubmed.ncbi.nlm.nih.gov/11973328/),
this tests the entire interval $26/35\le kE\le1$ if the ratio
is taken as 35. It permits arbitrarily slow capture of OmpR by
EnvZ-P. The protein counts alone determine neither the first-order
rate ratios nor the product of k with a concentration in these
time units. This is a sufficient bound without any claim to a
biological transition at 26. Compare the qualitative threshold
of [127](127_finite_abundance.md) and the smaller rate box of
[60](60_box.md) which treats unrestricted abundances.

## Bounds on the two varying coefficients

By [65](65_catalytic.md) take $m<(J+O)/4\le5/8$. Use the
fixed-total compact interior invariant sets of 04. Write
$\alpha=CF/(B(D+F))\le25/36$, $\beta=O/(N+O)\le5/9$,
$S=A\alpha/(k\beta)$, $\tau=D/(D+F)$. Then
$kS\le(5/4)(25/36)(9/4)=125/64$ so the closed system is
above threshold. By [06](06_logarithm.md)
\[
 y\le S+(1+\alpha)a+z+\tau t+(\alpha+\beta)h .
\]
Hence $ky\le125/64+1+25/36<15/4$ and
$k(R-r)=k(y+h+c)\le125/64+1+25/36+5/9<13/3$,
so $5/6\le r/R\le1$. This applies also at equilibrium.

Put $n=ka_*,\ v=bp_*,\ g=bR$. Then
\[
                       0<n\le1/2,\qquad 0<v\le n/6 .
\]
Indeed $Bz_*=(A+m)a_*+mh_*$ and $t_*=Cz_* /(D+F+m)$
give $E/a_*\ge1+(4/5)(1+8/25)>2$. Also
\[
 (J+m)c_*\le Ft_*\le\alpha((A+m)a_*+mh_*),\qquad
 (O+m)h_*\le Jc_* .
\]
Consequently, by the transfer complex balance,
\[
 \frac vn\le
 \frac{(1+I/(J+m))\,\alpha(A+m)}
      {kr_*(1-\alpha m/(O+m))}
 \le\frac{(1+(5/4)/(1+5/8))(25/36)(15/8)}
 {(26-13/3)(1-(25/36)(5/13))}<1/6 .
\]
Here $(1+(5/4)/(1+m))(5/4+m)$ increases on the interval.

## A linear system with two variable coefficients

For the certificate multiply **all** rates including m,b,k by
eight, so the nine first-order rates now lie in $[8,10]$,
$n\le4$, $n\ge6v$, and $ky\le30$. Lowercase species in
the next display denote deviations. Put $p=-a-z-t-c-h$,
$Y=-r-c-h$, $s=m+\partial_t$. With $\lambda$ the actual
$ky$ and $\rho$ the actual $r/R$, the exact system is
\[
\begin{aligned}
 f&=v r+g\rho p,& j&=\lambda a+nY,\\
 sa&=-Aa+Bz+(N+O)h-j,& sz&=Aa-(B+C)z+Dt+Jc,\\
 st&=Cz-(D+F)t,& sc&=f-(I+J)c,\\
 sh&=j-(N+O)h,& sr&=Oh+Ic-f .
\end{aligned}
\]
Denote the six by six matrix on the right by $M(\lambda,\rho)$,
with coordinates in order $a,z,t,c,h,r$. Let U have columns
$e_5-e_1,g(e_4-e_6)$ and let L extract $(a,p)$. At the center
$(15,11/12)$ write $M_0=M(15,11/12)$ and set
\[
 D_0=\operatorname{diag}(15,1/12),\qquad
 G(s)=L(s\,\mathrm{Id}-M_0)^{-1}U D_0 .
\]
Thus the input to G is the pair $(a,p)$ multiplied componentwise
by real numbers of magnitude at most one, varying with time.
Use the weighted Euclidean norm with squared length
$|a|^2+|p|^2/16$. We show $M_0$ is Hurwitz and
G has induced norm strictly below one throughout $\Re s\ge0$.

## Determinant certificate

Write $d_{\lambda,\rho}=\det(s\,\mathrm{Id}-M(\lambda,\rho))$,
$d$ for its center value, $H=L\,\operatorname{adj}(s\,\mathrm{Id}-M_0)U$,
and $\widehat G$ for G conjugated by $\operatorname{diag}(1,1/4)$.
At $s=i\omega$ put $(u,w)=\Re(u\overline w)$. Then
\[
\begin{aligned}
 P={}&\tfrac12(d_{0,1},d_{30,5/6})
       +\tfrac12(d_{0,5/6},d_{30,1})
       -\tfrac{225}{16}|H_{21}|^2-\tfrac19|H_{12}|^2\\
    ={}&|d|^2\det(\mathrm{Id}-\widehat G^*\widehat G)
              \qquad(d\ne0).
\end{aligned}
\]
Indeed the four corner determinants are d times
$\det(\mathrm{Id}-G\,\operatorname{diag}(\pm1,\pm1))$
by the matrix determinant lemma. Pairing opposite corners
retains the constant and squared determinant terms and
subtracts the two squared diagonal entries. The last two
subtractions account for the off-diagonal entries in the
weighted coordinates.

The [integer certificate](computations/verify_abundance_box.py)
verifies $P>0$ for every $\omega$, $g,v\ge0$, $0<n\le4$,
$n\ge6v$. It builds d and the adjugate by the characteristic
polynomial recursion, checking that the two off-diagonal
numerators are independent of the center parameters.
It forms $576P$ in $x=\omega^2,g,v,n$ with integral coefficients
on the grid $\{8,9,10\}^9$. Each factor in the products has
degree at most one per first-order rate, checked symbolically.
Hence in each rate the three values $a,b,c$ give twice the
quadratic Bernstein coefficients $2a,4b-a-c,2c$.
Apply this along all nine axes.

At $x^0$ substitute $n\gets n+6v$ before the sign check.
All resulting coefficients are nonnegative and the coefficients
of $n^2$ and $v^2$ without g are strictly positive throughout
the box. For positive powers of x, the only coefficients
needing further work belong to $xg^j n$ for $j=0,1,2$.
Group with their constant and quadratic terms in n. For each
such $u+bn+wn^2$ the checker verifies the three nonnegative
Bernstein coefficients $u,u+2b,u+4b+16w$ on $[0,4]$.
All arrays use arbitrary precision integers for these operations.

## From the sign to convergence

For fixed admissible parameters start at high positive frequency
where d is nonzero and G is small. As frequency decreases,
positivity of P prevents a singular value of $\widehat G$
from reaching one. Nor can d vanish at a first endpoint since
$0<P\le |d|^2$ up to that endpoint. Thus d has no imaginary
root, and the gain is strictly below one on the axis. The same
holds at $g=v=0$. There $M(0,1)$ is Hurwitz. Indeed c decays
independently, the block on $Y+h,h$ has trace $-(n+N+O)$
and determinant $nO$, and the remaining a,z,t block is a
transient compartment system with exit F. Varying $\lambda$
from zero to 15 at $g=v=0$ cannot introduce an imaginary mode
by the gain bound and determinant lemma. Next continuously
increase g and v from zero to their given values with n fixed.
The center remains Hurwitz by the imaginary-axis exclusion.
The maximum modulus principle on scalar matrix elements between
unit vectors now gives the strict gain bound on the closed
right half-plane, using decay at infinity.

For any complete orbit in the compact invariant set, the stable
center driven by the bounded input has the convolution solution
from the infinite past. On $[-T,T]$ truncate the input to that
interval. By Plancherel the output norm in weighted $L^2$ is at
most a fixed factor below one times the input norm, using the
line $m+i\omega$. The omitted past costs a bounded amount
independent of T by exponential decay. Since the input norm is
at most the actual output norm on the interval, both are bounded
in $L^2$ on the whole line. Applying the same strict inequality
on the line without truncation forces both to vanish. Stability
then kills all six deviations. This proves global convergence.
