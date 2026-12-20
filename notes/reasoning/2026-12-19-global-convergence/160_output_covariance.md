# A nonlinear output correlation at low nucleotide binding rates

**Theorem.** In the large-free-sensor theorem of
[38](38_free_sensor.md) the condition involving the regulator
total may be replaced by
\[
          \frac{a_*}{h_*}\ \ge\
               \frac{A}{A+m}+\frac{A}{N+O+m}.                  \tag{1}
\]
Keep its flux units $Jc_*=1$, compact positive ranges of
$a_*,t_*,p_*,r_*,c_*,y_*,h_*,q,d,i,n$ and closed boundary convention.
Thus all sufficiently large $z_*$ give convergence throughout the
admissible growth range subject to (1). For instance $a_*=2$,
$r_*=40$ and all other listed parameters one give $A=1/2$,
$N+O+m=2-m$ and $0\le m<1/2$. Condition (1) holds throughout.
At zero growth neither test of 38 or [39](39_comparison.md)
applies, since $R=43>32$ and $AN=1/2<O(N+ky_*)=2$.

The ratio in (1) compares ADP-bound EnvZ available to bind OmpR-P
with that already holding OmpR-P. At zero growth the test is
$a_*/h_*\ge 1+A/(N+O)$. It allows the regulator reserve to be
large. The threshold on free sensor still depends on the chosen
compact ranges. As in 38, the two nucleotide binding constants
decrease with increasing $z_*$.

## Proof

It suffices to treat the limiting system (1) of 38, with constant
supply to the ADP branch and constant phosphorylation flux. We use
the exact association law in an invariant average, in view of the
limitation on four averaged sectors in [101](101_mean_sectors.md).
Use $x=a+h$, $X=x-x_*$, $H=h-h_*$, $Y=y-y_*$ and $L=N+O+m$.
Then
\[
 X'=-A(a-a_*)-mX,\qquad h'=kay-Lh.
\]
Work on a compact invariant set with positive concentrations.
Define
\[
 v=X'/A,\qquad a_0=a_*-(m/A)X,\qquad
 h_0=h_*+(1+m/A)X,\quad H_0=h_0-h_*,\quad b_0=a_*+X .
\]
Thus $a=a_0-v,\ h=h_0+v,\ H=H_0+v$.
At minimum and maximum X, $v=0$, so both affine functions
$a_0,h_0$ are strictly positive throughout. In particular
$x\ge a_0$ and $b_0\ge a_*-Ah_* /(A+m)\ge Ah_* /L$.
Use brackets for invariant averages. Terms $v f(X)$ with continuous
f average to zero by taking a primitive.

The h equation gives
\[
             k[HY]=[Hh'/a]+L[H(h/a-h_*/a_*)].
\]
Since $h'=X'-a'$, integration by parts gives
\[
 [Hh'/a]= A[v(H/a+\log a)]
        = A\left[\frac{b_0 v^2}{a a_0}+v\log(a/a_0)\right].
\]
Indeed $[H'\log a]=[X'\log a]$ and $H/a=b_0/a-1$.
For the static term use $h/a=x/a-1$ and expand $1/a$ to
first order about $a_0$ with exact remainder $v^2/(a a_0^2)$.
The identity $H(h/a)=b_0 x/a-b_0-x+a$ gives
\[
 [H(h/a-h_*/a_*)]
   =\left[H_0(h_0/a_0-h_*/a_*)+\frac{x b_0 v^2}{a a_0^2}\right].
\]
The logarithm satisfies $v\log(a/a_0)\ge-v^2/\min(a,a_0)$.
The combined remainder is therefore bounded below in average by
\[
 \left[\frac{v^2}{a a_0}
 \left(A\min(H,H_0)+\frac{L x b_0}{a_0}\right)\right]\ge0 ,
\]
since both H and $H_0$ are at least $-h_*$.
The retained term $H_0(h_0/a_0-h_*/a_*)$ is nonnegative,
as $h_0$ increases and $a_0$ is nonincreasing with X.
This proves $[HY]\ge0$. With $w=r+c=R-y-h$ it yields
\[
                      [H(w-w_*)]\le-[H^2].
\]
The unrestricted transfer inequality (3) of 38 now gives rigidity
by pairing the w equation with $w-w_*$. When O vanishes in the
limit, positive m forces $w=w_*$ first. The same inequality for H
then forces $H=0$. The rest of 38, including the exclusion of
unbounded free phosphorylated sensor and the limiting Hurwitz
argument, does not use its regulator inequality.
