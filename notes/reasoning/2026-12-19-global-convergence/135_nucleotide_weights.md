# Slow and rapid capture from nucleotide-dependent costs

Use the first-order hypotheses of [133](133_regulator_capture.md)
with arbitrary $I>0$. Set
\[
 d=C/(D+F-K+C),\qquad f=CF/(D+F-J),\qquad g=br_*.
\]
Assume $Fd\le J$. A sufficient test for global convergence is
that some $1-J/O\le q\le2$, with $\delta=qF/(D+F-J)$, satisfies
\[
 I+(q-1)(g/q-J)\ge f,\qquad
 (q-\delta)I+(q-1-\delta)(g-qJ)\ge0.                         \tag{1}
\]
Use the closed convention of [04](04_execution_trace.md) and
the prescribed-total exponential estimate of [129](129_nine_rays.md).
At or below the closed threshold apply 04 directly.

In particular $I\ge f$ works for all g by taking $q$ equal to
$g/J$ clipped to $[1,2]$. The gain in the first inequality is
$g+J-g/q-Jq$, maximized at $\sqrt{g/J}$ before clipping.
With $N=O=C=F=1,A=2,B=10,D=5,J=1/2$, we have $f=2/11$.
Even with I arbitrarily small the choice $q=1/2$ works for
$g\le3/44$, hence for $bR\le3/44$ at every growth rate.
At the other extreme use $q=1+\sqrt{f/J}$ for
$g\ge(\sqrt J+\sqrt f)^2$. The slow capture case lets binding
be infrequent even when nearly every closed transfer complex
delivers phosphate. The gap between the sufficient ranges does
not imply a failure of convergence.

## A change of costs

Use the exact error generator of 133. The only unbounded binding
steps to check are the replacements for Q and H. Use the families
of [130](130_transfer_success.md), replacing its d by the d above.
Write $\Pi$ for the three-coordinate generator of 130. Define
\[
 \tau=\frac{CF}{AC+(D+F)(A+B)},\quad s=\frac{A+B+C}{C}\tau,
 \quad Z(x)=\tau x_z+s x_t,\quad \lambda=A\tau,\quad
 \rho=1+\lambda/O .
\]
For every simplex point u direct substitution gives
\[
                Z(\Pi u+Fu_t e_z)=\lambda-Fu_t.             \tag{2}
\]
Indeed the row coefficients on $e_a,e_z,e_t$ are
$A\tau,Cs-(B+C)\tau,(D+F)(\tau-s)$ respectively.
Here $\lambda\le CF/(D+F)\le Fd\le J$ and
$0<\tau<s\le (1+C/B)F/(D+F)<1$.

* On the five base rays keep cost W. Use
  $\gamma=qJ/(B-4K/3)$ and $\sigma=C\gamma/(D+F-K)$,
  with lifts $-qX+\delta t\le c\le w$, $X=a+z+t+h$.
* Give the pure c vector cost $\rho$.
* In coordinates $(x,h,w)$ give $(u,-1,1)$ cost $1-Z(u)$,
  $(-v,0,1)$ cost $\rho$ and $(u-v,-1,1)$ cost $\rho+Z(u)$.
  Here $u$ is in the simplex cut by $u_t\le d$ and v is in
  the full simplex. All three families use $0\le c\le1$.

As usual take the signed hull after dividing by costs. Affinity
again permits using just the corners. For paired positive and
negative parts of masses $U\le V$ as in 130, the cost is now
$\rho V+Z(\text{positive part})$. Since $Z(e_a)=0$,
the H images of $e_w$ and the negative simplex fit exactly.
The tilted ray check is as in 133, with all three lower lifts
in the signed sum again giving the required endpoint. Q preserves
the ball directly.

## Base and pure c checks

The base cone checks of 133 still apply since $q\le2$,
$0<\delta<q$, $B\gamma\le K$, $\sigma\le\gamma/3$ and
$2(\gamma+\theta\sigma)\le\beta$. In the tilted ray check use
\[
 (B+C+qJ-K)\gamma-(D-(q-\delta)J)\sigma-qJ\ge0.
\]
The upper lift is unchanged. At the lower lift the slack derivative is
\[
 [qI+(q-1)(g-qJ)]X-\delta Cz+\delta(qJ-I-g)t .
\]
The bracket is at least $\delta C$ by (1). The t ray uses
the second inequality in (1). At the tilted ray the lower bound
is $\delta[C(1-\sigma)-qJ\sigma]\ge0$ since
$qJ\le K/2$, $\gamma\le3/11$ and $D+F-K\ge3K/2$.
This proves base invariance at nonincreasing W cost.
For pure c the coefficient decays at $I+J+g$, paying for
$J(e_z-e_w)$ at cost $J\rho$.

## The three simplex checks

Use the same five-coordinate Euler decompositions as in 130,
writing $\epsilon$ for step size. They are feasible since
$d\le1/4$, $B(1-d)\ge K$ and
$D+F-K\ge(1-d)\max(C/d,L_0)$.
For the first family $X=0$ so the extra c derivative is $-gc$.
For the other two $X=-1$ so it is $g(1-c)$. At c zero the
latter increase fits the remaining simplex mass, and at c one
it vanishes.

For $(u,-1,1)$ the remaining positive part is
$u+\epsilon(\Pi u-l e_a+Fu_t e_z)$ with $l=K+Lu_a$.
Its Z increment is $\epsilon(\lambda-Fu_t)$ by (2).
At c zero the signed contributions cost $Fu_t+N+Lu_a$
per unit step, so the total cost derivative is
$-O+2Fu_t-\lambda\le0$ by $Fd\le J\le O/2$.
At c one the z contribution $J-Fu_t$ is nonnegative.
The w contribution is $N+Lu_a-J$, and the pure c shortage
is at most O. Hence the cost derivative is at most
\[
             -O-J+J-Fu_t+\rho O-\lambda+Fu_t=0 .
\]

For $(-v,0,1)$ the added positive part is proportional to
$e_a$ with zero Z cost. Thus the same estimate as 130 works
since $\rho\ge1$.

For $(u-v,-1,1)$ write $Q_0=O+Fu_t-Fv_t\ge0$.
The remaining negative mass is $1-\epsilon(O+Jc)$ and
the positive Z increment is again $\epsilon(\lambda-Fu_t)$.
At c zero the added signed z term costs $Q_0$ per unit step,
giving total derivative $-Fv_t$. At c one it also supplies
up to $qQ_0$ of the required lift. Paying for the remainder
by pure c gives a total derivative at most
\[
          -\rho J-Fv_t+\rho(O-qQ_0)_+ .
\]
This is nonpositive: for $x=Fv_t\in[0,O]$ the convex function
$\rho(O-q(O-x))_+-x$ is at most $\rho J$ at both endpoints,
by $q\ge1-J/O$ and $(\rho-1)O=\lambda\le J$.
This finishes the norm check. Apply the same face and kernel
argument as in 133.

## Lean verification

Run `bash lean/check_chemical.sh` from this directory after building the
library. [NucleotideGlobal](lean/NucleotideGlobal.lean) proves the
global stability criterion, the exponential gauge bound on prescribed
totals and the all-capture result. The gauge uses the
[weighted ball](lean/NucleotideBody.lean). Its
[base](lean/NucleotideCone.lean), [top](lean/NucleotideStep.lean) and
[paired](lean/NucleotidePair.lean) estimates hold throughout the lift
interval. The [potential inequalities](lean/NucleotidePotential.lean)
bound the cost of each remaining complex directly.

[NucleotideExamples](lean/NucleotideExamples.lean) gives a test on
totals alone. In the example, with arbitrary positive b, I and k, any
one of the following suffices in the positive equilibrium regime.

* $I\ge 2/11$.
* $bR\le 3/44+I$.
* $b(R-E-Y)+8I/3\ge 212/165$, where Y is the undiluted set point.

[NucleotideSharp](lean/NucleotideSharp.lean) proves the upper bound
$(\sqrt g-\sqrt J)^2$ on the gain for any positive q. It also checks
the radical cutoff in the rapid-capture example above. The bound
limits this particular sufficient test. It cannot rule out global
stability by a different argument.
