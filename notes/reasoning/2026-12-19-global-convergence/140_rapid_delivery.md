# Fast catalytic delivery with competing dissociation

**Theorem.** Use [139](139_equal_growth.md) with
$A=B=C=D=F=N=O=1$, arbitrary $I,b,k,E,R>0$ and $m\ge0$.
At a positive equilibrium put $g=br_*$ and $L=ky_*$.
Each of the following implies global convergence:
\[
 \begin{array}{ll}
 J\ge1, & I\ge(g-1)(J-1),\\
 J\ge2, & g\ge1,\quad I\le g.
 \end{array}
\]
Use the boundary convention of [04](04_execution_trace.md).
On prescribed totals at positive growth some norm of the error
decays at least as fast as $\exp(-(m-2(L-1)_+)t)$.

In particular **all capture and dissociation rates work at
$J=2$**. For $J>2$ all I work at $g\le(J-1)/(J-2)$.
Every $J\ge2$ works at $I\le1$, with no restriction on g.
These are comparisons in units of the autophosphorylation rate.
They allow catalytic transfer with very little delay and a high
chance of phosphate delivery even when the regulator supply varies.
They do not establish the rates of the biological circuit.

## Output bound and generators

In addition to the generators of 139 use
\[
 Z=(e_z-e_c)e_c^\top,\qquad
 D_1=(e_h-e_a)e_a^\top-2\,\mathrm{Id}.
\]
Z transfers the deviation in the complex to free EnvZ, leaving r
unchanged. We have $M_{J,L}=M_{1,L}+(J-1)Z$.
For the exact equilibrium, suppressing stars,
\[
 z=(1+m)a+mh,\qquad z=(2+m)t,\quad
 t\ge(1+m/J)Jc,\quad Jc\ge(1+m)h,\quad La=(2+m)h .
\]
Consequently
\[
 L\le\frac{(2+m)(1+m)}{(2+m)(1+m)(1+m/J)-m}
      \le 1+\frac m{2+2m+m^2}.
\]
Thus $m-2(L-1)_+>0$ at positive growth. It suffices to
check nonexpansion of short Euler steps for $D_1$ and the
undiluted error generator with L capped at one: add
$(L-1)_+D_1$ and subtract the remaining scalar dilution.
At zero growth $L=1$ at a positive equilibrium.

## Three norm certificates

The [exact checker](computations/verify_rapid_delivery.py) uses
python-flint with assertions enabled. In each case it verifies
full dimension and checks nonnegative rational decompositions
of total weight at most one for every nonzero image up to sign
and repetition. Coordinates are $(a,z,t,h,c,r)$ as in 139.
Both endpoints of each candidate interval for the capped output
coefficient l are checked, so $0\le l\le1$ follows by convexity.

* For [slow capture](computations/slow_capture.json) and
  [moderate capture](computations/moderate_capture.json) use
  $0\le g\le1/2$ and $1/2\le g\le1$ respectively.
  Check the resets for $H,Q,U,Z$ and Euler steps of length
  $1/50$ for $D_1$ and $M_{1,l}+gP$ at both capture endpoints.
  The two balls have 227 and 226 opposite pairs and the checks
  cover 1565 and 1538 distinct nonzero images.
* For [rapid delivery](computations/rapid_delivery.json)
  check the resets for $H,Q,P,Z$ and Euler steps of length
  $1/100$ for $D_1,P+U$ and $M_{2,l}+P+iU$ at $i=0,1$.
  The 241 opposite pairs give 1765 distinct nonzero images.

All sums of the verified generators with nonnegative coefficients
give nonexpanding sufficiently short steps by convexity.

For $g\le1$ the first two balls cover the exact drift with
$J\ge1$ by adding $(J-1)Z$ along with the binding and dissociation
generators. For $g>1$ in the first test change the c coordinate
to $\tilde c=c/g$ and set $\tilde r=w-\tilde c$ with $w=c+r$.
This preserves p and y. Now
\[
 \tilde J=gJ,\qquad \tilde g=1,\qquad
 \tilde I=I-(g-1)(J-1)\ge0
\]
give exactly the transformed drift except for the Q term.
Indeed the coefficient of $-\tilde c$ from the fixed capture and
exits remains $g+I+J$, and $\tilde J\tilde c=Jc$.
The Q reset sets $\tilde c=w/g$, the mixture with weights
$1/g,1-1/g$ of the Q and U resets. This proves the first test.

For the second test take $i=\min(1,I)$. The remaining capture
and dissociation drift is
\[
                  (I-i)(P+U)+(g-1-I+i)P .
\]
Both coefficients are nonnegative. Add $(J-2)Z$ and the H
and Q terms. The positive-growth argument of 139 applies.
At zero growth the kernel check of 111 works for all $J>0$.
For a changed coordinate system pull the norm back to the original
variables before applying the kernel argument.

## Finding the rapid delivery ball

A useful box is visible in the face of the conserved row W.
Write
\[
 d=a-t,\quad x=z+2(a+h),\quad W=x-d/2+c+r,\quad u=W-r.
\]
On $W=1$ for $M_{J,1}+gP+IU$ the equations include
\[
 \begin{aligned}
 a'&=x-4a,&h'&=a-2h,&d'&=2h-2d,\\
 x'&=J(u-x)+(J/2-1)d,&
 u'&=(g-1)h+(g-I)d/2+Ix-(g+I)u .
 \end{aligned}
\]
This explains the lower faces $x,u\ge0$ for $J\ge2$ and
$g\ge\max(1,I)$. The initial box used for discovery was
\[
 0\le a\le2/5,\quad 0\le h,d\le1/5,\quad
 0\le x\le1+d/2,\quad 0\le u\le1 .
\]
For instance at $x=1+d/2$ the derivative of $x-d/2$ is
$J(u-1)-h\le0$. At $u=1$ the upper bound on x gives
$u'\le(g-1)h+gd/2-g<0$. The box supplies starting directions.
The certificate also includes directions away from that face
to handle H, other output coefficients and dilution.

## Lean coverage

[DeliveryGlobal](lean/DeliveryGlobal.lean) proves both sufficient tests,
the decay bound and the additional range $1\le J\le 2$ of 141.
The tests also give a sufficient inequality independent of equilibrium
capture. If $J>2$ and $(J-2)(I-1)\le 1$, then $g\ge I$ is covered by
the second test and $g<I$ implies $(g-1)(J-1)\le I$ by the same
inequality. For example, at $J=3$ all $0<I\le2$ work independently
of binding rates, growth and protein abundances in the positive regime.
This only uses the fixed sets of directions. It does not require the
moving directions of 141.

Run `bash lean/check_chemical.sh --affine` from this directory. The
[generator](computations/emit_delivery.py) reconstructs signed weights
for all five fixed sets, including the two middle intervals of 141.
Lean checks the integer identities and the [step operators](lean/DeliveryField.lean),
the [change of coordinates](lean/DeliveryPull.lean), the
[middle and rapid regimes](lean/DeliveryHigh.lean), and the
[output bound and decay loss](lean/DeliveryBound.lean).
