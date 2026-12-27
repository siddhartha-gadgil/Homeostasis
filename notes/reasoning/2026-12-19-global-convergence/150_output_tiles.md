# Global attraction at a prescribed loss of output

**Theorem.** At the seven equal rates of [144](144_quarter.md),
with positive growth and $L=ky_*$, global convergence holds if
$L\le7/8$ or $m\ge1/54$. For $\max(J,g)\le1/16$ the output
condition may be relaxed to $L\le9/10$, where $g=br_*$.

The first test uses the equilibrium output itself, available from the
scalar reduction. A deficit of at least one eighth relative to the
closed robust set point guarantees that the predicted output will be
reached regardless of the starting distribution. Scarcity of OmpR
alone can also cause a deficit. The test does not identify its cause.

**Proof.** By 144 and [149](149_envelope.md) we need only consider
$1/50<J<1/4$, $g<1/4$. As in [143](143_output_rows.md) exchange
$J,g$ when $g>J$ by scaling the transfer complex with factor $J/g$
at fixed $c+r$. The extra return coefficient is nonnegative.
Write $j=\max(J,g)$ and $q=\min(J,g)$.

Use the following symmetric convex hulls of **columns** as in
the first test in 144. Bounds in the table are in units of $1/800$.

|file suffix|j|L|pairs|distinct nonzero images|
|---|---|---|---:|---:|
|tile1|16–50|0–200|258|2579|
|tile2|50–200|0–200|336|3338|
|tile3|50–200|200–600|386|3953|
|tile4|16–50|200–600|702|7402|
|tile5|16–50|600–720|682|7074|
|tile6|50–100|600–700|546|5580|
|tile7|100–200|600–700|683|7117|

The [checker](computations/verify_output_rows.py) verifies full rank
and containment under the three resets and
$\mathrm{Id}+(M_{j,L}+qP)/100$ at both endpoints of each interval
with $q=0,j$. These are the vertices of the prism with $0\le q\le j$.
The matrix is affine so containment holds throughout. Thus on the
prescribed totals the error decays at least as fast as $\exp(-mt)$
in the corresponding norm. The usual limiting totals argument of 144
gives convergence for arbitrary initial totals.

For the growth test use equilibrium concentrations without stars.
The balance equations give
\[
 \frac{1+m+mL/(2+m)}{2+m}a=t
 =Jc+m(p+c),\quad gp=(I+J+m)c,\quad
 Jc\ge(1+m)h=\frac{(1+m)La}{2+m}.
\]
Consequently
\[
 \frac1L\ge (1+m/J)(1+m/g)-\frac{m}{(1+m)(2+m)}
 \ge (1+4m)^2-m/2.
\]
For $m\ge1/54$ this exceeds $8/7$. Finally
[146](146_output_product.md) now excludes $J\le3/100$ from
any remaining failure.

## Formal coverage of the output test

[FaceWindow](lean/FaceWindow.lean) verifies the following at the equal
centre for positive rates, including zero growth above threshold.
When $0<J\le1$ and either $L\le7/8$ or $J\le3/100$, the test
$$
  \max(0,1-50J)(1/50-g)\le I
$$
suffices for global asymptotic stability and the prescribed-total
decay estimate. In particular $J\le3/100$ and $J+I\ge1/50$ work
independently of protein abundance and both association rates. The
proof uses all seven column lists and the product test of 146.
The small-delivery peak proof in 149 is a separate argument.

[FaceDose](lean/FaceDose.lean) gives the sensor dose interpretation.
Given a cover from $1/n$ to one, the usual minimum regulator
requirement and the two sensor abundances above it apply to
globally attracting positive equilibria if $J+I\ge1/n$ or
$J\le3/100$ and the target is at least three quarters of the closed set
point. Use [Face.quarter](lean/FaceQuarter.lean) for $n=4$.
These are two different EnvZ totals in different systems, with
a unique attracting equilibrium at each total. The target is free
OmpR-P and growth is positive in this statement.

Run `bash check_chemical.sh --tiles` from the Lean directory.

## Counting dilution in the exit rate

[Face.one_fiftieth](lean/FaceGrowth.lean) (namespace
`GlobalEnvZ.Priced.Face`) proves global asymptotic stability at the
equal centre for $m\ge1/50$, arbitrary positive association and
transfer rates and arbitrary positive totals. More precisely
`growth_global` needs $m\ge1/54$ and $m+I+J\ge1/50$.
For $J\le3/100$, [slow_growth_exit](lean/FaceShift.lean) uses
only the second condition and positive growth.

The additional observation is that the first, fourth and fifth
column hulls contain the pure complex axis at unit magnitude and
all columns have complex coordinate of magnitude at most one.
[FaceAxis](lean/FaceAxis.lean) checks these facts and proves
nonexpansion of projection onto this axis. The generator of the
projection step is minus the projection clearing the complex.
This lets scalar loss contribute to the effective return coefficient
after scaling the complex coordinate by $50J$.

Indeed, the only case needing the new estimate has $J,g<1/50$
and $L<3/4$. Scale to $J'=1/50$, $g'=50Jg$ and use an allowance
$u=\max(0,(1-50J)(1/50-g)-I)$. The scaled return coefficient
plus $u$ is nonnegative and $u<m$ since $g>0$ and $m+I+J\ge1/50$.
The other coordinates absorb the same loss by the projection step.
The remaining rate $m-u$ is strictly positive. Thus dilution, which
removes both proteins in the complex, enters the stability test
alongside the two chemical exits. This mathematical bound makes
no claim about measured growth rates.
