# Six minima replace the backward test for slow delivery

[Area.all_growth and Area.slow_delivery](lean/AreaAll.lean) prove
global asymptotic stability at the seven unit rates when
$0<J\le1/50$. At positive growth both protein totals and all
remaining rates can take arbitrary positive values. At zero growth
use the fixed class above threshold with the usual boundary
exclusion. The result allows both large and small amounts of each
protein and arbitrary competition between dissociation and delivery.
It does not establish that these rate comparisons hold in a cell.

The algebra below replaces the backward integration in
[149](149_envelope.md) at the equal centre. For $m\ge1/50$ use
[one_fiftieth](lean/FaceGrowth.lean). For $0<m\le1/50$ we prove
the peak bound on any nonempty compact core, then use the
[area and basin argument](275_tube.md).

## Normalization and growth of the supply

Write $j=Jc+mE$, $s=m+j'/j$, $L=ky$ and $Y=\max L$.
Use lower case $a,z,t,h$ below for the four sensor amounts **divided
by j**. Write $u=(y-1/k)/j$. In this notation
\[
 (\partial_t+s)(a,z,t,h)=(z-a+2h-La,a+t-2z+1,z-2t,La-2h).
\]
[AreaSupply](lean/AreaSupply.lean) applies the extremum calculation
of [148](148_supply.md) to $j'/j$ and gives $s\ge-1/50$.
Assume $Y>2$. The supply test of 147 implies
$1/(kE)<8.5(m+J)$. [AreaEnvelope](lean/AreaEnvelope.lean) uses
the cumulative maxima and shifted output test of 149 to give
\[
  h,t\le H,\quad u+0.625h\le8.85,\quad
  H\le\min(14.2,2Y-1.25).
\]
For the last improvement, at a maximum $h_0$ of h we have
$1.98h_0\le Y(2.25+0.08h_0)$ using the cumulative bound
$a+h\le2.25+1.08h_0$. For $2\le Y\le7.725$ this gives
$h_0\le2Y-1.25$, and above this interval use $14.2$.
At the maximum of $j'/j$ the two upper bounds needed are
$Jt$ and $J(h+m(y/j+h))$. Since $m/(kj)\le1/(kE)$ these imply
[the effective dilution estimate](lean/AreaNormalized.lean)
\[
 s\le d=\min(Y/25-1/50,3/10)+2m.
\]

## Six separate minima

Let $X,Z,T,z_0,t_0,D$ be the minima of
$a+h,a+h+z,a+h+z+t,z,t,Ya-h$, respectively.
Put $n=2+d$. At those minima the normalized equations give
\[
 nX\ge Z,\quad nZ\ge X+T+1,\quad (1+d)T\ge Z+1,
 \qquad nYz_0\ge D+Yt_0+Y,\quad nt_0\ge z_0 .
\]
At a minimum of $Ya-h$ the equation gives
$(Y+2+s)D\ge Y(z+h)$ since $L\le Y$.
Consequently $D\ge0$. Use the identity
$(Y+1)(z+h)=Y(a+z+h)+z-D$ at that minimum to obtain
\[
 (Y^2+4Y+2+d(Y+1))D\ge Y^2Z+Yz_0.
\]
At the actual output maximum, $Ya-h\le Jc/j\le1/(1+50m)$
where c denotes the original transfer complex amount.

The first five inequalities imply
\[
 Z\ge n^2/P,\quad Yz_0\ge f(D+Y),\qquad
 P=n^2(1+d)-(1+d)-n,\quad f=2/3-5d/9\le n/(n^2-1).
\]
Writing $r=1+50m$, substitution would force
\[
 Y^2n^2r+P((rY+1)f-Y^2-4Y-2-d(Y+1))\le0 .
\]
[AreaMargin](lean/AreaMargin.lean) proves strict positivity by
expanding on $2\le Y\le8$ and $Y\ge8$ in nonnegative factors.
[AreaChain](lean/AreaChain.lean) implements the six minima.
This contradiction completes the peak proof without any time mesh.

After verifying the Hurwitz blocks as in [275](275_tube.md), use
`lean/check_chemical.sh --slow` for the combined replay.
