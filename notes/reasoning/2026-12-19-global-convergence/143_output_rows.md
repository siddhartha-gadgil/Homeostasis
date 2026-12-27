# A moving dual face for all growth rates

**Theorem.** In the units and notation of [139](139_equal_growth.md)
set $A=B=C=D=F=N=O=1$. At a positive equilibrium write $g=br_*$.
Allow arbitrary growth. In addition to $J\ge1$ or $g\ge1$ the
following conditions each suffice for global convergence:
\[
      J,g\ge1/4,\qquad\text{or}\qquad
      J,g\le1,\quad I\ge(1-J)(1-g).
\]
In the new cases with $J,g\le1$ the error norm on prescribed totals
decays at least as fast as $\exp(-mt)$ at positive growth. Use the
closed convention of [04](04_execution_trace.md).

For example $J\ge1/4$ and $b(R-E-1/k)\ge1/4$ work at every
growth rate by 139 for $J\le1$ and [141](141_moving_capture.md)
otherwise. Thus the complex can form and deliver phosphate at
rates appreciably below the autophosphorylation rate, with no
required loss by dissociation. The second test quantifies how a
competing return to free reactants can suffice even with very slow
capture and delivery. Neither test estimates in vivo kinetics.

## Scaling and ordering

Write $w=c+r$, $X=a+z+t+h$, $v=b\hat p$, $L=ky_*$ as in 139.
For $J,g\le1$ we have $0<L\le1$. In the exact deviation generator
without scalar dilution the transfer equations are
\[
 c'=-(I+J+g)c-gX+v(w-c),\qquad w'=h-Jc .
\]
Replace c by $\lambda c$ preserving w, $0<\lambda\le1$. The
transformed generator has
\[
 J'=J/\lambda,\quad g'=\lambda g,\quad v'=\lambda v,\quad
 I'=I+J+g-J'-g'+(1-\lambda)v.
\]
At $\lambda=J$ the second test guarantees nonnegative $I'$ and
the weak ball of 139 applies. At $g>J$ taking $\lambda=J/g$
interchanges J and g with $I'\ge0$. This suffices to reduce
the first test within the unit square to $1/4\le g\le J\le1$.
The balls below allow arbitrary nonnegative coefficients for
$Q,U,H$, including the state-dependent return rate.

## The dual construction

Keep $M_{J,L},P,Q,U,H$ of 139. Denote the coordinate rows by
$a,z,t,h,c,r$ and put
\[
 u=(3/2,1,1/2,3/2,0,0),\quad W=u+h/2+c+r,\quad
 s=1-L,\quad B=M_{J,L}+gP .
\]
Here s is constant along the orbit. We have $WB=-sa/2$.
Use as norm the maximum absolute evaluation over a list of fixed
rows and the rows
\[
                         W-sd,\quad d\in D .
\]
The polytope D is the convex hull of 29 slopes including zero,
with $d_r=0$ and $0\le d_c\le1$. The
[checker](computations/verify_output_rows.py) uses python-flint
and assertions enabled. The [slope data](computations/output_rows_face.json)
store a homogenizing 1 in the r slot. All targets have last
coordinate one so a symmetric hull representation of total cost
at most one necessarily uses only positive signs and total cost one.

The slope checks on the entire unit cube of $J,g,L$ are
\[
 d+(dB+a/2)/100\in D,\quad d-d_c c\in D,\quad
                   d'=d-d_c(c+u/2)\in D .
\]
Corners suffice by affinity. The first check gives exactly the
Euler step of the moving row, the second its reset under $1+U$.
Here 1 denotes the identity. Under $1+Q$ the moving row becomes
\[
 (1-sd_c)(W-sd')+sd_c(W-c-r-u/2-sd').
\]
The residual row and $(W-sd)(1+H)$ lie in the fixed symmetric
hull by the endpoint checks at $s=0,1$. This particular shift by
$u/2$ reduces the sensor contribution in the residual row.

The fixed rows span and their symmetric hull contains all their
images under $1+H,1+Q,1+U$. It contains their images under
$1+B/100$ with the sole permitted exception of $\pm W$, already
handled by the zero slope. Again the checker uses corners of the
parameter box. The [341 rows](computations/output_rows_upper.json)
cover $3/8\le g,J\le1$. The [428 rows](computations/output_rows_lower.json)
cover $1/4\le g\le3/8,\ 1/4\le J\le1$. The checker solves for
exact weights on supplied independent supports as in
[142](142_closed_transfer.md). There are 118 distinct targets
for the slopes and 2486 and 3388 for the two fixed lists.
For discovery it helped to include $0.92(W-d)$ among the initial
fixed rows, followed by reset closure, pruning and adding Euler
steps at failed tangencies.

Thus all tested maps are nonexpanding by duality and convexity.
The frozen generator admits a nonexpanding short step before
scalar dilution as in 139. This proves the norm estimate, and
translation from the past on the omega set proves convergence
at positive growth. At zero growth use 142.

## Lean coverage of the return test

[TransferReturn](lean/TransferReturn.lean) proves the second test at
positive rates. `Equal.return_supports` pulls the weak ball back by
scaling the complex coordinate by $J$, preserving the sum of complex
and free unphosphorylated regulator. For $J\le1$ this also provides
the prescribed-total estimate via `Supports.decay`.
Combining with the moving hull, `Equal.return_totals` proves stability if
$$
  \max(0,1-J)\big(1-\max(0,b(R-E-1/k))\big)\le I .
$$
In particular $I+J\ge1$ suffices independently of abundance.
This covers positive growth and zero growth above threshold.
The moving dual face argument below the return bound is separate.
Run `bash check_chemical.sh --affine` from the Lean directory.
