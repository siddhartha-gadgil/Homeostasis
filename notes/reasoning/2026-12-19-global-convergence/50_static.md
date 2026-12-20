# A regime where static binding succeeds and arbitrary switching fails

Use physical units and let the seven rates $(A,B,C,D,F,J,O)$ be
\[
                      (50,1/306,1,1,1,1,50).
\]
The four remaining kinetic constants may range in arbitrary compact
positive sets. The following two conclusions hold also in an open
neighbourhood of the seven displayed values.

1. For sufficiently large **both** totals, all $m\ge9999/10000$ give
   global convergence from every nonnegative start. No restriction on
   their ratio is needed.
2. For all dilutions, any sequence of failures with both totals tending
   to infinity must have deviations of order E in all four free binding
   reactants, in the oscillation sense of [48](48_fourth_row.md).
   In particular no near-equilibrium failure with $M/E\to0$ is possible
   here, even at either of the double transitions.

The second conclusion follows from the first. At the stated rates the
necessary cubic of 48 reads
\[
 (2+m)(1+m)(50+m)-306m=(m-1)(m^2+54m-100)=0.
\]
Both positive roots are at least one. The polynomial stays positive
on the compact dilution interval from zero through $9999/10000$ for
all sufficiently small rate perturbations. Choose the neighbourhood
with compact closure inside these strict conditions.

## Proof by static graph integrals

The idea is to keep a primitive of each scalar nonlinearity in the
Lyapunov function, as in the [multivariable Popov criterion](https://www.sciencedirect.com/science/article/abs/pii/S0005109809004208).
Take limiting deviations as in [49](49_frozen.md) and put
$X=(v,w,t,g)^\top$, $a=\hat a=f(v)$, $b=-\hat r=j(w)$.
Both functions vanish at zero, are nondecreasing and have slopes at
most one. Now $z=-v-w-t$, $h=g+v-a$, $c=b-g$, and the equation is
\[
 X'=(Bz-Aa-Jc+Oh,\ Ft-Oh,\ Cz-(D+F)t,\ Jc-Oh)^\top-mX .
\]
Write $d=9999/10000$ and let $D_d$ denote the right hand side at $m=d$.
Consider
\[
 \mathcal V=\tfrac12 X^\top QX+
        L\int_0^v f(u)\,du+K\int_0^w j(u)\,du .
\]
With the integer data of the [exact check](computations/verify_static.py)
one has $Q\succ0$, $L,K,U,V>0$ and the following strict quadratic
inequality in six independent real variables $(X,a,b)\ne0$:
\[
 (X^\top Q+La e_1^\top+Kb e_2^\top)D_d
            +U a(v-a)+V b(w-b)<0 .
\]
The checker uses the four and six leading principal minors respectively.
The last two terms are nonnegative on the graphs, and replacing d by
any larger m subtracts $(m-d)(X^\top QX+Lav+Kbw)\ge0$.
Consequently $\mathcal V'\le-\epsilon |X|^2$ for some $\epsilon>0$.
Since $\mathcal V$ is bounded above and below by positive multiples of
$|X|^2$, a bounded entire solution must vanish. All inequalities needed
at d are strict matrix tests and persist under small perturbations of
the seven rates. Along any attempted sequence of failures,
[40](40_diameter.md) bounds dilution from above and [45](45_two_pools.md)
extracts a nonzero normalised limit. This contradiction proves the
first conclusion.

## Why the dependence on the state matters

At the same parameters take $m=1$ and prescribe slopes externally,
$a=l v,\ b=r w$, with $(l,r)=(0,1)$ for half a time unit followed
by $(1,0)$ for $1/50$ of a unit. Repeat. All constant choices are
strictly stable by 49 or the preceding argument with linear graphs.
Yet the transition matrix for one period has trace below $-4.54$
as checked by ball arithmetic in the same script. Its spectral radius
is greater than one. Strictness also permits switching between interior
slopes close to these endpoints.

Thus even a general norm giving contraction under arbitrary changes of
both slopes cannot prove this particular result. A primitive works
because each slope comes from one fixed function of its coordinate.
The switching example is external and is not an autonomous counterexample.
