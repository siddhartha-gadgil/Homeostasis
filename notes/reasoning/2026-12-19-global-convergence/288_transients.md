# Long output transients on the stable side of a hypothetical failure

Fix positive kinetics and a finite positive OmpR ceiling. If global
stability fails at any positive growth and any positive supplies in
that range, take the largest failing growth $M$ from [285](285_last.md).
There exist fixed supplies and **one fixed nonnegative preparation**
with the following property. For either observable of
[287](287_total.md), there are levels $a<c$ and $L>0$ so that for
any $N$ and tolerance $\epsilon>0$ there is an integer $j>2LN$
such that for **all** growth rates sufficiently close to $M$ from
above, the trajectory

* has readings below $a$ and above $c$ in each interval
  $[2Li,2Li+L]$ for $i=0,\ldots,N-1$,
* is within $\epsilon$ of its initial state in all eight
  concentrations at time $j$,
* converges to the positive equilibrium for that growth rate.

The levels and window can depend on the readout. Growth is constant
during each experiment, with synthesis adjusted to keep the same
target totals. The parameter interval can shrink with the number of
swings and the return tolerance. The statement supplies no periodic
orbit, instability of the equilibrium, or evidence of actual failure.

[AreaReturn](lean/AreaReturn.lean) takes a minimal compact nonempty
subset invariant forward under the time-one map inside the obstruction.
The cluster set of the sampled orbit is nonempty and compact, and
invariant forward by continuous dependence. Minimality therefore
gives returns arbitrarily close to the starting state at arbitrarily
large integer times. The same argument works at every fixed sampling
step with a possibly different initial point.
[AreaTransient](lean/AreaTransient.lean) combines these returns with
the two strict crossings from [286](286_detection.md) on each of
finitely many blocks. At those finitely many times the strict tests
persist by continuity in growth. Every larger growth in the specified
supply range has global stability by maximality.
