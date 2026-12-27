# 344. An obstruction to dropping the catalytic bound by reweighting

Use the central profile of [343](343_profile.md). The first pivot
of the uniform test at the zero vertex requires e≤400. Indeed the
H² coefficient is 200e−e²/2. This is only a necessary condition.

Suppose o=O/m is known exactly. Then in the same proof one could
replace the penalty e²/2 by (e−o)²/2, even choosing e for each set
of rates. For o≥1400 and A=98m this adjusted form is indefinite
or fails nonnegativity at (r',y')=(0,800) for every e and every
choice of the three sensor weights. There is no restriction on D,
I or N. These positive rates are realizable by 343.

Indeed l=98/99, j=(o+200)/3 and f=(o+213)/5. Evaluate at

    X=3, Y=5.02, Z=10.07, C'=(1.01o+225.2)/j, H=2.

The three weighted rows vanish for every d. The result is

    200j(C')²−800e−2(e−o)²
    ≤ 620(o+250)−800o+80000 < 0,

using j(C')²≤3.1(o+250) and (e−o+200)²≥0.
See [price_limit and test_limit](lean/NetProfileLimit.lean).

This is a test vector for a quadratic form. It need not be the
deviation at a physical state with these free regulator levels.
It gives no dynamical counterexample. A proof covering this regime
could restrict the possible deviations at the extreme corner or
control the average without a pointwise test on the full triangle.
