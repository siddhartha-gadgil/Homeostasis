# Mean-square control of transfer flux

For fixed totals and nonnegative dilution, take a reference in the
class with zero velocity in the transfer complex coordinate. Write δ
for deviation from this reference, j = Jc for transfer, M = a+z+t+h
for mobile sensor and U = y+h for pooled output. Every stationary
probability measure satisfies

    ⟨(δj)²⟩ ≤ 53 η² ⟨(δM)² + (δU)²⟩,
    η = min(J,b(E+R)J/(I+J)).

No lower bound on I+J or small flux ceiling is required. For d = δc
and reference free concentrations p,r, the actual free concentrations
are p−d−δM and r−d−δU. NetSlowCoreBinding and NetSlowCoreBindSpeed
give two possible multipliers for the scalar complex equation, one
for each branch of the minimum. NetSlowCoreMean integrates the chosen
multiplier to a C¹ storage function (transfer_storage). Stationarity
cancels its derivative (transfer_mean). A converse estimate controlling
M and U by j remains to be proved for this approach to large flux.
