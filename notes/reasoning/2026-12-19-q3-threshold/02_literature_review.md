# Prior art and significance, 19 December 2026

Decision: pursue the project with the abundance trade-off as the main result. The threshold coefficient is a good first check. Treat priority as provisional.

## Closest overlap

[Straube 2014, Eq. 1 and Figs. 2–3](https://journals.plos.org/ploscompbiol/article?id=10.1371/journal.pcbi.1003614) gives the Batchelor–Goulian response in the low sensor-to-regulator limit. In our notation the equation is

    y² − (I + Cp + Ct)y + Cp I = 0.

Put e = Cp − y, Δ = I − Cp. Then e(Δ + e) = Ct(Cp − e). At Δ = 0 the physical root has e = √(Cp Ct) + O(Ct). Implicit differentiation gives dy/dI = e/(Δ + 2e + Ct), tending to 1/2 there. The whole scaled profile follows by setting Δ = d√Ct. These are deductions from the published equation. Ct describes kinetic reversibility in this reduction, not balanced growth. Neither the shape nor the half slope alone makes a strong priority claim. [Buchler and Louis](https://www.dna.caltech.edu/courses/cs191/paperscs191/Buchler_and_Louis_ultrasensitivity.pdf) give another related threshold in molecular titration.

[Batchelor and Goulian 2003](https://pmc.ncbi.nlm.nih.gov/articles/PMC141058/) studied robustness to expression changes and reported a low EnvZ to OmpR abundance ratio. Their reporter is indirect. [Gao and Stock](https://pubmed.ncbi.nlm.nih.gov/23267085/) observed saturation in PhoB phosphorylation in another system. Neither establishes that EnvZ operates near our threshold. [Structural properties and asymptotic behavior of bacterial two-component systems](https://www.frontiersin.org/journals/systems-biology/articles/10.3389/fsysb.2025.1693064/full) treats additional fluxes and robustness. Perturbation specificity matters.

[Qian and Del Vecchio 2018](https://pmc.ncbi.nlm.nih.gov/articles/PMC5832733/) establish dilution as a cause of leaky integration. [Cappelletti, Gupta and Khammash](https://arxiv.org/abs/1910.05531) give the constrained integrator context. [Peng, Deng and Zou, §6, Thm. 6.1](https://arxiv.org/abs/2612.01996) already give an undiluted threshold at a particular rate vector, uniqueness with weak reverse reactions and a tolerance window along a ray of totals. Indexed PDF passages of pp. 7–8 were available, not a complete full-text review. Different perturbation and limit.

## What to claim and what to verify

I found no direct match for the finite-dilution minimum total, two EnvZ abundances giving a specified free output, or an all-rate coefficient with an optimal abundance in this eight-species model. The interesting distinction is that even with exact ACR in the closed model, both too little and too much sensor can limit a target under turnover. The proposed theorem quantifies both limits. Optimal refers to maximizing free output at given OmpR total, not fitness or accuracy for arbitrary targets. A peak need not lie in the physiological range.

Search covered indexed papers and preprints via web queries combining EnvZ/OmpR, ACR, synthesis, degradation, dilution, bifurcation, sensitivity, threshold, weak reverse reactions, optimal sensor abundance, biphasic response, molecular titration and bifunctional converter enzymes. This was a targeted search, not an exhaustive citation index review. Before a priority claim follow citations to the Batchelor–Goulian quadratic, check the full reverse-reaction paper, and search enzyme sequestration and dosage studies for equivalent inverse formulas. Distinguish free output, bound plus free phosphoprotein, and downstream reporter.

## Assessment after formalization

[Invariants reveal multiple forms of robustness in bifunctional enzyme systems](https://vcp.upf.edu/papers/jg-robustness.pdf)
already gives an extensive classification using steady-state invariants. The general observation
that bifunctional networks can realize different kinds of robustness has precedent.
The December reverse-reaction preprint also treats rational powers for a tolerance window.
Our exponents describe a deficit at a fixed boundary total. These are different observables.

The strongest candidate contribution is the all-rate abundance result with an explicit
growth-dependent optimum and precise limits on transferring it. Free versus complex-bound
observation, two choices of input form for IDH, and the exact ambiguity with an uncalibrated
binding rate all change what can be inferred. The model comparisons give hypotheses for
experiments. An empirical claim would need growth controls, measured abundance ranges,
a calibrated observable, and evidence for relaxation to the equilibrium.
