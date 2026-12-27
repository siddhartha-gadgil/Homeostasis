import AreaPeak
import AreaSystem
namespace GlobalEnvZ.Area
open Nine Flow Set LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Filter Topology
noncomputable section

variable {k : Nine.Rates} {m E R t : ℝ} {z : ℝ → Species} {v : Species}

/-- Differentiate along any curve in a single totals class. -/
theorem tangent (k : Nine.Rates) (m E R : ℝ) (hz : HasDerivAt z v t)
    (ht : ∀ᶠ s in 𝓝 t, envzCons (z s) = envzCons (z t)) :
    HasDerivAt (fun s => pick (velocity k m E R (z s)))
      (secant k (z t) (z t) (pick v) - m • pick v) t := by
  have h : DifferentiableAt ℝ (fun s => secant k (z t) (z s)) t := by
    have dh := hz.differentiableAt
    unfold Nine.secant Nine.frozen
    fun_prop
  have dh := pick_deriv hz (z t)
  have d := (h.hasDerivAt.clm_apply dh).sub (dh.const_smul m)
  have p0 : pick 0 = 0 := by ext i; fin_cases i <;> simp [pick,vec]
  simp only [sub_self,p0,map_zero,zero_add] at d
  apply (hasDerivAt_sub_const_iff (pick (velocity k m E R (z t)))).mp
  apply d.congr_of_eventuallyEq
  filter_upwards [ht] with s hs
  have e := difference k m E R hs
  change pick (velocity k m E R (z s)) - pick (velocity k m E R (z t)) =
    secant k (z t) (z s) (pick (z s-z t)) - m • pick (z s-z t)
  rw [← e]
  generalize velocity k m E R (z s) = a
  generalize velocity k m E R (z t) = b
  ext i
  fin_cases i <;> simp [pick,vec]
  ring

theorem velocity_variation (hz : HasDerivAt z (velocity k m E R (z t)) t)
    (ht : ∀ s, envzCons (z s) = ![E,R]) :
    Variation k m z (fun s => pick (velocity k m E R (z s))) t :=
  tangent k m E R hz (Eventually.of_forall fun s => (ht s).trans (ht t).symm)

open Priced.Equal (rates)
variable {b I J l : ℝ}

/-- Area decay for the velocity and a variation along the same solution. -/
theorem transverse (hb : 0 ≤ b) (hi : 0 ≤ I) (hj : J ∈ Icc (0:ℝ) (1/20))
    (hl : 0 ≤ l) {z : ℝ → Species} {y : ℝ → X} {r s : ℝ}
    (hrs : r ≤ s) (hz : ∀ t ∈ Icc r s, 0 ≤ z t) (hu : ∀ t ∈ Icc r s, l*z t 6 ≤ 2)
    (ht : ∀ t, envzCons (z t) = ![E,R])
    (hx : ∀ t ∈ Icc r s, HasDerivAt z (velocity (rates b I J l) m E R (z t)) t)
    (hy : ∀ t ∈ Icc r s, Variation (rates b I J l) m z y t) :
    Real.exp (2*m*s) * gauge Cert.data.ball (wedge (pick (velocity (rates b I J l) m E R (z s))) (y s)) ≤
      Real.exp (2*m*r) * gauge Cert.data.ball (wedge (pick (velocity (rates b I J l) m E R (z r))) (y r)) :=
  contraction (m := m) (z := z) (x := fun t => pick (velocity (rates b I J l) m E R (z t))) (y := y)
    hb hi hj hl hrs hz hu (fun t h => velocity_variation (hx t h) ht) hy

theorem Support.transverse {S : Set Species} (h : Support (rates b I J l) m E R S)
    (hb : 0 ≤ b) (hi : 0 ≤ I) (hj : J ∈ Icc (0:ℝ) (1/20))
    (hl : 0 < l) (hm : 0 < m) (test : PeakTest J l m E R)
    {z : ℝ → Species} {y : ℝ → X} {r s : ℝ}
    (hrs : r ≤ s) (hz : ∀ t, z t ∈ S)
    (hx : ∀ t ∈ Icc r s, HasDerivAt z (velocity (rates b I J l) m E R (z t)) t)
    (hy : ∀ t ∈ Icc r s, Variation (rates b I J l) m z y t) :
    Real.exp (2*m*s) * gauge Cert.data.ball (wedge (pick (velocity (rates b I J l) m E R (z s))) (y s)) ≤
      Real.exp (2*m*r) * gauge Cert.data.ball (wedge (pick (velocity (rates b I J l) m E R (z r))) (y r)) :=
  Area.transverse hb hi hj hl.le hrs (fun t _ => h.nn _ (hz t))
    (fun t _ => h.bound hl hm ⟨hj.1, by linarith [hj.2]⟩ test _ (hz t))
    (fun t => h.totals _ (hz t)) hx hy

#print axioms Support.transverse
#print axioms transverse
#print axioms tangent
#print axioms velocity_variation
end
end GlobalEnvZ.Area
