import NetAllCaptureScale
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

def cutoff (k : Nine.Rates) (R : ℝ) :=
  let L := Cut.limit k (fraction k R)
  min L (threshold k R/(1+k 8*R/L))

theorem cutoff_pos (hk : ∀ i, 0 < k i) (hr : 0 < R) : 0 < cutoff k R := by
  have a := (feedback hk (budget hk hr).pos).2.1
  have t := positive hk hr
  have h8 := hk 8
  unfold cutoff
  dsimp only
  positivity

theorem independent (v : ℝ) : cutoff (Function.update k 5 v) R = cutoff k R := by
  simp [cutoff,unchanged,Cut.limit,slopeBound,fraction,load,Function.update]

theorem global_upper {I : ℝ} (hiR : I ≤ R) (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < I) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < I) (small : k 5*E < cutoff k R) :
    ClassGlobal k m E I := by
  have hR := hr.trans_le hiR
  let L := Cut.limit k (fraction k R)
  have bu := budget hk hR
  obtain ⟨hc,pl,h⟩ := feedback hk bu.pos
  change 0 < L at pl
  change k 5*E < min L (threshold k R/(1+k 8*R/L)) at small
  obtain ⟨a,t⟩ := lt_min_iff.mp small
  rcases lt_or_ge (k 8*E) L with low|high
  · apply class_global hk he hr hm hy
    intro S hs hw
    have y (x : Species) (hx : x ∈ S) : x 6 ≤ R := by
      have u : x 4+x 5+x 6+x 7 = I := congrFun (hs.totals x hx) 1
      have hn := hs.nonneg x hx
      linarith [hn 4,hn 5,hn 7]
    apply collapse hk he hr hm bu hc hs y _ hw
    intro x hx
    apply h
    have hn := hs.nonneg x hx
    have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun (hs.totals x hx) 0
    apply lt_of_le_of_lt _ (show max (k 5) (k 8)*E < L by
      rw [max_mul_of_nonneg _ _ he.le]; exact max_lt a low)
    unfold P
    linarith only [mul_le_mul_of_nonneg_right (le_max_left (k 5) (k 8)) (hn 3),
      mul_le_mul_of_nonneg_right (le_max_right (k 5) (k 8)) (hn 0),
      mul_le_mul_of_nonneg_left (show x 3+x 0 ≤ E by linarith [hn 1,hn 2,hn 5,hn 7])
        (lt_max_of_lt_left (hk 5) : 0 < max (k 5) (k 8)).le]
  have h8 := hk 8
  apply scale_upper hiR hk he hr hm hy
  apply lt_of_le_of_lt _ ((lt_div_iff₀ (by positivity : 0 < 1+k 8*R/L)).mp t)
  have j : k 5*R ≤ k 5*E*(k 8*R/L) := by
    rw [← mul_div_assoc,le_div_iff₀ pl]
    linarith only [mul_le_mul_of_nonneg_left high (mul_pos (hk 5) hR).le]
  linarith only [j]

theorem global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (small : k 5*E < cutoff k R) :
    ClassGlobal k m E R :=
  global_upper le_rfl hk he hr hm hy small

theorem uniform (hk : ∀ i, 0 < k i) (hr : 0 < R) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ v E m : ℝ, 0 < v → 0 < E → 0 ≤ m →
      (m = 0 → Growth.Y (Function.update k 5 v) < R) →
      v*E < ρ → ClassGlobal (Function.update k 5 v) m E R := by
  refine ⟨cutoff k R,cutoff_pos hk hr,?_⟩
  intro v E m pv he hm hy ve
  have hv : ∀ i, 0 < Function.update k 5 v i := by
    intro i
    by_cases hi : i = 5
    · simpa [hi]
    simpa [hi] using hk i
  apply global hv he hr hm hy
  rwa [independent,Function.update_self]

#print axioms cutoff_pos
#print axioms independent
#print axioms global_upper
#print axioms global
#print axioms uniform
end AllCapture
end
end GlobalEnvZ.Crossing.Net
