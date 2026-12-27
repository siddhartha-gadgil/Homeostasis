import TauCeti.Analysis.Green.Jordan
import TauCeti.Analysis.Complex.PlaneSeparation.Area
import Mathlib.Analysis.SpecialFunctions.Sqrt
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section

def Down (d : ℂ) (f : ℂ → ℝ) :=
  ContDiff ℝ 1 f ∧ ∀ z : ℂ, ∀ t : ℝ, 0 ≤ t → f (z + t • d) ≤ f z

def smoothMax (e x y : ℝ) := (x+y+Real.sqrt ((x-y)^2+e^2))/2

theorem soft_bounds {e : ℝ} (pe : 0 < e) (x y : ℝ) :
    max x y ≤ smoothMax e x y ∧ smoothMax e x y ≤ max x y+e := by
  unfold smoothMax
  have a := Real.sq_sqrt (show 0 ≤ (x-y)^2+e^2 by positivity)
  have b := Real.sqrt_nonneg ((x-y)^2+e^2)
  rcases le_total x y with h|h
  · rw [max_eq_right h]
    constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) pe.le]
  rw [max_eq_left h]
  constructor <;> nlinarith [mul_nonneg (sub_nonneg.mpr h) pe.le]

theorem soft_mono {e x y a b : ℝ} (hx : x ≤ a) (hy : y ≤ b) :
    smoothMax e x y ≤ smoothMax e a b := by
  have step (p q r s : ℝ) (hp : p ≤ q) (hr : r ≤ s) :
      Real.sqrt ((p-r)^2+e^2) ≤ Real.sqrt ((q-s)^2+e^2)+(q-p)+(s-r) := by
    let u := Real.sqrt ((q-s)^2+e^2)
    have hu : 0 ≤ u := Real.sqrt_nonneg _
    have sq : u^2 = (q-s)^2+e^2 := Real.sq_sqrt (by positivity)
    have up : q-s ≤ u := by nlinarith [sq_nonneg e]
    have dn : s-q ≤ u := by nlinarith [sq_nonneg e]
    apply Real.sqrt_le_iff.mpr
    refine ⟨by change 0 ≤ u+(q-p)+(s-r); linarith,?_⟩
    change _ ≤ (u+(q-p)+(s-r))^2
    nlinarith only [sq,mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr dn),
      mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr up),mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hr)]
  unfold smoothMax
  linarith only [step x a y b hx hy]

theorem Down.merge {d : ℂ} {f g : ℂ → ℝ} {e : ℝ} (hf : Down d f) (hg : Down d g) (pe : 0 < e) :
    Down d (fun z => smoothMax e (f z) (g z)) := by
  refine ⟨?_,fun z t ht => soft_mono (hf.2 z t ht) (hg.2 z t ht)⟩
  have a := hf.1
  have b := hg.1
  unfold smoothMax
  fun_prop (disch := intro x; positivity)

theorem Down.flip {d : ℂ} {f : ℂ → ℝ} (hf : Down d f) :
    Down (-d) (fun z => -f z) := by
  refine ⟨hf.1.neg,?_⟩
  intro z t ht
  simpa using hf.2 (z + t • -d) t ht

#print axioms Down.merge
#print axioms Down.flip
end
end GlobalEnvZ.Crossing.Net.SlowCore
