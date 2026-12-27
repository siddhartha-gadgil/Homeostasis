import NetSlowCoreLow
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut

def speed (k : Nine.Rates) (E R : ℝ) := min (k 7) (k 5*(R+E)*k 7/(k 6+k 7))

theorem speed_pos (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) : 0 < speed k E R :=
  lt_min (hk 7) (div_pos (mul_pos (mul_pos (hk 5) (add_pos hr he)) (hk 7)) (add_pos (hk 6) (hk 7)))

def capacity (k : Nine.Rates) (E R : ℝ) :=
  min (k 7*min E R) (k 5*E*R*k 7/(k 6+k 7))

theorem cap_pos (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) : 0 < capacity k E R :=
  lt_min (mul_pos (hk 7) (lt_min he hr))
    (div_pos (mul_pos (mul_pos (mul_pos (hk 5) he) hr) (hk 7)) (add_pos (hk 6) (hk 7)))

theorem flux (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S) (hx : x ∈ S) :
    k 7*x 5 ≤ capacity k E R := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ (continuous_apply 5).continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => w t 5) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mx (cl t)
  have eq := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dw 0) 5)
  rw [hw] at eq
  simp [velocity,envz_field] at eq
  have hn := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have u : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have p3 : z 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  have p4 : z 4 ≤ R := by linarith [hn 5,hn 6,hn 7]
  have p5 : x 5 ≤ z 5 := mx hx
  have h3 : z 5 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 3,hn 7]
  have he := (hn 5).trans h3
  have h4 : z 5 ≤ R := by linarith [hn 4,hn 6,hn 7]
  unfold capacity
  apply le_min (mul_le_mul_of_nonneg_left (p5.trans (le_min h3 h4)) (hk 7).le)
  rw [le_div_iff₀ (add_pos (hk 6) (hk 7))]
  have j : (k 6+k 7)*x 5 ≤ k 5*E*R := by
    apply (mul_le_mul_of_nonneg_left p5 (add_pos (hk 6) (hk 7)).le).trans
    linarith only [eq,mul_nonneg hm (hn 5),
      mul_le_mul_of_nonneg_left (mul_le_mul p3 p4 (hn 4) he)
        (hk 5).le]
  linarith only [mul_le_mul_of_nonneg_left j (hk 7).le]

theorem weight {η : ℝ} (hk : ∀ i, 0 < k i) (pt : 0 < t) (_pq : 0 < q)
    (pb : 0 < b) (pg : 0 < g) (pe : 0 < η) (sp : η = speed k E R)
    (lim : η*(4*(b+g)+8*t) ≤ q*t) :
    ∃ w : ℝ, 0 < w ∧ (η = k 7 → 2*w ≤ t) ∧ (w ≤ t ∨ 2*w*k 5*(R+E) ≤ t*(k 6+k 7)) ∧
      2*(b+g)*k 7 ≤ q*w ∧ 4*t*k 7 ≤ q*w := by
  let w := t*k 7/(2*η)
  have h7 := hk 7
  have eq : 2*η*w=t*k 7 := by unfold w; field_simp
  refine ⟨w,by unfold w; positivity,?_,?_,?_,?_⟩
  · intro e
    rw [e] at eq
    apply le_of_mul_le_mul_left _ h7
    linarith only [eq]
  · unfold speed at sp
    rcases min_choice (k 7) (k 5*(R+E)*k 7/(k 6+k 7)) with h|h
    · left
      rw [sp.trans h] at eq
      apply le_of_mul_le_mul_left _ h7
      linarith only [eq,mul_pos pt h7]
    right
    have e := (eq_div_iff (add_pos (hk 6) h7).ne').mp (sp.trans h)
    apply le_of_mul_le_mul_left _ h7
    linear_combination  -(2*w)*e + (k 6+k 7)*eq
  · apply le_of_mul_le_mul_left _ pe
    linarith only [mul_le_mul_of_nonneg_right lim h7.le,congrArg (fun r => q*r) eq,
      mul_pos (mul_pos pe pt) h7]
  · apply le_of_mul_le_mul_left _ pe
    linarith only [mul_le_mul_of_nonneg_right lim h7.le,congrArg (fun r => q*r) eq,
      mul_pos (mul_pos pe (add_pos pb pg)) h7]

#print axioms flux
#print axioms weight
end SlowCore
end
end GlobalEnvZ.Crossing.Net
