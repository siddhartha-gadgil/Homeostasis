import NetSlowCoreAnyHigh
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
open Critical.Cut
variable {b g d f w q t H C D Q T h lo hi : ℝ}

def windowSize (hi O b g d f : ℝ) :=
  let C := (b+g+d+f)*(b+g)/b
  let Q := 1/(2*(b+g+d+f))
  let T := (4*(b+g)+2*(2*(b+g+d)+f)*hi*C)/Q
  let q := 8+4*T*O/b
  let D := C+2*q
  min (min (1/(2*D)) (1/(4*D*D))) (min (1/hi) (min (b/T) (Q/q)))

set_option maxHeartbeats 1600000 in
theorem window {O : ℝ} (phi : 0 < hi) (po : 0 < O)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) :
    let ε := windowSize hi O b g d f
    0 < ε ∧ ∀ k : Nine.Rates, (∀ i, 0 < k i) →
      (k 9+k 10)*f=1 → k 0*d=1+k 8*ceiling k*f →
      k 2*g=1+k 1*d → k 4*b=1+k 3*g → k 10 = O →
      ∀ E R m : ℝ, 0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
        k 8*E ≤ hi → m+k 7 ≤ ε*min 1 (k 5*E) → ClassGlobal k m E R := by
  let C := (b+g+d+f)*(b+g)/b
  let Q := 1/(2*(b+g+d+f))
  let T := (4*(b+g)+2*(2*(b+g+d)+f)*hi*C)/Q
  let q := 8+4*T*O/b
  let D := C+2*q
  have pc : 0 < C := by unfold C; positivity
  have pQ : 0 < Q := by unfold Q; positivity
  have pT : 0 < T := by unfold T; positivity
  have pq : 0 < q := by unfold q; positivity
  have pD : 0 < D := by unfold D; positivity
  let ε := min (min (1/(2*D)) (1/(4*D*D))) (min (1/hi) (min (b/T) (Q/q)))
  change 0 < ε ∧ _
  refine ⟨by unfold ε; positivity,?_⟩
  intro k hk hf hd hg hb ho E R m he hr hm hy v bound
  change m+k 7 ≤ ε*min 1 (k 5*E) at bound
  let l := min 1 (k 5*E)
  have pl : 0 < l := lt_min zero_lt_one (mul_pos (hk 5) he)
  have one : l ≤ 1 := min_le_left _ _
  have ph := add_pos_of_nonneg_of_pos hm (hk 7)
  have bound' := (div_le_iff₀ pl).mpr bound
  have full := bound.trans (mul_le_of_le_one_right (by unfold ε; positivity) one)
  simp only [ε,le_min_iff] at bound' full
  obtain ⟨⟨s,r⟩,_⟩ := bound'
  obtain ⟨_,a,t,z⟩ := full
  have eq : Q*T = 4*(b+g)+2*(2*(b+g+d)+f)*hi*C := by unfold T; field_simp
  have eq' : q*b = 8*b+4*T*O := by unfold q; field_simp
  refine any_low (q := q) (Q := Q) hk he hr hm hy rfl pb pg pd pf hf hd hg hb
    (C := C) (by unfold C; exact le_of_eq (mul_div_cancel₀ _ pb.ne').symm)
    pl (min_le_right _ _) (div_pos pD pl) ?_ ?_ ?_ ?_ pT pq ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have e := (le_div_iff₀ (by positivity : 0 < 2*D)).mp s
    field_simp at e ⊢
    linarith only [e]
  · have e := (le_div_iff₀ (by positivity : 0 < 4*D*D)).mp r
    field_simp at e ⊢
    linarith only [e]
  · rw [mul_sub,mul_div_cancel₀ _ pl.ne']
    unfold D
    linarith only [mul_le_of_le_one_left pc.le one]
  · exact (mul_le_mul_of_nonneg_right v ph.le).trans (by rw [mul_comm]; exact (le_div_iff₀ phi).mp a)
  · rw [mul_comm]; exact (le_div_iff₀ pT).mp t
  · rw [mul_comm]; exact (le_div_iff₀ pq).mp z
  · unfold Q; apply le_of_eq; field_simp
  · linarith only [eq,show 0 < 2*(2*(b+g+d)+f)*hi*C by positivity]
  · unfold q; exact le_add_of_nonneg_right (by positivity)
  · rw [ho]; linarith only [eq',pb]
  linarith only [eq,pb,pg,mul_le_mul_of_nonneg_right v (by positivity : 0 ≤ 2*(2*(b+g+d)+f)*C)]

#print axioms window
end SlowCore
end
end GlobalEnvZ.Crossing.Net
