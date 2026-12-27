import MovingStep
import MovingGenerated

namespace GlobalEnvZ.Priced.Moving
open Nine Flow Set Delivery
noncomputable section

variable {J s : ℝ}

theorem combine {S : Set X} {x y z : X} (cv : Convex ℝ S)
    (hj : 2 ≤ J) (h : x+(1/100:ℝ) • y ∈ S) (g : x+z ∈ S) :
    x+(100+(J-2))⁻¹ • (y+(J-2) • z) ∈ S := by
  have hp : 0 < 100+(J-2) := by linarith
  have hh := cv h g (show 0 ≤ 100/(100+(J-2)) by positivity)
    (div_nonneg (sub_nonneg.mpr hj) hp.le) (by rw [← add_div,div_self hp.ne'])
  convert hh using 1
  ext k
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]
  field_simp
  ring

namespace Frame
variable (p : Frame) (hc : p.certified) (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    (hj : 2 ≤ J) (eq : J*s = 2)
include hc hb hs hj eq

theorem vertices {i : ℕ} (hi : i < p.n) (j : ℕ) (h : j < 7) :
    p.point s i + (if j = 4 ∨ j = 5 then (100+(J-2))⁻¹ else stepSize j) •
      act j s J (p.point s i) ∈ p.ball s := by
  obtain ⟨hm,rows⟩ := hc i hi
  have a := p.contains hc hb hs (rows j (by split <;> omega))
  rw [p.identity hm eq j (by omega)] at a
  by_cases he : j = 4 ∨ j = 5
  · rw [ite_eq_left he]
    have es : stepSize j = 1/100 := by rcases he with rfl|rfl <;> norm_num [stepSize]
    rw [es] at a
    by_cases hf : i < p.fixed
    · rw [ite_eq_left hf] at a
      have b := p.contains hc hb hs (rows 7 (by rw [ite_eq_left hf]; norm_num))
      rw [p.identity hm eq 7 (by norm_num)] at b
      have z : p.point s i + Z (p.point s i) ∈ p.ball s := by simpa [act,stepSize] using b
      convert combine hb.cv hj a z using 1
      have ea : act j s J = act j s 2 + (J-2) • Z := by
        rcases he with rfl|rfl <;> simp [act,drift] <;> module
      rw [ea]
      rfl
    · rw [ite_eq_right hf] at a
      simpa using combine hb.cv hj a (z := 0) (by simpa using p.vertex s hi)
  · rw [ite_eq_right he]
    have ea : act j s (if i < p.fixed then 2 else J) = act j s J := by
      interval_cases j <;> first | rfl | omega
    rwa [ea] at a

theorem safe (j : ℕ) (h : j < 7) : Safe (p.ball s) (act j s J) := by
  let e := if j = 4 ∨ j = 5 then (100+(J-2))⁻¹ else stepSize j
  have pe : 0 < e := by
    have hp : 0 < 100+(J-2) := by linarith
    unfold e stepSize
    split_ifs <;> positivity
  let T := LinearMap.id (R := ℝ) (M := X) + e • linear j s J h
  have v : ∀ x ∈ p.corners s, T x ∈ p.ball s := by
    rintro _ ⟨i,rfl⟩
    exact p.vertices hc hb hs hj eq i.isLt j h
  refine ⟨e,pe,?_⟩
  suffices p.ball s ⊆ T ⁻¹' p.ball s from fun _ hx => this hx
  apply convexHull_min
  · intro x hx
    rcases hx with a|a
    · exact v _ a
    · have neg := p.neg_mem s (v (-x) a)
      rw [map_neg,neg_neg] at neg
      exact neg
  · exact hb.cv.linear_preimage T

#print axioms safe
end Frame
end
end GlobalEnvZ.Priced.Moving
