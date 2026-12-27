import FaceData
import MovingHull

namespace GlobalEnvZ.Priced.Face
open Nine Flow Set Moving
noncomputable section

variable {p : Frame} {s : ℝ} {r : Weights} {m : ℕ} {u v w z : Row}

theorem part (hb : Body (p.ball s)) {n : ℕ} (hn : 0 < n)
    {a : Terms} (h : budget p n a = true) :
    (n:ℝ)⁻¹ • p.sum s a ∈ p.ball s := by
  simp only [budget,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [← hb.compact.isClosed.closure_eq,← gauge_le_one_iff_mem_closure hb.cv hb.neighborhood,
    gauge_smul_of_nonneg (by positivity),smul_eq_mul,inv_mul_le_iff₀ (by positivity),mul_one]
  exact (p.estimate s hb h.1).trans (by exact_mod_cast h.2)

theorem identity {a b c d e f x y z w k n t : ℝ}
    (h₀ : k*a = n*x) (h₁ : k*(b+2*c) = n*(x+y+z))
    (h₂ : k*(2*d+e) = n*(y+z+w)) (h₃ : k*f = n*w) :
    k*((1-t)*((1-t)*((1-t)*a+t*b)+t*((1-t)*c+t*d))+
      t*((1-t)*((1-t)*c+t*d)+t*((1-t)*e+t*f))) =
    n*((1-t)*((1-t)*x+t*y)+t*((1-t)*z+t*w)) := by
  linear_combination (1-t)^3*h₀ + (1-t)^2*t*h₁ + (1-t)*t^2*h₂ + t^3*h₃

theorem blend_mem {x y : X} (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1)
    (hx : x ∈ p.ball s) (hy : y ∈ p.ball s) : blend s x y ∈ p.ball s :=
  hb.cv hx hy (sub_nonneg.mpr hs.2) hs.1 (by ring)

theorem contains (hb : Body (p.ball s)) (hs : s ∈ Icc (0:ℝ) 1) (hm : 0 < m)
    (ht : test p m u v w z r = true) :
    (m:ℝ)⁻¹ • blend s (blend s (lift u) (lift v)) (blend s (lift w) (lift z)) ∈ p.ball s := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ht
  obtain ⟨⟨⟨⟨hn,ha⟩,hb'⟩,hc⟩,eq⟩ := ht
  have a := part hb hn ha
  have b := part hb hn hb'
  have c := part hb hn hc
  convert blend_mem hb hs (blend_mem hb hs a b) (blend_mem hb hs b c) using 1
  ext i
  have h := eq i (by simp)
  simp only [blend,Frame.sum,lift,Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  field_simp
  rw [mul_comm _ (r.den:ℝ)]
  symm
  apply identity
  · exact_mod_cast h.1.1.1
  · exact_mod_cast h.1.1.2
  · exact_mod_cast h.1.2
  · exact_mod_cast h.2

#print axioms contains
end
end GlobalEnvZ.Priced.Face
