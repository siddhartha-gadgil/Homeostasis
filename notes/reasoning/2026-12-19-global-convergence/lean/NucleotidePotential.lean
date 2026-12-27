import NucleotideBounds

namespace GlobalEnvZ.Nucleotide
open Nine
noncomputable section

variable {A B C D F I J K O : ℝ}

def τ (A B C D F : ℝ) := C*F/(A*C+(D+F)*(A+B))
def weight (A B C D F : ℝ) := (A+B+C)*F/(A*C+(D+F)*(A+B))

structure Potential (A B C D F J O u v ρ : ℝ) : Prop where
  pos : 0 < u
  order : u < v
  lt : v < 1
  free : C*v-(B+C)*u = A*u
  atp : (D+F)*(u-v) = A*u-F
  loss : ρ*O = O+A*u
  rho : 1 ≤ ρ
  bound : A*u ≤ J

theorem potential (h : Order A B C D F I J K O) :
    Potential A B C D F J O (τ A B C D F) (weight A B C D F)
      (1+A*τ A B C D F/O) := by
  have w := h.base
  have hf := w.f
  have hc := w.c
  have hj := w.j
  have ho := hj.trans_le w.jo
  have hk := ho.trans w.ok
  have hb : 0 < B := by linarith [w.fast]
  have hd : 0 < D := by linarith [w.off]
  have ha : 0 < A := by linarith [w.supply]
  let H := A*C+(D+F)*(A+B)
  have ph : 0 < H := by unfold H; positivity
  have pc : 0 < D+F-K+C := by linarith [w.off]
  have pu : 0 < τ A B C D F := div_pos (mul_pos hc hf) ph
  refine ⟨pu,?_,?_,?_,?_,?_,?_,?_⟩
  · exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (by linarith : C < A+B+C) hf) ph
  · unfold weight
    rw [div_lt_one ph]
    unfold H
    linarith only [mul_lt_mul_of_pos_left (show F < A by linarith [w.transfer,w.supply]) hc,
      mul_pos hd ha,mul_pos hd hb]
  · unfold weight τ; field_simp; ring
  · unfold weight τ; field_simp; ring
  · field_simp
  · exact le_add_of_nonneg_right (div_nonneg (mul_pos ha pu).le ho.le)
  · apply le_trans _ h.delivered
    unfold τ d
    rw [← mul_div_assoc,← mul_div_assoc,div_le_div_iff₀ ph pc]
    unfold H
    linarith only [mul_pos (mul_pos hc hf) (mul_pos ha hk),
      mul_pos (mul_pos hc hf) (mul_pos (add_pos hd hf) hb)]

variable {u v ρ : ℝ}

theorem Potential.increment (p : Potential A B C D F J O u v ρ)
    {a z t : ℝ} (hm : a+z+t = 1) (e : ℝ) :
    u*(z+e*(A*a+D*t-(B+C)*z+F*t))+v*(t+e*(C*z-(D+F)*t)) =
    u*z+v*t+e*(A*u-F*t) := by
  linarith only [congrArg (fun x => e*z*x) p.free,congrArg (fun x => e*t*x) p.atp,
    congrArg (fun x => e*A*u*x) hm]

/-- The excess charge on the pure complex pays for small capture coefficients. -/
theorem Potential.pair (p : Potential A B C D F J O u v ρ)
    {c q x y : ℝ} (ho : 0 < O) (hj : 0 < J) (hjo : J ≤ O)
    (hq : 1-J/O ≤ q) (hc : 0 ≤ c) (hc' : c ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ O)
    (hy : 0 ≤ y) : ρ*max (c*O-q*(O+y-x)) 0 ≤ ρ*J*c+x := by
  have pr := zero_lt_one.trans_le p.rho
  have pq : 0 ≤ q := by linarith [(div_le_one ho).mpr hjo]
  have aux : ρ*(O-J) ≤ O := by
    linarith only [p.loss,p.bound,mul_le_mul_of_nonneg_right p.rho hj.le]
  rcases max_choice (c*O-q*(O+y-x)) 0 with e|e <;> rw [e]
  · have step : O*(c*(O-J)-q*(O+y-x)) ≤ (O-J)*x := by
      have qq : O-J ≤ q*O := by
        linarith only [mul_le_mul_of_nonneg_right hq ho.le,div_mul_cancel₀ J ho.ne']
      linarith only [mul_le_mul_of_nonneg_right qq (sub_nonneg.mpr hx'),
        mul_nonneg ho.le (mul_nonneg pq hy),
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sub_nonneg.mpr hjo) hc') ho.le]
    apply le_of_mul_le_mul_left _ ho
    linarith only [mul_le_mul_of_nonneg_left step pr.le,mul_le_mul_of_nonneg_right aux hx]
  · rw [mul_zero]
    positivity

theorem Potential.top (p : Potential A B C D F J O u v ρ)
    {c x : ℝ} (ho : 0 < O) (hjo : J ≤ O/2)
    (hc' : c ≤ 1) (hx' : x ≤ J) :
    |J*c-x|+ρ*(c*O) ≤ O+J*c+A*u-x := by
  have h : 2*J ≤ ρ*O := by
    linarith only [hjo,mul_le_mul_of_nonneg_right p.rho ho.le]
  rw [← le_sub_iff_add_le]
  exact abs_le.mpr ⟨by linarith only [p.loss,hx',mul_le_mul_of_nonneg_right h (sub_nonneg.mpr hc')],
    by linarith only [p.loss,mul_nonneg (mul_nonneg (zero_le_one.trans p.rho) ho.le) (sub_nonneg.mpr hc')]⟩

#print axioms potential
#print axioms Potential.increment
#print axioms Potential.pair
#print axioms Potential.top
end
end GlobalEnvZ.Nucleotide
