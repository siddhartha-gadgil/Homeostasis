import ChemicalTotals

namespace GlobalEnvZ.Chemical
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
noncomputable section
variable {k : Nine.Rates} {x : Species} {m E R : ℝ}

def amplification (k : Nine.Rates) := 1+k 4/k 3

theorem amp_ge (hp : ∀ i, 0 < k i) : 1 ≤ amplification k :=
  le_add_of_nonneg_right (div_pos (hp 4) (hp 3)).le

/-- The free regulator difference is controlled by the chemical gauge. -/
theorem Config.regulator (q : Config k) {w : X} (hw : w ∈ q.shape.ball) :
    |w 5-w 4| ≤ amplification k := by
  let p := q.shape
  let B := amplification k
  have hb : 1 ≤ B := amp_ge q.pos
  have hp : 0 < B := zero_lt_one.trans_le hb
  have atom (y : X) (hy : y ∈ p.atoms) : |y 5-y 4| ≤ B := by
    rcases hy with ⟨h,hw'⟩|⟨_,h4,u⟩|rfl|⟨z,hz,rfl⟩
    · have h3 := q.pos 3
      have h4 := q.pos 4
      have eq : B*p.θ = 1 := by
        simp only [p,B,amplification,shape]
        field_simp
      have le : 1+p.δ ≤ B := add_le_add le_rfl
        (div_le_div_of_nonneg_left h4.le h3 (by linarith [q.pos 2] : k 3 ≤ k 3+k 2))
      have hh : 0 ≤ y 0+y 1+y 3 := by
        have hs : p.g+p.s < 1 := q.test.small
        linarith only [h.a0,h.z0,mul_nonneg (sub_nonneg.mpr hs.le) h.h0,
          mul_nonneg p.sp.le h.h0]
      have upper := mul_le_mul_of_nonneg_left ((p.lower h).trans hw') hp.le
      rw [mul_one] at upper
      rw [abs_of_nonpos (sub_nonpos.mpr h.upper)]
      linarith only [upper,h.lower,mul_le_mul_of_nonneg_right le hh,
        mul_le_mul_of_nonneg_right hb h.w0,mul_nonneg hp.le (mul_nonneg p.gp.le h.h0),
        mul_nonneg p.sp.le h.h0,congrArg (fun a => a*(y 2+p.s*y 3)) eq]
    · exact (abs_le.mpr (show -1 ≤ y 5-y 4 ∧ y 5-y 4 ≤ 1 by
        constructor <;> linarith [u.c0,u.c1])).trans hb
    · simpa [Success.Shape.pureC,vec] using hb
    · have hu : |z 5-z 4| ≤ 1 := by
        cases hz with
        | single v lo hi =>
          simp [vec]; exact abs_le.mpr ⟨by linarith,by linarith⟩
        | pair t v =>
          simp [vec]; exact abs_le.mpr ⟨by linarith [t.c0],by linarith [t.c1]⟩
      simp only [Pi.smul_apply,smul_eq_mul,← mul_sub,abs_mul]
      have hr : 0 < p.ρ := zero_lt_one.trans_le p.rho
      rw [abs_of_pos (inv_pos.mpr hr)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ p.rho)).trans
        (hu.trans hb)
  suffices p.ball ⊆ {y : X | |y 5-y 4| ≤ B} from this hw
  apply closedConvexHull_min
  · intro y hy
    rcases hy with h|h
    · exact atom y h
    · have hy' := atom (-y) h
      simp only [Pi.neg_apply,neg_sub_neg,abs_sub_comm (y 4)] at hy'
      exact hy'
  · intro a ha b hb' r s hr hs hrs
    change |a 5-a 4| ≤ B at ha
    change |b 5-b 4| ≤ B at hb'
    change |r*a 5+s*b 5-(r*a 4+s*b 4)| ≤ B
    rw [show r*a 5+s*b 5-(r*a 4+s*b 4) = r*(a 5-a 4)+s*(b 5-b 4) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg hr,abs_of_nonneg hs]
    linarith only [mul_le_mul_of_nonneg_left ha hr,mul_le_mul_of_nonneg_left hb' hs,
      congrArg (fun u => u*B) hrs]
  · exact isClosed_le (by fun_prop) continuous_const

def correction (k : Nine.Rates) (w : X) : X :=
  ((w 5-w 4)/amplification k) • Success.Shape.pureC

theorem Config.correction_safe (q : Config k) :
    Flow.Safe q.shape.ball (fun w => correction k w-w) := by
  refine ⟨1,one_pos,fun w hw => ?_⟩
  simp only [one_smul,add_sub_cancel]
  apply q.shape.member
  unfold correction
  rw [q.shape.scale,abs_div,abs_of_pos (zero_lt_one.trans_le (amp_ge q.pos))]
  exact (mul_le_of_le_one_right (div_nonneg (abs_nonneg _) (zero_le_one.trans (amp_ge q.pos))) q.shape.pure_cost).trans
    ((div_le_one (zero_lt_one.trans_le (amp_ge q.pos))).mpr (q.regulator hw))

def shifted (k : Nine.Rates) (x y : Species) (u : ℝ) : X →L[ℝ] X :=
  Nine.secant k x y - u • ContinuousLinearMap.id ℝ X

theorem Config.shift_safe (q : Config k) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) {r : ℝ} (hr : 0 ≤ r)
    (hv : q.v = k 5*x 3+r) (y : Species) (hy : 0 ≤ y) :
    Flow.Safe q.shape.ball (shifted k x y (r*amplification k)) := by
  have ja : k 7 ≤ k 0 := by linarith [q.test.supply,q.pos 10]
  have h := q.base_safe (mul_pos (q.pos 8) (hx.1 6)).le
    (capture q.pos hm hx ja q.test.flux)
  have h₀ := (q.shape.safe q.test.small 0).scale (mul_nonneg (q.pos 5).le (hy 4))
  have h₂ := (q.shape.safe q.test.small 2).scale (mul_nonneg (q.pos 8).le (hy 0))
  have h₃ := q.correction_safe.scale (mul_nonneg hr (zero_le_one.trans (amp_ge q.pos)))
  have he : (shifted k x y (r*amplification k) : X → X) =
      adjusted k (k 8*x 6) q.v + (k 5*y 4) • (fun w => projection 0 w - w) +
        (k 8*y 0) • (fun w => projection 2 w - w) +
        (r*amplification k) • (fun w => correction k w-w) := by
    funext w
    change Nine.secant k x y w - (r*amplification k) • w =
      adjusted k (k 8*x 6) q.v w + (k 5*y 4) • (update 0 w - w) +
        (k 8*y 0) • (update 2 w - w) +
        (r*amplification k) • (correction k w-w)
    rw [Nine.secant,frozen_apply,hv]
    have hb := zero_lt_one.trans_le (amp_ge q.pos)
    ext i
    fin_cases i <;> simp [Nine.base,adjusted,update,vec,correction,Success.Shape.pureC] <;>
      simp only [Matrix.vecHead,Matrix.vecTail] <;> field_simp <;> ring!
  rw [he]
  exact Flow.Safe.add q.shape.cv
    (Flow.Safe.add q.shape.cv (Flow.Safe.add q.shape.cv h h₀) h₂) h₃

#print axioms Config.regulator
#print axioms Config.shift_safe
end
end GlobalEnvZ.Chemical
