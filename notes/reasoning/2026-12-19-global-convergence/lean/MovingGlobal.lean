import MovingSafe
import DeliveryGlobal

namespace GlobalEnvZ.Priced.Moving
open Nine Flow Set Delivery LeanTheory.CRN.Design
open Equal (rates)
open Generated (frame complete)
noncomputable section

variable {L G J I b l m E R : ℝ} {x : Species}

theorem remainder (hj : 2 ≤ J) (hi : 0 ≤ I) (hg : I ≤ (G-1)*(J-1)) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a+b*((2/J)/2) = G-1 ∧ b*(1-(2/J)/2) = I := by
  have h : 0 < J-1 := by linarith
  have hp : 0 < J := by linarith
  have r := (div_le_iff₀ h).mpr hg
  refine ⟨G-1-I/(J-1),I+I/(J-1),sub_nonneg.mpr r,by positivity,?_,?_⟩ <;>
    field_simp <;> ring

theorem high (hl : 0 ≤ L) (hj : 2 ≤ J) (hi : 0 ≤ I)
    (hg : I ≤ (G-1)*(J-1)) : Nonempty (Control L J G I) := by
  have hp : 0 < J := by linarith
  have hs : 2/J ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hp).mpr hj⟩
  have hb := frame.body (2/J) complete (by change 390 ≤ 394; norm_num)
    (by change 0 < 390; norm_num) Generated.axes
  have ok := frame.safe complete hb hs hj (mul_div_cancel₀ 2 hp.ne')
  refine ⟨⟨_,hb,ok 0 (by norm_num),ok 1 (by norm_num),?_,fun _ => ok 6 (by norm_num)⟩⟩
  have ha : Safe (frame.ball (2/J)) (drift 0 J 1 0) := ok 4 (by norm_num)
  have ht : Safe (frame.ball (2/J)) (drift 1 J 1 0) := ok 5 (by norm_num)
  let t := min L 1
  have h₀ : 0 ≤ t := le_min hl zero_le_one
  have h₁ : 0 ≤ 1-t := sub_nonneg.mpr (min_le_right _ _)
  have base : Safe (frame.ball (2/J)) (drift t J 1 0) := by
    convert Safe.add hb.cv (ha.scale h₁) (ht.scale h₀) using 1
    funext x
    ext k
    fin_cases k <;> simp [drift,B,Z,P,vec,-mul_eq_zero] <;> ring!
  obtain ⟨a,b,pa,pb,ea,eb⟩ := remainder hj hi hg
  have hP : Safe (frame.ball (2/J)) P := ok 2 (by norm_num)
  have hG : Safe (frame.ball (2/J)) (((2/J)/2) • P+(1-(2/J)/2) • U) := ok 3 (by norm_num)
  convert Safe.add hb.cv base (Safe.add hb.cv (hP.scale pa) (hG.scale pb)) using 1
  change drift t J G I = _
  rw [smul_add,smul_smul,smul_smul,← add_assoc (a • P),← add_smul,ea,eb]
  unfold drift
  module

theorem control (hl : 0 ≤ L) (hl' : J ≤ 2 → L ≤ 1) (hg : 0 ≤ G)
    (hj : 1 ≤ J) (hi : 0 ≤ I) : Nonempty (Control L J G I) := by
  by_cases h : Region J G I
  · exact Delivery.choose hl hl' hg hj hi h
  unfold Region at h
  push Not at h
  exact high hl h.1.le hi h.2.1.le

theorem every_transfer (hb : 0 < b) (hi : 0 < I) (hj : 1 ≤ J) (hl : 0 < l)
    (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hy : m = 0 → Growth.Y (rates b I J l) < R) :
    ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧ envzCons x = ![E,R] ∧
      Chemical.Stable (rates b I J l) m E R x ∧
      Decay (rates b I J l) m E R (loss (l*x 6)) x ∧ (0 < m → loss (l*x 6) < m) := by
  have hp := Equal.pos hb hi (zero_lt_one.trans_le hj) hl
  obtain ⟨x,hx,tx⟩ : ∃ x, Growth.PositiveSteady (rates b I J l) m E R x ∧
      envzCons x = ![E,R] := by
    rcases hm.eq_or_lt with h|h
    · subst m
      exact closed_exists (witnessOfBody hp (Case0.cert.body (L := 0) ⟨le_rfl,zero_le_one⟩)) he (hy rfl)
    · obtain ⟨x,hx⟩ := Growth.equilibrium_exists hp h he hr
      exact ⟨x,hx,Critical.equilibrium_totals h x hx.2⟩
  obtain ⟨p⟩ := control (mul_pos hl (hx.1 6)).le (capture_bound hm hx).1
    (mul_pos hb (hx.1 4)).le hj hi.le
  exact ⟨x,hx,tx,of_control hb hi hj hl hm he hr hx tx p⟩

#print axioms every_transfer
end
end GlobalEnvZ.Priced.Moving
