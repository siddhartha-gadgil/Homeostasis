import ResidenceSerialSwap
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def preserves (k l : Fin 11 → ℝ) (m : ℝ) : Prop :=
  ∀ ⦃E R : ℝ⦄ ⦃x : State⦄, Growth.PositiveSteady k m E R x →
    ∃ y, Growth.PositiveSteady l m E R y ∧ panel E R y = panel E R x

theorem realize_time {u : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hu : 0 < u) (lo : u < spanTime k m) (hi : spanTime k m < travel u) :
    ∃ l, (∀ i, 0 < l i) ∧ atpTime l m = u ∧ preserves k l m := by
  let r := Real.sqrt (spanTime k m-u)
  have hr : 0 < r := Real.sqrt_pos.mpr (sub_pos.mpr lo)
  have he : r^2 = spanTime k m-u := Real.sq_sqrt (sub_pos.mpr lo).le
  have hd : spanTime k m = u+r^2 := by linarith
  have h : 2*r < u := by
    by_contra! e
    unfold travel at hi
    linarith only [hi,he,mul_nonneg (sub_nonneg.mpr e) (add_pos (by positivity : 0 < 2*r) hu).le]
  obtain ⟨pos,eq⟩ := swap_rates hk hm hr h hd
  exact ⟨_,pos,eq,fun _ _ _ hx => ⟨_,swap_steady hk hm hr h hd hx⟩⟩

theorem panel_same {y : State} (e : panel E R y = panel E R x) :
    y 5 = x 5 ∧ y 7 = x 7 ∧ y 6 = x 6 := by
  have f : y 6+y 7 = x 6+x 7 := congrArg (fun p => p.data.P) e
  have h : y 7 = x 7 := congrArg (fun p => p.data.h) e
  exact ⟨congrArg (fun p => p.data.c) e,h,by linarith⟩

theorem exact_time (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hw : Growth.PositiveSteady k m W Z w)
    (det : x 5*z 7 ≠ z 5*x 7) (hy : x 6 ≠ z 6)
    (rank : rankTest (panel E R x) (panel U V z) (panel W Z w) ≠ 0) (u : ℝ) :
    let d := panelTime (panel E R x) (panel U V z) (panel W Z w)
    (∃ l, (∀ i, 0 < l i) ∧ atpTime l m = u ∧ preserves k l m) ↔
      0 < u ∧ u < d ∧ d < travel u := by
  dsimp only
  constructor
  · rintro ⟨l,hl,rfl,h⟩
    obtain ⟨a,ha,ea⟩ := h hx
    obtain ⟨b,hb,eb⟩ := h hz
    obtain ⟨c,hc,ec⟩ := h hw
    obtain ⟨aa,ab,ac⟩ := panel_same ea
    obtain ⟨ba,bb,bc⟩ := panel_same eb
    have id := identify hl hm ha hb hc (by rwa [aa,ab,ba,bb]) (by rwa [ac,bc])
      (by rwa [ea,eb,ec])
    rw [← ea,← eb,← ec,span_reading hl hm ha id]
    exact ⟨mul_pos hm (div_pos (add_pos (add_pos (hl 2) (hl 3)) (hl 4))
      (mul_pos (hl 2) (hl 4))),span_range hl hm⟩
  rw [span_reading hk hm hx (identify hk hm hx hz hw det hy rank)]
  exact fun ⟨h,a,b⟩ => realize_time hk hm h a b

#print axioms realize_time
#print axioms panel_same
#print axioms exact_time
end
end GlobalEnvZ.Residence
