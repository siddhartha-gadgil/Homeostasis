import ResidenceSerialExact
import ResidenceSerialTest
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

theorem lower_time {d q u : ℝ} (hu : 0 < u) (h : u < d) (t : d < travel u)
    (p : 0 < q) (e : d < travel q) :
    ∃ v, 0 < v ∧ v < d ∧ d < travel v ∧ v < q := by
  by_cases b : u < q
  · exact ⟨u,hu,h,t,b⟩
  have a : Continuous travel := by unfold travel; fun_prop
  obtain ⟨v,hv,eq⟩ := intermediate_value_Icc p.le a.continuousOn
    (show (d+travel q)/2 ∈ Set.Icc (travel 0) (travel q) from
      ⟨by norm_num [travel]; unfold travel at e; linarith,by linarith⟩)
  obtain ⟨l,r⟩ := hv
  have vp : 0 < v := by
    by_contra! f
    rw [le_antisymm f l] at eq
    norm_num [travel] at eq
    unfold travel at e
    linarith
  have vq : v < q := lt_of_le_of_ne r (by intro w; rw [w] at eq; linarith)
  exact ⟨v,vp,by linarith,by linarith,vq⟩

theorem sharp_delay (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hw : Growth.PositiveSteady k m W Z w)
    (det : x 5*z 7 ≠ z 5*x 7) (hy : x 6 ≠ z 6)
    (rank : rankTest (panel E R x) (panel U V z) (panel W Z w) ≠ 0)
    (s : ℝ) (hs : 0 < s) :
    serialTest (panel E R x) (panel U V z) (panel W Z w) s ↔
      ∀ l, (∀ i, 0 < l i) → preserves k l m → 1 ≤ m*s*delay l := by
  have aux : ∀ l, (∀ i, 0 < l i) → preserves k l m →
      transferTime (panel E R x) (panel U V z) = m/l 7 ∧
      (serialTest (panel E R x) (panel U V z) (panel W Z w) s → 1 ≤ m*s*delay l) := by
    intro l hl h
    obtain ⟨a,ha,ea⟩ := h hx
    obtain ⟨b,hb,eb⟩ := h hz
    obtain ⟨c,hc,ec⟩ := h hw
    obtain ⟨aa,ab,ac⟩ := panel_same ea
    obtain ⟨ba,bb,bc⟩ := panel_same eb
    have id := identify hl hm ha hb hc (by rwa [aa,ab,ba,bb]) (by rwa [ac,bc])
      (by rwa [ea,eb,ec])
    rw [← ea,← eb,← ec]
    exact ⟨(serial_data hl hm ha id).1,serial_delay hl hm ha id hs⟩
  refine ⟨fun t l hl h => (aux l hl h).2 t,?_⟩
  intro all
  by_contra fail
  simp only [serialTest,not_or,not_le] at fail
  have d := exact_time hk hm hx hz hw det hy rank
  obtain ⟨p,h,t⟩ := (d (atpTime k m)).mp ⟨k,hk,rfl,fun _ _ _ e => ⟨_,e,rfl⟩⟩
  obtain ⟨v,vp,vd,vt,vq⟩ := lower_time p h t fail.1 fail.2
  obtain ⟨l,hl,rfl,pr⟩ := (d v).mpr ⟨vp,vd,vt⟩
  rw [(aux l hl pr).1] at vq
  have lt := (lt_div_iff₀ hs).mp (lt_sub_iff_add_lt.mp vq)
  have bad := all l hl pr
  rw [delay,mul_comm m s,mul_assoc,mul_add,mul_one_div] at bad
  unfold atpTime at lt
  linarith only [lt,bad]

#print axioms lower_time
#print axioms sharp_delay
end
end GlobalEnvZ.Residence
