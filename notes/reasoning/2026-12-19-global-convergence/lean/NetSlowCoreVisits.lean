import NetSlowCoreEnergy
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open TauCeti
open scoped Interval
variable {γ : ℝ → ℂ} {a b r : ℝ} {p : ℂ}


theorem between_visits (cg : Continuous γ) (inj : Function.Injective γ)
    (pr : 0 < r) {u v : ℝ} (hu : u ≤ a) (hab : a < b) (hv : b ≤ v)
    (lu : dist (γ u) p ≤ r) (lv : dist (γ v) p ≤ r)
    (out : ∀ t ∈ Icc a b, r ≤ dist (γ t) p) :
    ∃ i j, i ≤ a ∧ b ≤ j ∧ Excursion γ i j p r := by
  let D := fun t => dist (γ t) p
  have c : Continuous D := cg.dist continuous_const
  have cp (i j : ℝ) : IsCompact (Icc i j ∩ {t | D t ≤ r}) :=
    isCompact_Icc.inter_right (isClosed_le c continuous_const)
  obtain ⟨i,⟨⟨ui,ia⟩,hi⟩,mi⟩ := (cp u a).exists_isMaxOn
    ⟨u,⟨le_rfl,hu⟩,lu⟩ continuous_id.continuousOn
  obtain ⟨j,⟨⟨bj,jv⟩,hj⟩,mj⟩ := (cp b v).exists_isMinOn
    ⟨v,⟨hv,le_rfl⟩,lv⟩ continuous_id.continuousOn
  refine ⟨i,j,ia,bj,ia.trans_lt (hab.trans_le bj),pr,inj.injOn,hi,hj,?_⟩
  rintro t ⟨it,tj⟩
  by_contra! bad
  rcases lt_or_ge t a with l|l
  · have n : ∀ᶠ s in 𝓝[>] t, D s < r ∧ s < a :=
      ((c.continuousAt.eventually (gt_mem_nhds bad)).and (gt_mem_nhds l)).filter_mono
        nhdsWithin_le_nhds
    obtain ⟨s,⟨ds,sa⟩,ts⟩ := (n.and self_mem_nhdsWithin).exists
    have ts' : t < s := ts
    have si : s ≤ i := mi (show s ∈ Icc u a ∩ {t | D t ≤ r} from
      ⟨⟨(ui.trans it).trans ts'.le,sa.le⟩,ds.le⟩)
    exact (ts'.not_ge (si.trans it))
  rcases le_or_gt t b with h|h
  · exact bad.not_ge (out t ⟨l,h⟩)
  have n : ∀ᶠ s in 𝓝[<] t, D s < r ∧ b < s :=
    ((c.continuousAt.eventually (gt_mem_nhds bad)).and (lt_mem_nhds h)).filter_mono
      nhdsWithin_le_nhds
  obtain ⟨s,⟨ds,bs⟩,st⟩ := (n.and self_mem_nhdsWithin).exists
  have st' : s < t := st
  have js : j ≤ s := mj (show s ∈ Icc b v ∩ {t | D t ≤ r} from
    ⟨⟨bs.le,st'.le.trans (tj.trans jv)⟩,ds.le⟩)
  exact st'.not_ge (tj.trans js)

theorem action_mono (cg : ContDiff ℝ 1 γ) {i j : ℝ} (ia : i ≤ a) (ab : a ≤ b) (bj : b ≤ j) :
    (∫ t in a..b, action γ t) ≤ ∫ t in i..j, action γ t := by
  have cd := (contDiff_one_iff_deriv.mp cg).2
  have c : Continuous (action γ) := ((Complex.continuous_re.comp cd).pow 2).add
    ((Complex.continuous_im.comp cd).pow 2)
  exact intervalIntegral.integral_mono_interval ia ab bj
    (Eventually.of_forall (fun t => by unfold action; positivity)) (c.intervalIntegrable _ _)

#print axioms between_visits
#print axioms action_mono
end
end GlobalEnvZ.Crossing.Net.SlowCore
