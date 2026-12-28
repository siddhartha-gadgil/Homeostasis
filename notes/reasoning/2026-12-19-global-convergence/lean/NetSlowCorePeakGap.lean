import NetSlowCoreClipped
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

def cornerOK (p ε : ℝ) (u : Species) :=
  0 ≤ u 0+p ∧ -ε ≤ u 6 ∧ -ε ≤ Cut.total u ∧ (u 0+p)*u 6 ≤ ε

def peakOK (k : Nine.Rates) (ε m p : ℝ) (u v : Species) :=
  cornerOK p ε u ∧ cornerOK p ε v ∧ mag5 v = 1 ∧
  tiltedEnergy k p v ≤ tiltedEnergy k p u ∧
  decay k m p u ≤ (k 10*|response k u|+weight3 k*p)*ε

abbrev Peaks := ℝ × ℝ × ℝ × Species × Species

def peakBox (k : Nine.Rates) (d B : ℝ) : Set Peaks :=
  (Icc 0 1 ×ˢ Icc 0 B ×ˢ Icc d 2 ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) ∩
    {x | peakOK k x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2}

set_option maxHeartbeats 1200000 in
theorem peak_compact (k : Nine.Rates) (d B : ℝ) : IsCompact (peakBox k d B) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod
    (isCompact_Icc.prod isCompact_Icc)))).inter_right
  simp only [peakOK,cornerOK,ofPred_and,mag5,size,tiltedEnergy,decay,chain,
    loss3,response,mobile,Cut.total]
  repeat' first | apply IsClosed.inter | apply isClosed_le | apply isClosed_eq
  all_goals fun_prop

theorem peak_gap (hk : ∀ i, 0 < k i) (pd : 0 < d) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ m ∈ Icc (0:ℝ) B, ∀ p ∈ Icc d (2:ℝ),
      ∀ u ∈ Icc (-1:Species) 1, ∀ v ∈ Icc (-1:Species) 1, ¬ peakOK k ε m p u v := by
  rcases (peakBox k d B).eq_empty_or_nonempty with empty|ne
  · refine ⟨1,zero_lt_one,le_rfl,?_⟩
    intro m hm p hp u hu v hv h
    have e : ((1,m,p,u,v) : Peaks) ∈ peakBox k d B :=
      ⟨⟨⟨zero_le_one,le_rfl⟩,hm,hp,hu,hv⟩,h⟩
    rw [empty] at e
    exact e
  obtain ⟨⟨r,m,p,u,v⟩,⟨⟨hr,hm,hp,hu,hv⟩,h⟩,mx⟩ :=
    (peak_compact k d B).exists_isMinOn ne continuous_fst.continuousOn
  have pr : 0 < r := by
    rcases (show 0 ≤ r from hr.1).eq_or_lt with e|e
    · subst r
      change peakOK k 0 m p u v at h
      simp only [peakOK,cornerOK,neg_zero,mul_zero] at h
      obtain ⟨⟨a,_,b,c⟩,⟨_,y,t,z⟩,mag,le,dec⟩ := h
      have pp : 0 < p := pd.trans_le hp.1
      have q := decay_zero hk hm.1 pp b a c dec
      exact False.elim (zero_ne_one ((energy_zero pp v t y z hk (le.trans q)).symm.trans mag))
    exact e
  refine ⟨r/2,half_pos pr,(half_lt_self pr).le.trans hr.2,?_⟩
  intro i hi j hj a ha b hb ok
  have mem : ((r/2,i,j,a,b) : Peaks) ∈ peakBox k d B :=
    ⟨⟨⟨(half_pos pr).le,(half_lt_self pr).le.trans hr.2⟩,hi,hj,ha,hb⟩,ok⟩
  exact (half_lt_self pr).not_ge (mx mem)

#print axioms peak_gap

end
end GlobalEnvZ.Crossing.Net.SlowCore
