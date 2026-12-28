import NetSlowCoreDampedShape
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



abbrev DampPair := ℝ × DampShape × Species × Species

def shapeBox (l B : ℝ) : Set DampPair :=
  (Icc 0 1 ×ˢ Icc 0 (fun _ => B) ×ˢ Icc (-1) 1 ×ˢ Icc (-1) 1) ∩
    {x | shapeOK x.2.1 l x.1 x.2.2.1 x.2.2.2}

set_option maxHeartbeats 1800000 in
theorem shape_compact (l B : ℝ) : IsCompact (shapeBox l B) := by
  apply (isCompact_Icc.prod (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).inter_right
  simp only [shapeOK,ofPred_and,shapeEnergy,shapeLoss,shapeForce,mobile,Cut.total]
  repeat' first | apply IsClosed.inter | apply isClosed_le
  all_goals fun_prop

theorem shape_gap (pl : 0 < l) (B : ℝ) :
    ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ∀ j ∈ Icc (0 : DampShape) (fun _ => B),
      ∀ u ∈ Icc (-1:Species) 1, ∀ v ∈ Icc (-1:Species) 1, ¬ shapeOK j l ε u v := by
  rcases (shapeBox l B).eq_empty_or_nonempty with empty|ne
  · refine ⟨1,zero_lt_one,le_rfl,?_⟩
    intro j hj u hu v hv h
    have e : ((1,j,u,v) : DampPair) ∈ shapeBox l B :=
      ⟨⟨⟨zero_le_one,le_rfl⟩,hj,hu,hv⟩,h⟩
    rw [empty] at e
    exact e
  obtain ⟨⟨r,j,u,v⟩,⟨⟨hr,hj,_,_⟩,h⟩,mx⟩ :=
    (shape_compact l B).exists_isMinOn ne continuous_fst.continuousOn
  have pr : 0 < r := by
    rcases (show 0 ≤ r from hr.1).eq_or_lt with e|e
    · subst r
      exact False.elim (shape_zero (j := j) (u := u) (v := v) hj.1 pl h)
    exact e
  refine ⟨r/2,half_pos pr,(half_lt_self pr).le.trans hr.2,?_⟩
  intro i hi a ha b hb ok
  have mem : ((r/2,i,a,b) : DampPair) ∈ shapeBox l B :=
    ⟨⟨⟨(half_pos pr).le,(half_lt_self pr).le.trans hr.2⟩,hi,ha,hb⟩,ok⟩
  exact (half_lt_self pr).not_ge (mx mem)

#print axioms shape_gap

end
end GlobalEnvZ.Crossing.Net.SlowCore
