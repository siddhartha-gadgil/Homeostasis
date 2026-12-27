import VariationTime
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

theorem sampled {x : ℤ → Species} {z : ℤ → Covector Species}
    (a : q.Adjoint S x z) (i : ℤ) :
    q.move i (x 0) = x i ∧ q.pull (x 0) (z 0) i = z i := by
  have succ (j : ℤ) : q.move 1 (x j) = x (j+1) ∧ q.pull (x j) (z j) 1 = z (j+1) := by
    obtain ⟨_,_,eq,_,rel⟩ := a.2 j
    refine ⟨eq.symm,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,hw⟩ := q.move_onto 1 (x j) v
    change q.push 1 (x j) w = v at hw
    rw [← hw,q.pairing_const]
    exact (rel w).trans (congrArg (z (j+1)) (q.move_deriv 1 (x j) w).symm)
  have pred (j : ℤ) : q.move (-1) (x j) = x (j-1) ∧ q.pull (x j) (z j) (-1) = z (j-1) := by
    obtain ⟨mx,mz⟩ := succ (j-1)
    rw [sub_add_cancel] at mx mz
    rw [← mx,← mz,← q.pull_add,← q.move_add,neg_add_cancel]
    simp [move,pull]
  induction i using Int.induction_on with
  | zero => simp [move,pull]
  | succ i ih =>
    rw [Int.cast_add,Int.cast_one,add_comm (↑(i:ℤ) : ℝ),q.move_add,q.pull_add,ih.1,ih.2]
    exact succ _
  | pred i ih =>
    rw [Int.cast_sub,Int.cast_one,sub_eq_add_neg,add_comm (↑(-(i:ℤ)) : ℝ),q.move_add,q.pull_add,ih.1,ih.2]
    exact pred _

#print axioms sampled

theorem pull_bound {x : ℤ → Species} {z : ℤ → Covector Species}
    (h : IsCompact S) (a : q.Adjoint S x z) (mem : ∀ t, q.move t (x 0) ∈ S) :
    ∃ B : ℝ, ∀ t : ℝ, ‖q.pull (x 0) (z 0) t‖ ≤ B := by
  obtain ⟨B,b⟩ := ((isCompact_Icc (a := (-1:ℝ)) (b := 0)).prod h).exists_bound_of_continuousOn
    q.push_regular.continuous.continuousOn
  refine ⟨B,fun t => ?_⟩
  let i := ⌊t⌋
  let s := t - (i:ℝ)
  have eq : s + i = t := sub_add_cancel _ _
  have hs : -s ∈ Icc (-1:ℝ) 0 := by
    unfold s i
    constructor <;> linarith [Int.floor_le t,Int.lt_floor_add_one t]
  rw [← eq,q.pull_add,(q.sampled a i).2,pull,← q.move_add,eq]
  apply (ContinuousLinearMap.opNorm_comp_le _ _).trans
  exact (mul_le_of_le_one_left (norm_nonneg _) (a.2 i).2.1).trans
    (b (-s,q.move t (x 0)) ⟨hs,mem t⟩)

theorem physical (hm : 0 < m) (h : invariant k m E R S) {x : Species} (hx : x ∈ S)
    (t : ℝ) : q.move t x ∈ S ∧
      HasDerivAt (fun s => q.move s x) (velocity k m E R (q.move t x)) t := by
  obtain ⟨u,hu,mu,du⟩ := h.1.lift _ hx
  have mem (s) : (m,u s) ∈ region m E R := by
    have b := species_bound E R _ (h.1.totals _ (mu s)) (h.1.nonneg _ (mu s))
    exact ⟨⟨hm.le,(lt_add_one _).le⟩,b.1,fun i => (b.2 i).trans (by linarith)⟩
  have eq : (fun s => q.move s x) = u := by
    funext s
    rw [← hu]
    exact congrArg Prod.snd (q.orbit mem du s)
  change (fun s => q.move s x) t ∈ S ∧
    HasDerivAt (fun s => q.move s x) (velocity k m E R ((fun s => q.move s x) t)) t
  rw [eq]
  exact ⟨mu t,du t⟩

#print axioms pull_bound

end Model
end
end GlobalEnvZ.Variation
