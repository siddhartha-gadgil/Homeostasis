import VariationMass
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}
namespace Model
variable (q : Model k E R (region m E R)) {ι : Type} [Fintype ι]

open Sensor

private theorem bounded_decay {I : Type} (a : I → ℝ) (s : I → I)
    {r B : ℝ} (hr : 0 < r) (lt : r < 1) (bd : ∀ i, a i ≤ B)
    (step : ∀ i, a i = r * a (s i)) (j : I) : a j ≤ 0 := by
  have h : BddAbove (range a) := ⟨B, by rintro _ ⟨i,rfl⟩; exact bd i⟩
  let M := sSup (range a)
  have ub (i) : a i ≤ M := le_csSup h (mem_range_self i)
  have bound : M ≤ r * M := by
    apply csSup_le ⟨a j,mem_range_self _⟩
    rintro _ ⟨i,rfl⟩
    rw [step i]
    exact mul_le_mul_of_nonneg_left (ub _) hr.le
  exact (ub j).trans (by nlinarith)

theorem restriction (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x : ℤ → Species} {z : ℤ → Covector Species} (a : q.Adjoint S x z) :
    ∃ v : Species, envzCons v = 0 ∧ z 0 v ≠ 0 := by
  by_contra! kill
  let r := Real.exp (-m)
  have pos : 0 < r := Real.exp_pos _
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have back (i : ℤ) (u : Species) :
      ∃ v, envzCons u = r • envzCons v ∧ z (i+1) u = z i v := by
    obtain ⟨v,rfl⟩ := q.move_onto 1 (x i) u
    obtain ⟨mem,_,_,_,rel⟩ := a.2 i
    exact ⟨v,q.move_totals hk he hr (in_initial hk hm he hr h.1 no _ mem) v,
      by rw [q.move_deriv]; exact (rel v).symm⟩
  have zero (n : ℕ) : ∀ v, envzCons v = 0 → z n v = 0 := by
    induction n with
    | zero => simpa using kill
    | succ n ih =>
      intro u hu
      obtain ⟨v,e,b⟩ := back (n:ℤ) u
      rw [Nat.cast_succ,b]
      exact ih v ((smul_eq_zero.mp (e.symm.trans hu)).resolve_left pos.ne')
  have recu (n : ℕ) (u : Species) : z n u = r * z (n+1) u := by
    obtain ⟨v,e,b⟩ := back (n:ℤ) u
    have d := zero n (u-r • v) (by rw [map_sub,map_smul,e,sub_self])
    rw [map_sub,map_smul,smul_eq_mul,sub_eq_zero] at d
    rw [b,d]
  apply a.1
  apply ContinuousLinearMap.ext
  intro u
  have d := bounded_decay (fun n : ℕ => ‖z n u‖) Nat.succ pos lt
    (fun n => ((z n).le_opNorm u).trans
      (mul_le_of_le_one_left (norm_nonneg u) (a.2 n).2.1))
    (fun n => by rw [recu n u,norm_mul,Real.norm_eq_abs,abs_of_pos pos,Nat.cast_succ]) 0
  simpa using d

#print axioms restriction

theorem class_tangent (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (h : invariant k m E R S) (no : ∀ x ∈ S, velocity k m E R x ≠ 0)
    {x v : ℤ → Species} {τ : ℤ → ℝ} (a : q.NormalChain S x v τ) (i : ℤ) :
    envzCons (v i) = 0 := by
  have mass (j) : envzCons (velocity k m E R (x j)) = 0 := by
    obtain ⟨y,hy,my,dy⟩ := h.1.lift _ (a.2 j).1
    have f : ∀ t, envzCons (y t) = ![E,R] := by
      intro t
      exact h.1.totals _ (my t)
    let C := envzCons.toContinuousLinearMap
    have d := C.hasFDerivAt.comp_hasDerivAt 0 (dy 0)
    have e : C ∘ y = fun _ => ![E,R] := funext f
    rw [e,hy] at d
    exact d.unique (hasDerivAt_const _ _)
  let r := Real.exp (-m)
  have pos : 0 < r := Real.exp_pos _
  have lt : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have step (j : ℤ) : envzCons (v (j+1)) = r • envzCons (v j) := by
    obtain ⟨mem,_,_,_,_,rel⟩ := a.2 j
    rw [rel,map_add,map_smul,mass,smul_zero,add_zero,← q.move_deriv]
    exact q.move_totals hk he hr (in_initial hk hm he hr h.1 no _ mem) (v j)
  let C := envzCons.toContinuousLinearMap
  have bd (j) : ‖envzCons (v j)‖ ≤ ‖C‖ :=
    (C.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg _) (a.2 j).2.1)
  apply norm_le_zero_iff.mp
  apply bounded_decay _ (fun j => j-1) pos lt bd _ i
  intro j
  have e := step (j-1)
  rw [sub_add_cancel] at e
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos pos]

#print axioms class_tangent

end Model
end
end GlobalEnvZ.Variation
