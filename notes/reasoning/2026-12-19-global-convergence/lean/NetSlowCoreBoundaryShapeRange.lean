import NetSlowCoreBoundaryShape
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight
open Critical Sensor
variable {D : Set Robust.Params}

abbrev Base := Robust.Params × Species

def rests (D : Set Robust.Params) : Set Base :=
  {u | u.1 ∈ D ∧ u.1.2.1 = 0 ∧ u.2 ∈ pool u.1.2.2.1 u.1.2.2.2 ∧ Robust.field u.1 u.2 = 0}

theorem compact_rests (hc : IsCompact D) : IsCompact (rests D) := by
  obtain ⟨M,b⟩ := hc.exists_bound_of_continuousOn
    (f := fun q : Robust.Params => q.2.2.1 + q.2.2.2) (by fun_prop)
  have c : Continuous (fun u : Base => ![u.1.2.2.1,u.1.2.2.2]) := by
    apply continuous_pi
    intro i
    fin_cases i <;> simp <;> fun_prop
  apply (hc.prod (isCompact_Icc (a := (0:Species)) (b := fun _ => M))).of_isClosed_subset
  · exact (hc.isClosed.preimage continuous_fst).inter
      ((isClosed_eq (by fun_prop) continuous_const).inter
        (((isClosed_le continuous_const continuous_snd).inter
          (isClosed_eq (envzCons.continuous_of_finiteDimensional.comp continuous_snd) c)).inter
            (isClosed_eq Robust.field_cont continuous_const)))
  rintro ⟨q,x⟩ ⟨h,_,hx,_⟩
  have a := species_bound _ _ _ hx.2 hx.1
  exact ⟨h,a.1,fun i => (a.2 i).trans ((le_abs_self _).trans (b q h))⟩

theorem shape_cont (u : Base) (hk : ∀ i, 0 < u.1.1 i) (hd : 0 < u.2 3) (i : Fin 8) :
    ContinuousAt (fun w : Base => shape w.1.1 (w.2 3) i) u := by
  have l := mul_pos (hk 5) hd
  fin_cases i <;> simp [shape] <;> fun_prop (disch := first | exact l.ne' | exact (hk _).ne')

theorem slope_bound (hc : IsCompact D) (hv : ∀ q ∈ D, legal q) (i j : Fin 8) :
    ∃ K > (0:ℝ), ∀ {k : Nine.Rates} {E R : ℝ} {x : Species}, (k,0,E,R) ∈ D →
      x ∈ pool E R → velocity k 0 E R x = 0 → |shape k (x 3) i / shape k (x 3) j| ≤ K := by
  let g := fun u : Base => shape u.1.1 (u.2 3) i / shape u.1.1 (u.2 3) j
  have c : ContinuousOn g (rests D) := by
    rintro ⟨⟨k,m,E,R⟩,x⟩ ⟨h,e,hx,v⟩
    change m = 0 at e
    subst m
    obtain ⟨hk,_,he,_⟩ := hv _ h
    have d := donor_pos hk he hx v
    exact ((shape_cont _ hk d i).div (shape_cont _ hk d j) (nonzero hk d j)).continuousWithinAt
  obtain ⟨K,b⟩ := (compact_rests hc).exists_bound_of_continuousOn c
  exact ⟨max 1 K,lt_max_of_lt_left one_pos,fun {k E R x} h hx v =>
    (b ((k,0,E,R),x) ⟨h,rfl,hx,v⟩).trans (le_max_right _ _)⟩

end Eight
#print axioms Eight.slope_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
