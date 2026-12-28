import NetSlowCoreBoundaryBand
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor

abbrev Record := (Robust.Params × Species) × Species

def assemble (u : Record) : Point :=
  ((u.1.1.1,u.1.1.2.1,u.1.1.2.2.1,u.1.1.2.2.2,u.1.2),u.2)

theorem assemble_cont : Continuous assemble := by unfold assemble; fun_prop

def floorW (q : Robust.Params) := min (q.2.2.2 - Growth.Y q.1) (q.2.2.1 + q.2.2.2)

structure Witness (q : Robust.Params) (p x : Species) : Prop where
  bad : ¬safe q
  ref : p ∈ pool q.2.2.1 q.2.2.2
  eq : Robust.field q p = 0
  pw : floorW q ≤ Critical.W q.1 p
  state : x ∈ pool q.2.2.1 q.2.2.2
  xw : floorW q ≤ Critical.W q.1 x
  core : ∃ S, Robust.core q S ∧ p ∉ S ∧ x ∈ S

def records (D : Set Robust.Params) : Set Record :=
  {u | u.1.1 ∈ D ∧ Witness u.1.1 u.1.2 u.2}

theorem records_compact {D : Set Robust.Params} (hc : IsCompact D) :
    IsCompact (closure (records D)) := by
  obtain ⟨M,b⟩ := hc.exists_bound_of_continuousOn
    (f := fun q : Robust.Params => q.2.2.1 + q.2.2.2) (by fun_prop)
  let B := Icc (0 : Species) (fun _ => M)
  have cb : IsCompact B := isCompact_Icc
  have sub (q : Robust.Params) (hq : q ∈ D) : pool q.2.2.1 q.2.2.2 ⊆ B := by
    intro y hy
    have a := species_bound _ _ _ hy.2 hy.1
    exact ⟨a.1,fun i => (a.2 i).trans ((le_abs_self _).trans (b q hq))⟩
  have c := (hc.prod cb).prod cb
  apply c.of_isClosed_subset isClosed_closure
  apply closure_minimal _ c.isClosed
  rintro ⟨⟨q,p⟩,x⟩ ⟨hq,w⟩
  exact ⟨⟨hq,sub q hq w.ref⟩,sub q hq w.state⟩

theorem floor_ref (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hp : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R]) :
    floorW (k,m,E,R) ≤ Critical.W k p := by
  have c : Critical.Core k m E R {p} := by
    refine ⟨isCompact_singleton,by simpa,by simpa using (fun i => (hp.1 i).le : ∀ i, 0 ≤ p i),?_⟩
    intro y hy
    obtain rfl : y = p := hy
    refine ⟨fun _ => y,rfl,fun _ => rfl,?_⟩
    intro t
    rw [show velocity k m E R y = 0 from funext hp.2]
    exact hasDerivAt_const _ _
  apply barrier hk hm he c _ p rfl
  intro _ y hy
  obtain rfl : y = p := hy
  have a := (Critical.lower hk y (fun i => (hp.1 i).le)).2
  exact lt_of_lt_of_le (by linarith only [hp.1 0,hp.1 1,hp.1 4,hp.1 5,hp.1 7,mul_pos (Critical.coeff hk).2.1 (hp.1 2)]) a

#print axioms records_compact
#print axioms floor_ref

end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
