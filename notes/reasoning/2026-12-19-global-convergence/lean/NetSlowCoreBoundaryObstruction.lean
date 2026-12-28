import NetSlowCoreBoundaryBasin
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open Critical Sensor
variable {D : Set Robust.Params}

theorem failure_iff :
    ¬safe (k,m,E,R) ↔ ∃ p z, Failure k m E R p z := by
  refine ⟨?_,fun ⟨_,_,h⟩ => h.unsafe⟩
  intro bad
  unfold safe at bad
  push Not at bad
  obtain ⟨h,hy,no⟩ := bad
  obtain ⟨hk,hm,he,hr⟩ := h
  obtain ⟨p,hp,tp⟩ := steady hk hm he hr hy
  refine ⟨p,?_⟩
  by_contra fail
  apply no
  apply Cut.class_global hk he hr hm hy
  intro S c w
  have all (x) (hx : x ∈ S) : x ∈ basin k m E R p := by
    obtain ⟨z,e,mem,d⟩ := c.lift x hx
    refine ⟨z,e,?_,fun t _ => ⟨c.nonneg _ (mem t),c.totals _ (mem t),d t⟩⟩
    by_contra lim
    exact fail ⟨z,⟨⟨hk,hm,he,hr⟩,hy,hp,tp,allowed
      ⟨c.nonneg _ (mem 0),c.totals _ (mem 0)⟩ (fun a => w a _ (mem 0)),fun t _ => d t,lim⟩⟩
  have f := core_basin c (relative_trap hk hm hp tp) all
  exact fun x hx y hy' => (f x hx).trans (f y hy').symm

def params (u : Point) : Robust.Params := (u.1.1,u.1.2.1,u.1.2.2.1,u.1.2.2.2.1)

theorem params_cont : Continuous params := by unfold params; fun_prop

theorem realize (hd : (k,m,E,R) ∈ D) (bad : ¬safe (k,m,E,R)) :
    ∃ p x, ((k,m,E,R,p),x) ∈ live (bundle D) := by
  obtain ⟨p,z,h⟩ := failure_iff.mp bad
  obtain ⟨M,b⟩ := common_box k m E R h.par.2.1 {z 0} isCompact_singleton
  have ev : ∀ᶠ t in atTop, z t ∈ Icc (0:Species) (fun _ => E+M+(R+M)) :=
    (eventually_ge_atTop 0).mono fun t ht => (b _ rfl h.run.nn h.deriv _ ht).1
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_mapClusterPt_of_frequently ev.frequently
  exact ⟨p,x,into_live h.limit_core.1 (h.mem hd) x hx⟩

#print axioms failure_iff
#print axioms realize
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
