import NetSlowCoreBoundaryCorner
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open LeanTheory.LimitPaths
variable {K : Set Point}

def live (K : Set Point) := (fun f : C(ℝ,Point) => f 0) '' paths K

theorem live_compact (hc : IsCompact K) : IsCompact (live K) :=
  (paths_compact hc).image (continuous_eval_const 0)

theorem live_sub : live K ⊆ K := by
  rintro _ ⟨f,hf,rfl⟩
  exact (hf 0).1

theorem live_core (hc : IsCompact K)
    (sub : ∀ x, ((k,m,E,R,p),x) ∈ K → x ∈ pool E R) :
    Critical.Core k m E R {x | ((k,m,E,R,p),x) ∈ live K} := by
  have su : {x | ((k,m,E,R,p),x) ∈ live K} ⊆ pool E R := fun x hx => sub x (live_sub hx)
  refine ⟨(pool_compact E R).of_isClosed_subset
    ((live_compact hc).isClosed.preimage (continuous_const.prodMk continuous_id)) su,
    fun _ h => (su h).2,fun _ h => (su h).1,?_⟩
  rintro x ⟨f,hf,e⟩
  have fixed (t) : (f t).1 = (k,m,E,R,p) := (hf t).2.1.trans (congrArg Prod.fst e)
  refine ⟨fun t => (f t).2,congrArg Prod.snd e,?_,?_⟩
  · intro t
    refine ⟨shift t f,?_,?_⟩
    · intro u
      refine ⟨(hf (t+u)).1,(fixed _).trans (fixed _).symm,?_⟩
      simpa only [Function.comp_def,smul_eq_mul,one_smul,one_mul] using!
        ((hf (t+u)).2.2.scomp u ((hasDerivAt_id' u).const_add t))
    change f (t+0) = _
    rw [add_zero]
    exact Prod.ext (fixed t) rfl
  intro t
  have h := (hf t).2.2
  unfold field at h
  rw [fixed t] at h
  exact h

theorem into_live (h : Critical.Core k m E R S)
    (inc : ∀ x ∈ S, ((k,m,E,R,p),x) ∈ K) (x) (hx : x ∈ S) :
    ((k,m,E,R,p),x) ∈ live K := by
  obtain ⟨z,e,mem,d⟩ := h.lift x hx
  have c : Continuous z := continuous_iff_continuousAt.mpr fun t => (d t).continuousAt
  exact ⟨⟨fun t => ((k,m,E,R,p),z t),continuous_const.prodMk c⟩,
    fun t => ⟨inc _ (mem t),rfl,d t⟩,Prod.ext rfl e⟩

#print axioms live_core
#print axioms into_live
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
