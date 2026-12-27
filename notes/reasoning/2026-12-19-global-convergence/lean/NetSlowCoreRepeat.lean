import NetSlowCoreReturn
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

theorem unrepeatable (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (sgn : Signs k m E R b g d β S) (emb : Topology.IsEmbedding (fun y : S => chart k b g d β y))
    (mem : ∀ t, x t ∈ S) (dx : ∀ t, HasDerivAt x (velocity k m E R (x t)) t)
    {a r : ℝ} (lt : a < r) (cl : x a = x r) : velocity k m E R (x a) = 0 := by
  by_contra ne
  obtain ⟨t,l,e,mn⟩ := first_hit dx ne lt cl
  apply no_loop hk hs sgn emb mem dx l e
  have step (i j : ℝ) (hi : i ∈ Ico a t) (hj : j ∈ Ico a t)
      (eq : x i = x j) (ij : i < j) : False :=
    mn (a+(j-i)) (by linarith only [ij]) (by linarith only [hi.1,hj.2])
      (return_shift hs mem dx eq a)
  intro i hi j hj eq
  exact le_antisymm (le_of_not_gt (step j i hj hi eq.symm)) (le_of_not_gt (step i j hi hj eq))

theorem global_core (hk : ∀ i, 0 < k i) (he : 0 < E) (hs : Core k m E R S)
    (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (good : Cut.ClassGlobal k m E R) : S.Subsingleton := by
  obtain ⟨p,_,_,_,att,_⟩ := good
  have ok (z) (hz : z ∈ S) : admissible m E R z := by
    refine ⟨hs.nonneg _ hz,fun e => ⟨hs.totals _ hz,Or.inr ?_⟩⟩
    subst m
    have a := Core.adp hk he hs z hz (hw rfl z hz)
    have t : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    have n := hs.nonneg z hz
    linarith only [t,a,n 1,n 2,n 5,n 7]
  have eq (y) (hy : y ∈ S) : y = p := by
    obtain ⟨w,ew,mw,dw⟩ := hs.lift y hy
    by_contra h
    obtain ⟨T,_,u⟩ := att S hs.compact ok (dist y p) (dist_pos.mpr h)
    have d (t : ℝ) (_ : 0 ≤ t) :
        HasDerivAt (fun r => w (r+ -T)) (velocity k m E R (w (t+ -T))) t := by
      simpa only [Function.comp_def,one_smul] using
        (dw (t+ -T)).scomp t ((hasDerivAt_id' t).add_const (-T))
    have q := u (fun r => w (r+ -T)) (mw _) d T le_rfl
    simp [ew] at q
  exact fun y hy z hz => (eq y hy).trans (eq z hz).symm

#print axioms unrepeatable
#print axioms global_core
end
end GlobalEnvZ.Crossing.Net.SlowCore
