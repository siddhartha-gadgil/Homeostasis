import NetJointStockNormalized
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}

open Critical.Filters

theorem rescale {a b : ℝ} (hk : ∀ i, 0 < k i) (hb : 0 < b) (ha : 0 < a)
    (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m) (hy : m = 0 → Growth.Y (bind k b a) < R)
    (st : ClassGlobal (bind k (b/a) 1) m (a*E) (a*R)) :
    ClassGlobal (bind k b a) m E R := by
  have hj := bind_pos hk hb ha
  apply class_global hj he hr hm hy
  intro S hs hw
  obtain ⟨z,_,_,_,hu,_⟩ := st
  have adm (x : Species) (hx : x ∈ S) : admissible m (a*E) (a*R) (a • x) := by
    have hn := hs.nonneg x hx
    refine ⟨fun i => mul_nonneg ha.le (hn i),?_⟩
    intro h
    subst m
    have tx := hs.totals x hx
    have h0 := Core.adp hj he hs x hx (hw rfl x hx)
    have e : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
    refine ⟨?_,Or.inr (mul_lt_mul_of_pos_left (by linarith [hn 1,hn 2,hn 5,hn 7] : x 3 < E) ha)⟩
    have r : x 4+x 5+x 6+x 7 = R := congrFun tx 1
    rw [← e,← r]
    ext i
    fin_cases i <;> simp [envzCons]
  have eq (x : Species) (hx : x ∈ S) : a • x = z := by
    by_contra ne
    have hp := dist_pos.mpr ne
    obtain ⟨T,_,ht⟩ := hu ((fun u => a • u) '' S)
      (hs.compact.image (by fun_prop)) (by rintro _ ⟨u,hz,rfl⟩; exact adm u hz) _ hp
    obtain ⟨g,hg,cl,dg⟩ := hs.lift x hx
    have path (t : ℝ) (_ : 0 ≤ t) : HasDerivAt (fun s => a • g (s-T))
        (velocity (bind k (b/a) 1) m (a*E) (a*R) (a • g (t-T))) t := by
      rw [scale_field k b m E R ha]
      refine HasDerivAt.const_smul (f := fun s => g (s-T)) a ?_
      simpa only [Function.comp_def,one_smul] using!
        (dg (t-T)).scomp t ((hasDerivAt_id' t).sub_const T)
    have hh := ht (fun s => a • g (s-T)) ⟨_,cl _,rfl⟩ path T le_rfl
    rw [sub_self,hg] at hh
    exact (lt_irrefl _) hh
  exact fun x hx y hy => smul_right_injective _ ha.ne' ((eq x hx).trans (eq y hy).symm)

#print axioms rescale
end JointStock
end
end GlobalEnvZ.Crossing.Net
