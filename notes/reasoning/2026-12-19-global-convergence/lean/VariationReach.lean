import VariationBinding
namespace GlobalEnvZ.Variation
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology TauCeti Metric
open scoped NNReal
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species}

open MeasureTheory

namespace Binding
open Projection
variable {d : Projection} {μ : Measure (d.normals k m E R S)}

theorem advance [IsProbabilityMeasure μ] (hs : IsCompact S) (a : moments μ)
    (tr : unseen μ (C-U)) (rm : unseen μ (H-A)) {v : Species}
    (hv : envzCons v = 0) (hide : unseen μ v) : unseen μ (linear k v) := by
  apply propagate hs a hv (by simp [linear]) hide
  intro u hu
  rw [jac,map_add,map_add,map_sub,map_smul,map_smul,map_smul,tr u hu,rm u hu,hide u hu]
  simp

theorem columns (k : Nine.Rates) :
    linear k A = k 0 • (Z-A) ∧ linear k U = 0 ∧
    linear k (C-U) = k 6 • (U-C) + k 7 • (Z-C) ∧
    linear k (H-A) = (k 9+k 10) • (A-H) + k 10 • U - k 0 • (Z-A) ∧
    linear k (Z-U) = k 1 • (A-Z) + k 2 • (T-Z) ∧
    linear k (k 0 • (Z-A) - k 10 • U) =
      k 0 • (linear k (Z-U) - linear k A) := by
  repeat' constructor
  all_goals
    funext i
    simp only [linear,Pi.add_apply,Pi.sub_apply,Pi.smul_apply]
    simp [A,U,C,Z,H]
  all_goals ring

#print axioms columns
theorem either_input [IsProbabilityMeasure μ] (hs : IsCompact S) (a : moments μ)
    (hk : ∀ i, 0 < k i) : ¬ (unseen μ (C-U) ∧ unseen μ (H-A)) := by
  rintro ⟨tr,rm⟩
  obtain ⟨ca,_,ct,ch,cz,cl⟩ := columns k
  have adv := @advance m E R k S d μ _ hs a tr rm
  have zu : unseen μ (Z-U) := by
    intro u hu
    have e := adv (v := C-U) (by simp) tr u hu
    have b := sub_eq_zero.mp ((u.val.2.map_sub C U).symm.trans (tr u hu))
    rw [ct,map_add,map_smul,map_smul,map_sub,map_sub,b,sub_self,smul_zero,zero_add] at e
    rw [map_sub]
    exact (smul_eq_zero.mp e).resolve_left (hk 7).ne'
  have comb : unseen μ (k 0 • (Z-A) - k 10 • U) := by
    intro u hu
    have e := adv (v := H-A) (by simp) rm u hu
    have b := sub_eq_zero.mp ((u.val.2.map_sub H A).symm.trans (rm u hu))
    rw [ch,map_sub,map_add,map_smul,map_sub,b,sub_self,smul_zero,zero_add] at e
    rw [map_sub]
    exact sub_eq_zero.mpr (sub_eq_zero.mp e).symm
  have bz := adv (v := Z-U) (by simp) zu
  have bc := adv (v := k 0 • (Z-A) - k 10 • U) (by simp) comb
  obtain ⟨u,hu⟩ := Measure.nonempty_support (μ := μ) (NeZero.ne _)
  have az := bc u hu
  rw [cl,map_smul,map_sub,bz u hu,zero_sub,ca,map_smul,map_sub] at az
  have za := sub_eq_zero.mp ((smul_eq_zero.mp (neg_eq_zero.mp
    ((smul_eq_zero.mp az).resolve_left (hk 0).ne'))).resolve_left (hk 0).ne')
  have eu := comb u hu
  rw [map_sub,map_smul,map_sub,za,sub_self,smul_zero,zero_sub,neg_eq_zero,map_smul] at eu
  have uu := (smul_eq_zero.mp eu).resolve_left (hk 10).ne'
  have zz := (sub_eq_zero.mp ((u.val.2.map_sub Z U).symm.trans (zu u hu))).trans uu
  have aa := za.symm.trans zz
  have hh := (sub_eq_zero.mp ((u.val.2.map_sub H A).symm.trans (rm u hu))).trans aa
  have cc := (sub_eq_zero.mp ((u.val.2.map_sub C U).symm.trans (tr u hu))).trans uu
  have et := bz u hu
  rw [cz,map_add,map_smul,map_sub,aa,zz,sub_zero,smul_zero,zero_add,map_smul,map_sub,zz,sub_zero] at et
  have tt := (smul_eq_zero.mp et).resolve_left (hk 2).ne'
  have zero : d.cut u.val.2 = 0 := by
    apply ContinuousLinearMap.ext
    intro v
    change u.val.2 (d.P v) = 0
    rw [expand (d.into v)]
    simp [aa,zz,tt,hh,cc,uu]
  exact one_ne_zero (u.property.2.1.symm.trans (by rw [← u.property.2.2.1,zero,norm_zero]))

#print axioms either_input

theorem visible [IsProbabilityMeasure μ] (hs : IsCompact S) (a : moments μ)
    (hk : ∀ i, 0 < k i) :
    0 < ∫ u, (u.val.2 (C-U))^2 + (u.val.2 (H-A))^2 ∂μ := by
  let := isCompact_iff_compactSpace.mp (d.compact (k := k) (m := m) (E := E) (R := R) hs)
  let g := fun u : d.normals k m E R S => (u.val.2 (C-U))^2 + (u.val.2 (H-A))^2
  have c : Continuous g := by unfold g; fun_prop
  have nn : 0 ≤ g := fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _)
  refine lt_of_le_of_ne (integral_nonneg nn) ?_
  intro e
  have ae := (integral_eq_zero_iff_of_nonneg nn
    (c.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp e.symm
  have zero : μ.support ⊆ {u | g u = 0} :=
    Measure.support_subset_of_isClosed (isClosed_eq c continuous_const) ae
  apply either_input hs a hk
  constructor <;> intro u hu <;> have z : g u = 0 := zero hu <;> unfold g at z <;> nlinarith

#print axioms visible

end Binding
end
end GlobalEnvZ.Variation
