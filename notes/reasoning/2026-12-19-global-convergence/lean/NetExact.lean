import NetWindowRate
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


open Variation Sensor

theorem exact_test (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R) :
    Robust.good (k,m,E,R) ↔ ∀ ε > (0:ℝ), ∃ F : Species → ℝ, ContDiff ℝ 2 F ∧
      ∀ x ∈ pool E R, (speed k m x)^2 ≤ fderiv ℝ F x (velocity k m E R x)+ε := by
  constructor
  · rintro ⟨p,hp,st⟩ ε pe
    have pv : speed k m p = 0 := by
      rw [speed,← pooled k m E R,show velocity k m E R p = 0 from funext hp.2]
      simp [V]
    have cs : Continuous (fun y : Species => (speed k m y)^2) := by
      unfold speed net V
      fun_prop
    obtain ⟨a,pa,near⟩ := Metric.eventually_nhds_iff.mp (cs.continuousAt.eventually
      (gt_mem_nhds (show (speed k m p)^2 < ε by simpa [pv] using pe)))
    obtain ⟨t,nt,late⟩ := st.2.1 (pool E R) (pool_compact _ _)
      (fun _ h => ⟨h.1,fun h0 => (hm.ne' h0).elim⟩) a pa
    obtain ⟨q⟩ := model k E R (region_compact m E R)
    refine ⟨-(window q t),(smooth_window q t).neg,?_⟩
    intro x hx
    obtain ⟨z,hz,r⟩ := orbit_exists hk hm.le he hr hx
    have lt := late z (hz.symm ▸ hx) (fun u hu => (r u hu).2.2) t le_rfl
    have mt := forward q hm r nt
    rw [hz] at mt
    have d := ((smooth_window q t).differentiable (by norm_num) x).hasFDerivAt.neg
    rw [d.fderiv]
    change _ ≤ -(fderiv ℝ (window q t) x (velocity k m E R x))+ε
    rw [lie q hm t hx,mt]
    have l : (speed k m (z t))^2 < ε := near lt
    linarith only [l]
  intro cert
  apply global_of_storage hk hm he hr
  intro ε pe
  obtain ⟨F,df,hF⟩ := cert ε pe
  exact ⟨F,df.differentiable (by norm_num),fun x nn mass _ => hF x ⟨nn,mass⟩⟩

#print axioms exact_test
end
end GlobalEnvZ.Crossing.Net
