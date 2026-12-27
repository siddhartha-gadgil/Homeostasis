import NetWindow
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

open TauCeti Variation Sensor
variable (q : Model k E R (region m E R))

theorem pool_region (hm : 0 < m) (hx : x ∈ pool E R) :
    (m,x) ∈ region m E R := by
  have h := species_bound E R x hx.2 hx.1
  exact ⟨⟨hm.le,(lt_add_one _).le⟩,hx.1,fun i => (h.2 i).trans (by dsimp; linarith)⟩

theorem forward (hm : 0 < m) {z : ℝ → Species} (r : Orbit k m E R z)
    {t : ℝ} (ht : 0 ≤ t) : q.move t (z 0) = z t := by
  suffices q.flow t (m,z 0) = (m,z t) from congrArg Prod.snd this
  symm
  apply eq_flowOfLipschitz_of_isIntegralCurveOn q.lip (γ := fun s => (m,z s)) (s := Ici 0)
  · intro u hu
    change HasDerivWithinAt _ (q.field (m,z u)) _ _
    rw [(q.agrees _ (pool_region hm (r.mem u hu))).eq_of_nhds]
    exact ((hasDerivAt_const u m).prodMk (r u hu).2.2).hasDerivWithinAt
  rw [uIcc_of_le ht]
  exact Icc_subset_Ici_self

theorem lie (hm : 0 < m) (t : ℝ) (hx : x ∈ pool E R) :
    fderiv ℝ (window q t) x (velocity k m E R x) =
      (speed k m (q.move t x))^2-(speed k m x)^2 := by
  have d : HasDerivAt (fun u => q.move u x) (velocity k m E R x) 0 := by
    have a : HasDerivAt (fun u => q.flow u (m,x)) (q.field (q.flow 0 (m,x))) 0 :=
      hasDerivAt_flowOfLipschitz q.lip (m,x) 0
    rw [q.flow.map_zero,id_eq,(q.agrees _ (pool_region hm hx)).eq_of_nhds] at a
    exact a.snd
  have e : HasFDerivAt (window q t) (fderiv ℝ (window q t) x) (q.move 0 x) := by
    rw [show q.move 0 x = x by simp [Model.move]]
    exact ((smooth_window q t).differentiable (by norm_num) x).hasFDerivAt
  have u : HasDerivAt ((window q t) ∘ (fun r => q.move r x))
      (fderiv ℝ (window q t) x (velocity k m E R x)) 0 := e.comp_hasDerivAt 0 d
  exact u.unique (window_rate q t x)

#print axioms lie
end
end GlobalEnvZ.Crossing.Net
