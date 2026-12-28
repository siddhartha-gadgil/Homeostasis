import NetSlowCoreBoundaryAdpFlat
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Eight

theorem moves (i : Fin 8) : varies (fun x => x i) := by
  by_cases j : i ∈ Five.indices
  · exact Five.moves j
  have ij : i = 0 ∨ i = 3 ∨ i = 4 := by
    fin_cases i <;> simp [Five.indices] at j ⊢
  rintro ⟨k,m,E,R,p⟩ S h good y
  obtain ⟨T,sub,mi⟩ := minimal_core (S := S) h
  obtain ⟨x,hx⟩ := mi.1.2
  obtain ⟨_,hk,hm,_⟩ := good x (sub hx)
  have c := mi.1.1
  have u := support_of_core c mi.1.2
  have vary := Transfer.moves (k,m,E,R,p) T mi.1 (fun x hx => good x (sub hx))
  by_contra! bad
  obtain ⟨z,e,mem,dz⟩ := c.lift x hx
  have g : Modes.Path k m E R z := by
    refine ⟨hk,hm,dz,?_⟩
    intro a
    obtain ⟨w,_,hw⟩ := c.compact.exists_isMaxOn mi.1.2
      (show Continuous (fun v : Species => ‖(v a : ℂ)‖) by fun_prop).continuousOn
    exact ⟨_,fun t => hw (mem t)⟩
  have eq : ∀ t, z t = z 0 := by
    rcases ij with rfl|l
    · exact g.adp (fun t => bad _ (sub (mem t)))
    have pos : 0 < y := by
      obtain ⟨w,hw,mw,dw⟩ := u.peak (fun w => w 5) (by fun_prop)
        (fun _ _ d => hasDerivAt_pi.mp d 5)
      obtain ⟨v,hv,nv⟩ := vary 0
      have pw := lt_of_lt_of_le (lt_of_le_of_ne (u.nn v hv 5) (Ne.symm nv)) (mw v hv)
      have a : 0 < k 5*w 3*w 4 := by
        simp [velocity,envz_field] at dw
        linarith only [dw,mul_pos (add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm) pw]
      rw [← bad w (sub hw)]
      rcases l with rfl|rfl
      · exact pos_of_mul_pos_right (pos_of_mul_pos_left a (u.nn _ hw 4)) (hk 5).le
      exact pos_of_mul_pos_right a (mul_nonneg (hk 5).le (u.nn _ hw 3))
    exact g.reactant l pos (fun t => bad _ (sub (mem t)))
  obtain ⟨w,hw,n⟩ := vary (x 5)
  obtain ⟨ψ,t,_⟩ := (returns mi mem dz w hw).exists_seq_tendsto
  have l : Tendsto (z ∘ ψ) atTop (𝓝 x) := by
    rw [show z ∘ ψ = fun _ => x from funext fun j => (eq _).trans e]
    exact tendsto_const_nhds
  exact n (congrFun (tendsto_nhds_unique t l) 5)

end Eight
#print axioms Eight.moves
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
