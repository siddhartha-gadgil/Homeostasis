import NetSlowCoreBoundaryDonorFlat
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Donor

theorem pair (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (u : Support k m E R S)
    {i : Fin 8} (idx : i = 1 ∨ i = 2) {y : ℝ} (h : ∀ x ∈ S, x i = y) :
    ∃ Z W, ∀ x ∈ S, x 1 = Z ∧ x 2 = W := by
  rcases idx with rfl|rfl
  · obtain ⟨a,ha,ma,da⟩ := u.peak (fun x => x 2) (by fun_prop)
      (fun _ _ d => hasDerivAt_pi.mp d 2)
    obtain ⟨b,hb,mb,db⟩ := u.peak (fun x => -x 2) (by fun_prop)
      (fun _ _ d => (hasDerivAt_pi.mp d 2).neg)
    simp [velocity,envz_field,h a ha,h b hb] at da db
    have eq : a 2 = b 2 := by
      apply mul_left_cancel₀ (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm).ne'
      linarith only [da,db]
    exact ⟨y,a 2,fun x hx => ⟨h x hx,by linarith only [eq,ma x hx,mb x hx]⟩⟩
  obtain ⟨a,ha⟩ := u.peak (fun x => x 1) (by fun_prop) (fun _ _ d => hasDerivAt_pi.mp d 1)
  have e := Flat.fixed_deriv u (fun x => x 2) (fun _ _ d => hasDerivAt_pi.mp d 2)
    (fun x hx w hw => (h x hx).trans (h w hw).symm)
  refine ⟨a 1,y,fun x hx => ⟨?_,h x hx⟩⟩
  have da := e a ha.1
  have dx := e x hx
  simp [velocity,envz_field,h a ha.1,h x hx] at da dx
  exact mul_left_cancel₀ (hk 2).ne' (by linarith only [da,dx])

theorem moves {i : Fin 8} (idx : i = 1 ∨ i = 2) : varies (fun x => x i) := by
  rintro ⟨k,m,E,R,p⟩ S h validS y
  obtain ⟨T,sub,mi⟩ := minimal_core (S := S) h
  obtain ⟨x,hx⟩ := mi.1.2
  obtain ⟨_,hk,hm,_⟩ := validS x (sub hx)
  by_contra! bad
  have u := support_of_core mi.1.1 mi.1.2
  obtain ⟨Z,W,f⟩ := pair hk hm u idx (y := y) (fun x hx => bad x (sub hx))
  have stop := Flat.fixed_deriv u (fun x => x 1) (fun _ _ d => hasDerivAt_pi.mp d 1)
    (fun x hx w hw => (f x hx).1.trans (f w hw).1.symm)
  let X := k 4*W/k 7
  have t (x) (hx : x ∈ T) : k 4*x 2/k 7 = X := by rw [(f x hx).2]
  have dv : along k m E R T (v k) (j k m (level k m E R X Z W)) := by
    intro z mem dz i
    have a := v_deriv hk (dz i) (t _ (mem i)) (u.totals _ (mem i)) (stop _ (mem i))
    rw [(f _ (mem i)).1,(f _ (mem i)).2] at a
    exact a
  obtain ⟨c,hc⟩ := flat hk hm mi t dv
  obtain ⟨w,hw,n⟩ := Transfer.moves (k,m,E,R,p) T mi.1 (fun x hx => validS x (sub hx)) c
  exact n (hc w hw)

end Donor
#print axioms Donor.moves
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
