import NetSlowCoreBoundaryConstant
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Transfer
variable {c : ℝ}

theorem positive (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (u : Support k m E R S)
    (flat : ∀ x ∈ S, x 5 = c) (fall : ∃ x ∈ S, velocity k m E R x 4 < 0) :
    0 < c ∧ ∀ x ∈ S, 0 < x 6 ∧ 0 < baseline k m c x := by
  have dc := Flat.fixed_deriv u (fun x => x 5)
    (fun _ _ d => hasDerivAt_pi.mp d 5) (fun a ha b hb => (flat a ha).trans (flat b hb).symm)
  obtain ⟨i,hi,f⟩ := fall
  rw [balance (flat i hi) (dc i hi) (total u hi)] at f
  have hb := add_pos_of_pos_of_nonneg (hk 10) hm
  have pc : 0 < c := by
    apply pos_of_mul_pos_right _ (hk 7).le
    linarith only [f,mul_nonneg hb.le (u.nn _ hi 7),mul_nonneg hm (u.nn _ hi 6)]
  obtain ⟨j,hj,mj,dj⟩ := u.peak (fun x => -x 6) (by fun_prop)
    (fun _ _ d => (hasDerivAt_pi.mp d 6).neg)
  have py : 0 < j 6 := by
    by_contra! n
    have z := le_antisymm n (u.nn _ hj 6)
    simp [velocity,envz_field,z,flat j hj] at dj
    linarith only [dj,mul_pos (hk 7) pc,mul_nonneg (hk 9).le (u.nn _ hj 7)]
  obtain ⟨r,hr,mr,dr⟩ := u.peak (fun x => x 4) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 4)
  have a := offset hk (flat r hr) (dc r hr) (total u hr)
  rw [dr] at a
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp a.symm).resolve_left (hk 10).ne')
  refine ⟨pc,fun x hx => ⟨by linarith only [py,mj x hx],?_⟩⟩
  have l : r 6+r 7 ≤ x 6+x 7 := by
    linarith only [mr x hx,total u hx,total u hr,flat r hr,flat x hx]
  have q : 0 < baseline k m c r := by rw [eq]; linarith only [mj r hr,py]
  exact q.trans_le (sub_le_sub (mul_le_mul_of_nonneg_left l (div_pos hb (hk 10)).le) le_rfl)

end Transfer
#print axioms Transfer.positive
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
