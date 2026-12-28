import NetSlowCoreBoundaryDonorRange
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Donor
variable {X a : ℝ}

theorem flat (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (mi : Minimal (invariant k m E R) S)
    (t : ∀ x ∈ S, k 4*x 2/k 7 = X) (dv : along k m E R S (v k) (j k m a)) :
    ∃ c, ∀ x ∈ S, x 5 = c := by
  let L := k 6+k 7+m
  let B := k 7+m
  let Z := m+k 7-k 10*(k 7/k 0)
  let l := m/(k 10*k 7)
  let G := fun x => energy m (k 5) L B X Z a l (q k x) (d k m X x) (v k x)
  have cg : Continuous G := by unfold G energy adjust work prim v d q; fun_prop
  have dq : along k m E R S (q k) (d k m X) :=
    fun z mem dz i => q_deriv hk (dz i) (t _ (mem i))
  have pos := bounds hk hm mi.1 dq dv
  have pl : 0 < L := add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm
  have ge (z : ℝ → Species) (mem : ∀ i, z i ∈ S)
      (dz : ∀ i, HasDerivAt z (velocity k m E R (z i)) i) (i : ℝ) :
      ∃ g, HasDerivAt (fun t => G (z t)) g i ∧ L*(d k m X (z i))^2 ≤ g := by
    have der := energy_deriv (d := fun t => d k m X (z t)) (dq z mem dz i)
      (d_deriv hk (dz i) (t _ (mem i))) (dv z mem dz i) m (k 5) L B X Z a l
    have r : z i 4 = v k (z i)+Z*q k (z i)-X+d k m X (z i) := by unfold v Z d; ring
    exact ⟨_,der,gain (mul_pos (hk 10) (hk 7)) (hk 5)
      (pos _ (mem i)).1 (pos _ (mem i)).2 (mi.1.1.nonneg _ (mem i) 4) hm r rfl rfl⟩
  have eq := Transfer.constant_of_gain mi G (fun _ _ => cg.continuousAt) (by
    intro z mem dz i
    obtain ⟨g,hg,r⟩ := ge z mem dz i
    exact ⟨_,hg,(mul_nonneg pl.le (sq_nonneg _)).trans r⟩)
  have zero (x) (hx : x ∈ S) : d k m X x = 0 := by
    obtain ⟨z,e,mem,dz⟩ := mi.1.1.lift x hx
    obtain ⟨g,hg,r⟩ := ge z mem dz 0
    have f : g = 0 := hg.unique (by
      rw [show (fun i => G (z i)) = fun _ => G x from funext fun i => eq _ (mem i) x hx]
      exact hasDerivAt_const _ _)
    rw [f,e] at r
    by_contra n
    exact (mul_pos pl (sq_pos_of_ne_zero n)).not_ge r
  have cq : Continuous (q k) := by unfold q; fun_prop
  have c := Transfer.constant_of_gain mi (q k) (fun _ _ => cq.continuousAt)
    (fun z mem dz i => ⟨_,dq z mem dz i,(zero _ (mem i)).ge⟩)
  obtain ⟨i,hi⟩ := mi.1.2
  refine ⟨X-m*q k i,fun x hx => ?_⟩
  have h := zero x hx
  unfold d at h
  rw [c x hx i hi] at h
  linarith only [h]

end Donor
#print axioms Donor.flat
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
