import NetSlowCoreConvergence
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

/-- Regulator outside the output pool, in association-rate units. -/
def available (k : Nine.Rates) (R : ℝ) (u : Species) := k 5*(R-Cut.total u)

def vacancy (k : Nine.Rates) (R D T : ℝ) (u : Species) :=
  (available k R u+D)*(T-u 5)

theorem vacancy_balance (hs : Core k m E R S) (hu : u ∈ S)
    (ex : IsMinOn (vacancy k R D T) S u ∨ IsMaxOn (vacancy k R D T) S u) :
    (-k 5*pooled k m u)*(T-u 5)+(available k R u+D)*
      ((k 6+k 7+m)*u 5-k 5*u 4*u 3) = 0 := by
  obtain ⟨z,hz,mem,dz⟩ := hs.lift u hu
  have hd := dz 0
  rw [hz] at hd
  have ht : HasDerivAt (fun t => Cut.total (z t)) (pooled k m u) 0 := by
    rw [show pooled k m u = Cut.total (velocity k m E R u) by
      simp [pooled,Cut.total,velocity,envz_field]; ring]
    exact Cut.total_deriv hd
  have ha := (((ht.const_sub R).const_mul (k 5)).add_const D).mul
    ((hasDerivAt_pi.mp hd 5).const_sub T)
  have e := (show IsLocalExtr (fun t => vacancy k R D T (z t)) 0 by
    rcases ex with h|h
    · exact Or.inl (Eventually.of_forall fun t => by dsimp; rw [hz]; exact h (mem t))
    exact Or.inr (Eventually.of_forall fun t => by dsimp; rw [hz]; exact h (mem t))).hasDerivAt_eq_zero ha
  rw [hz] at e
  simp [available,velocity,envz_field] at e ⊢
  linear_combination e

theorem available_eq (hs : Core k m E R S) (hu : u ∈ S) :
    available k R u = k 5*u 4+k 5*u 5 := by
  have e : u 4+u 5+u 6+u 7 = R := congrFun (hs.totals u hu) 1
  unfold available Cut.total
  rw [← e]
  ring

theorem output_cap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hu : u ∈ S) : m*Cut.total u ≤ k 7*E := by
  obtain ⟨w,hw,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩
    (show Continuous Cut.total by unfold Cut.total; fun_prop).continuousOn
  obtain ⟨z,hz,mem,dz⟩ := hs.lift w hw
  have h : IsLocalMax (fun t => Cut.total (z t)) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hz]; exact mx (mem t)
  have a := h.hasDerivAt_eq_zero (Cut.total_deriv (dz 0))
  rw [hz] at a
  have eq : k 7*w 5-k 10*w 7-m*Cut.total w = 0 := by
    rw [← a]; simp [velocity,envz_field,Cut.total]; ring
  have n := hs.nonneg w hw
  have mass : w 0+w 1+w 2+w 3+w 5+w 7 = E := congrFun (hs.totals w hw) 0
  have b : w 5 ≤ E := by linarith only [mass,n 0,n 1,n 2,n 3,n 7]
  exact (mul_le_mul_of_nonneg_left (show Cut.total u ≤ Cut.total w from mx hu) hm).trans
    (by linarith only [eq,mul_nonneg (hk 10).le (n 7),mul_le_mul_of_nonneg_left b (hk 7).le])

#print axioms vacancy_balance
#print axioms output_cap
end
end GlobalEnvZ.Crossing.Net.SlowCore
