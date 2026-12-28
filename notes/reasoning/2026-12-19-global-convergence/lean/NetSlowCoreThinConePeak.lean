import NetSlowCoreThinCone
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


variable {weights : Fin 5 → ℝ} {ω : ℝ}

set_option maxHeartbeats 1800000 in
theorem cone_obstruction {z : ℝ → Species} (dz : HasDerivAt z v 0)
    (hm : 0 ≤ m) (pq : 0 < q) (pr : ∀ i, 0 < weights i)
    (force : ConeForces weights ω t l m q (z 0) v)
    (i : Fin 5) (pos : 0 < coneGap weights ω t l (z 0) i)
    (mx : ∀ a j, coneGap weights ω t l (z a) j ≤ coneGap weights ω t l (z 0) i) :
    False := by
  let c := sg (coneRow ω (z 0) i)
  let D := |coneRow ω (z 0) i|/weights i
  have dn : 0 ≤ D := div_nonneg (abs_nonneg _) (pr i).le
  have sq (j) : (|coneRow ω (z 0) j|/weights j)^2 =
      (coneRow ω (z 0) j/weights j)^2 := by rw [div_pow,sq_abs,div_pow]
  unfold coneGap at pos mx
  rw [← sq] at pos
  have p : 0 < D^2-(t*Cut.total (z 0))^2-(l*z 0 5)^2 := pos
  have dp : 0 < D := lt_of_le_of_ne dn (by
    intro h
    rw [← h] at p
    linarith only [p,sq_nonneg (t*Cut.total (z 0)),sq_nonneg (l*z 0 5)])
  have b (j) : |coneRow ω (z 0) j| ≤ weights j*D := by
    rw [mul_comm,← div_le_iff₀ (pr j),← sq_le_sq₀ (div_nonneg (abs_nonneg _) (pr j).le) dn]
    unfold D
    rw [sq,sq]
    linarith only [mx 0 j]
  have y : |t*Cut.total (z 0)| ≤ D := by
    rw [← sq_le_sq₀ (abs_nonneg _) dn,sq_abs]
    linarith only [p,sq_nonneg (l*z 0 5)]
  have h : |l*z 0 5| ≤ D := by
    rw [← sq_le_sq₀ (abs_nonneg _) dn,sq_abs]
    linarith only [p,sq_nonneg (t*Cut.total (z 0))]
  obtain ⟨a,b',g⟩ := force D dp y h b
  have e : |coneRow ω (z 0) i| = weights i*D := (mul_div_cancel₀ _ (pr i).ne').symm
  have neg : c*coneRow ω v i/weights i+m*D ≤ -q*D := by
    rw [← sub_neg_eq_add,sub_le_iff_le_add,div_le_iff₀ (pr i)]
    unfold c
    linarith only [g i e]
  have loc : IsLocalMax (fun a => (c*coneRow ω (z a) i/weights i)^2-
      (t*Cut.total (z a))^2-(l*z a 5)^2) 0 := by
    apply Eventually.of_forall
    intro a
    have cs : c^2=1 := by unfold c sg; split <;> norm_num
    simp only [div_pow,mul_pow,cs,one_mul]
    simpa only [div_pow,mul_pow] using mx a i
  have eq := loc.hasDerivAt_eq_zero ((((((cone_deriv dz ω i).const_mul c).div_const
    (weights i)).pow 2).sub (((Cut.total_deriv dz).const_mul t).pow 2)).sub
    (((hasDerivAt_pi.mp dz 5).const_mul l).pow 2))
  apply plane_conflict (v := t*Cut.total v) (j := l*v 5) hm pq dn p neg
  · convert a using 2
    ring
  · convert b' using 2
    ring
  rw [show c*coneRow ω (z 0) i = _ from AllCapture.hit _] at eq
  simpa only [Nat.reduceSub,pow_one,Nat.cast_ofNat] using eq

#print axioms cone_obstruction
end
end GlobalEnvZ.Crossing.Net.SlowCore
