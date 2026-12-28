import NetSlowCoreOrder
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

def tilt (k : Nine.Rates) (b g d β T : ℝ) (u : Species) :=
  Cut.total u-β*u 7-β*k 8*T*lag b g d u

theorem tilt_zero (hs : Core k m E R S) (hu : u ∈ S)
    (ex : IsMinOn (tilt k b g d β T) S u ∨ IsMaxOn (tilt k b g d β T) S u)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10) :
    (1-β*k 8*T*(b+g))*k 7*u 5-m*(tilt k b g d β T u+β*k 8*T*(b+g)*E)
      +β*k 8*u 0*(T-u 6) = 0 := by
  obtain ⟨z,hz,mem,dz⟩ := hs.lift u hu
  have e := dz 0
  rw [hz] at e
  have a (i : Fin 8) := hasDerivAt_pi.mp e i
  have l := ((((a 0).const_mul (b+g+d)).add ((a 1).const_mul (b+g))).add
    ((a 2).const_mul b)).add ((a 7).const_mul (b+g+d+0))
  have h := ((Cut.total_deriv e).sub ((a 7).const_mul β)).sub (l.const_mul (β*k 8*T))
  have loc : IsLocalExtr (fun t => tilt k b g d β T (z t)) 0 := by
    rcases ex with r|r
    · exact Or.inl (Eventually.of_forall fun t => by dsimp; rw [hz]; exact r (mem t))
    exact Or.inr (Eventually.of_forall fun t => by dsimp; rw [hz]; exact r (mem t))
  have eq := loc.hasDerivAt_eq_zero h
  change Cut.total (velocity k m E R u)-β*velocity k m E R u 7-
    β*k 8*T*lag b g d (velocity k m E R u) = 0 at eq
  rw [lag_drift hd hg hb] at eq
  simp [tilt,Cut.total,velocity,envz_field] at eq ⊢
  linear_combination eq - u 7*be

theorem weighted_tilt_margin {H : ℝ} (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hu : u ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (pt : 0 ≤ T) (cap : β*k 8*T ≤ H) :
    tilt k b g d β T u ≤ Cut.total u ∧
    Cut.total u ≤ tilt k b g d β T u+(1+H*(b+g+d))*E := by
  have n := hs.nonneg u hu
  have mass : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun (hs.totals u hu) 0
  have l : 0 ≤ lag b g d u := by
    have n0 := n 0
    have n1 := n 1
    have n2 := n 2
    have n7 := n 7
    unfold lag read
    positivity
  have a : lag b g d u ≤ (b+g+d)*E := by
    unfold lag read
    rw [← mass]
    linarith only [mul_nonneg pd.le (n 1),mul_nonneg (add_pos pg pd).le (n 2),
      mul_nonneg (add_pos (add_pos pb pg) pd).le (add_nonneg (n 3) (n 5))]
  have t : 0 ≤ β*k 8*T := mul_nonneg (mul_pos pβ (hk 8)).le pt
  have v := cap
  unfold tilt
  constructor
  · linarith only [mul_nonneg t l,mul_nonneg pβ.le (n 7)]
  linarith only [mul_le_mul v a l (t.trans v),mul_le_mul_of_nonneg_right one (n 7),
    mass,n 0,n 1,n 2,n 3,n 5]

theorem tilt_margin {H : ℝ} (hk : ∀ i, 0 < k i) (hs : Core k m E R S) (hu : u ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (pt : 0 ≤ T) (cap : k 8*T ≤ H) :
    tilt k b g d β T u ≤ Cut.total u ∧
    Cut.total u ≤ tilt k b g d β T u+(1+H*(b+g+d))*E := by
  apply weighted_tilt_margin hk hs hu pb pg pd pβ one pt
  linarith only [cap,mul_le_mul_of_nonneg_right one (mul_nonneg (hk 8).le pt)]

#print axioms weighted_tilt_margin
#print axioms tilt_zero
#print axioms tilt_margin
end
end GlobalEnvZ.Crossing.Net.SlowCore
