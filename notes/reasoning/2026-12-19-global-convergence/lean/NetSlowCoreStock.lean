import NetSlowCoreBandGlobal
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

def stock (x : Species) := mobile x+x 6

theorem stock_le (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hu : u ∈ pool E R) (hv : v ∈ pool E R)
    (eu : velocity k m E R u 5 = 0) (ev : velocity k m E R v 5 = 0) :
    u 5 ≤ v 5+stock v := by
  by_contra! bad
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun hu.2 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun hu.2 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have n : ∀ i, 0 ≤ u i := hu.1
  have p : ∀ i, 0 ≤ v i := hv.1
  unfold stock mobile at bad
  have e : u 3 ≤ v 3 := by linarith only [a,b,bad,n 0,n 1,n 2,n 7,p 6]
  have f : u 4 ≤ v 4 := by linarith only [r,s,bad,n 6,n 7,p 0,p 1,p 2]
  have t : v 5 < u 5 := by linarith only [bad,p 0,p 1,p 2,p 6,p 7]
  simp [velocity,envz_field] at eu ev
  linarith only [eu,ev,mul_le_mul_of_nonneg_left (mul_le_mul e f (n 4) (p 3)) (hk 5).le,
    mul_lt_mul_of_pos_left t (add_pos_of_pos_of_nonneg (add_pos (hk 6) (hk 7)) hm)]

theorem stock_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hu : u ∈ S) : u 5 ≤ v 5+stock v := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  exact (show u 5 ≤ z 5 from mx hu).trans
    (stock_le hk hm ⟨hs.nonneg _ hz,hs.totals _ hz⟩ hv e (by rw [eq]; rfl))

#print axioms stock_peak

end
end GlobalEnvZ.Crossing.Net.SlowCore
