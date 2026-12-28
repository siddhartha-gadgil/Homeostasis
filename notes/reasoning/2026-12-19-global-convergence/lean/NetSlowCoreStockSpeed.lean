import NetSlowCoreStock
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

theorem flux_gap (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (hu : u ∈ pool E R) (hv : v ∈ pool E R)
    (eu : velocity k m E R u 5 = 0) (ev : velocity k m E R v 5 = 0) :
    k 7*(u 5-v 5) ≤ speed k E R*stock v := by
  have n : ∀ i, 0 ≤ u i := hu.1
  have p : ∀ i, 0 ≤ v i := hv.1
  have sn : 0 ≤ stock v := by
    unfold stock mobile
    linarith only [p 0,p 1,p 2,p 6,p 7]
  have h7 := hk 7
  rcases le_or_gt (u 5) (v 5) with h|h
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos h7.le (sub_nonpos.mpr h))
      (mul_nonneg (speed_pos hk he hr).le sn)
  unfold speed
  rw [min_mul_of_nonneg _ _ sn]
  apply le_min
  · apply mul_le_mul_of_nonneg_left _ h7.le
    linarith only [stock_le hk hm hu hv eu ev]
  have a : u 0+u 1+u 2+u 3+u 5+u 7 = E := congrFun hu.2 0
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have r : u 4+u 5+u 6+u 7 = R := congrFun hu.2 1
  have s : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have da : u 3-v 3 ≤ stock v := by
    unfold stock mobile
    linarith only [a,b,h,n 0,n 1,n 2,n 7,p 6]
  have dr : u 4-v 4 ≤ stock v := by
    unfold stock mobile
    linarith only [r,s,h,n 6,n 7,p 0,p 1,p 2]
  have lim : u 4+v 3 ≤ R+E := by
    linarith only [b,r,n 5,n 6,n 7,p 0,p 1,p 2,p 5,p 7]
  have prod : u 3*u 4-v 3*v 4 ≤ (R+E)*stock v := by
    linarith only [mul_le_mul_of_nonneg_right lim sn,mul_le_mul_of_nonneg_right da (n 4),
      mul_le_mul_of_nonneg_right dr (p 3)]
  simp [velocity,envz_field] at eu ev
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (add_pos (hk 6) h7)).mpr
  linarith only [mul_le_mul_of_nonneg_left prod (mul_pos h7 (hk 5)).le,
    congrArg (fun q => k 7*q) eu,congrArg (fun q => k 7*q) ev,
    mul_nonneg (mul_nonneg h7.le hm) (sub_nonneg.mpr h.le)]

#print axioms flux_gap

theorem flux_stationary (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hv : v ∈ pool E R) (e : velocity k m E R v 5 = 0) :
    k 7*v 5 ≤ speed k E R*E := by
  have b : v 0+v 1+v 2+v 3+v 5+v 7 = E := congrFun hv.2 0
  have s : v 4+v 5+v 6+v 7 = R := congrFun hv.2 1
  have p : ∀ i, 0 ≤ v i := hv.1
  have h7 := hk 7
  unfold speed
  rw [min_mul_of_nonneg _ _ he.le]
  apply le_min
  · apply mul_le_mul_of_nonneg_left _ h7.le
    linarith only [b,p 0,p 1,p 2,p 3,p 7]
  have a : v 3 ≤ E := by linarith only [b,p 0,p 1,p 2,p 5,p 7]
  have c : v 4 ≤ R+E := by linarith only [s,p 5,p 6,p 7,he]
  simp [velocity,envz_field] at e
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (add_pos (hk 6) h7)).mpr
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul c a (p 3) ((p 4).trans c))
    (mul_pos h7 (hk 5)).le,congrArg (fun q => k 7*q) e,
    mul_nonneg (mul_nonneg h7.le hm) (p 5)]

theorem flux_ref (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hv : v ∈ pool E R) (ev : velocity k m E R v = 0) :
    k 7*v 5 ≤ speed k E R*E :=
  flux_stationary hk hm he hv (by rw [ev]; rfl)

theorem flux_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E) (hr : 0 < R)
    (sp : speed k E R ≤ s) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hu : u ∈ S) : k 7*u 5 ≤ k 7*v 5+s*stock v := by
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_apply 5).continuousOn
  obtain ⟨x,hx,mem,dx⟩ := hs.lift z hz
  have loc : IsLocalMax (fun t => x t 5) 0 :=
    Eventually.of_forall fun t => by dsimp; rw [hx]; exact mx (mem t)
  have e := loc.hasDerivAt_eq_zero (hasDerivAt_pi.mp (dx 0) 5)
  rw [hx] at e
  have h := flux_gap hk hm he hr (show z ∈ pool E R from ⟨hs.nonneg _ hz,hs.totals _ hz⟩)
    hv e (by rw [eq]; rfl)
  have p : ∀ i, 0 ≤ v i := hv.1
  have n : 0 ≤ stock v := by unfold stock mobile; linarith only [p 0,p 1,p 2,p 6,p 7]
  linarith only [h,mul_le_mul_of_nonneg_right sp n,
    mul_le_mul_of_nonneg_left (show u 5 ≤ z 5 from mx hu) (hk 7).le]

#print axioms flux_ref

end
end GlobalEnvZ.Crossing.Net.SlowCore
