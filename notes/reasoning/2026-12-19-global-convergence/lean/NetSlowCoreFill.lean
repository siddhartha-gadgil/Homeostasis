import NetSlowCoreTiltGap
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

theorem fill (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hs : Core k m E R S) (hu : u ∈ S)
    (pW : 0 < W)
    (mass : ∀ z ∈ S, k 8*mobile z ≤ 1)
    (out : ∀ z ∈ S, k 8*z 6 ≤ H)
    (big : 2*(N+1+H) ≤ M) (ph : 0 < H)
    (gain : 4*(1+W)*N ≤ M)
    (cap : M*k 7 < k 8*capacity k E R) (dil : m ≤ W*k 7) :
    N < k 8*u 5 := by
  obtain ⟨z,hz,mn,eq⟩ := row_min hs hu 5
  apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left mn (hk 8).le)
  by_contra! bad
  have h := hs.nonneg z hz
  have a : mobile z+z 3+z 5 = E := by
    have e : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    unfold mobile
    linarith only [e]
  have r : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have c := cap.trans_le (mul_le_mul_of_nonneg_left
    (show capacity k E R ≤ k 7*min E R from min_le_left _ _) (hk 8).le)
  have t : M < k 8*min E R := by
    apply lt_of_mul_lt_mul_right _ (hk 7).le
    linarith only [c]
  have e : E ≤ 2*z 3 := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [bad,mass z hz,big,ph,congrArg (fun x => k 8*x) a,
      t.trans_le (mul_le_mul_of_nonneg_left (min_le_left _ _) (hk 8).le)]
  have h7 : z 7 ≤ mobile z := by unfold mobile; linarith only [h 0,h 1,h 2]
  have v : R ≤ 2*z 4 := by
    apply le_of_mul_le_mul_left _ (hk 8)
    linarith only [bad,mass z hz,big,congrArg (fun x => k 8*x) r,out z hz,
      mul_le_mul_of_nonneg_left h7 (hk 8).le,
      t.trans_le (mul_le_mul_of_nonneg_left (min_le_right _ _) (hk 8).le)]
  have bal : k 5*z 3*z 4 = (k 6+k 7+m)*z 5 := by
    simp [velocity,envz_field] at eq
    linarith only [eq]
  have p := add_pos (hk 6) (hk 7)
  have l : M < k 8*(k 5*E*R)/(k 6+k 7) := by
    have y := cap.trans_le (mul_le_mul_of_nonneg_left
      (show capacity k E R ≤ k 5*E*R*k 7/(k 6+k 7) from min_le_right _ _) (hk 8).le)
    apply lt_of_mul_lt_mul_right _ (hk 7).le
    rw [div_mul_eq_mul_div]
    rw [← mul_div_assoc] at y
    simpa only [mul_assoc] using y
  have u' : k 6+k 7+m ≤ (1+W)*(k 6+k 7) := by linarith only [dil,mul_pos pW (hk 6)]
  have y := mul_le_mul u' bad (mul_nonneg (hk 8).le (h 5)) (mul_pos (by positivity) p).le
  have z' := mul_le_mul e v hr.le (he.le.trans e)
  linarith only [(lt_div_iff₀ p).mp l,congrArg (fun x => k 8*x) bal,y,
    mul_le_mul_of_nonneg_left z' (mul_pos (hk 8) (hk 5)).le,
    mul_le_mul_of_nonneg_right gain p.le]

#print axioms fill

theorem removal_floor (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m) (one : m ≤ 1)
    (hs : Core k m E R S) (hu : u ∈ S)
    (pβ : 0 < β) (ph : 0 < H)
    (out : ∀ z ∈ S, k 8*z 6 ≤ H)
    (filled : ∀ z ∈ S, N < k 8*z 5)
    (gain : W*(k 0+H+1)*(k 1+k 2+1) ≤ β*k 1*N) :
    W*k 7 < β*k 8*u 0 := by
  obtain ⟨a,ha,ma,da⟩ := row_min hs hu 0
  obtain ⟨z,hz,mz,dz⟩ := row_min hs ha 1
  have na := hs.nonneg a ha
  have nz := hs.nonneg z hz
  simp [velocity,envz_field] at da dz
  have r : k 1*a 1 ≤ (k 0+H+1)*a 0 := by
    linarith only [da,mul_nonneg (add_pos (hk 9) (hk 10)).le (na 7),
      mul_le_mul_of_nonneg_right one (na 0),mul_le_mul_of_nonneg_right (out a ha) (na 0)]
  have s : k 7*z 5 ≤ (k 1+k 2+1)*a 1 := by
    linarith only [dz,mul_nonneg hm he.le,mul_nonneg (hk 0).le (nz 0),mul_nonneg (hk 3).le (nz 2),
      mul_le_mul_of_nonneg_right one (nz 1),
      mul_le_mul_of_nonneg_left mz (add_pos (add_pos (hk 1) (hk 2)) zero_lt_one).le]
  have p := add_pos (add_pos (hk 1) (hk 2)) zero_lt_one
  have q := add_pos (add_pos (hk 0) ph) zero_lt_one
  have c : k 1*(k 7*z 5) ≤ (k 0+H+1)*(k 1+k 2+1)*u 0 := by
    linarith only [mul_le_mul_of_nonneg_left r p.le,mul_le_mul_of_nonneg_left s (hk 1).le,
      mul_le_mul_of_nonneg_left ma (mul_pos q p).le]
  apply lt_of_mul_lt_mul_left _ (mul_pos q p).le
  linarith only [mul_le_mul_of_nonneg_right gain (hk 7).le,
    mul_lt_mul_of_pos_left (filled z hz) (mul_pos (mul_pos pβ (hk 1)) (hk 7)),
    mul_le_mul_of_nonneg_left c (mul_pos pβ (hk 8)).le]

#print axioms removal_floor
end
end GlobalEnvZ.Crossing.Net.SlowCore
