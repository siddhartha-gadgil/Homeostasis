import NetSlowCoreThinCoordinate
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



set_option maxHeartbeats 2400000 in
theorem attained_peaks (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (fl : ∀ z ∈ S, k 7*|(z-v) 5| ≤ L)
    (out : ∀ z ∈ S, k 8*z 0*|(z-v) 6| ≤ W) :
    ∃ q : Fin 6 → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ z ∈ S, ∀ i, |six (z-v) i| ≤ q i) ∧
    (∃ z ∈ S, q 0 = |(z-v) 7|) ∧
    (k 9+k 10)*q 0 ≤ k 8*v 6*(q 1-q 0)+W ∧
    k 0*(q 1-q 0) ≤ k 1*(q 2-q 1) ∧
    k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+L ∧
    k 4*(q 3-q 2) ≤ L := by
  choose y hy eq bd using six_coordinate hs hp hu
  let q (i) := |six (y i-v) i|
  let c (i) := sg (six (y i-v) i)
  have hit (i) : c i*six (y i-v) i = q i := AllCapture.hit _
  have top (i j) : c i*six (y i-v) j ≤ q j :=
    (AllCapture.under _ _).trans (bd j _ (hy i))
  have flux (i) : c i*(k 7*(y i-v) 5) ≤ L := by
    apply (AllCapture.under _ _).trans
    rw [abs_mul,abs_of_pos (hk 7)]
    exact fl _ (hy i)
  have mn (i) := mul_nonneg hm (abs_nonneg (six (y i-v) i))
  refine ⟨q,fun _ => abs_nonneg _,fun _ hz i => bd i _ hz,⟨y 0,hy 0,rfl⟩,?_,?_,?_,?_⟩
  · have h := eq 0
    have e : m*six (y 0-v) 0 = k 8*v 6*(six (y 0-v) 1-six (y 0-v) 0)+
        k 8*(y 0) 0*(y 0-v) 6-(k 9+k 10)*six (y 0-v) 0 := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c 0*r) e
    have n : 0 ≤ m*q 0 := mn 0
    have f : c 0*(k 8*(y 0) 0*(y 0-v) 6) ≤ W := by
      apply (AllCapture.under _ _).trans
      rw [abs_mul,abs_of_nonneg (mul_nonneg (hk 8).le (hs.nonneg _ (hy 0) 0))]
      exact out _ (hy 0)
    rw [← hit 0] at n ⊢
    linarith only [g,n,f,
      mul_le_mul_of_nonneg_left (top 0 1) (mul_pos (hk 8) (hp.1 6)).le]
  · have h := eq 1
    have e : m*six (y 1-v) 1 = k 0*(six (y 1-v) 0-six (y 1-v) 1)+
        k 1*(six (y 1-v) 2-six (y 1-v) 1) := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c 1*r) e
    have n : 0 ≤ m*q 1 := mn 1
    rw [← hit 1] at n ⊢
    linarith only [g,n,
      mul_le_mul_of_nonneg_left (top 1 0) (hk 0).le,
      mul_le_mul_of_nonneg_left (top 1 2) (hk 1).le]
  · have h := eq 2
    have e : m*six (y 2-v) 2 = k 2*(six (y 2-v) 1-six (y 2-v) 2)+
        k 3*(six (y 2-v) 3-six (y 2-v) 2)+k 7*(y 2-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c 2*r) e
    have n : 0 ≤ m*q 2 := mn 2
    rw [← hit 2] at n ⊢
    linarith only [g,n,flux 2,
      mul_le_mul_of_nonneg_left (top 2 1) (hk 2).le,
      mul_le_mul_of_nonneg_left (top 2 3) (hk 3).le]
  · have h := eq 3
    have e : m*six (y 3-v) 3 = k 4*(six (y 3-v) 2-six (y 3-v) 3)+k 7*(y 3-v) 5 := by
      simp [six,mobile,vel,velocity,envz_field] at h
      simp [six,mobile]
      linarith only [h]
    have g := congrArg (fun r => c 3*r) e
    have n : 0 ≤ m*q 3 := mn 3
    rw [← hit 3] at n ⊢
    linarith only [g,n,flux 3,
      mul_le_mul_of_nonneg_left (top 3 2) (hk 4).le]

theorem cumulative_peaks (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (fl : ∀ z ∈ S, k 7*|(z-v) 5| ≤ L)
    (out : ∀ z ∈ S, k 8*z 0*|(z-v) 6| ≤ W) :
    ∃ q : Fin 6 → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ z ∈ S, ∀ i, |six (z-v) i| ≤ q i) ∧
    (k 9+k 10)*q 0 ≤ k 8*v 6*(q 1-q 0)+W ∧
    k 0*(q 1-q 0) ≤ k 1*(q 2-q 1) ∧
    k 2*(q 2-q 1) ≤ k 3*(q 3-q 2)+L ∧
    k 4*(q 3-q 2) ≤ L := by
  obtain ⟨q,n,b,_,e⟩ := attained_peaks hk hm hs hp hu fl out
  exact ⟨q,n,b,e⟩

#print axioms attained_peaks
#print axioms cumulative_peaks

end
end GlobalEnvZ.Crossing.Net.SlowCore
