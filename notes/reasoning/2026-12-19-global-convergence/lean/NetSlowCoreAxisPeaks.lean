import NetSlowCoreThinUniform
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


def axisRow (x : Species) (i : Fin 6) :=
  offsetSix (if i = 2 ∨ i = 3 then 1 else 0) x i

set_option maxHeartbeats 3000000 in
theorem axis_losses (hk : ∀ i, 0 < k i) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    ∃ q : Fin 6 → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ z ∈ S, ∀ i, |axisRow (z-v) i| ≤ q i) ∧
    k 0*(q 1-H)+m*q 1 ≤ k 1*(q 2-q 1+U) ∧
    k 2*(q 2-q 1-U)+m*q 2 ≤ k 3*(q 3-q 2)+k 10*H ∧
    k 4*(q 3-q 2)+m*q 3 ≤ k 10*H := by
  choose y hy eq bd using fun i => offset_coordinate (if i = 2 ∨ i = 3 then 1 else 0) hs hp hu i
  let q i := |axisRow (y i-v) i|
  let c i := sg (axisRow (y i-v) i)
  have hit (i) : c i*axisRow (y i-v) i = q i := AllCapture.hit _
  have top (i j) : c i*axisRow (y i-v) j ≤ q j :=
    (AllCapture.under _ _).trans (bd j _ (hy i))
  have h (i) : c i*(y i-v) 7 ≤ H := (AllCapture.under _ _).trans (bh _ (hy i))
  have a (i) : c i*Cut.total (y i-v) ≤ U := (AllCapture.under _ _).trans (bu _ (hy i))
  have b (i) : c i*(-Cut.total (y i-v)) ≤ U := by
    apply (AllCapture.under _ _).trans
    rw [abs_neg]
    exact bu _ (hy i)
  refine ⟨q,fun _ => abs_nonneg _,fun _ hz i => bd i _ hz,?_,?_,?_⟩
  · have e := eq 1
    have r : m*axisRow (y 1-v) 1 = k 0*((y 1-v) 7-axisRow (y 1-v) 1)+
        k 1*(axisRow (y 1-v) 2+Cut.total (y 1-v)-axisRow (y 1-v) 1) := by
      simp [offsetSix,six,mobile,vel,velocity,envz_field] at e
      simp [axisRow,offsetSix,six,Cut.total]
      linarith only [e]
    rw [← hit 1]
    linarith only [congrArg (fun r => c 1*r) r,
      mul_le_mul_of_nonneg_left (h 1) (hk 0).le,mul_le_mul_of_nonneg_left (top 1 2) (hk 1).le,
      mul_le_mul_of_nonneg_left (a 1) (hk 1).le]
  · have e := eq 2
    have r : m*axisRow (y 2-v) 2 = k 2*(axisRow (y 2-v) 1-axisRow (y 2-v) 2-
        Cut.total (y 2-v))+k 3*(axisRow (y 2-v) 3-axisRow (y 2-v) 2)+k 10*(y 2-v) 7 := by
      simp [offsetSix,six,mobile,vel,velocity,envz_field] at e
      simp [axisRow,offsetSix,six,mobile,Cut.total]
      linarith only [e]
    rw [← hit 2]
    linarith only [congrArg (fun r => c 2*r) r,
      mul_le_mul_of_nonneg_left (h 2) (hk 10).le,mul_le_mul_of_nonneg_left (top 2 1) (hk 2).le,
      mul_le_mul_of_nonneg_left (top 2 3) (hk 3).le,mul_le_mul_of_nonneg_left (b 2) (hk 2).le]
  have e := eq 3
  have r : m*axisRow (y 3-v) 3 = k 4*(axisRow (y 3-v) 2-axisRow (y 3-v) 3)+k 10*(y 3-v) 7 := by
    simp [offsetSix,six,mobile,vel,velocity,envz_field] at e
    simp [axisRow,offsetSix,six,mobile]
    linarith only [e]
  rw [← hit 3]
  linarith only [congrArg (fun r => c 3*r) r,mul_le_mul_of_nonneg_left (h 3) (hk 10).le,
    mul_le_mul_of_nonneg_left (top 3 2) (hk 4).le]

#print axioms axis_losses
theorem axis_peaks (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (hu : u ∈ S)
    (bu : ∀ z ∈ S, |Cut.total (z-v)| ≤ U) (bh : ∀ z ∈ S, |(z-v) 7| ≤ H) :
    ∃ q : Fin 6 → ℝ, (∀ i, 0 ≤ q i) ∧ (∀ z ∈ S, ∀ i, |axisRow (z-v) i| ≤ q i) ∧
    k 0*(q 1-H) ≤ k 1*(q 2-q 1+U) ∧
    k 2*(q 2-q 1-U) ≤ k 3*(q 3-q 2)+k 10*H ∧
    k 4*(q 3-q 2)+m*q 3 ≤ k 10*H := by
  obtain ⟨q,n,b,e,f,g⟩ := axis_losses hk hs hp hu bu bh
  exact ⟨q,n,b,(le_add_of_nonneg_right (mul_nonneg hm (n 1))).trans e,
    (le_add_of_nonneg_right (mul_nonneg hm (n 2))).trans f,g⟩

#print axioms axis_peaks
end
end GlobalEnvZ.Crossing.Net.SlowCore
