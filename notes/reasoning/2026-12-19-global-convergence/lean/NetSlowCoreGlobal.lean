import NetSlowCoreHigh
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut
variable {M : ℝ}

def lower (k : Nine.Rates) (L : ℝ) :=
  min 1 (k 1*radius k L/((k 1+k 2+1)*(k 0+1+JointStock.loss k)))

def cutoff (k : Nine.Rates) (L : ℝ) :=
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let q := lower k L
  min (radius k L) (min (q/((1+k 9/k 10)*(2*f+1)))
    (q*min b f/(top b g d f*(b+g+top b g d f))))

theorem lower_pos (hk : ∀ i, 0 < k i) (pl : 0 < L) : 0 < lower k L := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pr := radius_pos hk pl
  unfold lower JointStock.loss
  dsimp only
  positivity

theorem positive (hk : ∀ i, 0 < k i) (pl : 0 < L) : 0 < cutoff k L := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pr := radius_pos hk pl
  have pq := lower_pos hk pl
  unfold cutoff
  dsimp only
  unfold top
  positivity

set_option maxHeartbeats 1800000 in
theorem global_reserve (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (pl : 0 < L) (ex : L ≤ k 6+k 7 ∨ L ≤ reserve k E R L)
    (slow : speed k E R < cutoff k L)
    (small : k 8*capacity k E R < cutoff k L) : ClassGlobal k m E R := by
  have pr := radius_pos hk pl
  have le : cutoff k L ≤ radius k L := min_le_left _ _
  rcases le_total (k 8*(m*E)) (radius k L) with lo|hi
  · exact low_growth hk he hr hm hy pl ex (slow.le.trans le) (small.le.trans le) lo
  have pm : 0 < m := pos_of_mul_pos_left
    (pos_of_mul_pos_right (pr.trans_le hi) (hk 8).le) he.le
  let d := 2/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  let f := (1+(2*k 9+k 10)*(b+g+d)+k 9)/k 10
  let q := lower k L
  let P := capacity k E R
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h5 := hk 5
  have h6 := hk 6
  have h7 := hk 7
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have pf : 0 < f := by unfold f; positivity
  have pw : 0 < top b g d f := by unfold top; positivity
  have pq : 0 < q := lower_pos hk pl
  have pP : 0 < P := cap_pos hk he hr
  have px : 0 < JointStock.loss k := by unfold JointStock.loss; dsimp only; positivity
  have one : q ≤ 1 := min_le_left _ _
  have u : cutoff k L ≤ q/((1+k 9/k 10)*(2*f+1)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  have v : cutoff k L ≤ q*min b f/(top b g d f*(b+g+top b g d f)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  have gap := (lt_div_iff₀ (by positivity)).mp (slow.trans_le v)
  have bound : (1+k 9/k 10)*(2*f+1)*(k 8*P) ≤ q := by
    rw [mul_comm]
    exact (le_div_iff₀ (by positivity)).mp (small.le.trans u)
  have cmp : 1 ≤ (1+k 9/k 10)*(2*f+1) := by
    nlinarith [div_pos h9 h10,mul_pos pf (div_pos h9 h10)]
  have sm : k 8*P ≤ q := by
    linarith only [bound,mul_le_mul_of_nonneg_right cmp (mul_pos h8 pP).le]
  have pay : q ≤ k 1*radius k L/((k 1+k 2+1)*(k 0+1+JointStock.loss k)) := min_le_right _ _
  have big := ((le_div_iff₀ (by positivity)).mp pay).trans (mul_le_mul_of_nonneg_left hi h1.le)
  have cap : (k 1+k 2+1)*((k 0+1)*q+JointStock.loss k*(k 8*P)) ≤ k 8*k 1*(m*E) := by
    linarith only [big,mul_le_mul_of_nonneg_left sm
      (mul_pos (add_pos (add_pos h1 h2) zero_lt_one) px).le]
  have fl (S) (hs : Core k m E R S) (z) (hz : z ∈ S) : k 7*z 5 ≤ P := flux hk hm hs hz
  obtain ⟨p,hp⟩ := Growth.equilibrium_exists hk pm he hr
  apply high hk he hr pm pb pg pd pf (by unfold d; field_simp)
    (by unfold g; field_simp) (by unfold b; field_simp) (by unfold f; field_simp) hp pq
    (JointStock.output hk pm fl pf pq one cap hp bound) one (by rwa [mul_comm] at gap)
  exact fun _ hs _ hx => JointStock.supply hk pm one cap hs (fl _ hs) hx

theorem global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (pl : 0 < L) (ex : L ≤ k 6+k 7)
    (slow : speed k E R < cutoff k L)
    (small : k 8*capacity k E R < cutoff k L) : ClassGlobal k m E R :=
  global_reserve hk he hr hm hy pl (Or.inl ex) slow small

#print axioms global_reserve
#print axioms positive
#print axioms global
end SlowCore
end
end GlobalEnvZ.Crossing.Net
