import NetSlowCoreBandGain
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

def bandEps (k : Nine.Rates) (l B : ℝ) :=
  let d := dampFloor k l B
  d/(d/2+dampTop k B+(dampTop k B)^2/d)

def bandCut (k : Nine.Rates) (l B : ℝ) :=
  let e := bandEps k l B
  (e*dampFloor k l B/2)/(21*bandCoeff k l B e)

theorem band_pos (hk : ∀ i, 0 < k i) (pl : 0 < l) (pb : 0 < B) :
    0 < dampFloor k l B ∧ 0 < bandEps k l B ∧
    0 < bandCoeff k l B (bandEps k l B) ∧ 0 < bandCut k l B := by
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h9 := hk 9
  have h10 := hk 10
  have d : 0 < dampFloor k l B := by unfold dampFloor weight3; positivity
  have t : 0 < dampTop k B := by unfold dampTop; positivity
  have e : 0 < bandEps k l B := by unfold bandEps; dsimp only; positivity
  have c : 0 < bandCoeff k l B (bandEps k l B) := by unfold bandCoeff weight3; positivity
  exact ⟨d,e,c,by unfold bandCut; dsimp only; positivity⟩

theorem band_small (pd : 0 < D) (pc : 0 < C) (pa : 0 < a) (ns : 0 ≤ s)
    (slow : s < D/(21*C)) : a*(C^2/D)*212*s^2 < a*D/2 := by
  have b := (lt_div_iff₀ (by positivity : 0 < 21*C)).mp slow
  have g := pow_lt_pow_left₀ b (by positivity) (by decide : (2:ℕ) ≠ 0)
  apply lt_of_mul_lt_mul_left _ pd.le
  have f := div_mul_cancel₀ (C^2) pd.ne'
  linarith only [mul_lt_mul_of_pos_left g pa,
    congrArg (fun x => a*x*s^2) f,show 0 ≤ a*C^2*s^2 by positivity]

set_option maxHeartbeats 1000000 in
theorem band_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R) (hm : 0 ≤ m)
    (hy : m = 0 → Growth.Y k < R) (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (pl : 0 < l) (pb : 0 < B) (slow : speed k E R < bandCut k l B)
    (test : ∀ S, Core k m E R S → (m = 0 → ∀ z ∈ S, 0 < Critical.W k z) →
      ∀ u ∈ S, Band k m l B v u) : Cut.ClassGlobal k m E R := by
  obtain ⟨pd,pe,pc,_⟩ := band_pos hk pl pb
  let e := bandEps k l B
  let d := dampFloor k l B
  let D := e*d/2
  let C := bandCoeff k l B e
  have pp : 0 < D := div_pos (mul_pos pe pd) (by norm_num)
  have h8 := hk 8
  have h9 := hk 9
  have h10 := hk 10
  have ns : 0 ≤ speed k E R := by
    have h5 := hk 5
    have h6 := hk 6
    have h7 := hk 7
    unfold speed
    positivity
  apply gain_global (ε := k 8*e) hk he hr hm hy hv eq
    (mul_pos h8 (div_pos (sq_pos_of_pos pc) pp)) (band_small pp pc h8 ns slow)
  intro S hs hw u hu
  have band := test S hs hw u hu
  obtain ⟨py,ps⟩ := band.pos hk pl
  refine ⟨by simpa using py,ps,?_,?_⟩
  · have a : k 8*(C^2/D)*(k 8*D) = (k 8*C)^2 := by field_simp
    rw [a]
    exact band_gain hk pl pe band
  apply band_loss hk hm pl pb band pe pd le_rfl
  have pt : 0 < dampTop k B := by unfold dampTop; positivity
  exact (div_mul_cancel₀ d (by change d/2+dampTop k B+(dampTop k B)^2/d ≠ 0
                               have : 0 < d := pd
                               positivity)).le

#print axioms band_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
