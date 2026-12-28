import NetSlowCoreThinCritical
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



theorem closed_setpoint (hk : ∀ i, 0 < k i) (hp : Growth.PositiveSteady k 0 E R v) :
    v 6 = Growth.Y k := by
  have h := Critical.drift (m := 0) (E := E) (R := R) hk v
  rw [show velocity k 0 E R v = 0 from funext hp.2,zero_mul,add_zero] at h
  have z : Critical.W k 0 = 0 := by simp [Critical.W]
  rw [z] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
    (mul_pos (Critical.coeff hk).2.2.2 (hp.1 0)).ne')

set_option maxHeartbeats 1200000 in
theorem closed_reconstruct (hk : ∀ i, 0 < k i) (he : 0 < E)
    (hs : Core k 0 E R S) (hw : ∀ z ∈ S, 0 < Critical.W k z)
    (hp : Growth.PositiveSteady k 0 E R v) (tp : envzCons v = ![E,R])
    (bd : ∀ z ∈ S, ∀ i : Fin 6, i ≤ 3 → |six (z-v) i| ≤ D)
    (hu : u ∈ S) : mag5 (u-v) ≤ (9+2*Cut.factor k)*D := by
  obtain ⟨a,ha,mn⟩ := hs.compact.exists_isMinOn ⟨u,hu⟩ (continuous_W k).continuousOn
  obtain ⟨b,hb,mx⟩ := hs.compact.exists_isMaxOn ⟨u,hu⟩ (continuous_W k).continuousOn
  have cmp (z) (hz : z ∈ S) := abs_le.mp (critical_compare hk (hs.totals z hz) tp (bd z hz))
  have ca := (cmp a ha).1
  have cb := (cmp b hb).2
  rw [Pi.sub_apply,critical_extreme hk he hs ha (hw a ha) (.inl mn),closed_setpoint hk hp] at ca
  rw [Pi.sub_apply,critical_extreme hk he hs hb (hw b hb) (.inr mx),closed_setpoint hk hp] at cb
  have y : |(u-v) 6| ≤ 2*(1+Cut.factor k)*D := by
    have l : Critical.W k a ≤ Critical.W k u := mn hu
    have r : Critical.W k u ≤ Critical.W k b := mx hu
    apply abs_le.mpr
    constructor <;> linarith only [ca,cb,l,r,(cmp u hu).1,(cmp u hu).2]
  have h : |(u-v) 7| ≤ D := bd u hu 0 (by decide)
  have x : |(u-v) 0+(u-v) 7| ≤ D := bd u hu 1 (by decide)
  have z : |(u-v) 0+(u-v) 7+(u-v) 1| ≤ D := bd u hu 2 (by decide)
  have t : |(u-v) 0+(u-v) 1+(u-v) 2+(u-v) 7| ≤ D := bd u hu 3 (by decide)
  have rows : |(u-v) 0| ≤ 2*D ∧ |(u-v) 1| ≤ 2*D ∧ |(u-v) 2| ≤ 2*D := by
    repeat' apply And.intro
    all_goals apply abs_le.mpr; constructor <;> linarith only [abs_le.mp h,abs_le.mp x,abs_le.mp z,abs_le.mp t]
  unfold mag5 size
  linarith only [rows,h,y]

#print axioms closed_reconstruct

end
end GlobalEnvZ.Crossing.Net.SlowCore
