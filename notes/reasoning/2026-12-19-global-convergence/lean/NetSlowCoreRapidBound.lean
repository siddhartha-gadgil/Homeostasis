import NetSlowCoreRapidRow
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


def rapidRate (k : Nine.Rates) := k 0+k 1+k 2+k 3+k 4+k 10+1

set_option maxHeartbeats 2400000 in
theorem rapid_bound (hk : ∀ i, 0 < k i) (pm : 0 < m)
    (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R v)
    (tp : envzCons v = ![E,R]) (small : speed k E R ≤ 1)
    (bd : ∀ z ∈ S, mag5 (z-v) ≤ M) (mn : 0 ≤ M)
    (ml : (k 0+k 1+k 2+k 3+k 4+k 10+1)*M ≤ m*L)
    (hu : u ∈ S) : mag5 (u-v) ≤ 7*L := by
  have fl (z) (hz : z ∈ S) : k 7*|(z-v) 5| ≤ M :=
    (c_peak hk pm.le hs hp tp bd hz).trans (by simpa using mul_le_mul_of_nonneg_right small mn)
  have r0 (u) (hu : u ∈ S) : |(u-v) 0+(u-v) 7| ≤ L := by
    obtain ⟨z,hz,mx,e⟩ := row_abs hs (funext hp.2) hu 0 7
    apply mx.trans
    apply le_of_mul_le_mul_left _ pm
    rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm]
    obtain ⟨a,b,c,d,_⟩ := mag_rows _ (bd z hz)
    have j := fl z hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at a b c d j ⊢
    have f := abs_le.mp (show |k 7*(z 5-v 5)| ≤ M by rw [abs_mul,abs_of_pos (hk 7)]; exact j)
    apply abs_le.mpr
    constructor <;> linarith only [e,ml,mul_le_mul_of_nonneg_left (abs_le.mp a).1 (hk 0).le,
      mul_le_mul_of_nonneg_left (abs_le.mp a).2 (hk 0).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).1 (hk 1).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).2 (hk 1).le,
      mul_nonneg (hk 2).le mn,mul_nonneg (hk 3).le mn,mul_nonneg (hk 4).le mn,mul_nonneg (hk 10).le mn,mn]
  have r1 (u) (hu : u ∈ S) : |(u-v) 6+(u-v) 7| ≤ L := by
    obtain ⟨z,hz,mx,e⟩ := row_abs hs (funext hp.2) hu 6 7
    apply mx.trans
    apply le_of_mul_le_mul_left _ pm
    rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm]
    obtain ⟨a,b,c,d,_⟩ := mag_rows _ (bd z hz)
    have j := fl z hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at a b c d j ⊢
    have f := abs_le.mp (show |k 7*(z 5-v 5)| ≤ M by rw [abs_mul,abs_of_pos (hk 7)]; exact j)
    apply abs_le.mpr
    constructor <;> linarith only [e,ml,f.1,
      f.2,
      mul_le_mul_of_nonneg_left (abs_le.mp d).1 (hk 10).le,
      mul_le_mul_of_nonneg_left (abs_le.mp d).2 (hk 10).le,
      mul_nonneg (hk 0).le mn,mul_nonneg (hk 1).le mn,mul_nonneg (hk 2).le mn,mul_nonneg (hk 3).le mn,mul_nonneg (hk 4).le mn,mn]
  have r2 (u) (hu : u ∈ S) : |(u-v) 1| ≤ L := by
    obtain ⟨z,hz,mx,e⟩ := row_single hs (funext hp.2) hu 1
    apply mx.trans
    apply le_of_mul_le_mul_left _ pm
    rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm]
    obtain ⟨a,b,c,d,_⟩ := mag_rows _ (bd z hz)
    have j := fl z hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at a b c d j ⊢
    have f := abs_le.mp (show |k 7*(z 5-v 5)| ≤ M by rw [abs_mul,abs_of_pos (hk 7)]; exact j)
    apply abs_le.mpr
    constructor <;> linarith only [e,ml,mul_le_mul_of_nonneg_left (abs_le.mp a).1 (hk 0).le,
      mul_le_mul_of_nonneg_left (abs_le.mp a).2 (hk 0).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).1 (hk 1).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).2 (hk 1).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).1 (hk 2).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).2 (hk 2).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).1 (hk 3).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).2 (hk 3).le,
      f.1,
      f.2,
      mul_nonneg (hk 4).le mn,mul_nonneg (hk 10).le mn,mn]
  have r3 (u) (hu : u ∈ S) : |(u-v) 2| ≤ L := by
    obtain ⟨z,hz,mx,e⟩ := row_single hs (funext hp.2) hu 2
    apply mx.trans
    apply le_of_mul_le_mul_left _ pm
    rw [← abs_of_pos pm,← abs_mul,abs_of_pos pm]
    obtain ⟨a,b,c,d,_⟩ := mag_rows _ (bd z hz)
    have j := fl z hz
    simp [vel,velocity,envz_field] at e
    simp only [Pi.sub_apply] at a b c d j ⊢
    have f := abs_le.mp (show |k 7*(z 5-v 5)| ≤ M by rw [abs_mul,abs_of_pos (hk 7)]; exact j)
    apply abs_le.mpr
    constructor <;> linarith only [e,ml,mul_le_mul_of_nonneg_left (abs_le.mp b).1 (hk 2).le,
      mul_le_mul_of_nonneg_left (abs_le.mp b).2 (hk 2).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).1 (hk 3).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).2 (hk 3).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).1 (hk 4).le,
      mul_le_mul_of_nonneg_left (abs_le.mp c).2 (hk 4).le,
      mul_nonneg (hk 0).le mn,mul_nonneg (hk 1).le mn,mul_nonneg (hk 10).le mn,mn]
  have h := bound_complex hk pm.le hs hp hu r0 r1
  have t (i : Fin 8) (b : |(u-v) i+(u-v) 7| ≤ L) : |(u-v) i| ≤ 2*L := by
    have l := (abs_sub ((u-v) i+(u-v) 7) ((u-v) 7)).trans (add_le_add b h)
    rw [add_sub_cancel_right] at l
    linarith only [l]
  unfold mag5 size
  linarith only [t 0 (r0 u hu),t 6 (r1 u hu),r2 u hu,r3 u hu,h]

#print axioms rapid_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
