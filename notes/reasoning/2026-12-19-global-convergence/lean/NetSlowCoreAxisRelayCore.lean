import NetSlowCoreAxisRelayRemoval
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



set_option maxHeartbeats 2000000 in
theorem relay_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (small : k 8*(E+v 6*axisCost P) ≤ a*(k 9+k 10+m)) (ha : a < 1)
    (gain : ∀ M : ℝ, (∀ z ∈ S, |Cut.total (z-v)| ≤ M) →
      (∀ z ∈ S, |(z-v) 7| ≤ a*M) → ∀ z ∈ S, |Cut.total (z-v)-mobile (z-v)| ≤ M+C*(a*M))
    (test : ∀ r ∈ Set.Icc (0 : ℝ) R, let l := k 6+m+k 5*v 3+k 5*r;
      (l*k 10+k 7*(k 5*r*C+k 10))*a < l*m+k 7*(m+k 5*v 3)) (hu : u ∈ S) : u = v := by
  obtain ⟨z,hz,e,bd⟩ := six_coordinate hs hp hu 4
  let M := |Cut.total (z-v)|
  have mn : 0 ≤ M := abs_nonneg _
  have bu (i) (hi : i ∈ S) : |Cut.total (i-v)| ≤ M := bd i hi
  have bh (i) (hi : i ∈ S) : |(i-v) 7| ≤ M := by
    obtain ⟨j,hj,_,bj⟩ := six_coordinate hs hp hi 0
    have h (x) (hx : x ∈ S) : |(x-v) 7| ≤ |(j-v) 7| := bj x hx
    apply (h i hi).trans
    by_contra! bad
    have t := relay_removal hk hm hs hp hj w o small
      (fun x hx => (bu x hx).trans bad.le) h
    exact (lt_irrefl _) (t.trans_lt (by simpa using mul_lt_mul_of_pos_right ha (mn.trans_lt bad)))
  have zero : M = 0 := by
    have gb (i) (hi : i ∈ S) := relay_removal hk hm hs hp hi w o small bu bh
    obtain ⟨r,hr,b⟩ := relay_loop hk hm hs hp tp hz bu gb (gain M bu gb) rfl e
    by_contra h
    have t := mul_lt_mul_of_pos_right (test r hr) (lt_of_le_of_ne mn (Ne.symm h))
    dsimp only [M] at t b
    linarith only [t,b]
  have sc (i) (hi : i ∈ S) := axis_scale hk hm hs hp hi w o bu bh
  have bx (i) (hi : i ∈ S) : |mobile (i-v)| ≤ M := by
    apply (sc i hi).2.1.trans
    rw [zero,mul_zero]
  have ct := (pool_transfer hk hm hs hp tp bx bu hu).1
  have ht := sensor_peak hk hm hs hp bx bu hu
  have t : |(u-v) 2| ≤ M := by
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm)
    simpa only [zero,mul_zero] using ht
  have a := (sc u hu).1
  have x := bx u hu
  have y := bu u hu
  have h := bh u hu
  simp only [zero,mul_zero,abs_nonpos_iff,mobile,Cut.total] at a x y h t ct
  obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
  have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
    (by
      have z1 : (u-v) 1 = 0 := by linarith only [x,a,h,t]
      have z6 : (u-v) 6 = 0 := by linarith only [y,h]
      simp only [AllCapture.total,a,z1,t,ct,z6,h,abs_zero,add_zero,le_refl])
  ext i
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))

#print axioms relay_core
end
end GlobalEnvZ.Crossing.Net.SlowCore
