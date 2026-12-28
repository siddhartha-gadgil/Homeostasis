import NetSlowCorePoolDrift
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


theorem node_pools (tu : envzCons u = ![E,R]) (tv : envzCons v = ![E,R])
    (bd : ∀ i j, node (u-v) i-node (u-v) j ≤ M) :
    |mobile (u-v)| ≤ M ∧ |(u-v) 6+(u-v) 7| ≤ M := by
  have a := congrFun tu 0
  have b := congrFun tv 0
  have c := congrFun tu 1
  have d := congrFun tv 1
  have f := bd 0 1
  have g := bd 1 0
  have h := bd 1 3
  have l := bd 3 1
  simp [envzCons,node,mobile] at a b c d f g h l ⊢
  constructor <;> apply abs_le.mpr <;> constructor <;> linarith

def exchangeGain (k : Nine.Rates) (m : ℝ) := 2*k 2/(k 3+k 4+m)

set_option maxHeartbeats 2000000 in
theorem pool_global (hk : ∀ i, 0 < k i) (he : 0 < E) (hr : 0 < R)
    (hm : 0 ≤ m) (fast : k 10+(k 4+k 10)*exchangeGain k m < m) :
    Cut.ClassGlobal k m E R := by
  let q := exchangeGain k m
  have pos := add_pos_of_pos_of_nonneg (add_pos (hk 3) (hk 4)) hm
  have pq : 0 < q := div_pos (mul_pos (by norm_num) (hk 2)) pos
  have pm := lt_trans (add_pos (hk 10) (mul_pos (add_pos (hk 4) (hk 10)) pq)) fast
  obtain ⟨v,hp⟩ := Growth.equilibrium_exists hk pm he hr
  have tp := Critical.equilibrium_totals pm _ hp.2
  apply Cut.class_global hk he hr hm (by intro e; linarith)
  intro S hs _
  have eqv (u : Species) (hu : u ∈ S) : u = v := by
    obtain ⟨z,hz,i,j,eq,bd⟩ := node_extreme hs hp hu
    let M := node (z-v) i-node (z-v) j
    have mn : 0 ≤ M := by simpa [M] using bd u hu 0 0
    have qn := mul_nonneg pq.le mn
    have pools' (w) (hw : w ∈ S) := node_pools (hs.totals w hw) tp (bd w hw)
    have bx (w) (hw : w ∈ S) := (pools' w hw).1
    have bu (w) (hw : w ∈ S) := (pools' w hw).2
    have bt (w) (hw : w ∈ S) : |(w-v) 2| ≤ q*M := by
      unfold q exchangeGain
      rw [div_mul_eq_mul_div,le_div_iff₀ pos,mul_comm]
      exact sensor_peak hk hm hs hp bx bu hw
    have mid (w) (hw : w ∈ S) := sensor_mid hk hm hs hp bx bu bt hw
    have bh (w) (hw : w ∈ S) := bound_complex hk hm hs hp hw mid
      (fun a ha => (bu a ha).trans (le_add_of_nonneg_right qn))
    have upper : m*M ≤ k 4*(q*M)+k 10*(M+q*M) :=
      (drift_bound hk hs hp hz i j eq (bd z hz)).trans
        (add_le_add (mul_le_mul_of_nonneg_left (bt z hz) (hk 4).le)
          (mul_le_mul_of_nonneg_left (bh z hz) (hk 10).le))
    have zero : M = 0 := by
      by_contra ne
      change k 10+(k 4+k 10)*q < m at fast
      linarith only [upper,mul_lt_mul_of_pos_right fast (lt_of_le_of_ne mn (Ne.symm ne))]
    have mid' : |(u-v) 0+(u-v) 7| ≤ M+q*M := mid u hu
    have bh' : |(u-v) 7| ≤ M+q*M := bh u hu
    have bx' : |mobile (u-v)| ≤ M := bx u hu
    have bu' : |(u-v) 6+(u-v) 7| ≤ M := bu u hu
    have bt' := bt u hu
    have bc : |(u-v) 5| ≤ M := by
      have a := bd u hu 1 2
      have b := bd u hu 2 1
      change -(u-v) 3-(u-v) 5-(-(u-v) 3) ≤ M at a
      change -(u-v) 3-(-(u-v) 3-(u-v) 5) ≤ M at b
      apply abs_le.mpr
      constructor <;> linarith only [a,b]
    simp only [zero,mul_zero,add_zero,abs_nonpos_iff,mobile] at mid' bh' bx' bu' bt' bc
    obtain ⟨h3,h4⟩ := pools (hs.totals u hu) tp
    have az := vanish (v := fun i => |(u-v) i|) (fun _ => abs_nonneg _) h3 h4
      (by
        have a : (u-v) 0 = 0 := by linarith only [mid',bh']
        have b : (u-v) 1 = 0 := by linarith only [bx',mid',bt']
        have c : (u-v) 6 = 0 := by linarith only [bu',bh']
        simp only [AllCapture.total,a,b,c,bt',bh',bc,abs_zero,add_zero,le_refl])
    ext l
    exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az l))
  exact fun u hu w hw => (eqv u hu).trans (eqv w hw).symm

#print axioms pool_global

end
end GlobalEnvZ.Crossing.Net.SlowCore
