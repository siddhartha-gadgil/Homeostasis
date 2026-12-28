import NetSlowCoreAxisRemoval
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
theorem axis_core (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R v) (tp : envzCons v = ![E,R])
    (w : ExchangeWindow k P) (o : k 10 ≤ P)
    (weak : k 8*R*axisCost P < k 9+k 10)
    (rem : k 8*R*(32+16*P*spanCost P) ≤ k 9+k 10)
    (pr : 16*axisCost P*R ≤ v 3) (hu : u ∈ S) : u = v := by
  obtain ⟨z,hz,e,bd⟩ := six_coordinate hs hp hu 4
  let M := |Cut.total (z-v)|
  have mn : 0 ≤ M := abs_nonneg _
  have bu (i) (hi : i ∈ S) : |Cut.total (i-v)| ≤ M := bd i hi
  have bh (i) (hi : i ∈ S) := axis_output hk hm hs hp hi w o weak bu
  obtain ⟨l,b,g,f,el,eb,pl,pb,pg,pf,ra,rb,ge,fe⟩ := axis_gains hk hm hp
  let L := (g+f)*M
  have fm := mul_nonneg pf.le mn
  have gm := mul_nonneg pg.le mn
  have tr := axis_transfer hk hm hs hp tp w o bu bh pr el ge
  have tr' : Tracks k m E R S v 5 (-k 7) g l (L/8) := by
    intro i hi
    apply (tr i hi).trans
    apply mul_le_mul_of_nonneg_left _ pl.le
    unfold L
    linarith only [fm]
  have fl (i) (hi : i ∈ S) : k 7*|(i-v) 5| ≤ 2*L := by
    have a := filter_bound hs hp hi pl pg.le tr bu
    rw [abs_mul,abs_neg,abs_of_pos (hk 7)] at a
    unfold L
    linarith only [a,gm,fm]
  have tf := axis_removal hk hm hs hp hu w o eb pb pf fe rem bu fl (by unfold L; linarith only [gm])
  have zero : M = 0 := paired_filters hm hs hp hz pl pg ra pb pf rb tr' tf
    (by unfold L; linarith) bu rfl e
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

#print axioms axis_core
end
end GlobalEnvZ.Crossing.Net.SlowCore
