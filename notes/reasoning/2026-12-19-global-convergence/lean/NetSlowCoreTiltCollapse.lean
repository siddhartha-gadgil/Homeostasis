import NetSlowCoreFill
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

theorem tilt_collapse (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pβ : 0 < β) (one : β ≤ 1)
    (hd : k 0*d=1) (hg : k 2*g=k 1*d) (hb : k 4*b=k 3*g) (be : β*(k 9+k 10)=k 10)
    (out : ∀ z ∈ S, k 8*z 6 ≤ H)
    (ll : L ≤ 1/4) (cost : (1+H*(b+g+d))*L ≤ 1/8) (ph : 0 < H)
    (swing : ∀ M : ℝ, (∀ x ∈ S, ∀ y ∈ S, mag5 (x-y) ≤ M) →
      ∀ x ∈ S, ∀ y ∈ S, size (x-y) ≤ L*M)
    (strong : ∀ z ∈ S, 4*(1+H*(b+g))*k 7 < m+β*k 8*z 0) : S.Subsingleton := by
  intro i hi j hj
  have cont : Continuous (fun z : Species × Species => mag5 (z.1-z.2)) := by
    unfold mag5 size
    fun_prop
  obtain ⟨⟨a,p⟩,⟨ha,hp⟩,mx⟩ := (hs.compact.prod hs.compact).exists_isMaxOn
    ⟨(i,j),hi,hj⟩ cont.continuousOn
  let P := mag5 (a-p)
  have h (x) (hx : x ∈ S) (y) (hy : y ∈ S) : mag5 (x-y) ≤ P :=
    mx (a := (x,y)) ⟨hx,hy⟩
  have tight : P ≤ 0 := by
    by_contra! pos
    have low := swing P h
    have small (x) (hx : x ∈ S) (y) (hy : y ∈ S) :
        (1+H*(b+g+d))*size (x-y) ≤ P/8 := by
      linarith only [mul_le_mul_of_nonneg_right cost pos.le,
        mul_le_mul_of_nonneg_left (low x hx y hy) (by positivity : 0 ≤ 1+H*(b+g+d))]
    have gap : 3*P/4 ≤ |a 6-p 6| := by
      have e : P = size (a-p)+|a 6-p 6| := rfl
      linarith only [low a ha p hp,e,mul_le_mul_of_nonneg_right ll pos.le]
    rcases le_total (p 6) (a 6) with e|e
    · rw [abs_of_nonneg (sub_nonneg.mpr e)] at gap
      exact tilt_gap hk hm hs ha hp pos gap h pb pg pd pβ one hd hg hb be out small strong
    rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr e)] at gap
    exact tilt_gap hk hm hs hp ha pos gap h pb pg pd pβ one hd hg hb be out small strong
  have c := (pair_peak hk hm hs hi hj h).trans tight
  obtain ⟨h3,h4⟩ := pools (hs.totals i hi) (hs.totals j hj)
  have t := (h i hi j hj).trans tight
  unfold mag5 size at t
  have az := vanish (v := fun l => |(i-j) l|) (fun _ => abs_nonneg _) h3 h4
    (by unfold AllCapture.total; linarith only [t,c])
  ext l
  exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az l))

#print axioms tilt_collapse
end
end GlobalEnvZ.Crossing.Net.SlowCore
