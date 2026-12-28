import NetSlowCoreProductRange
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



def tiltedEnergy (k : Nine.Rates) (p : ℝ) (u : Species) :=
  k 10*chain k u+weight3 k*p*Cut.total u

def decay (k : Nine.Rates) (m p : ℝ) (u : Species) :=
  k 10*(loss3 k u+weight3 k*(u 0+p)*u 7+2*m*chain k u)+weight3 k*p*m*Cut.total u

theorem chain_nn (hk : ∀ i, 0 < k i) (u : Species) : 0 ≤ chain k u := by
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  unfold chain
  positivity

theorem energy_zero (hp : 0 < p) (u : Species) (out : 0 ≤ Cut.total u)
    (yn : 0 ≤ u 6) (comp : (u 0+p)*u 6 ≤ 0) (hk : ∀ i, 0 < k i) (non : tiltedEnergy k p u ≤ 0) :
    mag5 u = 0 := by
  have pw := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have h10 := hk 10
  have g := chain_nn hk u
  unfold tiltedEnergy weight3 at non
  have t : Cut.total u = 0 := by
    by_contra! ne
    linarith only [non,mul_nonneg h10.le g,mul_pos (mul_pos pw hp) (lt_of_le_of_ne out (Ne.symm ne))]
  rw [t,mul_zero,add_zero] at non
  have c := nonpos_of_mul_nonpos_right non h10
  have l := mul_nonneg (mul_pos (hk 2) (hk 4)).le (sq_nonneg (u 0+u 7))
  have r := mul_nonneg (mul_pos (hk 1) (hk 4)).le (sq_nonneg (u 0+u 7+u 1))
  have s := mul_nonneg (mul_pos (hk 1) (hk 3)).le (sq_nonneg (mobile u))
  unfold chain at c
  have z {a b : ℝ} (pa : 0 < a) (h : a*b^2 ≤ 0) : b = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h pa) (sq_nonneg _))
  have a := z (b := u 0+u 7) (mul_pos (hk 2) (hk 4)) (by linarith only [c,r,s])
  have b := z (b := u 0+u 7+u 1) (mul_pos (hk 1) (hk 4)) (by linarith only [c,l,s])
  have d := z (b := mobile u) (mul_pos (hk 1) (hk 3)) (by linarith only [c,l,r])
  unfold mobile at d
  unfold Cut.total at t
  have y : u 6 = 0 := by
    by_contra ne
    have pos := lt_of_le_of_ne yn (Ne.symm ne)
    have e : 0 < u 0+p := by linarith
    exact (mul_pos e pos).ne' (le_antisymm comp (mul_pos e pos).le)
  unfold mag5 size
  rw [y,show u 7 = 0 by linarith,show u 0 = 0 by linarith,
    show u 1 = 0 by linarith,show u 2 = 0 by linarith]
  simp

#print axioms energy_zero

theorem decay_zero (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hp : 0 < p)
    (out : 0 ≤ Cut.total u) (pa : 0 ≤ u 0+p) (comp : (u 0+p)*u 6 ≤ 0)
    (non : decay k m p u ≤ 0) : tiltedEnergy k p u ≤ 0 := by
  have pw : 0 < weight3 k := mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)
  have h10 := hk 10
  have g := chain_nn hk u
  unfold decay at non
  have l : loss3 k u+weight3 k*((u 0+p)*u 7) ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ h10
    linarith only [non,mul_nonneg (mul_nonneg (mul_pos pw hp).le hm) out,
      mul_nonneg (mul_nonneg (mul_nonneg h10.le (by norm_num : (0:ℝ) ≤ 2)) hm) g]
  have q : 0 ≤ (u 0+p)*u 7 := by
    unfold Cut.total at out
    linarith only [comp,mul_nonneg pa out]
  have a := mul_nonneg (mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)).le (sq_nonneg (u 0))
  have b := mul_nonneg (mul_pos (mul_pos (hk 1) (hk 2)) (hk 4)).le (sq_nonneg (u 1))
  have c := mul_nonneg (mul_pos (mul_pos (hk 1) (hk 3)) (hk 4)).le (sq_nonneg (u 2))
  have d := mul_nonneg pw.le q
  unfold loss3 at l
  have z {a b : ℝ} (pa : 0 < a) (h : a*b^2 ≤ 0) : b = 0 :=
    sq_eq_zero_iff.mp (le_antisymm (nonpos_of_mul_nonpos_right h pa) (sq_nonneg _))
  have i := z (b := u 0) (mul_pos (mul_pos (hk 0) (hk 2)) (hk 4)) (by linarith only [l,b,c,d])
  have j := z (b := u 1) (mul_pos (mul_pos (hk 1) (hk 2)) (hk 4)) (by linarith only [l,a,c,d])
  have t := z (b := u 2) (mul_pos (mul_pos (hk 1) (hk 3)) (hk 4)) (by linarith only [l,a,b,d])
  have f : 0 < u 0+p := by rwa [i,zero_add]
  have h : u 7 = 0 := by
    apply le_antisymm _ (nonneg_of_mul_nonneg_right q f)
    apply nonpos_of_mul_nonpos_right _ f
    apply nonpos_of_mul_nonpos_right _ pw
    linarith only [l,a,b,c]
  have y := nonpos_of_mul_nonpos_right comp f
  have o : Cut.total u = 0 := by unfold Cut.total at *; linarith
  simp [tiltedEnergy,o,chain,mobile,i,j,t,h]

#print axioms decay_zero

end
end GlobalEnvZ.Crossing.Net.SlowCore
