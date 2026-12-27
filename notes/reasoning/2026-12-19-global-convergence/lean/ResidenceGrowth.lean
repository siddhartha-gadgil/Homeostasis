import ResidenceAllowance
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section

def delay (k : Fin 11 → ℝ) := (k 2+k 3+k 4)/(k 2*k 4)+1/k 7

theorem stimulated (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (c : ℝ) (hc : 2 ≤ c) (hc' : c ≤ 2.4) (ha : Sensor.ratio k ≤ c)
    (ht : loadRate m E R f*(1-c*(k 9+k 10)*delay k) ≤ k 9+(2.4-c)*(k 9+k 10) ∨
      1 ≤ (2.4*(k 9+k 10)+k 9)*delay k) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have he : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have ht' : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hcx : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have low := mul_le_mul_of_nonneg_right lo hr.le
  have high := mul_le_mul_of_nonneg_right hi hr.le
  obtain ⟨l⟩ := equilibrium_potential k m E R x hk hm hx tx
    (by change Sensor.ratio k * E ≤ x 6; linarith [mul_le_mul_of_nonneg_right (ha.trans hc') hE.le])
  let q := freeze k x hk hx.1
  have cp : 0 < competition q := div_pos (mul_pos q.hC q.hF)
    (mul_pos q.hB (add_pos q.hD q.hF))

  have hb : 1 ≤ c*(1/competition q) := by
    rw [← mul_div_assoc,le_div_iff₀ cp,one_mul,mul_one]; exact ha
  have hl := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    x (fun i => (hx.1 i).le) tx).1
  have hd : l.rate ≤ loadRate m E R f := by
    apply (le_div_iff₀ hE).mpr
    rw [potential_rate k m E R x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm
    unfold Potential.W
    linarith [hx.1 7]
  obtain ⟨eq,t,_⟩ := accounting l
  have tp : 0 < cycle q := add_pos
    (div_pos (add_pos (add_pos q.hC q.hD) q.hF) (mul_pos q.hC q.hF))
    (one_div_pos.mpr q.hJ)
  have wp : 0 < waiting q := div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)
  let z := l.a+l.extra
  have bd : z + 2*(1+l.p-l.rate/k 7) ≤ 2.4 := by
    rw [show 1+l.p-l.rate/k 7 = l.rate*waiting q from eq]
    apply allowance q.hK (hk 9).le tp.le wp.le hc hc' hb l.nonneg
      (l.bounds (hk 10).le).1 hd t _ ht
    rw [show q.K = k 9+k 10 from rfl,add_sub_cancel_left]; rfl
  obtain ⟨hz,hw⟩ := share_of_width k m E R x hk hm hx l (z-0.4)
    (by linarith only [bd]) (by linarith)
  rw [show 2-(z-0.4) = 2.4-z by ring] at hw
  exact stimulated_share k m E R f x hk hm hE hx tx hR hf lo hi l
    ⟨show z ≤ 2.4 by linarith only [hz],hw⟩

theorem stimulated_exit (k : Fin 11 → ℝ) (m E R f : ℝ) (x : State)
    (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hE : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (hR : 35*E ≤ R) (hf : x 6+x 7 = f*R) (lo : 0.24 ≤ f) (hi : f ≤ 3/10)
    (ha : Sensor.ratio k ≤ 2) (hd : 5*loadRate m E R f ≤ 7*k 9+2*k 10) :
    Cut.ClassGlobal k m E R := by
  apply stimulated k m E R f x hk hm hE hx tx hR hf lo hi 2 le_rfl (by norm_num) ha
  left
  have hp : 0 < delay k := add_pos
    (div_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4)) (mul_pos (hk 2) (hk 4)))
    (one_div_pos.mpr (hk 7))
  have hl : 0 ≤ loadRate m E R f := by
    have hr : 0 < R := by linarith
    have hfp : 0 < f := by linarith
    unfold loadRate
    positivity
  linarith only [hd,mul_nonneg hl (mul_pos (add_pos (hk 9) (hk 10)) hp).le]

#print axioms stimulated
#print axioms stimulated_exit
end
end GlobalEnvZ.Residence
