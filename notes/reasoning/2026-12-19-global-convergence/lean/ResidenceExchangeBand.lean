import ResidenceStockBudget
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem stock_band (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {S Z g : ℝ} (hs : E ≤ S) (ab : 35*S ≤ R) (lo : 7*S ≤ x 6+x 7)
    (hi : x 6+x 7 ≤ 10.5*S) (lb : 2 ≤ Z) (ub : Z ≤ 2.4)
    (band : ∃ ρ Y a b n t, ScaledShare.Band Z S R (x 6) (x 4) (x 7) ρ Y a b n t)
    (hg : 0 ≤ g) (scale : 2*g*E = Z*S) (test : exchangeTest k g ∨ stockTest k x g) :
    Cut.ClassGlobal k m E R := by
  have hr : 0 < R := by linarith
  have hS := he.trans_le hs
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have u : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have hc : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hh : x 7 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5]
  have hy : 6*S ≤ x 6 := by linarith
  have bound : part x*Sensor.ratio k ≤ g := by
    rcases test with h|h
    · have p : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
        (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
      exact (mul_le_mul_of_nonneg_right (min_le_left _ _) p.le).trans (by linarith [h.1])
    exact h.1
  have adp : x 0+x 7 ≤ 2*part x*E := by
    have sum : x 0+x 7+x 1 ≤ E := by linarith [hx.1 2,hx.1 3,hx.1 5]
    unfold part
    rcases min_choice (1/2 : ℝ) ((x 0+x 7)/(x 0+x 7+x 1)) with h|h <;> rw [h]
    · linarith [hx.1 1]
    have v := add_pos (hx.1 0) (hx.1 7)
    have j := add_pos v (hx.1 1)
    field_simp
    linarith only [sum,he]
  obtain ⟨l⟩ := occupied_potential k m E R x hk hm hx (by
    change Sensor.ratio k*(x 0+x 7) ≤ x 6
    have p : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    linarith only [mul_le_mul_of_nonneg_left adp p.le,
      mul_le_mul_of_nonneg_right bound he.le,scale,hy,hS,mul_le_mul_of_nonneg_right ub hS.le])
  let z := 2*part x*(l.a+l.extra)*E/S
  have ez : z*S = 2*part x*(l.a+l.extra)*E := div_mul_cancel₀ _ hS.ne'
  have pc : 0 ≤ part x := le_min (by norm_num)
    (div_pos (add_pos (hx.1 0) (hx.1 7)) (add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1))).le
  have hz : 0 ≤ z := div_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (add_nonneg (l.bounds (hk 10).le).1 (le_max_left _ _))) he.le) hS.le
  let w := 1+l.p-l.rate/k 7
  let q := freeze k x hk hx.1
  have wp : 0 ≤ w := by
    change 0 ≤ 1+l.p-l.rate/q.J
    rw [(accounting l).1]
    exact mul_nonneg l.nonneg (div_pos (add_pos q.hJ q.hI) (mul_pos q.hJ q.hg)).le
  have gap : z+2*w ≤ Z := by
    apply le_of_mul_le_mul_right _ hS
    have co : part x*(l.a+l.extra)+g*w ≤ g := by
      rcases test with h|h
      · exact exchange_budget hk hm hx l hg h
      exact stock_budget hk hx l h
    linarith only [ez,scale,mul_le_mul_of_nonneg_right co he.le,
      congrArg (fun a => a*w) scale,mul_le_mul_of_nonneg_right lb (mul_nonneg wp hS.le)]
  have cap : z ≤ Z := by linarith only [gap,wp]
  obtain ⟨hw,core⟩ := exchange_width hk hm he hx tx l hs hy (by linarith [hx.1 7]) ez (cap.trans ub)
  have tr := (share_of_width k m E R x hk hm hx l (2+z-Z)
    (by change 2+z-Z+2*w ≤ 2; linarith only [gap]) (by linarith)).2
  rw [show 2-(2+z-Z) = Z-z by ring] at tr
  let U := k 8*((k 10+l.rate)/(k 9+k 10))*x 0
  let V := l.rate*x 3/x 4
  have pu : 0 < U := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have pv : 0 ≤ V := div_nonneg (mul_nonneg l.nonneg (hx.1 3).le) (hx.1 4).le
  have hj : V/(m+U+V) ≤ 1/4*(Z-z) := by
    rw [div_le_iff₀ (by positivity : 0 < m+U+V)]
    exact tr.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right pv)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr cap)))
  obtain ⟨ρ,Y,a,b,n,t₀,cert⟩ := band
  obtain ⟨h₁,h₂,h₃,h₄,hgain⟩ := ScaledShare.band_gain Z S R (x 6) (x 4) (x 7) ρ Y a b n t₀ z
    hS (hx.1 6) (hx.1 4) (hh.trans hs) hz cap cert
  apply from_endpoints k m E R ρ x hk hm he hr hx tx l
    (by linarith only [cert.pool,hs]) cert.low cert.high ((1+z)*S) core
  intro Y' _ _ _ _ y ty _ bounds
  have hρ := cert.low
  apply endpoint_share k m E R _ x hk hm he hx tx l hj y ty _ _ _ h₁ h₂ h₃ h₄
    1.012 _ ((1+z)*S+ρ*S) ((1+z)*S+S) (by norm_num) (by positivity) (by positivity) hw
  · intro i
    obtain ⟨a',b'⟩ := bounds i
    exact ⟨a'.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hs hρ)),
      b'.trans (add_le_add le_rfl hs)⟩
  apply lt_of_le_of_lt _ hgain
  exact mul_le_mul_of_nonneg_left (enlarge_gain ((one_div_pos.mpr (hx.1 6)).le.trans h₁)
    ((one_div_pos.mpr (hx.1 4)).le.trans h₂)
    (mul_nonneg (by norm_num) (sub_nonneg.mpr cap)) hs) (by norm_num)

theorem exchange_band (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {S Z g : ℝ} (hs : E ≤ S) (ab : 35*S ≤ R) (lo : 7*S ≤ x 6+x 7)
    (hi : x 6+x 7 ≤ 10.5*S) (lb : 2 ≤ Z) (ub : Z ≤ 2.4)
    (band : ∃ ρ Y a b n t, ScaledShare.Band Z S R (x 6) (x 4) (x 7) ρ Y a b n t)
    (hg : 0 ≤ g) (scale : 2*g*E = Z*S) (test : exchangeTest k g) :
    Cut.ClassGlobal k m E R := by
  exact stock_band hk hm he hx tx hs ab lo hi lb ub band hg scale (.inl test)

#print axioms stock_band
#print axioms exchange_band
end
end GlobalEnvZ.Residence
