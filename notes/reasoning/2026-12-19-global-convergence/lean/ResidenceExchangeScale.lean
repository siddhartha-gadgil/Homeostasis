import ResidenceExchangeBand
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem stock_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {S Z g : ℝ} (hs : E ≤ S) (ab : 35*S ≤ R)
    (lo : (Z = 2 ∧ 7*S ≤ x 6+x 7) ∨ (Z = 2.4 ∧ 8.4*S ≤ x 6+x 7))
    (hi : x 6+x 7 ≤ 10.5*S) (hg : 0 ≤ g) (scale : 2*g*E = Z*S)
    (test : exchangeTest k g ∨ stockTest k x g) : Cut.ClassGlobal k m E R := by
  have ht : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have hc : x 5 ≤ S := by linarith only [t,hs,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  have hp : 35*S ≤ x 4+x 6+x 7+S := by linarith only [ht,hc,ab]
  have low : 7*S ≤ x 6+x 7 := by rcases lo with h|h <;> linarith [h.2]
  have lb : 2 ≤ Z := by rcases lo with h|h <;> linarith [h.1]
  have ub : Z ≤ 2.4 := by rcases lo with h|h <;> linarith [h.1]
  refine stock_band hk hm he hx tx hs ab low hi lb ub ?_ hg scale test
  suffices hv : ∃ ρ Y a b n t, ScaledShare.Band Z S (35*S) (x 6) (x 4) (x 7) ρ Y a b n t by
    obtain ⟨ρ,Y,a,b,n,t,g⟩ := hv
    exact ⟨ρ,Y,a,b,n,t,extend_band ab g⟩
  rcases lo with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact ScaledShare.moderate S _ _ _ _ (hx.1 7).le (he.trans_le hs) le_rfl
      (by linarith only [h]) (by linarith only [hi]) hp
  exact ScaledShare.sucrose S _ _ _ _ (hx.1 7).le (he.trans_le hs) le_rfl
    (by linarith only [h]) (by linarith only [hi]) hp

theorem exchange_scale (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {S Z g : ℝ} (hs : E ≤ S) (ab : 35*S ≤ R)
    (lo : (Z = 2 ∧ 7*S ≤ x 6+x 7) ∨ (Z = 2.4 ∧ 8.4*S ≤ x 6+x 7))
    (hi : x 6+x 7 ≤ 10.5*S) (hg : 0 ≤ g) (scale : 2*g*E = Z*S)
    (test : exchangeTest k g) : Cut.ClassGlobal k m E R := by
  exact stock_scale hk hm he hx tx hs ab lo hi hg scale (.inl test)

#print axioms stock_scale
#print axioms exchange_scale
end
end GlobalEnvZ.Residence
