import ResidenceTwinGain
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

theorem twin_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    (l : Potential (freeze k x hk hx.1) (k 10))
    (B : ℝ) (hb : E ≤ B) (hw : Width l x E B)
    (core : ∀ S, Core k m E R S → (m = 0 → ∀ u ∈ S, l.W u < R + E) →
      ∀ z ∈ S, l.L z ≤ -E+B)
    (hy : 4*(B+E) ≤ x 6) (hr : 4*(B+E) ≤ x 4) :
    Cut.ClassGlobal k m E R := by
  have ht : x 4+x 5+x 6+x 7 = R := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have py := hx.1 6
  have pr := hx.1 4
  have pp := hx.1 3
  have pb := he.trans_le hb
  have pR : 0 < R := by linarith [hx.1 5,hx.1 7]
  let j := (x 6+E)/(x 6+E+x 4)
  let ρ := (x 6+E)/R
  have jp : 0 ≤ ρ := by unfold ρ; positivity
  have tot : x 6+x 4 ≤ R := by linarith [hx.1 5,hx.1 7]
  have ju : ρ ≤ 1 := (div_le_one pR).mpr (by linarith)
  have low := (l.range (hk 10).le (le_add_of_nonneg_left (hk 9).le)
    x (fun i => (hx.1 i).le) tx).1
  have le : l.rate*x 3 ≤ m*(x 6+E) := by
    apply le_trans (mul_le_mul_of_nonneg_left (show x 3 ≤ E by
      linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 5,hx.1 7]) l.nonneg)
    rw [potential_rate k m E R x hk hx l tx]
    apply mul_le_mul_of_nonneg_left _ hm
    unfold Potential.W
    linarith
  let u := k 8*((k 10+l.rate)/(k 9+k 10))*x 0
  let v := l.rate*x 3/x 4
  have pu : 0 < u := mul_pos (mul_pos (hk 8) (div_pos (add_pos_of_pos_of_nonneg (hk 10)
    l.nonneg) (add_pos (hk 9) (hk 10)))) (hx.1 0)
  have pv : 0 ≤ v := div_nonneg (mul_nonneg l.nonneg pp.le) pr.le
  have hj : v/(m+u+v) ≤ j := by
    unfold j
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have ve : v*x 4 = l.rate*x 3 := div_mul_cancel₀ _ pr.ne'
    linarith only [le,ve,mul_pos pu (add_pos py he)]
  have pool : x 6+E ≤ ρ*R := (div_mul_cancel₀ _ pR.ne').symm.le
  apply from_endpoints k m E R ρ x hk hm he pR hx tx l pool jp ju B core
  intro Y _ _ _ _ y ty _ bounds
  have d : 0 < 4*(B+E) := by positivity
  obtain ⟨n,g⟩ := twin_gain he hb le_rfl hy hr tot
  exact endpoint_share k m E R j x hk hm he hx tx l hj y ty _ _ _ le_rfl
    (one_div_le_one_div_of_le d hr) (by positivity) n 1.012 B _ _ (by norm_num)
    (by positivity) (by positivity) hw bounds g

#print axioms twin_global
end
end GlobalEnvZ.Residence
