import NetRows
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}


theorem comparison (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hp : Growth.PositiveSteady k m E R p) (h : Support k m E R S)
    {d : ℝ} (hd : 0 < d)
    (hh : ∀ x ∈ S, s*(x 7-p 7) ≤ d*p 7)
    (hc : ∀ x ∈ S, k 7*(s*(x 5-p 5)-d*p 5) ≤ 0) :
    ∀ x ∈ S, X (s • (x-p)-d • p) < 0 := by
  let q (x : Species) := s • (x-p)-d • p
  obtain ⟨a,ha,ma,da⟩ := peak h xt s p
  obtain ⟨b,hb,mb,db⟩ := peak h yt s p
  obtain ⟨c,hc',mc,dc⟩ := peak h ut s p
  have ax (y : Species) (hy : y ∈ S) : X (q y) ≤ X (q a) := by
    have l := ma y hy
    simp only [q,X,Pi.sub_apply] at l ⊢
    linarith only [l]
  have by' (y : Species) (hy : y ∈ S) : Y (q y) ≤ Y (q b) := by
    have l := mb y hy
    simp only [q,Y,X,Pi.sub_apply] at l ⊢
    linarith only [l]
  have cu (y : Species) (hy : y ∈ S) : U (q y) ≤ U (q c) := by
    have l := mc y hy
    simp only [q,U,Y,X,Pi.sub_apply] at l ⊢
    linarith only [l]
  intro x hx
  apply lt_of_le_of_lt (ax x hx)
  by_contra! na
  have loss := mul_pos (mul_pos hd hm) he
  have af := (shift k m E R s d a p hp).first
  have bf := (shift k m E R s d b p hp).middle
  have cf := (shift k m E R s d c p hp).last
  change X _ = k 1*(Y (q a)-X (q a))+k 0*(q a 7-X (q a))-m*X (q a) at af
  change Y _ = k 2*(X (q b)-Y (q b))+k 3*(U (q b)-Y (q b))+k 7*q b 5+ -d*m*E-m*Y (q b) at bf
  change U _ = k 4*(Y (q c)-U (q c))+k 7*q c 5+ -d*m*E-m*U (q c) at cf
  have aa : q a 7 ≤ 0 := sub_nonpos.mpr (hh a ha)
  have bc : k 7*q b 5 ≤ 0 := hc b hb
  have cc : k 7*q c 5 ≤ 0 := hc c hc'
  have ab : X (q a) ≤ Y (q b) := by
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith only [af,da,mul_nonneg hm.le na,mul_le_mul_of_nonneg_left (by' a ha) (hk 1).le,
      mul_le_mul_of_nonneg_left (aa.trans na) (hk 0).le]
  have nb := na.trans ab
  have cb : Y (q b) < U (q c) := by
    apply lt_of_mul_lt_mul_left _ (hk 3).le
    linarith only [bf,db,bc,loss,mul_nonneg hm.le nb,
      mul_le_mul_of_nonneg_left ((ax b hb).trans ab) (hk 2).le,
      mul_le_mul_of_nonneg_left (cu b hb) (hk 3).le]
  linarith only [cf,dc,cc,loss,mul_nonneg hm.le (nb.trans cb.le),
    mul_le_mul_of_nonneg_left ((by' c hc').trans cb.le) (hk 4).le]

#print axioms comparison
end
end GlobalEnvZ.Crossing.Net
