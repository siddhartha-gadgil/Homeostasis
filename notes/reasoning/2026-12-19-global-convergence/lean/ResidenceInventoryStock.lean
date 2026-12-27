import ResidenceInventory
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R : ℝ} {x : State}

def available (k : Fin 11 → ℝ) (m E R L : ℝ) :=
  E - (needC k m L+needP k m R L+needT k m R L)

theorem inventory_stock (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {L d : ℝ} (low : L ≤ x 6+x 7)
    (tight : E-need k m R L ≤ d*available k m E R L) :
    part x ≤ d := by
  obtain ⟨cc,_,pp,tt,zz,_⟩ := inventory hk hm hx tx low
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have v := add_pos (add_pos (hx.1 0) (hx.1 7)) (hx.1 1)
  have h : x 0+x 7+x 1 ≤ available k m E R L := by
    unfold available
    linarith only [t,cc,pp,tt]
  apply (min_le_right _ _).trans
  rw [div_le_iff₀ v]
  rcases le_total 1 d with u|u
  · linarith only [hx.1 1,mul_le_mul_of_nonneg_right u v.le]
  have eq : available k m E R L - needZ k m R L = E-need k m R L := by
    unfold available need; ring
  linarith only [zz,eq,tight,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr u)]

theorem inventory_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (tx : envzCons x = ![E,R])
    {L d : ℝ} (ab : 35*E ≤ R) (hl : 0.24*R ≤ L) (low : L ≤ x 6+x 7)
    (upper : R-0.30*R ≤ needC k m (0.30*R) ∨ E ≤ need k m R (0.30*R))
    (tight : E-need k m R L ≤ d*available k m E R L)
    (ha : d*Sensor.ratio k*E ≤ 1.2*(R/35))
    (hb : d*E ≤ 1.2*(R/35)*(k 9+k 10)*delay k) :
    x 6+x 7 < 0.30*R ∧ Cut.ClassGlobal k m E R := by
  have hi : x 6+x 7 < 0.30*R := by
    by_contra! h
    obtain ⟨_,r,_,_,_,u⟩ := inventory hk hm hx tx h
    rcases upper with f|f <;> linarith
  refine ⟨hi,?_⟩
  have hr : 0 < R := by linarith
  let g := 1.2*(R/35)/E
  have eq : g*E = 1.2*(R/35) := div_mul_cancel₀ _ he.ne'
  have pg : 0 ≤ g := by unfold g; positivity
  have h := inventory_stock hk hm hx tx low tight
  refine stock_scale hk hm he hx tx (S := R/35) (Z := 2.4) (by linarith) (by linarith)
    (.inr ⟨rfl,by linarith⟩) (by linarith) pg (by linarith only [eq]) (.inr ⟨?_,?_⟩)
  · have p : 0 < Sensor.ratio k := div_pos (mul_pos (hk 2) (hk 4))
      (mul_pos (hk 1) (add_pos (hk 3) (hk 4)))
    exact (mul_le_mul_of_nonneg_right h p.le).trans
      ((mul_le_mul_iff_left₀ he).mp (ha.trans_eq eq.symm))
  apply h.trans
  apply (mul_le_mul_iff_left₀ he).mp
  rw [← eq] at hb
  linarith only [hb]

#print axioms inventory_stock
#print axioms inventory_global
end
end GlobalEnvZ.Residence
