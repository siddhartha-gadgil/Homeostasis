import WidthCore
import RobustLimit
import AreaDose
namespace GlobalEnvZ.Width
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

theorem Test.global (test : Test k m t) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p)
    (hn : k 8*p 6/(k 9+k 8*p 6) ≤ t) : Chemical.Stable k m E R p := by
  have hk := test.pos
  have hm := (div_pos (hk 2) test.weight).trans_le test.first
  have v : Robust.valid (k,m,E,R) := ⟨hk,hm,he,hr⟩
  have u := (div_le_iff₀ (add_pos (hk 9) (mul_pos (hk 8) (hp.1 6)))).mp hn
  have a : 0 ≤ k 9+k 8*p 6-k 8*p 6/t := by
    apply sub_nonneg.mpr
    rw [div_le_iff₀ test.weight,mul_comm _ t]
    exact u
  have iso : ∀ S, Critical.Core k m E R S → S.Subsingleton := by
    intro S h x hx y hy
    have eq := test.singleton (Area.of_core h ⟨x,hx⟩) hp a
    exact (eq x hx).trans (eq y hy).symm
  obtain ⟨x,hx,st⟩ := Robust.good_of_isolated v iso
  exact (Growth.unique_equilibrium hk hm he hr).unique hx hp ▸
    (show Chemical.Stable k m E R x from st)

theorem Test.all_totals (test : Test k m t) (ht : 1 ≤ t) :
    Area.Across k m := by
  intro E R x hx
  have hk := test.pos
  have hm := (div_pos (hk 2) test.weight).trans_le test.first
  have tx := Critical.equilibrium_totals hm x hx.2
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have he : 0 < E := by linarith only [a,hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 5,hx.1 7]
  have hr : 0 < R := by linarith only [b,hx.1 4,hx.1 5,hx.1 6,hx.1 7]
  apply test.global he hr hx
  exact le_trans ((div_le_one (add_pos (hk 9) (mul_pos (hk 8) (hx.1 6)))).mpr
    (le_add_of_nonneg_left (hk 9).le)) ht

/-- Equivalent scalar constraints on the growth rate. -/
theorem test (hk : ∀ i, 0 < k i) (ht : 0 < t)
    (a : t*k 1 ≤ m) (b : k 2/t ≤ m) (c : t*k 1 + extra k t ≤ m)
    (d : extra k t + k 2/t ≤ m) (e : t*k 1-k 2+extra k t+k 2/t ≤ m) :
    Test k m t := by
  have hm := (div_pos (hk 2) ht).trans_le b
  refine ⟨hk,ht,b,?_,?_⟩
  · rw [add_max]; exact max_le c (by simpa using a)
  simp only [max_add,add_max,max_le_iff]
  constructor <;> constructor <;> linarith [hk 2]

theorem dilution (hk : ∀ i, 0 < k i) (hb : k 1 ≤ m) (hc : k 2 ≤ m)
    (ho : k 10 ≤ m) (hd : k 10+k 2-k 1 ≤ m) : Area.Across k m := by
  apply Test.all_totals (t := 1) _ le_rfl
  apply test hk one_pos <;> simp [extra] <;> linarith

#print axioms Test.global
#print axioms dilution
/-- The paired-row constraint simplifies when the weight is at least one. -/
theorem weighted (hk : ∀ i, 0 < k i) (ht : 1 ≤ t)
    (bound : max (t*k 1) (k 2/t) + max (extra k t) 0 ≤ m) : Area.Across k m := by
  have ht' := zero_lt_one.trans_le ht
  have u := le_max_left (t*k 1) (k 2/t)
  have v := le_max_right (t*k 1) (k 2/t)
  have a := le_max_left (extra k t) 0
  have b := le_max_right (extra k t) 0
  have lower : k 2/t ≤ k 2 := div_le_self (hk 2).le ht
  apply Test.all_totals _ ht
  apply test hk ht' <;> linarith

theorem geometric (hk : ∀ i, 0 < k i) (h : k 1 ≤ k 2)
    (bound : Real.sqrt (k 1*k 2) + max (extra k (Real.sqrt (k 2/k 1))) 0 ≤ m) :
    Area.Across k m := by
  have b := hk 1
  have c := hk 2
  let t := Real.sqrt (k 2/k 1)
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr (by rw [le_div_iff₀ b]; simpa using h)
  have eq : t*k 1 = Real.sqrt (k 1*k 2) := by
    unfold t
    rw [Real.sqrt_div c.le,Real.sqrt_mul b.le]
    field_simp
    nlinarith [Real.sq_sqrt b.le]
  have a : k 2/t = t*k 1 := by
    rw [div_eq_iff (zero_lt_one.trans_le ht).ne']
    calc
      k 2 = t^2 * k 1 := by
        unfold t
        rw [Real.sq_sqrt (div_pos c b).le,div_mul_cancel₀ _ b.ne']
      _ = _ := by ring
  apply weighted hk ht
  rwa [a,max_self,eq]

#print axioms weighted
#print axioms geometric

end
end GlobalEnvZ.Width
