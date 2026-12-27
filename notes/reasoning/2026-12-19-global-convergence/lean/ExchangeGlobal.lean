import ExchangeCore
import RobustLimit
import AreaDose
namespace GlobalEnvZ.Exchange
open Width Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R t : ℝ} {x p : Species} {S : Set Species}

theorem Bound.all_totals (test : Bound k m t) : Area.Across k m := by
  intro E R p hp
  have hk := test.pos
  have hm := (hk 3).trans_le test.off
  have tx := Critical.equilibrium_totals hm p hp.2
  have a := congrFun tx 0
  have b := congrFun tx 1
  simp [envzCons] at a b
  have he : 0 < E := by linarith only [a,hp.1 0,hp.1 1,hp.1 2,hp.1 3,hp.1 5,hp.1 7]
  have hr : 0 < R := by linarith only [b,hp.1 4,hp.1 5,hp.1 6,hp.1 7]
  have v : Robust.valid (k,m,E,R) := ⟨hk,hm,he,hr⟩
  have iso : ∀ S, Critical.Core k m E R S → S.Subsingleton := by
    intro S h x hx y hy
    have eq := test.singleton (Area.of_core h ⟨x,hx⟩) hp
    exact (eq x hx).trans (eq y hy).symm
  obtain ⟨x,hx,st⟩ := Robust.good_of_isolated v iso
  exact (Growth.unique_equilibrium hk hm he hr).unique hx hp ▸
    (show Chemical.Stable k m E R x from st)

theorem comparison (hk : ∀ i, 0 < k i) (ht : 0 < g t) :
    pair k t ≤ k 4*g t + cost k t := by
  let L := max (k 10/g t) (t*k 3/g t)
  let Z := residual k t+t*(k 0-k 3)
  have le : max (k 10/g t) (t*k 3/g t-k 4) ≤ L :=
    max_le (le_max_left _ _) ((sub_le_self _ (hk 4).le).trans (le_max_right _ _))
  have b : max (k 4*g t+residual k t+t*(k 0-k 3)) 0 ≤ k 4*g t+max Z 0 := by
    apply max_le
    · rw [add_assoc]
      exact add_le_add le_rfl (le_max_left _ _)
    exact add_nonneg (mul_pos (hk 4) ht).le (le_max_right _ _)
  change _ + _ ≤ k 4*g t+(L+max Z 0)
  linarith only [le,b]

theorem exchange (hk : ∀ i, 0 < k i) (hn : 0 ≤ t) (ht : 0 < g t)
    (he : 0 ≤ residual k t) (hd : k 3 ≤ m) (hx : t*k 3+g t*k 0 ≤ m)
    (hy : k 4*g t+cost k t ≤ m) : Area.Across k m := by
  have c : 0 < cost k t :=
    add_pos_of_pos_of_nonneg (lt_max_of_lt_left (div_pos (hk 10) ht)) (le_max_right _ _)
  exact Bound.all_totals (t := t) ⟨hk,hn,ht,he,hd,hx,by linarith,
    by linarith [mul_pos (hk 4) ht],(comparison hk ht).trans hy⟩

theorem equal_binding (hk : ∀ i, 0 < k i) (h : k 1 = k 2) (ha : k 0 = 1)
    (hd : k 3 = 1) (hf : k 4 = 1) (ho : k 10 = 1) (hm : 5/2 ≤ m) :
    Area.Across k m := by
  apply exchange hk (by norm_num : (0:ℝ) ≤ 1/2) <;>
    norm_num [cost,residual,g,h,ha,hd,hf,ho,max_def] <;> linarith

#print axioms Bound.all_totals
#print axioms exchange
#print axioms equal_binding
/-- The joint estimate removes the additive phosphorylation cost
when dissociation dominates both release and phosphorylation. -/
theorem release (hk : ∀ i, 0 < k i) (hb : k 1 ≤ k 2)
    (ho : (k 1+k 2)*k 10 ≤ k 2*k 3)
    (hf : k 2*k 4+k 1*k 0 ≤ k 1*k 3) (hm : k 3 ≤ m) :
    Area.Across k m := by
  let t := k 1/(k 1+k 2)
  have b := hk 1
  have c := hk 2
  have s := add_pos b c
  have ht : 0 < t := div_pos b s
  have eg : g t = k 2/(k 1+k 2) := by unfold g t; field_simp; ring
  have hg : 0 < g t := eg.symm ▸ div_pos c s
  have e : residual k t = 0 := by unfold residual; rw [eg]; unfold t; field_simp; ring
  have u : k 4*g t+t*k 0 ≤ t*k 3 := by
    rw [eg]
    unfold t
    field_simp
    linarith only [hf]
  have a : k 0 ≤ k 3 := by
    apply le_of_mul_le_mul_left _ b
    linarith only [hf,mul_pos c (hk 4)]
  have l : t*k 3/g t ≤ k 3 := by
    rw [div_le_iff₀ hg,eg]
    unfold t
    field_simp
    exact mul_le_mul_of_nonneg_right hb (hk 3).le
  have h : k 10/g t ≤ k 3 := by
    rw [div_le_iff₀ hg,eg]
    field_simp
    linarith only [ho]
  have y := mul_le_mul_of_nonneg_left a hg.le
  have z : t*k 3+g t*k 3 = k 3 := by unfold g; ring
  apply Bound.all_totals (t := t)
  refine ⟨hk,ht.le,hg,e.ge,hm,by linarith only [y,z,hm],?_,?_,?_⟩
  · linarith only [u,z,hm,mul_pos hg (hk 3),mul_pos ht (hk 0)]
  · unfold cost
    rw [max_eq_right (show residual k t+t*(k 0-k 3) ≤ 0 by
      linarith only [e,mul_le_mul_of_nonneg_left a ht.le]),add_zero]
    exact (max_le h l).trans hm
  unfold pair
  rw [max_eq_right (show k 4*g t+residual k t+t*(k 0-k 3) ≤ 0 by
    linarith only [u,e]),add_zero]
  exact (max_le h ((sub_le_self _ (hk 4).le).trans l)).trans hm

#print axioms release

/-- A strict separation from the entire original family of exchange weights. -/
theorem separation (hk : ∀ i, 0 < k i) (hb : 10 ≤ k 1) (hc : k 1 = k 2)
    (ha : k 0 = 1) (hd : k 3 = 4) (hf : k 4 = 3) (ho : k 10 = 2) :
    Area.Across k 4 ∧ ∀ t, 0 ≤ t → 0 < g t → 0 ≤ residual k t →
      4 < k 4*g t+cost k t := by
  refine ⟨release hk hc.le ?_ ?_ hd.le,?_⟩
  · rw [ho,hd,← hc]; linarith
  · rw [hf,ha,hd,← hc]; linarith
  intro t hn hg he
  have h : t ≤ 1/2 := by
    have z := (div_le_iff₀ hg).mp (sub_nonneg.mp he)
    rw [← hc] at z
    unfold g at z
    apply le_of_mul_le_mul_left _ (hk 1)
    linarith
  have l : 1/2 ≤ g t := by unfold g; linarith
  have r := le_max_left (k 10/g t) (t*k 3/g t)
  unfold cost
  rw [hf]
  rcases le_total (1/3) t with u|u
  · have f : 3 ≤ k 10/g t := by rw [le_div_iff₀ hg,ho]; unfold g; linarith
    linarith only [l,r,f,le_max_right (residual k t+t*(k 0-k 3)) 0]
  have f : 5 ≤ residual k t := by
    unfold residual
    rw [le_sub_iff_add_le,add_comm,← le_sub_iff_add_le,div_le_iff₀ hg,← hc]
    unfold g
    linarith only [mul_le_mul_of_nonneg_left u (show 0 ≤ 2*k 1-5 by linarith),hb]
  have w := le_max_left (residual k t+t*(k 0-k 3)) 0
  rw [hd] at r
  rw [ha,hd] at w ⊢
  have v := (div_pos (hk 10) hg).trans_le r
  apply lt_of_lt_of_le _ (add_le_add le_rfl (add_le_add v.le w))
  linarith only [l,f,u]

#print axioms separation

end
end GlobalEnvZ.Exchange
