import RobustLimit
import AreaGain
namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R : ℝ} {k : Nine.Rates} {S : Set Species} {p : Species}

theorem gain_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (hp : Growth.PositiveSteady k m E R p)
    (small : (k 0+k 7)*(k 5*p 4+k 8*p 6) < m^2) :
    Chemical.Stable k m E R p := by
  have v : Robust.valid (k,m,E,R) := ⟨hk,hm,he,hr⟩
  have iso : ∀ S, Critical.Core k m E R S → S.Subsingleton := by
    intro S h x hx y hy
    have eq := (of_core h ⟨x,hx⟩).gain hk hm hp small
    exact (eq x hx).trans (eq y hy).symm
  obtain ⟨x,hx,st⟩ := Robust.good_of_isolated v iso
  exact (Growth.unique_equilibrium hk hm he hr).unique hx hp ▸
    (show Chemical.Stable k m E R x from st)

def zmin (k : Nine.Rates) (m E : ℝ) := m*E/(k 1+k 2+m)
def pmin (k : Nine.Rates) (m E R : ℝ) :=
  (k 4*(k 2*zmin k m E/(k 3+k 4+m))-(k 7+m)*R)/m
def amin (k : Nine.Rates) (m E R : ℝ) := (k 1*zmin k m E-m*R)/(k 0+m)

theorem free_lower (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    pmin k m E R ≤ p 3 ∧ amin k m E R ≤ p 0 := by
  have r := congrFun (Critical.equilibrium_totals hm p hp.2) 1
  simp [envzCons] at r
  have h := hp.1
  have hc : p 5 ≤ R := by linarith [h 4,h 6,h 7]
  have hh : p 7 ≤ R := by linarith [h 4,h 5,h 6]
  have e0 := hp.2 0
  have e1 := hp.2 1
  have e2 := hp.2 2
  have e3 := hp.2 3
  have e5 := hp.2 5
  have e7 := hp.2 7
  simp [envz_field] at e0 e1 e2 e3 e5 e7
  have hz : zmin k m E ≤ p 1 := by
    apply (div_le_iff₀ (add_pos (add_pos (hk 1) (hk 2)) hm)).mpr
    linarith only [e1,mul_pos (hk 0) (h 0),mul_pos (hk 3) (h 2),mul_pos (hk 7) (h 5)]
  have ht : k 2*zmin k m E/(k 3+k 4+m) ≤ p 2 := by
    apply (div_le_iff₀ (add_pos (add_pos (hk 3) (hk 4)) hm)).mpr
    linarith only [e2,mul_le_mul_of_nonneg_left hz (hk 2).le]
  constructor
  · apply (div_le_iff₀ hm).mpr
    linarith only [e3,e5,mul_le_mul_of_nonneg_left ht (hk 4).le,
      mul_le_mul_of_nonneg_left hc (add_pos (hk 7) hm).le]
  apply (div_le_iff₀ (add_pos (hk 0) hm)).mpr
  linarith only [e0,e7,mul_le_mul_of_nonneg_left hz (hk 1).le,
    mul_le_mul_of_nonneg_left hh hm.le]

/-- A dose test independent of both association rates. -/
theorem abundant (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (ht : 2*(k 0+k 7)*((k 6+k 7+m)*R) < m^2*pmin k m E R)
    (ha : 2*(k 0+k 7)*((k 9+k 10+m)*R) < m^2*amin k m E R) :
    ∃! x, Growth.PositiveSteady k m E R x ∧ Chemical.Stable k m E R x := by
  obtain ⟨x,hx,hu⟩ := Growth.unique_equilibrium hk hm he hr
  refine ⟨x,⟨hx,gain_global hk hm he hr hx ?_⟩,fun _ h => hu _ h.1⟩
  obtain ⟨a,b⟩ := free_lower hk hm hx
  have r := congrFun (Critical.equilibrium_totals hm x hx.2) 1
  simp [envzCons] at r
  have h := hx.1
  have hc : x 5 ≤ R := by linarith [h 4,h 6,h 7]
  have hh : x 7 ≤ R := by linarith [h 4,h 5,h 6]
  have c := hx.2 5
  have d := hx.2 7
  simp [envz_field] at c d
  have f := add_pos (hk 0) (hk 7)
  have u : 2*(k 0+k 7)*(k 5*x 4) < m^2 := by
    apply lt_of_mul_lt_mul_right _ (h 3).le
    have le : k 5*x 4*x 3 ≤ (k 6+k 7+m)*R := by
      linarith only [c,mul_le_mul_of_nonneg_left hc (add_pos (add_pos (hk 6) (hk 7)) hm).le]
    linarith only [mul_le_mul_of_nonneg_left le f.le,ht,mul_le_mul_of_nonneg_left a (sq_nonneg m)]
  have v : 2*(k 0+k 7)*(k 8*x 6) < m^2 := by
    apply lt_of_mul_lt_mul_right _ (h 0).le
    have le : k 8*x 6*x 0 ≤ (k 9+k 10+m)*R := by
      linarith only [d,mul_le_mul_of_nonneg_left hh (add_pos (add_pos (hk 9) (hk 10)) hm).le]
    linarith only [mul_le_mul_of_nonneg_left le f.le,ha,mul_le_mul_of_nonneg_left b (sq_nonneg m)]
  linarith only [u,v]

#print axioms gain_global
#print axioms abundant

theorem high_dose (hk : ∀ i, 0 < k i) (hm : 0 < m) (hr : 0 < R) :
    ∀ᶠ E : ℝ in atTop,
      ∃! x, Growth.PositiveSteady k m E R x ∧ Chemical.Stable k m E R x := by
  have sub {f : ℝ → ℝ} (h : Tendsto f atTop atTop) (c : ℝ) :
      Tendsto (fun x => f x - c) atTop atTop := by
    apply tendsto_atTop.2
    intro a
    filter_upwards [h.eventually (eventually_ge_atTop (a+c))] with x hx
    exact le_sub_iff_add_le.mpr hx
  have hz : Tendsto (fun E => zmin k m E) atTop atTop :=
    (tendsto_id.const_mul_atTop hm).atTop_div_const
      (add_pos (add_pos (hk 1) (hk 2)) hm)
  have ht := (hz.const_mul_atTop (hk 2)).atTop_div_const
    (add_pos (add_pos (hk 3) (hk 4)) hm)
  have hp : Tendsto (fun E => pmin k m E R) atTop atTop :=
    (sub (ht.const_mul_atTop (hk 4)) ((k 7+m)*R)).atTop_div_const hm
  have ha : Tendsto (fun E => amin k m E R) atTop atTop :=
    (sub (hz.const_mul_atTop (hk 1)) (m*R)).atTop_div_const (add_pos (hk 0) hm)
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (hp.const_mul_atTop (pow_pos hm 2)).eventually
      (eventually_gt_atTop (2*(k 0+k 7)*((k 6+k 7+m)*R))),
    (ha.const_mul_atTop (pow_pos hm 2)).eventually
      (eventually_gt_atTop (2*(k 0+k 7)*((k 9+k 10+m)*R)))] with E he a b
  exact abundant hk hm he hr a b

#print axioms high_dose

end
end GlobalEnvZ.Area
