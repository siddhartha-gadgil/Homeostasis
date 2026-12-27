import RadiiPathway
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}

theorem load_equiv (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    k 10*p 7 ≤ 10*m*(p 0+p 7) ↔
    k 10*(k 8*p 6) ≤ 10*m*(k 9+k 10+m+k 8*p 6) := by
  have e : velocity k m E R p 7 = 0 := hp.2 7
  norm_num [velocity,envz_field] at e
  have a := congrArg (fun z => k 10*z) e
  have b := congrArg (fun z => m*z) e
  have pn := add_pos (add_pos (hk 9) (hk 10)) hm
  constructor
  · intro h
    apply le_of_mul_le_mul_left _ (hp.1 0)
    linarith only [a,b,mul_le_mul_of_nonneg_left h pn.le]
  intro h
  apply le_of_mul_le_mul_left _ pn
  linarith only [a,b,mul_le_mul_of_nonneg_left h (hp.1 0).le]

theorem load_safe (hk : ∀ i, 0 < k i) (hm : 0 < m) {y : ℝ} (py : 0 < y)
    (h : k 10*y ≤ 10*m*(k 9+k 10+m+y)) :
    Safe k m (min (k 10/m) (201/20)) y := by
  rcases le_total (k 10/m) (201/20) with u|l
  · rw [min_eq_left u]
    exact automatic hk hm y
  rw [min_eq_right l]
  have po := hk 10
  have q : m*(201/20)/k 10 ≤ 1 := (div_le_one po).mpr
    (by linarith only [(le_div_iff₀ hm).mp l])
  rw [Safe,slack,min_eq_right q]
  field_simp
  linarith only [h,mul_pos hm (hk 9),mul_pos hm po,mul_pos hm py,sq_pos_of_pos hm]

theorem turnover (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (ab : 35*E ≤ R) (a : k 0 ≤ m/10) (b : k 1 ≤ 21/100*m)
    (rate : serial k m ≤ 9/5*m) (hp : Growth.PositiveSteady k m E R p)
    (h : k 10*p 7 ≤ 10*m*(p 0+p 7)) : Robust.good (k,m,E,R) :=
  guarded hk hm he ab a b rate hp
    (load_safe hk hm (mul_pos (hk 8) (hp.1 6)) ((load_equiv hk hm hp).mp h))

theorem serial_flux (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hp : Growth.PositiveSteady k m E R p) :
    k 10*p 7+m*(p 6+p 7) ≤ serial k m*E := by
  have e : p 0+p 1+p 2+p 3+p 5+p 7 = E :=
    congrFun (Critical.equilibrium_totals hm p hp.2) 0
  have q (i) : velocity k m E R p i = 0 := hp.2 i
  have h2 := q 2
  have h3 := q 3
  have h5 := q 5
  have h6 := q 6
  have h7 := q 7
  norm_num [velocity,envz_field] at h2 h3 h5 h6 h7
  have cap := flux hk hm (f := delivery k m/m) (div_mul_cancel₀ _ hm.ne').ge
    (z := p 1) (hp.1 2).le (by linarith only [h2])
    (show p 1+p 2 ≤ E-p 5 by linarith only [e,hp.1 0,hp.1 3,hp.1 7])
  rw [div_mul_cancel₀ _ hm.ne'] at cap
  have c : (delivery k m+k 7+m)*p 5 ≤ delivery k m*E := by
    linarith only [cap,h3,h5,mul_pos hm (hp.1 3)]
  have eq : k 10*p 7+m*(p 6+p 7) = k 7*p 5 := by linarith only [h6,h7]
  have pd := delivery_pos hk hm
  have j := hk 7
  rw [eq,serial,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left c j.le]

#print axioms load_equiv
#print axioms turnover
#print axioms serial_flux
end
end GlobalEnvZ.Width.Radii
