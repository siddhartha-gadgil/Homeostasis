import EqualRates
import NineSecant
import Mathlib.Analysis.Calculus.LocalExtr.Basic

namespace GlobalEnvZ.Area
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
open Priced.Equal (rates)
noncomputable section

/-- The only orbit information needed for the peak estimates is two-sided tangency. -/
structure Support (k : Nine.Rates) (m E R : ℝ) (S : Set Species) : Prop where
  compact : IsCompact S
  ne : S.Nonempty
  nn : ∀ x ∈ S, 0 ≤ x
  totals : ∀ x ∈ S, envzCons x = ![E,R]
  curve : ∀ x ∈ S, ∃ z : ℝ → Species, z 0 = x ∧
    HasDerivAt z (velocity k m E R x) 0 ∧ ∀ᶠ t in 𝓝 0, z t ∈ S

variable {b I J l m E R : ℝ} {S : Set Species} {k : Nine.Rates}

theorem Support.peak (h : Support k m E R S) (f : Species → ℝ) (hf : Continuous f)
    (hd : ∀ (z : ℝ → Species) (v : Species), HasDerivAt z v 0 →
      HasDerivAt (fun t => f (z t)) (f v) 0) :
    ∃ x ∈ S, (∀ y ∈ S, f y ≤ f x) ∧ f (velocity k m E R x) = 0 := by
  obtain ⟨x,hx,hmax⟩ := h.compact.exists_isMaxOn h.ne hf.continuousOn
  obtain ⟨z,hz,dz,hs⟩ := h.curve x hx
  refine ⟨x,hx,fun _ hy => hmax hy,?_⟩
  have hm : IsLocalMax (fun t => f (z t)) 0 := by
    filter_upwards [hs] with t ht
    simpa only [hz] using (show f (z t) ≤ f (z 0) by rw [hz]; exact hmax ht)
  exact hm.hasDerivAt_eq_zero (hd z _ dz)

def excess (x : Species) : ℝ := x 6 - (3*x 0/2 + x 1 + x 2/2 + x 7)

theorem Support.shifted (h : Support (rates b I J l) m E R S)
    (hl : 0 < l) (hm : 0 < m) (he : 0 ≤ E) :
    ∀ y ∈ S, l * excess y < 1 := by
  obtain ⟨x,hx,hmax,hv⟩ := h.peak excess (by unfold excess; fun_prop) (by
    intro z v d
    have p := hasDerivAt_pi.mp d
    exact (p 6).sub (((((p 0).const_mul 3).div_const 2).add (p 1) |>.add
      ((p 2).div_const 2)).add (p 7)))
  have eq : excess (velocity (rates b I J l) m E R x) =
      x 0 / 2 * (1-l*x 6) - m*(E+excess x) := by
    simp [excess,velocity,envz_field,rates]
    ring
  intro y hy
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hmax y hy) hl.le)
  by_contra! bad
  have hn : ∀ i, 0 ≤ x i := h.nn x hx
  have le : excess x ≤ x 6 := by
    unfold excess
    linarith [hn 0,hn 1,hn 2,hn 7]
  have pos : 0 < excess x := pos_of_mul_pos_right (by linarith : 0 < l * excess x) hl.le
  have neg := mul_nonpos_of_nonneg_of_nonpos (div_nonneg (hn 0) (by norm_num : (0:ℝ) ≤ 2))
    (show 1-l*x 6 ≤ 0 by linarith [mul_le_mul_of_nonneg_left le hl.le])
  linarith [mul_pos hm (add_pos_of_nonneg_of_pos he pos)]

theorem Support.mass (h : Support k m E R S) {x : Species} (hx : x ∈ S) :
    x 0 + x 1 + x 2 + x 3 + x 5 + x 7 = E ∧ x 4 + x 5 + x 6 + x 7 = R := by
  constructor
  · simpa [envzCons] using congrFun (h.totals x hx) 0
  · simpa [envzCons] using congrFun (h.totals x hx) 1

theorem Support.output (h : Support (rates b I J l) m E R S)
    (hl : 0 < l) (hm : 0 < m) (hj : J ≤ 1)
    (small : l*R ≤ 2 ∨ l*E ≤ 6/7) :
    ∀ y ∈ S, l*y 6 ≤ 2 := by
  obtain ⟨x,hx,hmax,hv⟩ := h.peak (fun x => x 6) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 6)
  intro y hy
  apply le_trans (mul_le_mul_of_nonneg_left (hmax y hy) hl.le)
  have hn : ∀ i, 0 ≤ x i := h.nn x hx
  obtain ⟨e,r⟩ := h.mass hx
  rcases small with hr|he
  · exact le_trans (mul_le_mul_of_nonneg_left (by linarith [hn 4,hn 5,hn 7] : x 6 ≤ R) hl.le) hr
  by_contra! bad
  simp [velocity,rates,envz_field] at hv
  have a : 3*x 0 ≤ E := by
    linarith [mul_le_mul_of_nonneg_right bad.le (hn 0),
      mul_le_mul_of_nonneg_right hj (hn 5),mul_nonneg hm.le (hn 6),hn 1,hn 2,hn 3]
  have shift := h.shifted hl hm (by linarith [hn 0]) x hx
  have le : x 6 - excess x ≤ 7*E/6 := by
    unfold excess
    linarith [hn 2,hn 3,hn 5]
  linarith [mul_le_mul_of_nonneg_left le hl.le]

#print axioms Support.shifted
#print axioms Support.output

/-- At four separate maxima the cumulative sensor balances form a triangular
chain of bounds on increments. No comparison flow is required. -/
theorem Support.supply (h : Support (rates b I J l) m E R S)
    (hl : 0 < l) (hm : 0 < m) {P : ℝ}
    (cap : ∀ x ∈ S, m*E + J*x 5 ≤ P) (small : l*P ≤ 2/17) :
    ∀ y ∈ S, l*y 6 ≤ 2 := by
  obtain ⟨x,hx,hmax,_⟩ := h.peak (fun x => x 6) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 6)
  obtain ⟨a,ha,ma,da⟩ := h.peak (fun x => x 7) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 7)
  obtain ⟨u,hu,mu,du⟩ := h.peak (fun x => x 7 + x 0) (by fun_prop) (by
    intro _ _ d
    have p := hasDerivAt_pi.mp d
    exact (p 7).add (p 0))
  obtain ⟨v,hv,mv,dv⟩ := h.peak (fun x => x 7 + x 0 + x 1) (by fun_prop) (by
    intro _ _ d
    have p := hasDerivAt_pi.mp d
    exact ((p 7).add (p 0)).add (p 1))
  obtain ⟨w,hw,mw,dw⟩ := h.peak (fun x => x 7 + x 0 + x 1 + x 2) (by fun_prop) (by
    intro _ _ d
    have p := hasDerivAt_pi.mp d
    exact (((p 7).add (p 0)).add (p 1)).add (p 2))
  simp [velocity,envz_field,rates] at da du dv dw
  have nn : ∀ z ∈ S, ∀ i, 0 ≤ z i := h.nn
  have ne : 0 ≤ E := by
    linarith only [(h.mass hx).1,nn x hx 0,nn x hx 1,nn x hx 2,nn x hx 3,nn x hx 5,nn x hx 7]
  have d : w 7+w 0+w 1+w 2 ≤ v 7+v 0+v 1+P := by
    linarith only [dw,cap w hw,mv w hw,mul_nonneg hm.le
      (add_nonneg (add_nonneg (add_nonneg (nn w hw 7) (nn w hw 0)) (nn w hw 1)) (nn w hw 2))]
  have c : v 7+v 0+v 1 ≤ u 7+u 0+2*P := by
    linarith only [dv,cap v hv,mu v hv,mw v hv,d,mul_nonneg hm.le
      (add_nonneg (add_nonneg (nn v hv 7) (nn v hv 0)) (nn v hv 1))]
  have q : u 7+u 0 ≤ a 7+2*P := by
    linarith only [du,ma u hu,mv u hu,c,mul_nonneg hm.le (add_nonneg (nn u hu 7) (nn u hu 0))]
  have Y := mul_nonneg hl.le (nn x hx 6)
  have top : a 7 ≤ (l*x 6)*P := by
    linarith only [da,mul_nonneg hm.le (nn a ha 7),
      mul_le_mul_of_nonneg_right (hmax a ha) (mul_nonneg hl.le (nn a ha 0)),
      mul_le_mul_of_nonneg_left (show a 0 ≤ 2*P by linarith only [mu a ha,q]) Y]
  have L : 2*(x 6 - excess x) ≤ (11+3*(l*x 6))*P := by
    unfold excess
    linarith only [mu x hx,mv x hx,mw x hx,top,q,c,d,nn x hx 7]
  intro y hy
  apply le_trans (mul_le_mul_of_nonneg_left (hmax y hy) hl.le)
  linarith only [h.shifted hl hm ne x hx,mul_le_mul_of_nonneg_left L hl.le,
    mul_le_mul_of_nonneg_left small (show 0 ≤ 11+3*(l*x 6) by linarith only [Y])]

#print axioms Support.supply

def PeakTest (J l m E R : ℝ) : Prop :=
  l*R ≤ 2 ∨ l*E ≤ 6/7 ∨ l*(m*E + J*min E R) ≤ 2/17

theorem Support.bound (h : Support (rates b I J l) m E R S)
    (hl : 0 < l) (hm : 0 < m) (hj : J ∈ Icc (0:ℝ) 1)
    (test : PeakTest J l m E R) : ∀ y ∈ S, l*y 6 ≤ 2 := by
  rcases test with hr|he|hs
  · exact h.output hl hm hj.2 (.inl hr)
  · exact h.output hl hm hj.2 (.inr he)
  apply h.supply hl hm _ hs
  intro x hx
  obtain ⟨e,r⟩ := h.mass hx
  have nn : ∀ i, 0 ≤ x i := h.nn x hx
  apply add_le_add_right
  apply mul_le_mul_of_nonneg_left _ hj.1
  exact le_min (by linarith [nn 0,nn 1,nn 2,nn 3,nn 7]) (by linarith [nn 4,nn 6,nn 7])

#print axioms Support.bound

theorem of_core (h : Critical.Core k m E R S) (hne : S.Nonempty) :
    Support k m E R S := by
  refine ⟨h.compact,hne,h.nonneg,h.totals,?_⟩
  intro x hx
  obtain ⟨z,hz,hs,hd⟩ := h.lift x hx
  exact ⟨z,hz,by simpa only [hz] using hd 0,Eventually.of_forall hs⟩

theorem Support.complex (h : Support (rates b I J l) m E R S)
    (hb : 0 ≤ b) (hd : 0 < I+J+m) :
    ∀ y ∈ S, y 5 ≤ min (min E R) (b*E*R/(I+J+m)) := by
  obtain ⟨x,hx,hmax,hv⟩ := h.peak (fun x => x 5) (by fun_prop)
    (fun _ _ d => hasDerivAt_pi.mp d 5)
  have nn : ∀ i, 0 ≤ x i := h.nn x hx
  obtain ⟨e,r⟩ := h.mass hx
  intro y hy
  apply le_trans (hmax y hy)
  have p : x 3 + x 5 ≤ E := by linarith [nn 0,nn 1,nn 2,nn 7]
  have q : x 4 + x 5 ≤ R := by linarith [nn 6,nn 7]
  refine le_min (le_min (by linarith [nn 3]) (by linarith [nn 4])) ((le_div_iff₀ hd).mpr ?_)
  simp [velocity,envz_field,rates] at hv
  have hp : x 3 ≤ E := by linarith [nn 5]
  have hq : x 4 ≤ R := by linarith [nn 5]
  linarith only [hv,mul_le_mul (mul_le_mul_of_nonneg_left hp hb) hq (nn 4)
    (mul_nonneg hb ((nn 3).trans hp))]

theorem Support.sharp (h : Support (rates b I J l) m E R S)
    (hl : 0 < l) (hm : 0 < m) (hb : 0 ≤ b) (hj : 0 ≤ J) (hd : 0 < I+J+m)
    (hs : l*(m*E+J*min (min E R) (b*E*R/(I+J+m))) ≤ 2/17) :
    ∀ y ∈ S, l*y 6 ≤ 2 :=
  h.supply hl hm (fun x hx => add_le_add_right
    (mul_le_mul_of_nonneg_left (h.complex hb hd x hx) hj) _) hs

#print axioms of_core
#print axioms Support.sharp

end
end GlobalEnvZ.Area
