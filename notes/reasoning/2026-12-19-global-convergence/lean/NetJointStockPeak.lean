import NetJointStock
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace JointStock

open Critical Critical.Cut WeakCapture
variable {b g d f l : ℝ}
theorem maximum (hs : Core k m E R S) (hx : x ∈ S) (b g d f l : ℝ) :
    ∃ z ∈ S, joint b g d f l x ≤ joint b g d f l z ∧
      joint b g d f l (velocity k m E R z) = 0 := by
  have cont : Continuous (joint b g d f l) := by unfold joint WeakCapture.stock; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨w,hw,cl,dw⟩ := hs.lift z hz
  refine ⟨z,hz,mx hx,?_⟩
  have loc : IsLocalMax (fun t => joint b g d f l (w t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hw]
    exact mx (cl t)
  have v := dw 0
  rw [hw] at v
  have a (i : Fin 8) := hasDerivAt_pi.mp v i
  exact loc.hasDerivAt_eq_zero (((((((a 0).const_mul (b+g+d)).add
    ((a 1).const_mul (b+g))).add ((a 2).const_mul b)).add
    ((a 5).const_mul (b+g+l))).add ((a 7).const_mul (b+g+d+f))).add ((a 6).const_mul f))

theorem bound (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hx : x ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hf : k 10*f=1) (hd : k 0*d=1)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g) (hl : k 7*(l-f)=1) :
    f*x 6 ≤ f*Growth.Y k+(b+g+d+f+l+f*Cut.factor k)*((b+g)*m*E+(b+g+l)*k 5*E*R) := by
  obtain ⟨z,hz,le,eq⟩ := maximum hs hx b g d f l
  rw [JointStock.balance hf hd hg hb hl] at eq
  have hn := hs.nonneg z hz
  have a : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
  have u : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have p3 : z 3 ≤ E := by linarith [hn 0,hn 1,hn 2,hn 5,hn 7]
  have p4 : z 4 ≤ R := by linarith [hn 5,hn 6,hn 7]
  have mx := mul_le_mul_of_nonneg_left (mul_le_mul p3 p4 (hn 4) ((hn 3).trans p3))
    (mul_pos (add_pos (add_pos pb pg) pl) (hk 5)).le
  have nz (w : Species) (h : w ∈ S) : 0 ≤ WeakCapture.stock b g d f l w :=
    (mul_nonneg (by positivity : 0 ≤ b+g+d) (hs.nonneg w h 0)).trans
      (sandwich pb pg pd pf pl (hs.nonneg w h)).1
  have jj : 0 ≤ joint b g d f l z := add_nonneg (nz z hz) (mul_nonneg pf.le (hn 6))
  have m0 : WeakCapture.mass z ≤ (b+g)*m*E+(b+g+l)*k 5*E*R := by
    linarith only [eq,mx,mul_nonneg hm jj,
      mul_nonneg (mul_pos (hk 6) (add_pos (add_pos pb pg) pl)).le (hn 5)]
  have pk := Cut.factor_pos hk
  unfold joint at le
  linarith only [le,nz x hx,(sandwich pb pg pd pf pl hn).2,
    mul_le_mul_of_nonneg_left (active hk he hm hs hw z hz) pf.le,
    mul_le_mul_of_nonneg_left m0 (by positivity : 0 ≤ b+g+d+f+l+f*Cut.factor k)]

#print axioms bound
end JointStock
end
end GlobalEnvZ.Crossing.Net
