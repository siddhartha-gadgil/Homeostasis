import PolytopeRates
import LeanTheory.Design.EnvZFlow

/-! # An invariant polytope step for the exact nonlinear difference -/

namespace GlobalEnvZ.Ball
open LeanTheory.CRN.Design
noncomputable section

def Safe (v : X → X) : Prop := ∃ s : ℝ, 0 < s ∧ ∀ x ∈ K, x + s • v x ∈ K

theorem Safe.add {v w : X → X} (hv : Safe v) (hw : Safe w) : Safe (v+w) := by
  obtain ⟨s,hs,h⟩ := hv
  obtain ⟨t,ht,g⟩ := hw
  have hp := add_pos hs ht
  refine ⟨s*t/(s+t),by positivity,fun x hx => ?_⟩
  have he : t/(s+t)+s/(s+t) = 1 := by rw [← add_div,add_comm t,div_self hp.ne']
  have hi := (convex_convexHull ℝ _) (h x hx) (g x hx)
    (by positivity : 0 ≤ t/(s+t)) (by positivity : 0 ≤ s/(s+t)) he
  refine (show x + _ = (t/(s+t)) • (x + s • v x) + (s/(s+t)) • (x + t • w x) from ?_).symm ▸ hi
  ext i
  simp
  field_simp
  ring

theorem Safe.scale {v : X → X} {a : ℝ} (hv : Safe v) (ha : 0 ≤ a) : Safe (a • v) := by
  obtain ⟨s,hs,h⟩ := hv
  rcases ha.eq_or_lt with he|hp
  · subst a
    exact ⟨1,one_pos,by simp⟩
  refine ⟨s/a,by positivity,fun x hx => ?_⟩
  rw [Pi.smul_apply,smul_smul,div_mul_cancel₀ _ hp.ne']
  exact h x hx

def frozen (B D O J L G H M U : ℝ) : X → X :=
  (2:ℝ)⁻¹ • (base (2*B) (2*D) (2*O) (2*J) (2*L) +
    G • direction Gen.bind + H • direction Gen.partner +
    M • direction Gen.remove + U • direction Gen.release)

theorem frozen_safe {B D O J L G H M U : ℝ}
    (hb : 1/2 ≤ B) (hb' : B ≤ 1) (ho : 1 ≤ O) (ho' : O ≤ 3/2)
    (hd : O ≤ D) (hd' : D ≤ 6) (hj : 0 ≤ J) (hj' : J ≤ B)
    (hl : 0 ≤ L) (hl' : L ≤ 1) (hg : 0 ≤ G) (hh : 0 ≤ H)
    (hm : 0 ≤ M) (hu : 0 ≤ U) : Safe (frozen B D O J L G H M U) := by
  have h : Safe (base (2*B) (2*D) (2*O) (2*J) (2*L)) := by
    refine ⟨(26:ℝ)⁻¹,by positivity,?_⟩
    apply all_rates <;> linarith
  have h0 : Safe (direction Gen.bind) := ⟨(26:ℝ)⁻¹,by positivity,endpoint0⟩
  have h1 : Safe (direction Gen.partner) := ⟨(26:ℝ)⁻¹,by positivity,endpoint1⟩
  have h2 : Safe (direction Gen.remove) := ⟨(26:ℝ)⁻¹,by positivity,endpoint2⟩
  have h3 : Safe (direction Gen.release) := ⟨(26:ℝ)⁻¹,by positivity,endpoint3⟩
  exact ((((h.add (h0.scale hg)).add (h1.scale hh)).add (h2.scale hm)).add
    (h3.scale hu)).scale (by positivity)

def pick (x : Fin 8 → ℝ) : X := ![x 0,x 1,x 2,x 7,x 5,x 4]

theorem secant {k : Fin 11 → ℝ} (m E R : ℝ) {x y : Fin 8 → ℝ}
    (ha : k 0 = 1) (hc : k 2 = k 1) (hf : k 4 = k 3) (hn : k 9 = k 10)
    (ht : envzCons y = envzCons x) :
    pick (Phase.velocity k m E R y - Phase.velocity k m E R x) =
      frozen (k 1) (k 3) (k 10) (k 7) (k 8*x 6) (k 5*y 4) (k 5*x 3)
        (k 8*y 0) (k 6-k 3) (pick (y-x)) - m • pick (y-x) := by
  have h0 := congrFun ht 0
  have h1 := congrFun ht 1
  simp [envzCons] at h0 h1
  have hp : y 3 = x 0+x 1+x 2+x 3+x 5+x 7-y 0-y 1-y 2-y 5-y 7 := by linarith
  have hy : y 6 = x 4+x 5+x 6+x 7-y 4-y 5-y 7 := by linarith
  ext i
  fin_cases i <;> simp [pick,Phase.velocity,envz_field,frozen,base,direction,ha,hc,hf,hn,hp,hy] <;>
    ring!

structure Paired (k : Fin 11 → ℝ) : Prop where
  pos : ∀ i, 0 < k i
  a : k 0 = 1
  c : k 2 = k 1
  f : k 4 = k 3
  n : k 9 = k 10
  bmin : 1/2 ≤ k 1
  bmax : k 1 ≤ 1
  omin : 1 ≤ k 10
  omax : k 10 ≤ 3/2
  dmin : k 10 ≤ k 3
  dmax : k 3 ≤ 6
  exit : k 3 ≤ k 6
  cat : k 7 ≤ k 1

variable {k : Fin 11 → ℝ} {m E R : ℝ} {x y : Fin 8 → ℝ}

/-- The equilibrium association coefficient lies in the certified interval,
including when growth vanishes. -/
theorem capture_bound (hk : Paired k) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) : k 8*x 6 ≤ 1 := by
  have he := hx.2
  unfold Growth.Steady at he
  rw [envz_field] at he
  have e0 := he 0
  have e2 := he 2
  have e3 := he 3
  have e5 := he 5
  have e6 := he 6
  have e7 := he 7
  simp [hk.a,hk.c,hk.f,hk.n] at e0 e2 e3 e5 e6 e7
  have pos := hx.1
  have hc : (k 10+m)*x 7 ≤ k 7*x 5 := by
    linarith only [e6,e7,mul_nonneg hm (pos 6).le]
  have hc' : (k 10+m)*x 7 ≤ x 5 := by
    exact hc.trans (mul_le_of_le_one_left (pos 5).le (hk.cat.trans hk.bmax))
  have ht : (1+m)*(k 10+m)*x 7 ≤ k 3*x 2 := by
    linarith only [hc,mul_le_mul_of_nonneg_left hc' hm,e3,e5,mul_nonneg hm (pos 3).le]
  apply le_of_mul_le_mul_left _ (show 0 < (1+m)*x 0 from mul_pos (by positivity) (pos 0))
  linarith only [ht,e0,e2,e7,mul_nonneg hm (pos 2).le,
    mul_nonneg (sq_nonneg m) (pos 7).le,congrArg (fun z : ℝ => m*z) e7]

/-- A single positive step of the frozen linear part preserves the entire
ball. The step may depend on the two states. -/
theorem safe_secant (hk : Paired k) (hm : 0 ≤ m)
    (hx : Growth.PositiveSteady k m E R x) (hy : 0 ≤ y)
    (ht : envzCons y = envzCons x) :
    ∃ v : X → X, Safe v ∧ (∀ (a : ℝ) z, v (a • z) = a • v z) ∧
      pick (Phase.velocity k m E R y - Phase.velocity k m E R x) =
        v (pick (y-x)) - m • pick (y-x) := by
  refine ⟨_,?_,?_,secant m E R hk.a hk.c hk.f hk.n ht⟩
  · exact frozen_safe hk.bmin hk.bmax hk.omin hk.omax hk.dmin hk.dmax (hk.pos 7).le
      hk.cat (mul_pos (hk.pos 8) (hx.1 6)).le (capture_bound hk hm hx)
      (mul_nonneg (hk.pos 5).le (hy 4)) (mul_pos (hk.pos 5) (hx.1 3)).le
      (mul_nonneg (hk.pos 8).le (hy 0)) (sub_nonneg.mpr hk.exit)
  · intro a z
    ext i
    fin_cases i <;> simp [frozen,base,direction] <;> ring!

#print axioms safe_secant
end
end GlobalEnvZ.Ball
