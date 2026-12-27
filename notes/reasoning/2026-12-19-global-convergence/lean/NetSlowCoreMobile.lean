import NetSlowCoreForces
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}

-- Retain the mass outside the donor and transfer complex in the minimum argument of Cut.acceptor.
open Critical.Cut

def mobile (x : Species) := x 0+x 1+x 2+x 7

theorem active (hk : ∀ i, 0 < k i) (hE : 0 < E) (hm : 0 ≤ m)
    (hS : Core k m E R S) (hb : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (x : Species) (hx : x ∈ S) :
    x 6 ≤ Growth.Y k + Cut.factor k * mobile x := by
  obtain ⟨z,hz,hmin⟩ := hS.compact.exists_isMinOn ⟨x,hx⟩ (continuous_W k).continuousOn
  obtain ⟨g,hg,hcl,dg⟩ := hS.lift z hz
  have der := W_deriv (k := k) g _ 0 (hasDerivAt_pi.mp (dg 0))
  rw [hg,Critical.drift hk] at der
  have hloc : IsLocalMin (fun t => Critical.W k (g t)) 0 := by
    apply Eventually.of_forall
    intro t
    dsimp only
    rw [hg]
    exact hmin (hcl t)
  have he := hloc.hasDerivAt_eq_zero der
  obtain ⟨ha,ht,hβ,hd⟩ := Critical.coeff hk
  have hs := Growth.Y_pos hk
  have hn := hS.nonneg z hz
  have hl : R - Growth.Y k ≤ Critical.W k z := by
    by_contra! h
    have hr : z 4 + z 5 + z 6 + z 7 = R := congrFun (hS.totals z hz) 1
    have hy : Growth.Y k < z 6 := by
      linarith only [hr,h,(Critical.lower hk z hn).2,hn 0,hn 1,mul_nonneg ht.le (hn 2)]
    have hd' : 0 < E + R - Critical.W k z := by linarith
    rcases hm.eq_or_lt with e|e
    · subst m
      have hp := Core.adp hk hE hS z hz (hb rfl z hz)
      linarith only [he,mul_pos (mul_pos hd hp) (sub_pos.mpr hy)]
    exact (add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg hd.le (hn 0))
      (sub_pos.mpr hy).le) (mul_pos e hd')).ne' he
  have hu : R - Growth.Y k ≤ Critical.W k x := hl.trans (hmin hx)
  have hx' := hS.nonneg x hx
  have hr : x 4 + x 5 + x 6 + x 7 = R := congrFun (hS.totals x hx) 1
  have hτ : Critical.τ k ≤ 1 := by
    rw [Critical.τ,div_le_iff₀ (add_pos (hk 3) (hk 4))]
    linarith [hk 4]
  unfold Critical.W at hu
  unfold Cut.factor mobile
  linarith only [hu,hr,hx' 5,hx' 7,mul_nonneg hβ.le (hx' 0),
    mul_nonneg (add_pos ha hβ).le (add_nonneg (hx' 1) (hx' 2)),
    mul_le_mul_of_nonneg_right hτ (hx' 2)]


def loadX (b g d f u : ℝ) (x : Species) := read b g d f x+u*x 6

theorem maximum (hs : Core k m E R S) (hx : x ∈ S) (b g d f u : ℝ) :
    ∃ z ∈ S, loadX b g d f u x ≤ loadX b g d f u z ∧
      loadX b g d f u (velocity k m E R z) = 0 := by
  have cont : Continuous (loadX b g d f u) := by unfold loadX read; fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨y,hy,cl,dy⟩ := hs.lift z hz
  refine ⟨z,hz,mx hx,?_⟩
  have loc : IsLocalMax (fun s => loadX b g d f u (y s)) 0 := by
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [hy]
    exact mx (cl s)
  have a := dy 0
  rw [hy] at a
  exact loc.hasDerivAt_eq_zero ((read_deriv a).add ((hasDerivAt_pi.mp a 6).const_mul u))

theorem mobile_bounds (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hn : ∀ i, 0 ≤ x i) :
    (b+g+d)*x 0 ≤ read b g d f x ∧ read b g d f x ≤ (b+g+d+f)*mobile x := by
  unfold read mobile
  constructor
  · linarith only [mul_nonneg (add_pos pb pg).le (hn 1),mul_nonneg pb.le (hn 2),
      mul_nonneg (add_pos (add_pos (add_pos pb pg) pd) pf).le (hn 7)]
  linarith only [mul_nonneg pf.le (hn 0),mul_nonneg (add_pos pd pf).le (hn 1),
    mul_nonneg (add_pos (add_pos pg pd) pf).le (hn 2)]

#print axioms active
#print axioms maximum
end SlowCore
end
end GlobalEnvZ.Crossing.Net
