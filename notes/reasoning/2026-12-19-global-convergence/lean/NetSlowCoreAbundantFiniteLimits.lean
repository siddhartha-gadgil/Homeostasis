import NetSlowCoreAbundantFiniteFlat
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}


namespace FiniteBinding
variable {u : AbundantPath P} {v : Fin 11 → ℝ} {q : Fin 11 → ℝ} {f : Filter ℕ}
variable {p : ℕ → AbundantPath P}

variable {y : ℝ → Species} {w : Species}

namespace Ends
variable {g : Filter ℝ} {V D : Species → ℝ}

theorem extremes (hx : x ∈ pathBox P) (cv : ContinuousOn V (hull x))
    (cd : ContinuousOn D (hull x)) (nn : ∀ z ∈ hull x, 0 ≤ D z) (d : rises V D x) :
    (∃ y, Translate x y ∧ (∀ t, D (y t) = 0) ∧ ∀ a t, V (x a) ≤ V (y t)) ∧
    (∃ y, Translate x y ∧ (∀ t, D (y t) = 0) ∧ ∀ a t, V (y t) ≤ V (x a)) := by
  have mono := monotone d nn
  constructor
  · obtain ⟨y,g,ng,hg,tr,ty⟩ := cluster hx atTop
    have lim := limit_value tr ty cv
    have bound (a t : ℝ) : V (x a) ≤ V (y t) := by
      apply ge_of_tendsto (lim t)
      filter_upwards [(eventually_ge_atTop (a-t)).filter_mono hg] with n hn
      exact mono (by linarith only [hn] : a ≤ n+t)
    have all (a b : ℝ) : V (y a) ≤ V (y b) :=
      le_of_tendsto (lim a) (Eventually.of_forall fun n => bound (n+a) b)
    exact ⟨y,tr,flat hx tr ty cv cd nn d (fun a b => le_antisymm (all a b) (all b a)),bound⟩
  obtain ⟨y,g,ng,hg,tr,ty⟩ := cluster hx atBot
  have lim := limit_value tr ty cv
  have bound (a t : ℝ) : V (y t) ≤ V (x a) := by
    apply le_of_tendsto (lim t)
    filter_upwards [(eventually_le_atBot (a-t)).filter_mono hg] with n hn
    exact mono (by linarith only [hn] : n+t ≤ a)
  have all (a b : ℝ) : V (y a) ≤ V (y b) :=
    ge_of_tendsto (lim b) (Eventually.of_forall fun n => bound (n+b) a)
  exact ⟨y,tr,flat hx tr ty cv cd nn d (fun a b => le_antisymm (all a b) (all b a)),bound⟩

theorem collapse (hx : x ∈ pathBox P) (cv : ContinuousOn V (hull x))
    (cd : ContinuousOn D (hull x)) (nn : ∀ z ∈ hull x, 0 ≤ D z) (d : rises V D x)
    (rigid : ∀ y, Translate x y → (∀ t, D (y t) = 0) → ∀ t, y t = 0) :
    ∀ t, x t = 0 := by
  obtain ⟨⟨y,hy,dy,up⟩,⟨z,hz,dz,lo⟩⟩ := extremes hx cv cd nn d
  have eq (s) : V (x s) = V 0 := by
    have a := up s 0
    have b := lo s 0
    rw [rigid y hy dy] at a
    rw [rigid z hz dz] at b
    exact le_antisymm a b
  have tr : Translate x x := ⟨fun s => subset_closure ⟨s,rfl⟩,box_continuous hx,
    fun _ _ _ _ h => h⟩
  apply rigid x tr
  intro s
  obtain ⟨p,lp,dp⟩ := d s
  rw [show (fun t => V (x t)) = (fun _ : ℝ => V 0) from funext eq] at dp
  exact le_antisymm (lp.trans (dp.unique (hasDerivAt_const _ _)).le) (nn _ (tr.mem s))

end Ends
#print axioms Ends.extremes
#print axioms Ends.collapse
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
