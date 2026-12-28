import NetSlowCoreAbundantFiniteHull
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

theorem shift_joint {g : Filter ℝ} (hx : x ∈ pathBox P)
    (ty : ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s))) (t : ℝ) :
    Tendsto (fun z : ℝ × ℝ => x (z.1+z.2)) (g ×ˢ 𝓝 t) (𝓝 (y t)) := by
  apply tendsto_pi_nhds.mpr
  intro i
  have a : Tendsto (fun z : ℝ × ℝ => 10*P*|z.2-t|) (g ×ˢ 𝓝 t) (𝓝 0) := by
    have u : Tendsto (fun s : ℝ => 10*P*|s-t|) (𝓝 t) (𝓝 0) := by
      simpa [ContinuousAt] using (show Continuous (fun s : ℝ => 10*P*|s-t|) by fun_prop).continuousAt (x := t)
    exact u.comp tendsto_snd
  have b : Tendsto (fun z : ℝ × ℝ => x (z.1+t) i) (g ×ˢ 𝓝 t) (𝓝 (y t i)) :=
    (tendsto_pi_nhds.mp (ty t) i).comp tendsto_fst
  apply tendsto_iff_dist_tendsto_zero.mpr
  have l := a.add (tendsto_iff_dist_tendsto_zero.mp b)
  rw [add_zero] at l
  apply squeeze_zero (fun _ => dist_nonneg) _ l
  intro z
  apply (dist_triangle _ (x (z.1+t) i) _).trans
  exact add_le_add (by rw [Real.dist_eq]; simpa using (hx.2 i (z.1+z.2) (z.1+t)).2) le_rfl

theorem shift_rows {g : Filter ℝ} [g.NeBot] (hx : x ∈ pathBox P)
    (mem : ∀ s, y s ∈ hull x) (ty : ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s))) :
    Translate x y := by
  have cy : Continuous y := by
    apply continuous_pi
    intro i
    apply continuous_iff_continuousAt.mpr
    intro t
    apply tendsto_iff_dist_tendsto_zero.mpr
    have a : Tendsto (fun s : ℝ => 10*P*|s-t|) (𝓝 t) (𝓝 0) := by
      simpa [ContinuousAt] using (show Continuous (fun s : ℝ => 10*P*|s-t|) by fun_prop).continuousAt (x := t)
    refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) a
    rw [Real.dist_eq]
    apply le_of_tendsto (((tendsto_pi_nhds.mp (ty s) i).sub (tendsto_pi_nhds.mp (ty t) i)).abs)
    exact Eventually.of_forall fun n => by simpa using (hx.2 i (n+s) (n+t)).2
  refine ⟨mem,cy,?_⟩
  intro U V cu cv d t
  have j := shift_joint hx ty t
  apply pass_derivative (f := g) (a := fun s => U (y s)) (b := fun s => V (y s))
    (U := fun n s => U (x (n+s))) (V := fun n s => V (x (n+s)))
  · intro n s
    simpa [Function.comp_def] using (d (n+s)).comp s ((hasDerivAt_id' s).const_add n)
  · exact fun s => (cu.tendsto _).comp (ty s)
  · exact (cv.tendsto _).comp j
  exact (cv.comp cy).continuousAt

theorem translate (hx : x ∈ pathBox P) (hw : w ∈ hull x) :
    ∃ y : ℝ → Species, y 0 = w ∧ Translate x y := by
  obtain ⟨y,g,ng,eq,mem,ty⟩ := hull_cluster hx hw
  exact ⟨y,eq,shift_rows hx mem ty⟩

#print axioms translate
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
