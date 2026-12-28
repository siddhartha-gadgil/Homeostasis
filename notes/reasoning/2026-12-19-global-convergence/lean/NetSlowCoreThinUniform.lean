import NetSlowCoreThinSigns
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


theorem positive_uniform (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 < m → speed k E R < δ → Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,sign⟩ := uniform_signs pp
  refine ⟨δ,pδ,?_⟩
  intro j m E R hj w o he hr pm small
  have hm := pm.le
  by_contra fail
  apply fail
  apply Cut.class_global hj he hr hm (fun h => False.elim (pm.ne' h))
  intro T hs hw
  by_contra ns
  obtain ⟨L,b,g,d,β,pl,proj,sgn,emb⟩ := sign hj w o he hr pm small fail T hs ns
  have steady (y : Species) (hy' : y ∈ T) : velocity j m E R y = 0 := by
    obtain ⟨z,hz,mem,dz⟩ := hs.lift y hy'
    have con : ∀ t, z t = z 0 := by
      by_contra nc
      have lt (a r : ℝ) (e : z a = z r) (l : a < r) : False :=
        nc (path_fixed hs mem dz (unrepeatable hj hs sgn emb mem dz l e))
      exact rigid hj he hr hm hs hw pl proj sgn emb mem dz
        (fun a r e => le_antisymm (le_of_not_gt (lt r a e.symm)) (le_of_not_gt (lt a r e)))
    have e : z = fun _ => z 0 := funext con
    have h := dz 0
    rw [hz] at h
    exact h.unique (by rw [e]; exact hasDerivAt_const _ _)
  exact ns (fun u hu v hv => stationary_unique hj he hr hm hs hw hu hv (steady u hu) (steady v hv))


theorem uniform_slow_transfer (pp : 1 ≤ P) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {k : Nine.Rates} {m E R : ℝ},
      (∀ i, 0 < k i) → ExchangeWindow k P → k 10 ≤ P →
      0 < E → 0 < R → 0 ≤ m → (m = 0 → Growth.Y k < R) →
      speed k E R < δ → Cut.ClassGlobal k m E R := by
  obtain ⟨δ,pδ,closed⟩ := closed_uniform pp
  obtain ⟨ε,pε,growing⟩ := positive_uniform pp
  refine ⟨min δ ε,lt_min pδ pε,?_⟩
  intro k m E R hk w o he hr hm hy slow
  obtain ⟨a,b⟩ := lt_min_iff.mp slow
  rcases hm.eq_or_lt with h|h
  · subst m
    exact closed hk w o he hr (hy rfl) a
  exact growing hk w o he hr h b

#print axioms positive_uniform
#print axioms uniform_slow_transfer
end
end GlobalEnvZ.Crossing.Net.SlowCore
