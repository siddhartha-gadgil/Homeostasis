import NetSlowCoreAbundantSlopes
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



variable {ι : Type*} {l : Filter ι} [l.NeBot]

theorem split_limit {X : ι → ℝ → Species} {Φ : ι → ℝ → ℝ} {e : ι → ℝ}
    (te : Tendsto e l (𝓝 0)) (h : ∀ᶠ n in l, X n ∈ pathBox P ∧ Φ n ∈ splitFamily ∧
      ∀ t, |X n t 0-Φ n (splitCoord (X n t))| ≤ e n) :
    ∃ y ∈ pathBox P, ∃ φ ∈ splitFamily, (∀ t, y t 0 = φ (splitCoord (y t))) ∧
      ∃ f : Filter ι, f.NeBot ∧ f ≤ l ∧
        ∀ t i, Tendsto (fun n => X n t i) f (𝓝 (y t i)) := by
  obtain ⟨y,hy,g,ng,gl,ty⟩ := path_cluster (h.mono (fun _ a => a.1))
  have b : ∀ᶠ n in g, Φ n ∈ splitFamily := (h.filter_mono gl).mono (fun _ a => a.2.1)
  obtain ⟨φ,hφ,c⟩ := split_compact.exists_clusterPt (f := map Φ g)
    (le_principal_iff.mpr (mem_map.mpr b))
  let f := g ⊓ comap Φ (𝓝 φ)
  have nf : f.NeBot := by
    rw [ClusterPt,← Filter.push_pull',map_neBot_iff] at c
    unfold f
    rwa [inf_comm]
  have fg : f ≤ g := inf_le_left
  have fl := fg.trans gl
  have tp : Tendsto Φ f (𝓝 φ) := tendsto_iff_comap.mpr inf_le_right
  have tx (t i) := (ty t i).mono_left fg
  refine ⟨y,hy,φ,hφ,?_,f,nf,fl,tx⟩
  intro t
  let d := splitCoord (y t)
  have td : Tendsto (fun n => splitCoord (X n t)) f (𝓝 d) := (tx t 0).sub (tx t 6)
  have p := ((tx t 0).sub (tendsto_pi_nhds.mp tp d)).abs
  have q := (te.mono_left fl).add (td.sub (tendsto_const_nhds (x := d))).abs
  have z := le_of_tendsto_of_tendsto p q (by
    filter_upwards [h.filter_mono fl] with n hn
    exact (abs_sub_le _ (Φ n (splitCoord (X n t))) _).trans
      (add_le_add (hn.2.2 t) (split_lip hn.2.1 _ _)))
  rw [sub_self,abs_zero,zero_add] at z
  exact sub_eq_zero.mp (abs_nonpos_iff.mp z)

#print axioms split_limit
end
end GlobalEnvZ.Crossing.Net.SlowCore
