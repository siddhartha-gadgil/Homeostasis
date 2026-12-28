import NetSlowCoreAbundantFiniteEnds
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

theorem limit_value (tr : Translate x y)
    (ty : ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s)))
    (cv : ContinuousOn V (hull x)) (t : ℝ) :
    Tendsto (fun n => V (x (n+t))) g (𝓝 (V (y t))) :=
  (cv _ (tr.mem t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ty t,Eventually.of_forall fun n => subset_closure ⟨n+t,rfl⟩⟩)

theorem flat [g.NeBot] (hx : x ∈ pathBox P) (tr : Translate x y)
    (ty : ∀ s, Tendsto (fun n => x (n+s)) g (𝓝 (y s)))
    (cv : ContinuousOn V (hull x)) (cd : ContinuousOn D (hull x))
    (nn : ∀ z ∈ hull x, 0 ≤ D z) (d : rises V D x)
    (same : ∀ a b, V (y a) = V (y b)) (t : ℝ) : D (y t) = 0 := by
  by_contra nz
  have p := (nn _ (tr.mem t)).lt_of_ne (Ne.symm nz)
  have j := shift_joint hx ty t
  have q : Tendsto (fun z : ℝ × ℝ => D (x (z.1+z.2))) (g ×ˢ 𝓝 t) (𝓝 (D (y t))) :=
    (cd _ (tr.mem t)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨j,Eventually.of_forall fun z => subset_closure ⟨z.1+z.2,rfl⟩⟩)
  obtain ⟨A,hA,B,hB,sub⟩ := Filter.mem_prod_iff.mp
    (q.eventually (lt_mem_nhds (half_lt_self p)))
  obtain ⟨b,r,⟨left,l⟩,small⟩ := mem_nhds_iff_exists_Ioo_subset.mp hB
  have k := (limit_value tr ty cv r).sub (limit_value tr ty cv t)
  rw [same r t,sub_self] at k
  have bound : (r-t)*(D (y t)/2) ≤ 0 := by
    apply ge_of_tendsto k
    filter_upwards [hA] with n hn
    obtain ⟨s,hs,e⟩ := slope_bound d (add_lt_add_right l n)
    have w : D (y t)/2 < D (x (n+(s-n))) := sub
      (show (n,s-n) ∈ A ×ˢ B from ⟨hn,small ⟨by linarith [hs.1],by linarith [hs.2]⟩⟩)
    rw [add_sub_cancel] at w
    rw [add_sub_add_left_eq_sub] at e
    exact (mul_le_mul_of_nonneg_left w.le (sub_pos.mpr l).le).trans e
  exact (mul_pos (sub_pos.mpr l) (half_pos p)).not_ge bound

end Ends
#print axioms Ends.flat
end FiniteBinding
end
end GlobalEnvZ.Crossing.Net.SlowCore
