import DeliveryGlobal
namespace GlobalEnvZ.Priced.Dual
open Nine Flow Set Filter Topology
noncomputable section

def polar (S : Set X) := {x : X | ∀ v ∈ S, v ⬝ᵥ x ≤ 1}

variable {S : Set X}

theorem body (h : Body S) : Body (polar S) := by
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy a b ha hb hab v hv
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    nlinarith only [hab,mul_le_mul_of_nonneg_left (hx v hv) ha,
      mul_le_mul_of_nonneg_left (hy v hv) hb]
  · have ho : IsOpen {p : X × X | p.1 ⬝ᵥ p.2 < 1} :=
      isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
    obtain ⟨u,w,_,hw,hu,hw0,sub⟩ := generalized_tube_lemma h.compact
      (isCompact_singleton (x := (0:X))) ho (by
        rintro ⟨v,x⟩ ⟨_,hx⟩
        change x = 0 at hx
        simp [hx])
    exact mem_of_superset (hw.mem_nhds (hw0 (mem_singleton _)))
      (fun x hx v hv => le_of_lt (sub (show (v,x) ∈ u ×ˢ w from ⟨hu hv,hx⟩)))
  · rw [Metric.isCompact_iff_isClosed_bounded]
    constructor
    · unfold polar
      simp only [ofPred_forall]
      exact isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    · obtain ⟨r,hr,sub⟩ := Metric.mem_nhds_iff.mp h.neighborhood
      refine isBounded_iff_forall_norm_le.mpr ⟨1/(r/2),fun x hx =>
        (pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ 1/(r/2))).mpr ?_⟩
      intro i
      have test (a : ℝ) (ha : |a| = r/2) : a*x i ≤ 1 := by
        rw [← single_dotProduct]
        apply hx _ (sub _)
        rw [Metric.mem_ball,dist_zero_right]
        exact lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg (by positivity : 0 ≤ r/2)).mpr
          (fun j => by simp only [Pi.single_apply,Real.norm_eq_abs]; split <;> simp [ha]; positivity))
          (half_lt_self hr)
      rw [Real.norm_eq_abs,le_div_iff₀' (by positivity)]
      rcases le_total 0 (x i) with a|a
      · rw [abs_of_nonneg a]
        exact test _ (abs_of_pos (by positivity))
      · rw [abs_of_nonpos a]
        simpa only [neg_mul,mul_neg] using test (-(r/2)) (by rw [abs_neg,abs_of_pos (half_pos hr)])

#print axioms body
end
end GlobalEnvZ.Priced.Dual
