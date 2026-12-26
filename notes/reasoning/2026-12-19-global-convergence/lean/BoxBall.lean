import BoxRates
import BoxData

namespace GlobalEnvZ.Box
open GlobalEnvZ.Ball Set Filter Topology
open scoped Pointwise
noncomputable section

abbrev X := State ℝ

def W (k : Kinetics) (x : X) : ℝ :=
  (1+α k)*x 0+x 1+θ k*x 2+(1+α k+β k)*x 3+x 4+x 5

def radius (k : Kinetics) (n : ℕ) : ℝ :=
  let q := (row n).q
  1-((α k-1/2)*q 0+(θ k-1/2)*q 1+(β k-1/2)*q 2)/96000

def point (k : Kinetics) (n : ℕ) : X := (radius k n)⁻¹ • lift (row n).u

def corners (k : Kinetics) := Set.range (fun i : Fin 86 => point k i.val)
def body (k : Kinetics) := convexHull ℝ (corners k ∪ -corners k)

variable {k : Kinetics} {n : ℕ}

theorem bounds (h : Rates k) (hn : n < 86) :
    2499/2500 ≤ radius k n ∧ radius k n ≤ 2501/2500 := by
  have ht := sizes n hn
  let q := (row n).q
  have hs : 4*|(q 0:ℝ)|+|(q 1:ℝ)|+|(q 2:ℝ)| ≤ 768000 := by
    simp only [← Int.cast_abs,← Int.natCast_natAbs]
    exact_mod_cast ht
  have h₀ := mul_le_mul_of_nonneg_right (alpha h) (abs_nonneg (q 0:ℝ))
  have h₁ := mul_le_mul_of_nonneg_right (theta h) (abs_nonneg (q 1:ℝ))
  have h₂ := mul_le_mul_of_nonneg_right (beta h) (abs_nonneg (q 2:ℝ))
  rw [← abs_mul] at h₀ h₁ h₂
  unfold radius
  dsimp only
  unfold q at *
  constructor <;> linarith [abs_le.mp h₀,abs_le.mp h₁,abs_le.mp h₂,abs_nonneg ((row n).q 0:ℝ)]

theorem positive (h : Rates k) (hn : n < 86) : 0 < radius k n := by
  linarith [(bounds h hn).1]

theorem face (k : Kinetics) (hn : onFace n = true) :
    W k (lift (row n).u) = -96000 * radius k n := by
  simp [onFace] at hn
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := hn
  have hr : 3*((row n).u 0:ℝ)+2*((row n).u 1:ℝ)+((row n).u 2:ℝ)+
      4*((row n).u 3:ℝ)+2*((row n).u 4:ℝ)+2*((row n).u 5:ℝ) = -192000 := by
    exact_mod_cast ha
  simp [W,lift,radius,hb,hc,hd]
  linarith only [hr]

theorem convex (k : Kinetics) : Convex ℝ (body k) := convex_convexHull ℝ _

theorem compact (k : Kinetics) : IsCompact (body k) := by
  have hf : (corners k).Finite := finite_range _
  exact (hf.union hf.neg).isCompact_convexHull ℝ

theorem vertex_mem (k : Kinetics) (hn : n < 86) : point k n ∈ body k :=
  subset_convexHull ℝ _ (.inl ⟨⟨n,hn⟩,rfl⟩)

theorem neg_mem {x : X} (hx : x ∈ body k) : -x ∈ body k := by
  suffices body k ⊆ {y | -y ∈ body k} from this hx
  apply convexHull_min
  · intro y hy
    change -y ∈ body k
    apply subset_convexHull
    rcases hy with h|h
    · exact .inr (by simpa using h)
    · exact .inl h
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ body k
    rw [neg_add,← smul_neg,← smul_neg]
    exact convex k hy hz ha hb hs

theorem zero_mem (k : Kinetics) : (0 : X) ∈ body k := by
  have hz := vertex_mem k (by norm_num : 0 < 86)
  simpa using convex k hz (neg_mem hz) (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)

theorem half_mem (h : Rates k) (hn : n < 86) :
    (1/2:ℝ) • lift (row n).u ∈ body k := by
  have hp := positive h hn
  have hr := (bounds h hn).2
  have ht := (convex k).smul_mem_of_zero_mem (zero_mem k) (vertex_mem k hn)
    (show radius k n/2 ∈ Icc (0:ℝ) 1 from ⟨by positivity,by linarith⟩)
  rw [point,smul_smul,show radius k n/2*(radius k n)⁻¹ = 1/2 by field_simp] at ht
  exact ht


set_option maxHeartbeats 500000 in
private theorem axes (h : Rates k) (i : Fin 6) :
    ∃ a : ℝ, 6 ≤ a ∧ Pi.single i (-a) ∈ body k := by
  have aux (a : ℝ) (n : ℕ) (hn : n < 86) (ha : 6 ≤ a)
      (he : Pi.single i (-a) = (1/2:ℝ) • lift (row n).u) :
      ∃ a : ℝ, 6 ≤ a ∧ Pi.single i (-a) ∈ body k :=
    ⟨a,ha,he.symm ▸ half_mem h hn⟩
  fin_cases i
  · apply aux 32000 14 (by norm_num) (by norm_num)
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]
  · apply aux 48000 44 (by norm_num) (by norm_num)
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]

  · have hm := convex k (half_mem h (by norm_num : 38 < 86))
      (neg_mem (half_mem h (by norm_num : 14 < 86)))
      (by norm_num : (0:ℝ) ≤ 20/23) (by norm_num : (0:ℝ) ≤ 3/23) (by norm_num)
    refine ⟨1632000/23,by norm_num,?_⟩
    convert hm using 1
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]
  · apply aux 24000 58 (by norm_num) (by norm_num)
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]
  · apply aux 48000 60 (by norm_num) (by norm_num)
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]
  · apply aux 48000 61 (by norm_num) (by norm_num)
    ext j
    fin_cases j <;> norm_num [Pi.single_apply,lift,row]

private theorem segment_mem (h : Rates k) (i : Fin 6) (u : ℝ) (hu : |u| ≤ 6) :
    Pi.single i u ∈ body k := by
  obtain ⟨a,ha,h⟩ := axes h i
  have hp : 0 < a := by linarith
  have ht : |u|/a ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one hp).mpr (hu.trans ha)⟩
  have hm := (convex k).smul_mem_of_zero_mem (zero_mem k) h ht
  rcases le_total u 0 with hn|hn
  · rw [abs_of_nonpos hn] at hm
    convert hm using 1
    ext j
    by_cases hj : j = i <;> simp [hj]; field_simp
  · rw [abs_of_nonneg hn] at hm
    convert neg_mem hm using 1
    ext j
    by_cases hj : j = i <;> simp [hj]; field_simp

theorem neighborhood (h : Rates k) : body k ∈ 𝓝 (0 : X) := by
  apply Filter.mem_of_superset (Metric.ball_mem_nhds _ (by norm_num : (0:ℝ) < 1))
  intro x hx
  rw [Metric.mem_ball,dist_zero_right] at hx
  have he : x = ∑ i : Fin 6, (1/6 : ℝ) • Pi.single i (6*x i) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [he]
  refine (convex k).sum_mem (by intros; norm_num) (by norm_num) ?_
  intro i _
  apply segment_mem h
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ)<6)]
  have hh := (norm_le_pi_norm x i).trans hx.le
  rw [Real.norm_eq_abs] at hh
  linarith

theorem absorbs (h : Rates k) : Absorbent ℝ (body k) := absorbent_nhds_zero (neighborhood h)

#print axioms absorbs
end
end GlobalEnvZ.Box
