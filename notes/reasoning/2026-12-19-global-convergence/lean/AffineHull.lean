import NineSecant
import Mathlib.Analysis.Convex.Combination
import LeanTheory.Certificates.KernelFact

/-! Signed hulls with prices depending on a fixed equilibrium parameter. -/
namespace GlobalEnvZ.Priced
open Nine Filter Set Topology
open scoped Pointwise
noncomputable section

abbrev Row := Fin 6 → ℤ
abbrev Terms := List (ℕ × ℤ)

structure Data where
  n : ℕ
  v : ℕ → Row
  price : Bool → ℕ → ℤ

def lift (v : Row) : X := fun i => (v i : ℝ)
def mix (s a b : ℝ) := (1-s)*a+s*b

namespace Data
variable (d : Data) (s : ℝ)

def cost (i : ℕ) := mix s (d.price false i) (d.price true i)
def point (i : ℕ) := (d.cost s i)⁻¹ • lift (d.v i)
def corners := range (fun i : Fin d.n => d.point s i)
def ball := convexHull ℝ (d.corners s ∪ -d.corners s)

def priceOK := (List.range d.n).all fun i => 0 < d.price false i && 0 < d.price true i

theorem positive (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1) {i : ℕ} (hi : i < d.n) :
    0 < d.cost s i := by
  simp [priceOK] at hp
  have ha : 0 < (d.price false i : ℝ) := by exact_mod_cast (hp i hi).1
  have hb : 0 < (d.price true i : ℝ) := by exact_mod_cast (hp i hi).2
  unfold cost mix
  rcases hs.1.eq_or_lt with he|he
  · rw [← he]; simpa using ha
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) ha.le) (mul_pos he hb)

theorem convex : Convex ℝ (d.ball s) := convex_convexHull ℝ _

theorem compact : IsCompact (d.ball s) := by
  have hf : (d.corners s).Finite := finite_range _
  exact (hf.union hf.neg).isCompact_convexHull ℝ

theorem vertex_mem {n : ℕ} (hn : n < d.n) : d.point s n ∈ d.ball s :=
  subset_convexHull ℝ _ (.inl ⟨⟨n,hn⟩,rfl⟩)

theorem neg_mem {x : X} (hx : x ∈ d.ball s) : -x ∈ d.ball s := by
  suffices d.ball s ⊆ {y | -y ∈ d.ball s} from this hx
  apply convexHull_min
  · intro y hy
    change -y ∈ d.ball s
    apply subset_convexHull
    rcases hy with h|h
    · exact .inr (by simpa using h)
    · exact .inl h
  · intro y hy z hz a b ha hb hs
    change -(a • y + b • z) ∈ d.ball s
    rw [neg_add,← smul_neg,← smul_neg]
    exact d.convex s hy hz ha hb hs


def small (v : X) := ∀ᶠ a : ℝ in 𝓝 0, a • v ∈ d.ball s

theorem small_add {x y : X} (hx : d.small s x) (hy : d.small s y) : d.small s (x+y) := by
  have t : Tendsto (fun a : ℝ => 2*a) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun a : ℝ => 2*a) by fun_prop).tendsto 0
  filter_upwards [t.eventually hx,t.eventually hy] with a ha hb
  have h := d.convex s ha hb (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  convert h using 1
  ext i
  simp
  ring

theorem small_mul {x : X} (hx : d.small s x) (r : ℝ) : d.small s (r • x) := by
  have t : Tendsto (fun a : ℝ => a*r) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun a : ℝ => a*r) by fun_prop).tendsto 0
  filter_upwards [t.eventually hx] with a ha
  rwa [smul_smul]

theorem small_vertex (hp : d.priceOK = true) (hs : s ∈ Icc (0:ℝ) 1)
    {i : ℕ} (hi : i < d.n) : d.small s (lift (d.v i)) := by
  have hc := d.positive s hp hs hi
  have hx := d.vertex_mem s hi
  have h : d.small s (d.point s i) := by
    filter_upwards [Ioo_mem_nhds (by norm_num : (-1:ℝ) < 0) zero_lt_one] with a ha
    have h := d.convex s hx (d.neg_mem s hx) (show 0 ≤ (1+a)/2 by linarith [ha.1])
      (show 0 ≤ (1-a)/2 by linarith [ha.2]) (by ring)
    convert h using 1
    ext j
    simp
    ring
  simpa [point,smul_inv_smul₀ hc.ne'] using d.small_mul s h (d.cost s i)

theorem body (h : ∀ i : Fin 6, d.small s (Pi.single i 1)) : Flow.Body (d.ball s) := by
  refine ⟨d.convex s,?_,d.compact s⟩
  have t (i : Fin 6) : Tendsto (fun x : X => 6*x i) (𝓝 0) (𝓝 0) := by
    simpa using (show Continuous (fun x : X => 6*x i) by fun_prop).tendsto 0
  have he : ∀ᶠ x : X in 𝓝 0, ∀ i : Fin 6, (6*x i) • (Pi.single i 1 : X) ∈ d.ball s :=
    eventually_all.mpr fun i => (t i).eventually (h i)
  filter_upwards [he] with x hx
  have eq : x = ∑ i : Fin 6, (1/6:ℝ) • ((6*x i) • (Pi.single i 1 : X)) := by
    ext j
    simp [Finset.sum_apply,Pi.single_apply]
  rw [eq]
  exact (d.convex s).sum_mem (by intros; norm_num) (by norm_num) (fun i _ => hx i)

#print axioms body
end Data
end
end GlobalEnvZ.Priced
