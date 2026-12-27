import AreaData
namespace GlobalEnvZ.Area
open Flow Set Filter Topology
noncomputable section

def lift (r : Row) : Space := fun i => r i

namespace Data
variable (d : Data)

def ball := {x : Space | ∀ i, i < d.n → |lift (d.v i) ⬝ᵥ x| ≤ (d.price i:ℝ)}

theorem estimate {x : Space} (hx : x ∈ d.ball) {w : Terms} (h : d.valid w = true) :
    |lift (d.total w) ⬝ᵥ x| ≤ (d.cost w:ℝ) := by
  induction w with
  | nil => simp [total,cost,show lift 0 = 0 by ext; simp [lift]]
  | cons a w ih =>
    obtain ⟨i,z⟩ := a
    simp only [valid,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    have e : lift (d.total ((i,z)::w)) = (z:ℝ) • lift (d.v i) + lift (d.total w) := by
      ext k
      simp [lift,total]
    rw [e,add_dotProduct,smul_dotProduct,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,cost]
    push_cast
    exact add_le_add (mul_le_mul_of_nonneg_left (hx i h.1) (abs_nonneg _)) (ih h.2)

theorem bound (h : d.Spans) (i : Index) : ∃ r : ℝ, ∀ x ∈ d.ball, ‖x i‖ ≤ r := by
  obtain ⟨a,w,ha⟩ := h i
  simp only [span,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at ha
  have h0 : (0:ℝ) < a := by exact_mod_cast ha.1.1
  refine ⟨(d.cost w:ℝ)/a,fun x hx => ?_⟩
  have e : lift (d.total w) = Pi.single i (a:ℝ) := by
    ext j
    simp [lift,ha.2 j (by simp),Pi.single_apply]
  have u := d.estimate hx ha.1.2
  rw [e,single_dotProduct,abs_mul,abs_of_pos h0] at u
  exact (le_div_iff₀' h0).mpr (by simpa using u)

theorem body (hp : (List.range d.n).all (fun i => 0 < d.price i) = true)
    (ha : d.Spans) : Body d.ball := by
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at hp
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy a b h₁ h₂ hab i hi
    rw [dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
    exact (add_le_add (mul_le_mul_of_nonneg_left (hx i hi) h₁)
      (mul_le_mul_of_nonneg_left (hy i hi) h₂)).trans_eq (by rw [← add_mul,hab,one_mul])
  · have e : d.ball = ⋂ i : Fin d.n,
        {x : Space | |lift (d.v i) ⬝ᵥ x| ≤ (d.price i:ℝ)} := by
      ext x
      simp [ball,Fin.forall_iff]
    rw [e]
    apply iInter_mem.mpr
    intro i
    have h : 0 < (d.price i:ℝ) := by exact_mod_cast hp i i.isLt
    have ho : IsOpen {x : Space | |lift (d.v i) ⬝ᵥ x| < (d.price i:ℝ)} :=
      isOpen_lt (by unfold dotProduct; fun_prop) continuous_const
    exact mem_of_superset (ho.mem_nhds (by simpa using h)) (fun x hx => (show |lift (d.v i) ⬝ᵥ x| < (d.price i:ℝ) from hx).le)
  · rw [Metric.isCompact_iff_isClosed_bounded]
    constructor
    · unfold ball
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_le (by unfold dotProduct; fun_prop) continuous_const
    choose r hr using d.bound ha
    obtain ⟨C,hC⟩ := (finite_range r).bddAbove
    refine isBounded_iff_forall_norm_le.mpr ⟨max 0 C,fun x hx =>
      (pi_norm_le_iff_of_nonneg (le_max_left _ _)).mpr ?_⟩
    intro i
    exact (hr i x hx).trans ((hC (mem_range_self i)).trans (le_max_right _ _))

theorem safe {f : Row → Row} {g : Space → Space} (h : d.Verified f)
    (he : ∀ r x, lift (f r) ⬝ᵥ x = 2000*(lift r ⬝ᵥ x) + lift r ⬝ᵥ g x) :
    Safe d.ball g := by
  refine ⟨1/2000,by norm_num,fun x hx i hi => ?_⟩
  obtain ⟨a,w,hw⟩ := h i hi
  simp only [good,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,beq_iff_eq] at hw
  have ha : 0 < (a:ℝ) := by exact_mod_cast hw.1.1.1
  have e : lift (d.total w) = (a:ℝ) • lift (f (d.v i)) := by
    ext j
    simp [lift,hw.2 j (by simp)]
  have bound := d.estimate hx hw.1.1.2
  have cost : (d.cost w:ℝ) ≤ a*2000*(d.price i:ℝ) := by exact_mod_cast hw.1.2
  have id : lift (d.total w) ⬝ᵥ x =
      ((a:ℝ)*2000)*(lift (d.v i) ⬝ᵥ (x+(1/2000:ℝ) • g x)) := by
    rw [e,smul_dotProduct,he,dotProduct_add,dotProduct_smul,smul_eq_mul,smul_eq_mul]
    ring
  rw [id,abs_mul,abs_of_pos (by positivity : 0 < (a:ℝ)*2000)] at bound
  exact le_of_mul_le_mul_left (bound.trans cost) (by positivity)

#print axioms safe
#print axioms body
end Data
end
end GlobalEnvZ.Area
