import RadiiGlobal
namespace GlobalEnvZ.Width.Radii
open Nine LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {k : Nine.Rates} {m E R M d : ℝ} {x p : Species} {S : Set Species}
variable {N L s g : ℝ}

theorem Frame.complex_bound (t : Frame k m M N d L) (h : Area.Support k m E R S)
    (hp : Growth.PositiveSteady k m E R p) (ps : 0 < s)
    (bound : ∀ z ∈ S, |stock (z-p)| ≤ s)
    (strict : ∀ z ∈ S, ∀ i j, node (z-p) i-node (z-p) j < (w k m M N d L i+w k m M N d L j)*s)
    (hg : 1 ≤ g) (gain : ∀ z ∈ S, k 8*z 0*(M+N-g) ≤ (k 9+k 10+m)*g)
    (y : Species) (hy : y ∈ S) : |node (y-p) 4-node (y-p) 5| ≤ g*s := by
  suffices cut : ∀ a : ℝ, |a| = 1 → a*(y 7-p 7) ≤ g*s by
    have e : node (y-p) 4-node (y-p) 5 = y 7-p 7 := by simp [node,coord]
    rw [e,abs_le]
    constructor <;> linarith only [cut 1 (by simp),cut (-1) (by simp)]
  intro a ha
  obtain ⟨z,hz,best⟩ := h.compact.exists_isMaxOn h.ne
    (show Continuous (fun z : Species => a*(z 7-p 7)) by fun_prop).continuousOn
  apply le_trans (best hy)
  obtain ⟨u,hu,hd,hs⟩ := h.curve z hz
  have peak : IsLocalMax (fun r => a*(u r 7-p 7)) 0 := by
    filter_upwards [hs] with r hr
    change a*(u r 7-p 7) ≤ a*(u 0 7-p 7)
    rw [hu]
    exact best hr
  have zero := peak.hasDerivAt_eq_zero (((hasDerivAt_pi.mp hd 7).sub_const (p 7)).const_mul a)
  have row : (k 8*z 0+k 8*p 6+(k 9+k 10+m))*(a*(z 7-p 7)) =
      k 8*z 0*(a*(node (z-p) 3-node (z-p) 5))+k 8*p 6*(a*stock (z-p)) := by
    have eq := hp.2 7
    simp [velocity,envz_field,node,coord,stock] at eq zero ⊢
    have az := zero.resolve_left (by intro e; simp [e] at ha)
    linarith only [congrArg (fun q => a*q) az,congrArg (fun q => a*q) eq]
  have v := strict z hz 3 5
  have r := strict z hz 5 3
  simp [w] at v r
  have dv : a*(node (z-p) 3-node (z-p) 5) ≤ (M+N)*s := by
    apply (le_abs_self _).trans
    rw [abs_mul,ha,one_mul,abs_le]
    constructor <;> linarith only [v,r]
  have dx : a*stock (z-p) ≤ g*s := by
    apply (le_abs_self _).trans
    rw [abs_mul,ha,one_mul]
    exact (bound _ hz).trans (le_mul_of_one_le_left ps.le hg)
  have l := mul_nonneg (t.pos 8).le (h.nn _ hz 0)
  have b := mul_pos (t.pos 8) (hp.1 6)
  have c := add_pos (add_pos (t.pos 9) (t.pos 10)) t.growth
  apply le_of_mul_le_mul_left _ (add_pos (add_pos_of_nonneg_of_pos l b) c)
  rw [row]
  linarith only [mul_le_mul_of_nonneg_left dv l,mul_le_mul_of_nonneg_left dx b.le,
    mul_le_mul_of_nonneg_right (gain z hz) ps.le]

#print axioms Frame.complex_bound
end
end GlobalEnvZ.Width.Radii
