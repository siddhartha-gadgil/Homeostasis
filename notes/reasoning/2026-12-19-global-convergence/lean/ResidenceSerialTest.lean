import ResidenceSerialRange
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def serialTest (a b c : Panel) (s : ℝ) : Prop :=
  let q := 1/s-transferTime a b
  q ≤ 0 ∨ travel q ≤ panelTime a b c

theorem serial_delay {b c : Panel} {s : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m)
    (hx : Growth.PositiveSteady k m E R x) (id : Identified k m x (panel E R x) b c)
    (hs : 0 < s) (test : serialTest (panel E R x) b c s) : 1 ≤ m*s*delay k := by
  obtain ⟨j,t⟩ := serial_data hk hm hx id
  rw [serialTest,j] at test
  let u := m*((k 2+k 3+k 4)/(k 2*k 4))
  have hu : 0 < u := mul_pos hm (div_pos (add_pos (add_pos (hk 2) (hk 3)) (hk 4))
    (mul_pos (hk 2) (hk 4)))
  have h : 1/s-m/k 7 ≤ u := by
    rcases test with h|h
    · exact h.trans hu.le
    by_contra! e
    have f := h.trans_lt t
    change travel _ < travel u at f
    unfold travel at f
    linarith only [e,f,mul_pos (sub_pos.mpr e) (add_pos (hu.trans e) hu)]
  have d := (div_le_iff₀ hs).mp (sub_le_iff_le_add.mp h)
  unfold u at d
  unfold delay
  rw [mul_comm m s,mul_assoc,mul_add,mul_one_div]
  linarith only [d]

theorem serial_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hw : Growth.PositiveSteady k m W Z w)
    (det : x 5*z 7 ≠ z 5*x 7) (hy : x 6 ≠ z 6)
    (rank : rankTest (panel E R x) (panel U V z) (panel W Z w) ≠ 0)
    (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (s : ℝ) (hs : 0 < s) (test : serialTest (panel E R x) (panel U V z) (panel W Z w) s)
    (exit : s ≤ exitRate (panel E R x).data (panel U V z).data)
    (rel : let a := panel E R x
           let b := panel U V z
           let c := panel W Z w
           s*(predictedADP a b c+a.data.h)+exitRate a.data b.data*a.data.h ≤ predictedRelease a b c) :
    Cut.ClassGlobal k m E R := by
  have id := identify hk hm hx hz hw det hy rank
  have t := serial_delay hk hm hx id hs test
  have hr : 0 < R := by linarith
  simp only [id.adp,id.exit,id.release] at rel exit
  apply release_flux k m E R ((x 6+x 7)/R) x hk hm.le he hx (equilibrium_totals hm x hx.2) ab
    (div_mul_cancel₀ _ hr.ne').symm ((le_div_iff₀ hr).mpr lo) ((div_le_iff₀ hr).mpr (by linarith)) _
    (mul_pos hm hs) t
  · linarith only [(le_div_iff₀ hm).mp exit,hk 9]
  change s*(x 0+x 7)+k 10/m*x 7 ≤ k 0/m*x 0 at rel
  field_simp at rel
  linarith only [rel]

#print axioms serial_delay
#print axioms serial_global
end
end GlobalEnvZ.Residence
