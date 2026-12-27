import ResidencePanelDelay
import LeanTheory.Design.EnvZDrivenReweighted
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.GrowingPair
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U V W Z : ℝ} {x z w : State}

def panelTest (a b c : Panel) : Prop :=
  let o := exitRate a.data b.data
  let t := measuredRate a b c
  let h := a.data.h
  let ad := predictedADP a b c
  16*h ≤ ad ∨ (t ≤ o ∧ t*(ad+h)+o*h ≤ predictedRelease a b c)

theorem panel_global (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E R x) (hz : Growth.PositiveSteady k m U V z)
    (hw : Growth.PositiveSteady k m W Z w)
    (det : x 5*z 7 ≠ z 5*x 7) (hy : x 6 ≠ z 6)
    (rank : rankTest (panel E R x) (panel U V z) (panel W Z w) ≠ 0)
    (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (test : panelTest (panel E R x) (panel U V z) (panel W Z w)) :
    Cut.ClassGlobal k m E R := by
  have id := identify hk hm hx hz hw det hy rank
  obtain ⟨pos,t⟩ := measured_delay hk hm hx id
  have hr : 0 < R := by linarith
  simp only [panelTest,id.adp,id.exit,id.release] at test
  change 16*x 7 ≤ x 0 ∨ _ at test
  rcases test with occ|⟨exit,rel⟩
  · obtain ⟨v,hv,tx,att,unif,st⟩ :=
      Driven.sixteenth_global hk hm he hx ab lo hi (by linarith only [occ])
    exact ⟨v,hv,tx,fun y hy => att y hy.1,fun A ha ha' => unif A ha (fun a h => (ha' a h).1),
      fun ε hε => by
        obtain ⟨r,p,s⟩ := st ε hε
        exact ⟨r,p,fun y hn _ => s y hn⟩⟩
  apply release_flux k m E R ((x 6+x 7)/R) x hk hm.le he hx (equilibrium_totals hm x hx.2) ab
    (div_mul_cancel₀ _ hr.ne').symm ((le_div_iff₀ hr).mpr lo) ((div_le_iff₀ hr).mpr (by linarith)) _ pos t
  · linarith only [(le_div_iff₀ hm).mp exit,hk 9]
  change measuredRate (panel E R x) (panel U V z) (panel W Z w)*(x 0+x 7)+k 10/m*x 7 ≤ k 0/m*x 0 at rel
  field_simp at rel
  linarith only [rel]

#print axioms panel_global
end
end GlobalEnvZ.Residence
