import NetSlowCoreBoundaryAdpRegular
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Modes
variable {z : ℝ → Species} {V : Submodule ℂ Signal}
namespace Path
variable (g : Path k m E R z)
include g
variable {b : ℝ}

theorem adp (f : ∀ t, z t 0 = b) : ∀ t, z t = z 0 := by
  let U := space z
  let H := regular U
  obtain ⟨h,w,l⟩ := g.adp_reg f
  have a : X z 0 ∈ H := by
    rw [show X z 0 = fun _ => (b:ℂ) by funext t; simp [X,f]]
    exact creg U _
  have t : W k m E R z 2 ∈ H := by
    rw [eq2]
    exact H.sub_mem (H.smul_mem _ g.free) (H.smul_mem _ g.atp)
  have u : W k m E R z 1 ∈ H := by
    by_cases j : k 1 = k 8*b
    · by_cases o : k 9+k 10-k 2 = 0
      · have n := add_pos (mul_pos (g.rates 3) (g.rates 2)) (mul_pos (g.rates 10) (g.rates 1))
        apply remove n.ne'
        have e : ((k 3*k 2+k 10*k 1:ℝ):ℂ) • W k m E R z 1 =
            ((k 3*(k 3+k 4+m):ℝ):ℂ) • W k m E R z 2 +
            ((k 10*m:ℝ):ℂ) • W k m E R z 7 := by
          funext s
          have r := g.rel₃ f j o s
          dsimp only at r
          simpa [W] using congrArg Complex.ofReal (show
            (k 3*k 2+k 10*k 1)*velocity k m E R (z s) 1 =
            k 3*(k 3+k 4+m)*velocity k m E R (z s) 2+k 10*m*velocity k m E R (z s) 7 by
              linarith only [r])
        rw [e]
        exact H.add_mem (H.smul_mem _ t) (H.smul_mem _ w)
      apply remove o
      have e : ((k 9+k 10-k 2:ℝ):ℂ) • W k m E R z 1 =
          -((k 3:ℂ) • W k m E R z 2 + (k 10:ℂ) • W k m E R z 7) := by
        funext s
        have r := g.rel₂ f j s
        dsimp only at r
        rw [add_assoc] at r
        simpa [W] using congrArg Complex.ofReal (eq_neg_of_add_eq_zero_left r)
      rw [e]
      exact H.neg_mem (H.add_mem (H.smul_mem _ t) (H.smul_mem _ w))
    apply remove (sub_ne_zero.mpr j)
    have e : ((k 1-k 8*b:ℝ):ℂ) • W k m E R z 1 =
        -(((k 8*b:ℝ):ℂ) • (W k m E R z 1-W k m E R z 6)+
          ((k 9+k 10:ℝ):ℂ) • W k m E R z 7) := by
      funext s
      have r := g.rel₁ f s
      dsimp only at r
      simpa [W] using congrArg Complex.ofReal (show
        (k 1-k 8*b)*velocity k m E R (z s) 1 =
        -(k 8*b*(velocity k m E R (z s) 1-velocity k m E R (z s) 6)+
          (k 9+k 10)*velocity k m E R (z s) 7) by linarith only [r])
    rw [e]
    exact H.neg_mem (H.add_mem (H.smul_mem _ l) (H.smul_mem _ w))
  apply g.finish _ h
  apply remove (g.rates 7).ne'
  have e := eq1 k m E R z
  rw [show (k 7:ℂ) • X z 5 = W k m E R z 1 - (fun _ => (m:ℂ)*↑E) -
      ((k 0:ℂ) • X z 0 - ((k 1:ℂ)+↑(k 2)+↑m) • X z 1+(k 3:ℂ) • X z 2) by rw [e]; abel]
  exact H.sub_mem (H.sub_mem u (creg U _)) (H.add_mem
    (H.sub_mem (H.smul_mem _ a) (H.smul_mem _ g.free)) (H.smul_mem _ g.atp))

end Path
end Modes
#print axioms Modes.Path.adp
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
