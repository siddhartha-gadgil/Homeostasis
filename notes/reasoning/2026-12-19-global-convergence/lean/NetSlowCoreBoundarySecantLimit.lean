import NetSlowCoreBoundaryNearest
namespace GlobalEnvZ.Crossing.Net.SlowCore.Boundary
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}

namespace Rim
open Critical Sensor
variable {z : ℝ → Species}
open GlobalEnvZ.Variation TauCeti
variable (q : Model k E R (region m E R))

theorem secant_bound {A B : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    {f : A → B} {D : A →L[ℝ] B} {a w : A}
    (df : HasStrictFDerivAt f D a)
    {x y v : ℕ → A} {d : ℕ → ℝ}
    (u : Tendsto x atTop (𝓝 a)) (r : Tendsto y atTop (𝓝 a))
    (l : Tendsto v atTop (𝓝 w)) (p : ∀ n, 0 < d n)
    (eq : ∀ n, x n-y n = d n • v n)
    (bd : ∀ n, d n ≤ ‖f (x n)-f (y n)‖) : 1 ≤ ‖D w‖ := by
  have all (ε : ℝ) (he : 0 < ε) : 1 ≤ ‖D w‖ + ε*‖w‖ := by
    apply ge_of_tendsto (((D.continuous.continuousAt.tendsto.comp l).norm).add
      (l.norm.const_mul ε))
    have lim : Tendsto (fun n => (x n,y n)) atTop (𝓝 (a,a)) := u.prodMk_nhds r
    filter_upwards [lim.eventually (df.isLittleO.def he)] with n h
    change ‖f (x n)-f (y n)-D (x n-y n)‖ ≤ ε*‖x n-y n‖ at h
    have g := norm_le_norm_add_norm_sub (D (x n-y n)) (f (x n)-f (y n))
    rw [norm_sub_rev (D _)] at g
    rw [eq,map_smul,norm_smul,Real.norm_of_nonneg (p n).le] at g
    rw [eq,norm_smul,Real.norm_of_nonneg (p n).le,map_smul] at h
    change 1 ≤ ‖D (v n)‖ + ε*‖v n‖
    apply le_of_mul_le_mul_left _ (p n)
    linarith only [g,h,bd n]
  have j : Tendsto (fun ε : ℝ => ‖D w‖+ε*‖w‖) (𝓝[>] 0) (𝓝 ‖D w‖) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Ioi 0)
      (show Tendsto (fun ε : ℝ => ‖D w‖+ε*‖w‖) (𝓝 0) (𝓝 (‖D w‖+0*‖w‖)) from
        Continuous.tendsto (by fun_prop) 0))
  exact ge_of_tendsto j (eventually_mem_nhdsWithin.mono fun _ h => all _ h)

end Rim
#print axioms Rim.secant_bound
end
end GlobalEnvZ.Crossing.Net.SlowCore.Boundary
