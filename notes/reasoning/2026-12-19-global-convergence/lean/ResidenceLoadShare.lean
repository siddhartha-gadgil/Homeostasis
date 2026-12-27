import LeanTheory.Design.EnvZScaledPools
import ResidenceLoad
namespace GlobalEnvZ.Residence
open LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase
open LeanTheory.CRN.Design.Critical LeanTheory.CRN.Design.Critical.Damping
open LeanTheory.CRN.Design.Sensor
noncomputable section
variable {k : Fin 11 → ℝ} {m E R U : ℝ} {x : State}

theorem load_share {p y r u v d : ℝ} (hm : 0 ≤ m) (he : 0 < E)
    (hr : 0 < r) (hu : 0 < u) (hv : 0 ≤ v) (hd : 0 ≤ d)
    (le : v ≤ m*(y+E)/E*p/r) (bound : (y+E)*p ≤ d*r*E) :
    v/(m+u+v) ≤ d/(1+d) := by
  have b : v ≤ m*d := by
    apply le.trans
    rw [div_le_iff₀ hr,div_mul_eq_mul_div,div_le_iff₀ he]
    linarith only [mul_le_mul_of_nonneg_left bound hm]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [b,mul_nonneg hu.le hd]

theorem load_global (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (he : 0 < E)
    (hx : Growth.PositiveSteady k m E U x) (tx : envzCons x = ![E,U])
    (cap : R ≤ U) (ab : 35*E ≤ R) (lo : 0.24*R ≤ x 6+x 7) (hi : x 6+x 7 ≤ 0.30*R)
    (L : ℝ) (scale : L*E ≤ R/35) (hl : 0 ≤ L)
    (exit : m ≤ k 9+k 10) (rel : releaseLoad k m E L x)
    (d g : ℝ) (hd : 0 ≤ d)
    (share : (x 6+x 7+E)*x 3 ≤ d*x 4*E)
    (stock : m*(x 6+x 7+E+L*E) ≤ (k 9+k 10)*(g*(R/35)-L*E))
    (cost : g+4*(d/(1+d)) ≤ 2.4) : Cut.ClassGlobal k m E U := by
  have hr : 0 < R := by linarith
  have hs : E ≤ R/35 := by linarith
  have hK := add_pos (hk 9) (hk 10)
  have ht : x 4+x 5+x 6+x 7 = U := congrFun tx 1
  have t : x 0+x 1+x 2+x 3+x 5+x 7 = E := congrFun tx 0
  have h5 : x 5 ≤ E := by linarith [hx.1 0,hx.1 1,hx.1 2,hx.1 3,hx.1 7]
  obtain ⟨l,b,z⟩ := load_potential hk hm he hx tx ab lo scale hl exit rel
  obtain ⟨ρ,Y,a,b₀,n,t₀,cert⟩ := ScaledShare.sucrose (R/35) R (x 6) (x 4) (x 7) (hx.1 7).le
    (he.trans_le hs) (by linarith) lo hi (by linarith only [ht,h5,hs,cap])
  apply scaled_endpoints k m E U (R/35) 2.4 x hk hm he (hr.trans_le cap) hx tx hs
    ⟨ρ,Y,a,b₀,n,t₀,extend_band cap cert⟩ l
  have zz : (l.a+l.extra)*E/(R/35) ≤ g := by
    rw [div_le_iff₀ (he.trans_le hs)]
    apply le_trans (mul_le_mul_of_nonneg_right z he.le)
    unfold burden
    field_simp
    linarith only [stock]
  have nd := div_nonneg hd (by positivity : (0:ℝ) ≤ 1+d)
  dsimp only
  refine ⟨by linarith only [cost,zz,nd],?_⟩
  have hp := hx.1 3
  have hy := hx.1 4
  have u := mul_pos (mul_pos (hk 8) (div_pos
    (add_pos_of_pos_of_nonneg (hk 10) l.nonneg) hK)) (hx.1 0)
  have v := div_nonneg (mul_nonneg l.nonneg hp.le) hy.le
  have le := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right b hp.le) hy.le
  exact (load_share hm he hy u v hd le share).trans (by linarith only [cost,zz])

#print axioms load_share
#print axioms load_global
end
end GlobalEnvZ.Residence
