import NetSlowCoreRadius
import LeanTheory.Design.EnvZFilterScaling
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace SlowCore

open Critical AllCapture
variable {b g d f w q t H : ℝ}
variable {P η ρ L : ℝ}
open Critical.Cut
variable {M : ℝ}

def mag5 (x : Species) := size x + |x 6|

theorem mag_pos (x : Species) : 0 ≤ mag5 x := add_nonneg (size_pos x) (abs_nonneg _)

theorem core_with (hs : Core k m E R S) (hp : Growth.PositiveSteady k m E R p)
    (tp : envzCons p = ![E,R]) : Core k m E R (insert p S) := by
  refine ⟨hs.compact.insert p,?_,?_,?_⟩
  · rintro z (rfl|hz)
    · exact tp
    exact hs.totals z hz
  · rintro z (rfl|hz)
    · exact fun i => (hp.1 i).le
    exact hs.nonneg z hz
  rintro z (rfl|hz)
  · refine ⟨fun _ => z,rfl,fun _ => mem_insert _ _,?_⟩
    intro s
    rw [show velocity k m E R z = 0 from funext hp.2]
    exact hasDerivAt_const _ _
  obtain ⟨g,a,c,d⟩ := hs.lift z hz
  exact ⟨g,a,fun s => mem_insert_of_mem p (c s),d⟩

theorem c_peak (hk : ∀ i, 0 < k i) (hm : 0 ≤ m) (hs : Core k m E R S)
    (hp : Growth.PositiveSteady k m E R p) (tp : envzCons p = ![E,R])
    (bound : ∀ z ∈ S, mag5 (z-p) ≤ M) (hx : x ∈ S) :
    k 7*|(x-p) 5| ≤ speed k E R*M := by
  have cont : Continuous (fun z : Species => |(z-p) 5|) := by fun_prop
  obtain ⟨z,hz,mx⟩ := hs.compact.exists_isMaxOn ⟨x,hx⟩ cont.continuousOn
  obtain ⟨g,hg,cl,dg⟩ := hs.lift z hz
  have loc : IsLocalMax (fun s => sg ((z-p) 5)*((g s-p) 5)) 0 := by
    apply Eventually.of_forall
    intro s
    dsimp only
    rw [hg,AllCapture.hit]
    exact (AllCapture.under _ _).trans (mx (cl s))
  have eq := loc.hasDerivAt_eq_zero
    ((hasDerivAt_pi.mp ((dg 0).sub_const p) 5).const_mul (sg ((z-p) 5)))
  rw [hg] at eq
  have h := c_row hk (core_with hs hp tp) (mem_insert_of_mem p hz) (mem_insert p S)
  dsimp only [vel] at h
  rw [show velocity k m E R p = 0 from funext hp.2,sub_zero,eq,zero_add] at h
  have hM := bound z hz
  have pM := (mag_pos _).trans hM
  have sizeM : max (size (z-p)) |Cut.total (z-p)| ≤ M := by
    apply le_trans _ hM
    unfold mag5
    apply max_le (le_add_of_nonneg_right (abs_nonneg _))
    unfold Cut.total size
    linarith only [abs_add_le ((z-p) 6) ((z-p) 7),abs_nonneg ((z-p) 0),
      abs_nonneg ((z-p) 1),abs_nonneg ((z-p) 2)]
  have hn := hs.nonneg z hz
  have a : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun tp 0
  have u : z 4+z 5+z 6+z 7 = R := congrFun (hs.totals z hz) 1
  have lim : z 4+p 3 ≤ R+E := by linarith [hn 5,hn 6,hn 7,hp.1 0,hp.1 1,hp.1 2,hp.1 5,hp.1 7]
  have cost := mul_nonneg (hk 5).le (add_nonneg (hn 4) (hp.1 3).le)
  have c := h.trans (mul_le_mul_of_nonneg_left sizeM cost)
  have ex := add_pos (hk 6) (hk 7)
  have j : (k 6+k 7+k 5*(z 4+p 3))*|(z-p) 5| ≤ k 5*(z 4+p 3)*M := by
    linarith only [c,mul_nonneg hm (abs_nonneg ((z-p) 5))]
  apply (mul_le_mul_of_nonneg_left (show |(x-p) 5| ≤ |(z-p) 5| from mx hx) (hk 7).le).trans
  unfold speed
  rw [min_mul_of_nonneg _ _ pM]
  apply le_min
  · apply mul_le_mul_of_nonneg_left _ (hk 7).le
    apply le_of_mul_le_mul_left _ (add_pos_of_pos_of_nonneg ex cost)
    linarith only [j,mul_nonneg ex.le pM]
  rw [div_mul_eq_mul_div,le_div_iff₀ ex]
  have r : (k 6+k 7)*|(z-p) 5| ≤ k 5*(R+E)*M := by
    linarith only [j,mul_nonneg cost (abs_nonneg ((z-p) 5)),
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lim (hk 5).le) pM]
  linarith only [mul_le_mul_of_nonneg_left r (hk 7).le]

#print axioms c_peak
end SlowCore
end
end GlobalEnvZ.Crossing.Net
