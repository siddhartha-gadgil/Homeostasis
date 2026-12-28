import NetSlowCoreLinear
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}

theorem scaled_mass {s : ℝ} (ps : 0 < s) (hk : ∀ i, 0 < k i) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hx : u ∈ S)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (out : ∀ z ∈ S, z 6 ≤ ceiling k)
    (syn : k 8*(m*E) ≤ B*s) (cap : k 8*capacity k E R ≤ M*s)
    (cost : (b+g+d+f)*(b+g)*(B+M) ≤ b*A) : k 8*mobile u ≤ A*s := by
  obtain ⟨z,hz,le,eq⟩ := maximum hs hx b g d f 0
  have e := balance (H := ceiling k) (u := 0) (x := z) (E := E) (R := R) (m := m)
    (by simpa using hf) (by simpa using hd) hg hb
  rw [e] at eq
  simp only [loadX,zero_mul,add_zero,sub_zero] at eq le
  have n := hs.nonneg z hz
  obtain ⟨l,r⟩ := mobile_bounds pb pg pd pf n
  have bound : mobile z ≤ (b+g)*(m*E+capacity k E R) := by
    linarith only [eq,mul_le_mul_of_nonneg_left (flux hk hm hs hz) (add_pos pb pg).le,
      mul_nonneg hm ((mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0)).trans l),
      mul_nonneg (mul_nonneg (hk 8).le (n 0)) (mul_nonneg pf.le (sub_nonneg.mpr (out z hz)))]
  have nx := hs.nonneg u hx
  have lower : b*mobile u ≤ read b g d f u := by
    unfold mobile read
    linarith only [mul_nonneg (add_pos pg pd).le (nx 0),mul_nonneg pg.le (nx 1),
      mul_nonneg (add_pos (add_pos pg pd) pf).le (nx 7)]
  have L := add_pos (add_pos (add_pos pb pg) pd) pf
  have h := lower.trans (le.trans (r.trans (mul_le_mul_of_nonneg_left bound L.le)))
  apply le_of_mul_le_mul_left _ pb
  linarith only [mul_le_mul_of_nonneg_left h (hk 8).le,mul_le_mul_of_nonneg_right cost ps.le,
    mul_le_mul_of_nonneg_left (add_le_add syn cap) (mul_pos L (add_pos pb pg)).le]

theorem scaled_state (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f)
    (hf : (k 9+k 10)*f=1) (hd : k 0*d=1+k 8*ceiling k*f)
    (hg : k 2*g=1+k 1*d) (hb : k 4*b=1+k 3*g)
    (syn : k 8*(m*E) ≤ C*k 7) (cap : k 8*capacity k E R ≤ C*k 7)
    (cost : (b+g+d+f)*(b+g)*(C+C) ≤ b*A) (small : C*k 7 ≤ 1) (tiny : A*k 7 ≤ 1)
    (en : 2*(1+C) ≤ k 8*E) (pc : 0 < C) (scale : k 8*ceiling k+1 = H) :
    ∀ z ∈ S, z 6 ≤ ceiling k ∧ Scale k m A C H z ∧ E ≤ 2*z 3 := by
  have out := capped hk he hm (syn.trans small) (cap.trans small) hs hw (fun _ hx => flux hk hm hs hx)
  rw [show headroom k 1 = ceiling k by unfold headroom; ring] at out
  intro z hz
  have mob := scaled_mass (hk 7) hk hm hs hz pb pg pd pf hf hd hg hb out syn cap cost
  have c : k 8*z 5 ≤ C := by
    apply le_of_mul_le_mul_right _ (hk 7)
    linarith only [cap,mul_le_mul_of_nonneg_left (flux hk hm hs hz) (hk 8).le]
  have n := hs.nonneg z hz
  have a : mobile z+z 3+z 5 = E := by
    have e : z 0+z 1+z 2+z 3+z 5+z 7 = E := congrFun (hs.totals z hz) 0
    unfold mobile
    linarith only [e]
  refine ⟨out z hz,⟨mob,?_,c,?_⟩,?_⟩
  · have h : z 7 ≤ mobile z := by unfold mobile; linarith only [n 0,n 1,n 2]
    unfold Cut.total
    linarith only [scale,mob,tiny,mul_le_mul_of_nonneg_left h (hk 8).le,
      mul_le_mul_of_nonneg_left (out z hz) (hk 8).le]
  · linarith only [syn,mul_le_mul_of_nonneg_right (show 1 ≤ k 8*E by linarith only [pc,en]) hm]
  apply le_of_mul_le_mul_left _ (hk 8)
  linarith only [congrArg (fun x => k 8*x) a,c,en,mob,tiny]

#print axioms scaled_state
end
end GlobalEnvZ.Crossing.Net.SlowCore
