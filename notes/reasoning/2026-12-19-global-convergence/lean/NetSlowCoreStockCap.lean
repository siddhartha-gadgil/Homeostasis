import NetSlowCoreStockSpeed
namespace GlobalEnvZ.Crossing.Net.SlowCore
open MeasureTheory Set Filter Topology
noncomputable section
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Sensor Critical
open scoped Interval
variable {m E R b g d β : ℝ} {k : Nine.Rates} {S : Set Species} {x : ℝ → Species}

variable {u v w : Species} {D G Z T : ℝ}

open AllCapture
variable {M B H A Q q f L C : ℝ}
variable {ε N W : ℝ}

variable {c p r z y l a t : ℝ}

variable {e h Y P U s : ℝ}

def stockAt (k : Nine.Rates) (m E s : ℝ) (v : Species) :=
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  (f*Growth.Y k+(b+g+d+f+f*Cut.factor k)*
    ((b+g)*m*E+(b+g+f)*(k 7*v 5+s*stock v)))/min b f

def stockCap (k : Nine.Rates) (m E : ℝ) (v : Species) := stockAt k m E (k 7) v

set_option maxHeartbeats 1600000 in
theorem stock_bound (hk : ∀ i, 0 < k i) (he : 0 < E) (hm : 0 ≤ m)
    (hr : 0 < R) (sp : speed k E R ≤ s)
    (hv : v ∈ pool E R) (eq : velocity k m E R v = 0)
    (hs : Core k m E R S) (hw : m = 0 → ∀ z ∈ S, 0 < Critical.W k z)
    (hu : u ∈ S) : stock u ≤ stockAt k m E s v := by
  let f := 1/k 10
  let d := 1/k 0
  let g := (1+k 1*d)/k 2
  let b := (1+k 3*g)/k 4
  have h0 := hk 0
  have h1 := hk 1
  have h2 := hk 2
  have h3 := hk 3
  have h4 := hk 4
  have h10 := hk 10
  have pf : 0 < f := by unfold f; positivity
  have pd : 0 < d := by unfold d; positivity
  have pg : 0 < g := by unfold g; positivity
  have pb : 0 < b := by unfold b; positivity
  have hf : (k 9+k 10)*f-k 9*f=1 := by unfold f; field_simp; ring
  have hd : k 0*d=1+k 8*0*(f-f) := by unfold d; field_simp; ring
  have hg : k 2*g=1+k 1*d := by unfold g; field_simp
  have hb : k 4*b=1+k 3*g := by unfold b; field_simp
  obtain ⟨z,hz,le,eqz⟩ := maximum hs hu b g d f f
  rw [balance hf hd hg hb] at eqz
  simp only [sub_self,zero_mul,mul_zero,sub_zero] at eqz
  have n := hs.nonneg z hz
  have p := hs.nonneg u hu
  obtain ⟨a,c⟩ := mobile_bounds pb pg pd pf n
  have nz : 0 ≤ loadX b g d f f z := add_nonneg
    ((mul_nonneg (add_pos (add_pos pb pg) pd).le (n 0)).trans a) (mul_nonneg pf.le (n 6))
  have lim : mobile z ≤ (b+g)*m*E+(b+g+f)*(k 7*v 5+s*stock v) := by
    linarith only [eqz,mul_nonneg hm nz,mul_le_mul_of_nonneg_left
      (flux_peak hk hm he hr sp hv eq hs hz)
      (add_pos (add_pos pb pg) pf).le]
  have fac := Cut.factor_pos hk
  have lo : stock u*min b f ≤ loadX b g d f f u := by
    have mn : 0 ≤ mobile u := by unfold mobile; exact add_nonneg (add_nonneg
      (add_nonneg (p 0) (p 1)) (p 2)) (p 7)
    have l : b*mobile u ≤ read b g d f u := by
      unfold mobile read
      linarith only [mul_nonneg (add_pos pg pd).le (p 0),mul_nonneg pg.le (p 1),
        mul_nonneg (add_pos (add_pos pg pd) pf).le (p 7)]
    unfold stock loadX
    linarith only [l,mul_le_mul_of_nonneg_right (min_le_left b f) mn,
      mul_le_mul_of_nonneg_right (min_le_right b f) (p 6)]
  apply (le_div_iff₀ (lt_min pb pf)).mpr
  apply (lo.trans le).trans
  unfold loadX
  linarith only [c,mul_le_mul_of_nonneg_left (active hk he hm hs hw z hz) pf.le,
    mul_le_mul_of_nonneg_left lim (by positivity : 0 ≤ b+g+d+f+f*Cut.factor k)]

#print axioms stock_bound

end
end GlobalEnvZ.Crossing.Net.SlowCore
