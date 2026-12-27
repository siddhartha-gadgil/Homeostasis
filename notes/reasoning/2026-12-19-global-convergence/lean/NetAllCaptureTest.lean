import NetAllCaptureStrict
import LeanTheory.Design.EnvZCopyAllGrowth
namespace GlobalEnvZ.Crossing.Net
open Nine Area LeanTheory.CRN.Design LeanTheory.CRN.Design.Phase Set Filter Topology
noncomputable section
variable {m E R s : ℝ} {k : Nine.Rates} {S : Set Species} {x p : Species}
open MeasureTheory Sensor
variable {μ : Measure (pool E R)} [IsProbabilityMeasure μ]
namespace AllCapture
open Coupled Coupled.Wide Profile Cube Partition
open Critical Critical.Cut
variable {b g d f l : ℝ}

theorem test {q : ℝ} (hk : ∀ i, 0 < k i) (hm : 0 < m) (he : 0 < E) (hr : 0 < R)
    (pb : 0 < b) (pg : 0 < g) (pd : 0 < d) (pf : 0 < f) (pl : 0 < l)
    (hd : k 0*d=2) (hg : k 2*g=1+k 1*d)
    (hb : k 4*b=1+k 3*g) (hf : k 10*f=1+(2*k 9+k 10)*(b+g+d)+k 9) (hl : l=b+g+(b+g+d+f+1)+1)
    (hp : Growth.PositiveSteady k m E R p)
    (small : k 8*p 6*(2*f+1) ≤ 1)
    (gap : l*k 5*(R+E) < q) (one : q ≤ 1) (tr : q ≤ k 7)
    (rem : ∀ S, Core k m E R S → ∀ x ∈ S, q ≤ k 8*x 0+m) : ClassGlobal k m E R := by
  apply class_global hk he hr hm.le (by intro h; linarith)
  intro S hs _
  have tp := Critical.equilibrium_totals hm _ hp.2
  have eq (x : Species) (hx : x ∈ S) : x = p := by
    obtain ⟨z,hz,le,dz⟩ := maximum hs hx p pb pg pd pf pl.le
    have hn := hs.nonneg z hz
    have tx := hs.totals z hz
    have a : z 4+z 5+z 6+z 7 = R := congrFun tx 1
    have u : p 0+p 1+p 2+p 3+p 5+p 7 = E := congrFun tp 0
    have lg : l*k 5*(z 4+p 3) < q := by
      apply lt_of_le_of_lt _ gap
      apply mul_le_mul_of_nonneg_left _ (mul_pos pl (hk 5)).le
      linarith [hn 5,hn 6,hn 7,hp.1 0,hp.1 1,hp.1 2,hp.1 5,hp.1 7]
    have v := splitflow (b := b) (g := g) (d := d) (f := f) (l := l) k m E R z p
    rw [show velocity k m E R p = 0 from funext hp.2,sub_zero,dz] at v
    obtain ⟨h3,h4⟩ := pools tx tp
    have az := strict hk hm.le pb pg pd pf pl hd hg hb hf hl (hn 4) (hp.1 3).le
      small lg one tr (rem S hs z hz) _ (fun i => abs_nonneg _) h3 h4
      (v.le.trans (majorize hk (hn 0) (hp.1 6).le (hn 4) (hp.1 3).le pb pg pd pf pl.le _))
    have zp : z = p := by
      ext i
      exact sub_eq_zero.mp (abs_eq_zero.mp (congrFun az i))
    rw [zp,sub_self] at le
    apply zero pb pg pd pf pl (hs.totals x hx) tp
    simpa [normW,sum] using le
  exact fun x hx y hy => (eq x hx).trans (eq y hy).symm

#print axioms test
end AllCapture
end
end GlobalEnvZ.Crossing.Net
