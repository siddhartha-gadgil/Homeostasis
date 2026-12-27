import OutputRoot

namespace GlobalEnvZ.Output
open Nine LeanTheory.CRN.Design Regulator
noncomputable section

variable {k : Nine.Rates} {m E R u c l : ℝ} {x : Species}

def tune (k : Nine.Rates) (l : ℝ) : Nine.Rates :=
  ![k 0,k 1,k 2,k 3,k 4,k 5,k 6,k 7,l,k 9,k 10]

def Realizes (k : Nine.Rates) (m E R u l : ℝ) (x : Species) : Prop :=
  0 < l ∧ Growth.PositiveSteady (tune k l) m E R x ∧
    envzCons x = ![E,R] ∧ x 6+x 7 = u

def floorC (k : Nine.Rates) (m u : ℝ) := m*u/k 7

def cost (k : Nine.Rates) (m R u : ℝ) :=
  load (1+timeCost k m*(k 7+m)) (1+timeCost k m*m)
    (k 0/(k 0+m)*(k 7/k 10)) ((k 6+k 7+m)/k 5) (R-u) (floorC k m u)

def feasible (k : Nine.Rates) (m E R u : ℝ) :=
  floorC k m u < R-u ∧ cost k m R u (floorC k m u) < E

theorem cost_increasing (hp : ∀ i, 0 < k i) (hm : 0 < m) (hr : u < R) :
    StrictMonoOn (cost k m R u) (Set.Iio (R-u)) := by
  have := time_pos hp hm
  have := hp 0
  have := hp 5
  have := hp 6
  have := hp 7
  have := hp 10
  exact increasing (by positivity) (by positivity) (by positivity) (by positivity)
    (sub_pos.mpr hr) _

theorem cost_root (hp : ∀ i, 0 < k i) (hm : 0 < m) (hu : 0 < u)
    (h : feasible k m E R u) :
    ∃! c, floorC k m u < c ∧ c < R-u ∧ cost k m R u c = E := by
  have := time_pos hp hm
  have := hp 0
  have := hp 5
  have := hp 6
  have := hp 7
  have := hp 10
  exact root (by positivity) (by positivity) (by positivity) (by positivity)
    (by unfold floorC; positivity) h.1 h.2

structure Balances (k : Nine.Rates) (m E R u c : ℝ) (x : Species) : Prop where
  complex : x 5 = c
  bound : k 10*x 7 = k 7*c-m*u
  output : x 6 = u-x 7
  free : x 4 = R-u-c
  transfer : k 5*x 3*x 4 = (k 6+k 7+m)*c
  phosphate : k 4*x 2 = (k 7+m)*c+m*x 3
  nucleotide : k 2*x 1 = (k 3+k 4+m)*x 2
  adp : (k 0+m)*x 0 = k 1*x 1-m*x 7
  total : x 0+x 1+x 2+x 3+c+x 7 = E

theorem accounting (hp : ∀ i, 0 < k i) (hm : 0 < m) (hc : c < R-u)
    {a z t p h : ℝ}
    (eh : k 10*h = k 7*c-m*u)
    (ep : k 5*p*(R-u-c) = (k 6+k 7+m)*c)
    (et : k 4*t = (k 7+m)*c+m*p)
    (ez : k 2*z = (k 3+k 4+m)*t)
    (ea : (k 0+m)*a = k 1*z-m*h) :
    cost k m R u c = a+z+t+p+c+h := by
  have := hp 0
  have := hp 2
  have := hp 4
  have := hp 5
  have := hp 7
  have := hp 10
  have h1 : (k 7/k 10)*(c-floorC k m u) = h := by
    unfold floorC
    field_simp
    linarith only [eh]
  have h2 : (k 6+k 7+m)/k 5*c/(R-u-c) = p := by
    rw [div_eq_iff (sub_pos.mpr hc).ne',div_mul_eq_mul_div,div_eq_iff (hp 5).ne']
    linarith only [ep]
  have h3 : timeCost k m*(k 4*t) = t+(1+k 1/(k 0+m))*z := by
    unfold timeCost
    rw [add_mul,show (1:ℝ)/k 4*(k 4*t) = t by field_simp]
    congr 1
    field_simp
    linarith only [congrArg (fun w => (k 0+m+k 1)*w) ez]
  have h4 : k 1/(k 0+m)*z+k 0/(k 0+m)*h = a+h := by
    field_simp
    linarith only [ea]
  unfold cost load
  rw [h2,mul_assoc (k 0/(k 0+m)) (k 7/k 10),h1]
  rw [et] at h3
  linarith only [h3,h4]

#print axioms accounting
end
end GlobalEnvZ.Output
