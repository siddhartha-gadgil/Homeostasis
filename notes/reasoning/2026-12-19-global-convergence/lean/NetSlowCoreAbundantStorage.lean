import NetSlowCoreAbundantObstruction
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


namespace Instant
variable {A B O g f r o m Z T a d : ℝ}

/-- r = C/(D+F), g = (D+F)/B, f = F/B, o = O/B. -/
def store (g f r o Z T : ℝ) :=
  g*(Z^2+r*T^2)+2*g^2*r*(Z-T)^2+2*g*r*f*(Z-T)*T+
    r*f*(1+r*g+g)*T^2+o*(g*(Z+r*T)^2+r*T^2)

def slope (g f r o Z T z t : ℝ) :=
  g*(2*Z*z+r*(2*T*t))+2*g^2*r*(2*(Z-T)*(z-t))+
  2*g*r*f*((z-t)*T+(Z-T)*t)+r*f*(1+r*g+g)*(2*T*t)+
  o*(g*(2*(Z+r*T)*(z+r*t))+r*(2*T*t))

def loss (g f r o a Z T : ℝ) :=
  (a-Z-r*g*(Z-T))^2+r*g*(1+r*g+2*g-f)*(Z-T)^2+
  r*f*T^2+o*(Z^2+r*T^2)

theorem store_nonneg (pg : 0 < g) (pf : 0 < f) (pr : 0 < r) (po' : 0 < o)
    (fg : f ≤ g) (Z T : ℝ) : 0 ≤ store g f r o Z T := by
  have p : 0 < 1+r*g+g-f := by linarith only [fg,mul_pos pr pg]
  rw [show store g f r o Z T =
    g*(Z^2+r*T^2)+r*(g*(Z-T)+f*T)^2+r*g^2*(Z-T)^2+
    r*f*(1+r*g+g-f)*T^2+o*(g*(Z+r*T)^2+r*T^2) by unfold store; ring]
  positivity

set_option maxHeartbeats 1400000 in
theorem energy_balance {z t y : ℝ}
    (hz : z = B*(a-Z-r*g*(Z-T))-m*Z)
    (ht : t = B*g*(Z-T)-m*T)
    (hy : y = -A*(a-Z+r*f*T+o*(Z+r*T))-O*a-m*d) :
    A*slope g f r o Z T z t+2*g*B*a*y =
    -(2*g*B*(A*loss g f r o a Z T+O*a^2+m*a*d)+2*m*A*store g f r o Z T) := by
  rw [hz,ht,hy]
  unfold slope loss store
  ring

#print axioms store_nonneg
#print axioms energy_balance
end Instant
end
end GlobalEnvZ.Crossing.Net.SlowCore
