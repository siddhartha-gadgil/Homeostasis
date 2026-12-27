import MovingData

namespace GlobalEnvZ.Priced.Face
open Moving

structure Weights where
  den : ℕ
  a : Terms
  b : Terms
  c : Terms

def budget (p : Frame) (n : ℕ) (w : Terms) : Bool :=
  (p.data false).valid w && (p.data false).bill false w ≤ n

/-- Coefficients of the homogeneous cubic in (1-s,s) for quadratic
weights applied to linearly moving vertices. -/
def test (p : Frame) (m : ℕ) (u v w z : Row) (r : Weights) : Bool :=
  0 < r.den && budget p r.den r.a && budget p r.den r.b && budget p r.den r.c &&
  (List.finRange 6).all fun i =>
    let x := (p.data false).total
    let y := (p.data true).total
    let d : ℤ := r.den
    let k : ℤ := m
    k*x r.a i == d*u i &&
    k*(y r.a i+2*x r.b i) == d*(u i+v i+w i) &&
    k*(2*y r.b i+x r.c i) == d*(v i+w i+z i) &&
    k*y r.c i == d*z i

structure Map where
  d : ℕ
  j : ℕ
  g : ℕ
  l : ℕ
  h : ℕ
  q : ℕ
  u : ℕ

def Map.image (r : Map) (x : Row) : Row :=
  let a := x 0
  let z := x 1
  let t := x 2
  let h := x 3
  let w := x 4
  let c := x 5
  let d : ℤ := r.d
  let b := -(r.g:ℤ)*c
  let u := (r.h:ℤ)*(a-h)
  ![80000*a+d*(z-a)+r.l*(h-a)+b,80000*z+d*(a-2*z+t)+b,80000*t+d*(z-2*t)+b,
    80000*h+d*(2*a-2*h+w)+b+u,80000*w+u+r.q*c,
    80000*c+r.j*(z-w-c)+b-r.u*c-r.q*c]

def checked (p : Frame) (a b : Map) (i : ℕ) (r : Weights) : Bool :=
  test p 80000 (a.image (p.start i)) (a.image (p.finish i))
    (b.image (p.start i)) (b.image (p.finish i)) r

def Valid (p : Frame) (a b : Map) := ∀ i, i < p.n → ∃ r, checked p a b i r = true

end GlobalEnvZ.Priced.Face
