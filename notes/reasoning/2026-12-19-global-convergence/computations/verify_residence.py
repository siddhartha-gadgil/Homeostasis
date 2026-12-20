"""Two flux bounds with a finite transfer residence time, note 82."""
import sympy as sp

assert __debug__
A,B,C,D,F,O,m,J,E = sp.symbols("A B C D F O m J E", positive=True)
a,z,t,h,y,c = sp.symbols("a z t h y c", nonnegative=True)
j = J*c
g = j-O*h-B*z-m*y
zp = A*a+D*t+j-(B+C+m)*z+m*E
common = -O*(B*z-m*h)-B*zp
loss = B*(A*a+m*E)
first = J*F*t-(J+m)*j+common
bound = (-(J+m+B)*g-(B*D-J*F)*t-B*(J+O-C)*z
         -(J+B)*O*h-(J+B+m)*m*y-loss)
assert sp.expand(first-bound) == 0
second = J*(O*h+m*(y+h)-j)+common
gap = B*O-m*(J-B)*(1+O/J)
bound = (-(J+B+B*m/J)*g-B*(J+O-C)*z-gap*h-B*(A*a+D*t)
         -B*m*(E-z-h-c)-B*m*y*(1+m/J)-B**2*m*z/J)
assert sp.cancel(second-bound) == 0
print("Both finite-residence barriers verified")
