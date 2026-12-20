"""Identities for 86, extending the comparison of 85 to growth."""
import sympy as sp

assert __debug__
A,B,C,D,F,O,m,E,z,t,h,y,Y,a,j = sp.symbols("A B C D F O m E z t h y Y a j")
L = B+C
Q = B*z+O*h+m*Y
g = j-Q
zp = A*a+D*t+j-(L+m)*z+m*E
tp = C*z-(D+F+m)*t
up = j-O*h-m*(y+h)
w = y+h-Y-z
assert sp.expand(up-zp+(O+m)*w-(L-O)*z+O*(Y-y)+m*Y+A*a+D*t+m*E) == 0
assert sp.expand((B-m)*(L+O+2*m)-(L-O-2*m)*(L+m)
                 -(O*(2*B+C)-C*L+2*B*m)) == 0
loss = D+F+B*D/F
assert sp.cancel(F*tp-B*zp+(loss+m)*(F*t-B*z)
                 +(B*loss-B**2-(B+F)*C)*z+B*(A*a+j+m*E)) == 0
low = B*zp+O*(j-(O+m)*h-m*Y)
high = B*zp+O*(B*z-m*h)
rem = B*(A*a+D*t)+m*(B*E-B*z-O*h)
assert sp.expand(low-(B+O)*j+L*Q-rem-(L-O)*(O*h+m*Y)) == 0
assert sp.expand(high-B*g-rem-B*((O-C)*z+O*h+m*Y)) == 0
# The two net transfer inputs with the dilution loss in the complex.
p,r,c,I,J,b = sp.symbols("p r c I J b")
v = b*p*r-(I+m)*c
cp = v-J*c
pp = F*t-b*p*r+I*c-m*p
rp = O*h-b*p*r+I*c+m*(y+h+c)
assert sp.expand(pp-F*t+m*(p+c)+v) == 0
assert sp.expand(rp-O*h-m*(y+h)+v) == 0
assert sp.expand(pp+cp-F*t+m*(p+c)+J*c) == 0
print("Output maximum, two supply bounds and diluted transfer equations verified")
