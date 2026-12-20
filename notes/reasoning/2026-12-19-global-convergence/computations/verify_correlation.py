"""Identities for 83 and 84. SymPy, assertions enabled."""
import sympy as sp
assert __debug__

x,H,Hp,Cpp,alpha,lam,tau,nu,rho,dp,kap,h0 = sp.symbols(
    "x H Hp Cpp alpha lam tau nu rho dp kap h0")
c = 1+lam*alpha
gamma = (1-tau/lam)/lam
a = alpha-gamma*c
b = gamma+dp
j = Hp+alpha*H
r = -H-lam*j
rp = -Hp-lam*Cpp
assert sp.cancel(j+tau*Cpp-dp*r-(a*H-b*r-tau*rp/lam)) == 0
f = (a*H-b*x)*x/(rho+nu*x)
assert sp.cancel(sp.diff(f,x,2)+2*rho*(b*rho+nu*a*H)/(rho+nu*x)**3) == 0
assert sp.cancel((b*rho+nu*a*H).subs(dp,kap*alpha*h0/rho)
                 -gamma*(rho-nu*c*H)-alpha*(kap*h0+nu*H)) == 0
assert sp.cancel(f.subs(x,-c*H)+c*(alpha+dp*c)*H**2/(rho-nu*c*H)) == 0

A,B,C,D,F,O,J,I,z,t,h,j,v,a = sp.symbols("A B C D F O J I z t h j v a")
w = F*t-B*z
loss = D+F+B*D/F
zp = A*a+D*t+j-(B+C)*z
tp = C*z-(D+F)*t
assert sp.cancel(F*tp-B*zp+loss*w+(B*loss-B**2-(B+F)*C)*z+B*(A*a+j)) == 0
g = j-O*h-B*z
assert sp.expand(B*zp+O*(j-O*h)-(B+O)*g
                 -B*(O-C)*z-B*O*h-B*(A*a+D*t)) == 0
assert sp.expand(B*zp+O*B*z-B*g-B*(O-C)*z-B*O*h-B*(A*a+D*t)) == 0
print("Transfer correlation, tangent sign and velocity estimates verified")
