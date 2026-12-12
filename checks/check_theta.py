"""Numerical check of the theta primitive renormalization. Not a proof.
Run with Python 3, numpy and scipy. All arguments below are real.
For the weighted series, integrate each nonconstant Fourier term by parts
twice. The remaining integral is summed by a quadrature only at low
frequencies, with a negligible high-frequency tail.
"""
import numpy as np
from scipy.integrate import quad
def prim(i,y,x,n):
    k=np.arange(n,dtype=float)+(0.5 if i==2 else 1.)
    c=2*((-1.)**k if i==4 else np.ones(n))
    w=lambda t:(1+y*t)**(-1.5)
    dw=lambda t:-1.5*y*(1+y*t)**(-2.5)
    ddw=lambda t:3.75*y*y*(1+y*t)**(-3.5)
    f=np.pi*k*k
    s=1j*f
    z=np.exp(s*x)
    val=(z*w(x)-1)/s-(z*dw(x)-dw(0))/s**2
    for j in range(min(n,120)):
        q=lambda trig:quad(ddw,0,x,weight=trig,wvar=f[j],epsabs=1e-12)[0]
        val[j]+=(q('cos')+1j*q('sin'))/s[j]**2
    return sum(c*val)+(0. if i==2 else quad(w,0,x)[0])
def check(n):
    errors=[]
    for i in [2,3,4]:
        for a in range(1,9):
            b={2:4,3:3,4:2}[i]
            j=({2:2,3:4,4:3}[b] if a%2 else b)
            for y,x in [(0.,0.34215926),(.35742,.576498),(.98,.99997)]:
                lhs=prim(i,y,1/(a+x),n)-prim(i,y,1/a,n)
                rhs=-(a+y)**(-1.5)*np.exp(1j*np.pi/4*(1-a*(i==4)))*np.conj(prim(j,1/(a+y),x,n))
                errors.append(abs(lhs-rhs))
    print('N',n,'tests',len(errors),'max absolute error',max(errors),'median',np.median(errors))
if __name__=='__main__':
    check(4096)
    check(65536)
