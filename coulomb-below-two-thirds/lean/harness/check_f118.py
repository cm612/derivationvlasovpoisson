# F118 ledger: partner counts N^{M-x} (reg:choices / direct options), per row, per level e_j in [d,e], per speed x.
# Exponents are positive numbers (N^{-exponent}). Scans a grid including endpoints; reports min margin per alternative.
from fractions import Fraction as F
import sys
def e6(j): return F(j,10**6)
t=e6(160558); d=e6(163409); e=e6(210398); f=e6(128662); r=e6(86398); vs=e6(91806)
vd=e6(64764); ve=e6(33438); ast=e6(183351); Cb0=e6(394450); S=e6(261000); pi=e6(100315)
Hlog=e6(173979); w=e6(80276)
n=1-3*t; rho=n-2*d-4*vs
dmid=(d+f)/2; dd=d+e6(19882); md=S-dd; vdag=e6(74185)
dhat=max(d,Hlog); mhat=S-dhat
ok=True
def aff(x0,x1,u): return x0+(x1-x0)*u
N=int(sys.argv[1]) if len(sys.argv)>1 else 24
worst={}
def rec(key,gap,info):
    global ok
    cur=worst.get(key)
    if cur is None or gap<cur[0]: worst[key]=(gap,info)
    if gap<=0: ok=False
for row in (1,2,3,4):
    for iu in range(N+1):
        u=F(iu,N)
        if row==1:
            ej=aff(d,e,u); M=S-ej; a=aff(d,ast,u); kap=0; db=aff(d,dd,u)
            vj=aff(vd,ve,u); xmax=min(aff(vd+e6(8000), S-e-e6(100),u), M, vdag)
            xmax=aff(vd+e6(8000), S-e-e6(100),u)
        elif row==2: M=md; a=dd; kap=0; db=d; xmax=vdag
        elif row==3: M=mhat; a=d; kap=0; db=d; xmax=r
        else: M=mhat; a=f; kap=rho; db=d; xmax=r
        if row>1 and iu>0: break
        for ix in range(N+1):
            x=xmax*F(ix,N)
            tag=f"row{row}"
            rec(tag+" M>x", M-x, (float(u),float(x)))
            rec(tag+" n-2min(a,dmid)+rho-3x<M", M-(n-2*min(a,dmid)+rho-3*x), (float(u),float(x)))
            J=max(db-a,0); A=n-2*db
            opt1=M-(n-2*min(a,db)-3*x)
            opt2=min(M-(n-2*db-3*x), (M-x)-J)
            opt3=min(J-(M-x), 3*M-(A+2*J))  # applicable if J>=M-x
            best=max(opt1,opt2)
            cands=[best]
            # further direct option: restart on N^{J'} intervals, J'=M-x-delta1, delta1 in (max(0,M-x-J), min(M-x,(3M-(A+2J)+x)/2))
            dlo=max(0,M-x-J); dhi=min(M-x,(3*M-(A+2*J)+x)/2)
            cands.append(dhi-dlo)
            Cb=Cb0-t-db
            lox=max(0,a-db,(n-2*db-M-3*x)/2); hix=min(M-x-J,a-x,Cb)
            loz=max(J,n-2*db-M-3*x); hiz=min(a-x,db-x)
            fin=-(n-4*a+pi-2*M+(2 if M-x<=pi else 3)*loz+kap)
            cands.append(min(hix-lox,hiz-loz,fin))
            rec(tag+" best alternative (max of direct, direct3, reg)",max(cands),(float(u),float(x),[float(c) for c in cands]))
for k_,(g,info) in sorted(worst.items()):
    print(f"  {'ok  ' if g>0 else 'FAIL'} {k_:42s} min gap={float(g):.6f} at {info}")
print("ALL OK" if ok else "SOME FAILED")
sys.exit(0 if ok else 1)
