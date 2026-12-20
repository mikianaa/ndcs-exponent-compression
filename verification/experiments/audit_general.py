"""Cross-check of the arithmetic kernels. The case decomposition is shared."""
from functools import lru_cache
from pathlib import Path
from math import isqrt
import json
import verify_general as g

D=1<<168
U=43
Z=10**8
def up(a,b):return (a+b-1)//b

def odd_sieve():
    flags=bytearray([1])*1500000
    for n in range(1,870):
        if not flags[n]:continue
        p=2*n+1
        for k in range(p*p//2,len(flags),p):flags[k]=0
    ps=[0,2]+[2*i+1 for i in range(1,len(flags)) if flags[i]]
    return ps[:g.J+1]

def coefficients(q,P,d,full):
    a,b=2*P,q*d
    if q==P or not full:
        return [D*(b-a)//b,D*a//b],False
    # Retain all masses representable to one unit of precision.
    c=2*(q-1)
    low=[D*(b-a)//b,D*a*(c-1)//(b*c)]
    x=D*a*(q*q-1)//(b*c)
    while True:
        x//=q*q
        if x==0:break
        low.append(x)
    return low,True

def step(u,q,P,d,mode):
    upper=mode in (1,2)
    low,inf=coefficients(q,P,d,mode>=2)
    bias=sum(u) if upper and inf else 0
    z=[bias]*len(u)
    if upper and not inf:low=[a+1 for a in low]
    for i,x in enumerate(low):
        for j in range(i,len(z)):z[j]+=x*u[j-i]
    if upper:return [up(x,D) for x in z]
    return [x//D for x in z]

def mass(q,P,d):
    a,b=2*P,q*d
    def moment(h):
        if q==P:return D+up((h-1)*a*D,b)
        c=2*(q-1)
        # Direct geometric summation of E[h^Y].
        v=c*(q*q-h)
        num=(b-a)*v+a*h*(c-1)*(q*q-h)+a*h*h*(q*q-1)
        return up(D*num,b*v)
    return a,b,moment(2),moment(8)

@lru_cache(None)
def kernel():
    # Write the loss as the linear first moment minus a bounded correction.
    # Work backwards, bounding that correction from below independently.
    r=27
    lower=[0]*(r+1)
    slope=0
    for k in range(g.J,g.N,-1):
        q=g.PS[k];P=q-1
        slope=up(2*D,P)+up(slope*mass(q,P,P)[2],D)
        conv=step(lower[::-1],q,P,P,3)[::-1]
        lower=[v+D*min(2<<j,P)//P for j,v in enumerate(conv)]
    # Omit the correction completely from r upwards for a valid linear extension.
    lower[-1]=0
    return [(slope<<i)-v for i,v in enumerate(lower)]

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use -O')
    assert g.PS==odd_sieve()
    g.W=D
    g.L=U
    g.EPS=up(D,Z)
    g.mass=mass
    g.step=step
    g.full_lower=lambda u,q,P,d:step(u,q,P,d,3)
    g.kernel=kernel
    got=g.certify()
    base=json.loads(Path('results/general17_certificate.json').read_text(encoding='utf8'))
    assert got['upper'].keys()==base['upper'].keys()
    errors={k:abs(v*base['scale']-base['upper'][k]*D) for k,v in got['upper'].items()}
    assert max(errors.values())*10**6 < D*base['scale']
    got['max_abs_difference_in_units_of_1e_12']=up(max(errors.values())*10**12,D*base['scale'])
    Path('results/general17_audit.json').write_text(json.dumps(got,indent=2)+'\n',encoding='utf8')
    print('PASS. All',len(errors),'upper bounds agree within 1e-6.')
