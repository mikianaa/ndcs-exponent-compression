"""Self contained, upward-rounded certificate for the prime power extension."""
from itertools import product
from functools import lru_cache
from math import prod, comb, isqrt
from pathlib import Path
import json

B=17
N=2500

W=10**42
J=200000
L=45
EPS=W//10**9
def ceil(x,y):return -(-x//y)
def fmt(x):return '%d.%09d'%(ceil(x*10**9,W)//10**9,ceil(x*10**9,W)%10**9)
def primes(end=3000000):
    a=bytearray([1])*(end+1)
    for i in range(2,isqrt(end)+1):
        if a[i]:a[i*i::i]=bytes(1+(end-i*i)//i)
    ps=[0]+[i for i in range(2,end+1) if a[i]][:J]
    assert len(ps)==J+1 and ps[-1]==2750159
    return ps
PS=primes()
def static(k,P):
    if k<=4:return 2
    for a,b,t in ((5,8,8),(9,12,16),(13,20,32),(21,33,64),(34,56,128),
                  (57,96,256),(98,166,512),(173,292,1024),(310,500,2048)):
        if a<=k<=b:return min(t,P)
    return P
SCHEDULE={
'ns':[2,2,4,4,4,6,8,10,12,14,18,22],
'star':[2,2,4,8,10,10,12,12,16,16],
'5f':[2,2,4,4,10,8,12,12,13,13,16]+[32]*8+[33]*2+[72]*13,
'7f':[2,2,4,8,10,8,12,12,13,16,16,16]+[32]*7+[33]*2+[72]*13,
'ab':[2,4,6,6,8,8,12,14,14,15,20,20,21,30,38,38,38,38,39,44,44,44,62,62,63]+[86]*7,
'c':[2,2,6,4,8,10,12,12,13,20,20,20,32,32,32,32,33,33,44,44,44,64]+[72]*8,
'plain':[]
}
def stage(k,s):
    q=PS[k];e=int(q>=B);P=q-e
    T=SCHEDULE[s]
    t=min(P,T[k-3] if k-3<len(T) else static(k,P))
    d=2*P-t
    assert 0<=t<=P
    return q,P,t,d

def mass(q,P,d):
    # Bounds for the conditional success probability a and for the
    # expectations of 2^Y and 8^Y, as integer multiples of W.
    x=2*P;y=q*d
    if P==q:return x,y,W+ceil(W*x,y),W+ceil(7*W*x,y)
    z=(q-1)*(q*q-2)
    m1=W+ceil(W*x*(z+q*q),y*z)
    z=(q-1)*(q*q-8)
    m3=W+ceil(7*W*x*(z+4*q*q),y*z)
    return x,y,m1,m3
def step(u,q,P,d,mode):
    # mode 0,1: binary lower and upper. 2: full law upper.
    x=2*P;y=q*d
    if mode<2 or q==P:
        return [((y-x)*w+(x*u[j-1] if j else 0)+(y-1 if mode else 0))//y for j,w in enumerate(u)]
    # survival function Y >= i is a, a/(2*(q-1)), then ratio q^(-2).
    # m'[j] = m[j] + (a times a signed convolution).
    # subtract T[j] and add T[j-1]. Each convolution is bounded both ways.
    coeff=2*(q-1)
    hlo=hhi=0
    prev=0
    out=[]
    for j,w in enumerate(u):
        lo=coeff*w+hlo
        hi=coeff*w+hhi
        out.append(w+ceil(x*(prev-lo),y*coeff))
        prev=hi
        hlo=w+hlo//(q*q)
        hhi=w+ceil(hhi,q*q)
    return out

def full_lower(u,q,P,d):
    if q==P:return step(u,q,P,d,0)
    x=2*P;y=q*d;c=2*(q-1)
    out=[]
    tail=0
    for j,z in enumerate(u):
        last=u[j-1] if j else 0
        out.append(((y-x)*c*z+x*(c-1)*last+x*tail)//(c*y))
        tail=((q*q-1)*last+tail)//(q*q)
    return out

def initial():return [W]+[0]*(L-1)
@lru_cache(None)
def kernel():
    # Common backward upper cost, with initial input 2^j.
    R=24
    f=[0]*(R+1)
    for k in range(J,N,-1):
        q=PS[k]
        assert q>=B and q>1030
        P=q-1
        g=[0]*(R+1)
        g[R]=ceil((2<<R)*W,P)+ceil(f[R]*mass(q,P,P)[2],W)
        diff=ceil(f[R]*q*q,q*q-2)
        c=2*(q-1)
        for j in reversed(range(R)):
            v=c*(f[j+1]-f[j])+diff
            g[j]=ceil(max((2<<j)-P,0)*W,P)+f[j]+ceil(2*v,q*c)
            diff=f[j+1]-f[j]+ceil(diff,q*q)
        f=g
    return f

def tail_value(h,j,f):
    # Convex interpolation between dyadic initial counts.
    b=h.bit_length()-1
    a=j+b; r=len(f)-1
    def value(i):return f[i] if i<=r else f[r]<<(i-r)
    return value(a)+ceil((h-(1<<b))*(value(a+1)-value(a)),1<<b)
@lru_cache(None)
def tail(s):
    u=initial()
    m3=W
    f=kernel()
    for k in range(3,N+1):
        q,P,t,d=stage(k,s)
        u=step(u,q,P,d,2)
        m3=ceil(m3*mass(q,P,d)[3],W)
    for k in range(N+1,J+1):
        q=PS[k]
        m3=ceil(m3*mass(q,q-1,q-1)[3],W)
    cost={v:0 for v in [1,2,3,4,5,6,9]}
    for h in cost:
        cost[h]=ceil(sum(z*tail_value(h,j,f) for j,z in enumerate(u)),W)+ceil(h**3*m3,1000*J*J)
    assert 96*J*m3 < EPS*(4**L)
    return cost,m3

GRIDS={
'5t':('plain',(2,),(3,),(2,),{5},0),
'5f':('5f',(3,),(4,),(3,),{5},0),
'7f':('7f',(4,),(4,),(4,),{7},0),
'7n':('plain',(3,),(4,),(None,),{5,7},0),
'57':('plain',(3,5),(2,2,4),(3,5,15),{5,7},4),
'511':('plain',(3,9),(2,2,4),(None,)*3,{5,11},4),
'5g':('plain',(3,11),(2,2,4),(3,None,None),{5},4),
'7g':('plain',(5,9),(2,2,4),(None,)*3,{7},4),
'gg':('plain',(9,11),(2,2,4),(None,)*3,set(),4),
'35a0':('ab',(2,3),(1,2,2),(0,0,6),{5},0),
'35a1':('ab',(2,3),(1,2,2),(0,1,5),{5},0),
'35a2':('ab',(2,3),(1,2,2),(1,2,4),{5},0),
'35a3':('ab',(2,3),(1,2,2),(1,3,3),{5},0),
'35a4':('ab',(2,3),(1,2,2),(2,3,2),{5},0),
'35c0':('c',(2,3),(0,2,2),(None,0,4),{5},2),
'35c1':('c',(2,3),(0,2,2),(None,1,3),{5},2),
'35c2':('c',(2,2),(0,2,2),(None,2,2),{5},0),
'7m':('ns',(6,),(4,),(4,),{7},0)
}
def tables(rs,weights,caps):
    states=[]
    for bits in product((0,1),repeat=len(rs)):
        w=prod(1 if b else r-1 for b,r in zip(bits,rs))
        active=sum(b<<i for i,b in enumerate(bits))
        tags=[v if i&active==i else 0 for i,v in enumerate(weights,1)]
        h=1+sum(tags)
        restore=[v if c is not None else 0 for v,c in zip(tags,caps)]
        states.append((w,h,restore,sum(restore)))
    return states
def grid(s,rs,weights,caps,skip,core,tails):
    norm=prod(rs)
    rows=tables(rs,weights,caps)
    u=initial()
    base=core*W
    prices=[[] for c in caps]
    for k in range(3,N+1):
        q,P,t,d=stage(k,s)
        if q in skip:continue
        inc=[0]*len(caps)
        for w,h,tags,r in rows:
            a=b=0
            for j,z in enumerate(u):
                v=(2*h<<j)-t
                if v<=0 or not z:continue
                a+=z*max(0,v-2*r)
                b+=z*min(v,2*r)
            base+=ceil(w*a,d)
            if r:
                for i,x in enumerate(tags):inc[i]+=ceil(w*b*x,d*r)
        for i,v in enumerate(inc):
            if v:prices[i].append((v,k))
        u=step(u,q,P,d,2)
    extra=sum(sum(v for v,k in sorted(z,reverse=True)[:c]) for z,c in zip(prices,caps))
    after=sum(w*tails[h] for w,h,_,_ in rows)
    return ceil(base+extra+after,norm)+EPS

def single(s,r,m,skip,tails,cap=None):
    if cap is None:cap=r
    # If all r external slots are used, any non-centre stage
    # without a slot must also avoid every unmarked-only predecessor.
    u=initial(); marked=initial(); rest=initial()
    prices=[]; base=0; counted=0
    prev=0
    minx,miny=1,1
    for k in range(3,N+1):
        q,P,t,d=stage(k,s)
        if q in skip:continue
        prev+=1
        full=sum(z*((r-1)*max((2<<j)-t,0)+max((2*(1+m)<<j)-t,0)) for j,z in enumerate(u))
        base+=ceil(full,d)
        save=0
        for i,y in enumerate(marked):
            if y:save+=y*sum(z*min(max(0,(2*(1+m)<<(i+j))-t),2*m<<j) for j,z in enumerate(rest))
        prices.append(save//(d*W))
        if counted<cap:
            marked=step(marked,q,P,d,0)
            counted+=1
        else:rest=step(rest,q,P,d,0)
        if prev<=cap:
            if 2*P*miny<q*d*minx:minx,miny=2*P,q*d
        else:assert 2*P*miny<=q*d*minx
        u=step(u,q,P,d,2)
    fullcap=ceil(base-sum(sorted(prices,reverse=True)[cap:])+(r-1)*tails[1]+tails[m+1],r)+EPS
    return fullcap
RULES={'rank4':(0,0),'triple':(0,3),'pair':(0,2),'fork':(1,2),'triangle':(0,3),'star':(1,3)}
def permits(rule,c,b,size):
    if size<2:return False
    if rule=='rank4':return size>=4
    if rule=='triple':return size>=3 and b>=1
    if rule=='pair':return b==2 if size==2 else b>=1
    if rule=='fork':return c==1 and b==1 if size==2 else c==1 or b==2
    if rule=='triangle':return c+b>=2
    if rule=='star':return c==1 or b==3
@lru_cache(None)
def number(rule,ac,ab,xc,xb,j):
    u=0
    for c in range(ac+1):
        for b in range(ab+1):
            u+=comb(ab,b)*sum(comb(j,i) for i in range(j+1) if permits(rule,c+xc,b+xb,1+c+b+i))
    return (1<<(j+ac+ab))+3*u

@lru_cache(None)
def profiles(s,rule,c,b,x,y,pivot,cut):
    # A centre constrained to be at least PS[pivot] goes first at pivot.
    # Other roles occupy the earliest remaining slots.
    slots=[pivot] if c else []
    slots.extend([i for i in range(3,9) if not c or i!=pivot][:b])
    r=[{} for j in range(L)]
    vals=[stage(i,s) for i in slots]
    den=prod(q*d for q,P,t,d in vals)
    for bits in product((0,1),repeat=len(slots)):
        w=prod((2*P if bit else q*d-2*P) for bit,(q,P,t,d) in zip(bits,vals))
        ac=sum(bits[:c]);ab=sum(bits[c:])
        for j,row in enumerate(r):
            h=number(rule,ac,ab,x,y,j)-4*ac*cut
            assert h>=1
            row[h]=row.get(h,0)+w
    return tuple(sorted(slots)),den,[list(row.items()) for row in r]
@lru_cache(None)
def payoff(s,rule,c,b,x,y,pivot,cut,t):
    slots,den,r=profiles(s,rule,c,b,x,y,pivot,cut)
    return slots,den,[sum(w*(2*h-t) for h,w in row if 2*h>t) for row in r]

def no_singleton(s,rules):
    labels={}
    for rule in rules:
        for pivot in ([3,4,5] if rule=='star' else [3]):
            labels[rule,pivot]={(0,0,0):0}
    f=v=initial()
    laws={():initial()}
    extra=other=peak=0
    fifth=fifthU=fifthB=initial(); prices=[]
    star5gain=0
    prev=[]
    for k in range(3,N+1):
        q,P,t,d=stage(k,s)
        if k<=6:
            for a,b in prev:assert 2*P*b<=q*d*a
            prev.append((2*P,q*d))
        else:
            for a,b in prev:assert 2*P*b<=q*d*a
        inc=ceil(sum((w-z)*max(0,(8<<j)-6-t) for j,(w,z) in enumerate(zip(f,v))),d)
        alt=ceil(sum((w-z)*max(0,(8<<j)-6-6*j-t) for j,(w,z) in enumerate(zip(f,v))),d)
        extra+=inc; other+=alt; peak=max(peak,inc-alt)
        if k>3:
            prices.append(sum(w*min(2,max(0,(4<<j)-t)) for j,w in enumerate(fifth))//(4*d))
            # When 5 is inactive in a 5-star, all extra terms have size >=3.
            star5gain+=3*sum((a-b)*min(6*j,max(0,(8<<j)-6-t)) for j,(a,b) in enumerate(zip(fifthU,fifthB)))//(4*d)
            fifth=step(fifth,q,P,d,0)
            fifthU=full_lower(fifthU,q,P,d)
            fifthB=step(fifthB,q,P,d,1)
        cache={}
        for (rule,pivot),dp in labels.items():
            new={}
            C,A=RULES[rule]
            for (c,b,used),val in dp.items():
                for x,y in [(0,0),(1,0),(0,1)]:
                    if c+x>C or b+y>A:continue
                    if rule=='star':
                        if pivot<5 and (x!=int(k==pivot)):continue
                        if pivot==5 and x and k<5:continue
                    for cut in range(2 if (rule=='star' and c and pivot<5) else 1):
                        nxt=used+int(rule=='star' and c and pivot<5 and not cut)
                        if nxt>PS[pivot]-1:continue
                        idx=(rule,c,b,x,y,pivot,cut)
                        if idx not in cache:
                            slots,den,u=payoff(*((s,)+idx+(t,)))
                            if slots not in laws:
                                z=initial()
                                for a in range(3,k):
                                    if a not in slots:
                                        qq,PP,tt,dd=stage(a,s)
                                        z=step(z,qq,PP,dd,1)
                                laws[slots]=z
                            assert max(slots,default=2)<k
                            cache[idx]=ceil(sum(a*z for a,z in zip(u,laws[slots])),den*d)
                        key=(c+x,b+y,nxt)
                        new[key]=max(new.get(key,0),val+cache[idx])
            labels[rule,pivot]=new
        for slots,u in laws.items():laws[slots]=step(u,q,P,d,1)
        f=step(f,q,P,d,2)
        v=step(v,q,P,d,0)
    savings=sum(sorted(prices,reverse=True)[4:])
    out={}
    for (rule,pivot),dp in labels.items():
        cost=extra
        if rule in ('triple','rank4','pair'):
            cost=other-savings+(peak if rule=='pair' else 0)
        if rule=='star' and pivot==3:cost-=star5gain
        out[rule+str(pivot)]=max(dp.values())+cost+tail(s)[0][4]+EPS
    return out


def shift(u):
    # Multiply by 2^G with Prob(G>=j)=B^(-j).
    v=[]; carry=0
    for z in u:
        carry=ceil(carry+(B-1)*z,B)
        v.append(carry)
    return v

def multiple(s):
    # Cores with at least one prime >= B.
    vals={}
    for rs,c,skip,name in [
        ((3,B-3),1,{5},'5big'),((5,B-3),1,{7},'7big'),
        ((9,B-3),1,set(),'11big'),((B-3,B-3),2,set(),'bigbig')]:
        rows=tables(rs,(2,2,4),(None,)*3)
        den=prod(rs)
        tot=ceil(4*W*(B**c),(B-1)**c)
        a=initial();m3=tail(s)[1]
        for k in range(3,N+1):
            q,P,t,d=stage(k,s)
            if q in skip:continue
            u=[a,shift(a)];u.append(shift(u[1]))
            for j,(w,h,_,_) in enumerate(rows):
                exp=(j%2)+(j//2 if c==2 else 0)
                tot+=ceil(w*sum(v*max((2*h<<r)-t,0) for r,v in enumerate(u[exp])),d)
            a=step(a,q,P,d,2)
        f=kernel()
        a=initial()
        for k in range(3,N+1):
            q,P,t,d=stage(k,s)
            a=step(a,q,P,d,2)
        u=[a,shift(a)];u.append(shift(u[1]))
        for j,(w,h,_,_) in enumerate(rows):
            exp=(j%2)+(j//2 if c==2 else 0)
            tot+=w*ceil(sum(v*tail_value(h,r,f) for r,v in enumerate(u[exp])),W)
            tot+=w*ceil(h**3*m3*(B-1)**exp,1000*J*J*(B-8)**exp)
        vals[name]=ceil(tot,den)+EPS
    return vals

def large(s):
    a=b=initial()
    before=0
    reg=heavy=None
    for k in range(3,N+1):
        q,P,t,d=stage(k,s)
        def loss(u,h):
            return sum(w*max(0,(2*h<<j)-t) for j,w in enumerate(u))
        if k>=5:
            start=before+ceil(loss(a,4),d)
            if q<B:
                q0,p0,t0,d0=stage(5,s)
                assert P*q0*d0<=p0*q*d
                reg=max(reg or 0,start)
            if q>=B:
                assert 28*P<=q*d
                heavy=max(heavy or 0,start)
            if k>5:
                x=2*p0;y=q0*d0
                inc=ceil((y-x)*loss(b,1)+x*loss(b,5),y*d)
                # the centre may be at the current stage or already passed
                reg=max(prevreg+inc,start if q<B else 0)
            prevreg=reg
            if q>=B:
                if q>B:
                    inc=ceil(13*loss(a,1)+loss(shift(a),5),14*d)
                    heavy=max(prevheavy+inc,start)
                prevheavy=heavy
        before+=ceil(loss(a,1),d)
        a=step(a,q,P,d,2)
        if k!=5:b=step(b,q,P,d,2)
    ex=tail(s)[0][4]+EPS
    return reg+ex,max(before,heavy)+ex

def certify():
    assert __debug__ and B==17 and N==2500 and J==200000
    print("Computing the common continuation",flush=True)
    kernel()
    out={}
    for key,(s,rs,wt,cp,sk,ini) in GRIDS.items():
        tt=tail(s)[0]
        if key in ('5f','7f'):
            cap=rs[0]
            out[key+'_saturated']=single(s,cap,4,sk,tt)
            cp=(cap-1,)
        out[key]=grid(s,rs,wt,cp,sk,ini,tt)
        print(key,fmt(out[key]),flush=True)
    out.update(multiple('plain'))
    out['star_small'],out['star_large']=large('ns')
    out['7m_sat']=single('ns',6,4,{7},tail('ns')[0],5)
    ns=no_singleton('ns',RULES)
    out.update({'list_'+k:v for k,v in ns.items()})
    out['mixed7']=ceil(max(ns.values())+2*max(out['7m'],out['7m_sat']),3)+ceil(W,6)
    for key,val in out.items():
        print(key,fmt(val),flush=True)
    assert 1000*max(out.values())<999*W
    return dict(boundary=B,scale=W,N=N,J=J,truncation=L,epsilon=EPS,upper=out,
                maximum=max(out.values()),margin=W-max(out.values()),
                tails={s:tail(s)[0] for s in SCHEDULE if s!='star'},
                moments={s:tail(s)[1] for s in SCHEDULE if s!='star'})

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Do not use Python optimization')
    data=certify()
    Path('results/general17_certificate.json').write_text(json.dumps(data,indent=2)+'\n',encoding='utf8')
    print('PASS. Maximum upper bound',fmt(data['maximum']))
