"""Diagnostic for the 13-adic extension, restricted to three core models.
These are upper estimates, not covering examples or proofs of optimality.
"""
import verify_general as g

if __name__=='__main__':
    g.B=13
    for code in ('7f','35a3','35c2'):
        s,rs,ww,caps,skip,core=g.GRIDS[code]
        if code=='7f':caps=(3,)
        print('B=13',code,g.fmt(g.grid(s,rs,ww,caps,skip,core,g.tail(s)[0])),flush=True)
