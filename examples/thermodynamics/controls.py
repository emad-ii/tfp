from fractions import Fraction as F
from itertools import product

def Gibbs(reference, grade, rate):
    w = [m*rate**e for m,e in zip(reference,grade)]
    return [x/sum(w) for x in w]

cases=0
for a,b in product(range(1,9),repeat=2):
    r=F(a,b)
    for e,f,g in product(range(5),repeat=3):
        first=(e,f); second=(0,g)
        x=Gibbs((1,3),first,r); y=Gibbs((2,1),second,r)
        z=Gibbs((2,1,6,3),tuple(i+j for i,j in product(first, second)),r)
        assert z==[i*j for i,j in product(x,y)]
        for delta in range(1,5):
            p=Gibbs((2,5,3),(0,0,delta),r)
            assert p[0]*5==p[1]*2 and p[2]>0
            assert p[2] <= 3*r**delta/7
        cases+=1

assert Gibbs((2,5,3),(0,0,1),F(0))==[F(2,7),F(5,7),F(0)]
assert (1+1)*(1+1)!=1+(1+1) # monotonicity alone does not compose
assert (F(1,2)*0+F(1,2)*2)==1 # mean conserved, individual jumps do not conserve
assert Gibbs((1,1,1),(0,1,2),F(1,2)) != Gibbs((1,1,1),(0,1,3),F(1,2))
print(f"PASS: {cases:,} exact product-grid controls, plus cold and independence checks.")
