from fractions import Fraction as F
from itertools import product
n=0
for p in ((1,1,1),(1,2,7),(3,2,1),(5,9,8)):
 for v in product(range(-8,9),repeat=3):
    w=[F(t)*F(2)**s for t,s in zip(p,v)]
    q=[wi/sum(w) for wi in w]
    c=lambda i,j:q[i]*p[j]/(q[j]*p[i])
    assert c(0,1)*c(1,2)==c(0,2)==F(2)**(v[0]-v[2])
    assert sum(q)==1
    n+=1
assert 2**(2**3)!=2**(1**3)*2**(1**3)
print(f'{n:,} exact three-label odds and normalization controls plus cubic rival.')
