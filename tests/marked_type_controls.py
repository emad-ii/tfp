from fractions import Fraction as F
from itertools import product
from math import factorial,prod
nchecks=0
def counts(n,k):
 if k==1:
    yield (n,)
 else:
    for v in range(n+1):
      for vec in counts(n-v,k-1): yield (v,*vec)
for k in (2,3):
 for n in range(1,11):
  for a in counts(n,k):
   q=tuple(F(i,n) for i in a)
   mult=factorial(n)//prod(factorial(i) for i in a)
   word_q=prod(v**i for v,i in zip(q,a))
   for pc in counts(10,k):
    if not min(pc):continue
    p=tuple(F(i,10) for i in pc)
    word_p=prod(v**i for v,i in zip(p,a))
    assert (mult*word_q)/(mult*word_p)==word_q/word_p
    if n<=4:
      words=[w for w in product(range(k),repeat=n) if all(w.count(i)==a[i] for i in range(k))]
      assert sum(prod(p[i] for i in w) for w in words)==mult*word_p
    nchecks+=1
assert F(4)*F(1,2)**4==F(1,4)
assert F(4)*F(3,4)**3*F(1,4)==F(27,64)
assert F(27,64)/F(1,4)==F(27,16)
print(f'{nchecks:,} exact rational type comparisons, incl. null revised cells and enumerated short words.')
# The same marked two-toss count identifies the cost even when the before-law
# is not unique. Conditioning on the count does not establish independence.
p1,p2=(F(1,4),F(3,4)),(F(3,4),F(1,4))
q=(F(1,2),F(1,2))
assert p1 != p2
assert 2*p1[0]*p1[1] == 2*p2[0]*p2[1] == F(3,8)
assert (2*q[0]*q[1])/(2*p1[0]*p1[1]) == F(4,3)
iid={(a,b):F(1,4) for a,b in product((0,1),repeat=2)}
copied={(0,0):F(1,2),(1,1):F(1,2)}
assert sum(v for w,v in iid.items() if sum(w)==1)==F(1,2)
assert sum(v for w,v in copied.items() if sum(w)==1)==0
prior=(F(1),F(0))
assert 2*prior[0]*prior[1] == 0    # explicitly off the supported case
