# Theorem 3: the two inequalities for maximum and minimum over a pair, for all orders with ties of four numbers.
from itertools import product
sg=lambda a,b:(b>a)-(b<a)
tight=[0,0]; n=0
for a,b,c,d in product(range(4),repeat=4):          # h(x), h(zx) -> h(px), h(zpx)
    t=[sg(a,c),sg(b,d)]; T=[sg(max(a,b),max(c,d)),sg(min(a,b),min(c,d))]
    R,F,R1,F1=t.count(1),t.count(-1),T.count(1),T.count(-1); n+=1
    assert R1<=2*R and F<=F1+R
    tight[0]+=R1==2*R>0; tight[1]+=F==F1+R and R>0
print('cases',n,'both inequalities hold; equality with a rise occurs',tight)
# Z/3 with one move: least ratio 1/2 on a 3-cycle
best=min((sum(h[(i+1)%3]>h[i] for i in range(3))/sum(h[(i+1)%3]<h[i] for i in range(3)) for h in product(range(3),repeat=3) if len(set(h))>1)); print('Z/3 with one move:',best)
# the two crossings of the linear program, by hand: values 0..11 with one rise and with none, and opposite balance
def steps(P):
    R=F=0
    for j in range(3):
        a,b=P[(j+1)%3],P[(j-1)%3]; i,_,i2,_=P[j]
        for x,y in ((i,a[1]),(i,b[3]),(i2,a[3]),(i2,b[1])): R+=y>x; F+=y<x
    return R,F
e=(0,5,6,11); D=(1,8,7,2); Fs=(9,4,3,10); print('splitting',steps((D,(e[1],e[0],e[3],e[2]),Fs)))
b=(1,5,8,9); a=(2,4,5.5,10); c=(0,6,7,11); print('absorbing',steps(((a[0],a[1],a[3],a[2]),(b[2],b[0],b[1],b[3]),(c[3],c[2],c[1],c[0]))))
