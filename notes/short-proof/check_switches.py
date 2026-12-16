# Test for "A group that finite matrices cannot imitate", by an AI agent that refereed it. Evidence, not a proof.
# Run: python3 check_switches.py 1 3 1 5   (seed, number N of switches, extra size k, number of random lists)
# Proposition 7 with exact hidden switches (epsilon = 0).  Y = real functions on {0,1}^N x [k]; w_a = sign of bit a; x_a flips bit a.
# On the block x_a*(functions): C_H = (1/2N)(C_YYY + flip_a C_YYY flip_a).  m = sum_{a,h} a_h tr(M_h^2 C(C+a_h)^-1)
import random,math,sys
random.seed(int(sys.argv[1])); N=int(sys.argv[2]); k=int(sys.argv[3]); T=int(sys.argv[4])
D=2**N*k
def jac(A):
    n=len(A);A=[r[:] for r in A];V=[[float(i==j) for j in range(n)] for i in range(n)]
    for sw in range(40):
        if sum(A[i][j]**2 for i in range(n) for j in range(i))<1e-22: break
        for p in range(n):
            for q in range(p+1,n):
                b=A[p][q]
                if abs(b)<1e-15: continue
                th=(A[q][q]-A[p][p])/(2*b);t=(1 if th>=0 else -1)/(abs(th)+math.sqrt(th*th+1));c=1/math.sqrt(t*t+1);s=t*c
                for M in (A,V):
                    for r in M: u,v=r[p],r[q]; r[p]=c*u-s*v; r[q]=s*u+c*v
                rp,rq=A[p],A[q]; A[p]=[c*u-s*v for u,v in zip(rp,rq)]; A[q]=[s*u+c*v for u,v in zip(rp,rq)]
    return [A[i][i] for i in range(n)],V
lo=9
for _ in range(T):
    m=random.randint(1,6); dec=random.choice([1,.6,.3])
    F=[[dec**i*random.gauss(0,1)*(random.random()<.6) for _ in range(D)] for i in range(m)]
    F=[[f[w] for w in range(D)] for f in F]
    M=[sum(f[w]**2 for f in F) for w in range(D)]; s=random.uniform(.4,1)/max(M)
    F=[[math.sqrt(s)*t for t in f] for f in F]+[[math.sqrt(max(0,1-s*M[w])) for w in range(D)]]
    # kernel in orthonormal basis sqrt(D)*delta_w : coefficient f(w)/sqrt(D)
    C1=[[sum(f[u]*f[v] for f in F)/D for v in range(D)] for u in range(D)]
    w,V=jac(C1); P=[(w[j],[V[i][j]*math.sqrt(D*w[j]) for i in range(D)]) for j in range(D) if w[j]>1e-10]
    K3=[[(C1[u][v]*D)**3/D for v in range(D)] for u in range(D)]
    tot=0;first=0
    for a in range(N):
        fl=lambda u:u^(1<<a)
        for which in (0,1):
            G=[[(K3[u][v]+K3[fl(u)][fl(v)])/(2*N) if which==0 else K3[u][v]/N for v in range(D)] for u in range(D)]
            e,W=jac(G)
            for ah,f in P:
                t=sum(max(e[j],0)/(max(e[j],0)+ah)*sum((f[u]*W[u][j])**2 for u in range(D)) for j in range(D))*ah
                if which==0: tot+=t
                else: first+=t
    # normalisation: sum over d_i,h |d_i v_h|^2 = 1
    assert tot>=9/16-1/N-1e-9 and first>=5/8-2/N-1e-9 and tot<=1+1e-9,(tot,first)
    lo=min(lo,tot); 
print("switch N=%d k=%d: bound %.4f, least score seen %.4f"%(N,k,9/16-1/N,lo))
