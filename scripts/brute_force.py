"""Brute-force check of the formulas in Hibbard (1961), independent of Lean.

Lower bounds: the machines S and T of the paper (non-uniform for n <= 7, uniform for
n <= 6). Upper bounds: every distinguished machine with 2 or 3 states, 1 or 2 inputs
and up to n output symbols. Takes about a minute.
"""
import itertools
def split(M,B,a):
    d={}
    for q in B: s,o=M[q][a]; d.setdefault(o,set()).add(s)
    return [frozenset(x) for x in d.values()]
def uniform(M,A):
    st=frozenset([frozenset(A)]); 
    norm=lambda F: frozenset(b for b in F if len(b)>1)
    cur={norm(st)}; seen=set(cur); w=0
    while cur:
        if frozenset() in cur: return w
        nx=set()
        for F in cur:
            for a in range(len(M[0])):
                G=norm([c for b in F for c in split(M,b,a)])
                if G not in seen: seen.add(G); nx.add(G)
        cur=nx; w+=1
    return None
def adaptive(M,A):
    m=len(M[0]); n=len(M)
    subs=[frozenset(c) for r in range(1,n+1) for c in itertools.combinations(range(n),r)]
    v={b:(0 if len(b)==1 else 10**9) for b in subs}
    ch=True
    while ch:
        ch=False
        for b in subs:
            if len(b)>1:
                x=1+min(max(v[c] for c in split(M,b,a)) for a in range(m))
                if x<v[b]: v[b]=x; ch=True
    return v[frozenset(A)]
def dist(M):
    n=len(M);m=len(M[0]); c=[0]*n
    while True:
        k=[(c[q],tuple((c[M[q][a][0]],M[q][a][1]) for a in range(m))) for q in range(n)]
        ids={x:i for i,x in enumerate(sorted(set(k)))}; c2=[ids[x] for x in k]
        if len(set(c2))==len(set(c)): return len(set(c2))==n
        c=c2
def S(n,moore):
    m=n-2 if moore else n-1; M=[]
    for i in range(1,n+1):
        r=[]
        for j in range(1,m+1):
            s=i
            if j==i-1 and 2<=i<=n-1: s=i+1
            elif j==i-2 and i>=3: s=i-1
            o=int(i==n) if moore else int(i==n and j==n-1)
            r.append((s-1,o))
        M.append(r)
    return M
f1=lambda n,k:(2*n-k)*(k-1)//2
f2=lambda n,k:f1(n,k)-(k-2)
for moore,f in((0,f1),(1,f2)):
    for n in range(2+moore,8):
        M=S(n,moore); assert dist(M)
        for k in range(2,n+1):
            a,u=adaptive(M,range(k)),(uniform(M,range(k)) if n<=6 else None)
            assert a==f(n,k) and u in(None,a),(moore,n,k,a,u)
print("lower-bound machines ok; Moore n=2 inputs:",len(S(2,1)[0]))
# exhaustive upper bounds
for n,m in((2,1),(2,2),(3,1),(3,2)):
    for moore,f in((0,f1),(1,f2)):
        best={}; cnt=0
        outs=itertools.product(range(n),repeat=n if moore else n*m)
        outs=[o for o in outs]
        for t in itertools.product(range(n),repeat=n*m):
            for o in outs:
                M=[[(t[q*m+a],o[q] if moore else o[q*m+a]) for a in range(m)] for q in range(n)]
                if not dist(M): continue
                cnt+=1
                for k in range(2,n+1):
                    for A in itertools.combinations(range(n),k):
                        u=uniform(M,A); a=adaptive(M,A)
                        assert a<=u<=f(n,k)
                        b=best.get(k,(0,0)); best[k]=(max(b[0],a),max(b[1],u))
        print("Moore" if moore else "general","n",n,"m",m,"machines",cnt,"max(e,u)",best,"bound",{k:f(n,k) for k in range(2,n+1)})
ex=[[(2,0),(1,0),(0,0)],[(3,0),(0,1),(1,0)],[(0,1),(2,0),(3,0)],[(1,1),(3,0),(2,1)]]
print("example p604 adaptive,uniform",adaptive(ex,range(4)),uniform(ex,range(4)))
