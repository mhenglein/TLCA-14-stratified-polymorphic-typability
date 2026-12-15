# Comparing the two graph formulas with the formal inputs

15 December 2026 · [Mathematical definitions](../paper/copies.tex) · [Lean revision](https://github.com/mhenglein/TLCA-14-stratified-polymorphic-typability/commit/a44a5f23a6d1b7c707b2044ce3ebfdb9e05536c7)

The following check builds both graph translations and the two translations from Appendix A using **named variables**. Only the last traversal converts a name to its distance from the nearest binder. A free occurrence would fail that lookup. Lean instead builds the terms directly with numerical indices. The comparison uses the full syntax of each term, including the order of arguments, and does not compute typability. For the 18 short computations it also follows every possible single beta contraction, including steps under binders. Before substitution a fresh traversal checks that the argument is closed. A remaining redex at the advertised bound fails the test.

From `formal/` after building [these modules](../docs/reproduction.md#complexity-at-fixed-order), run the following with Python 3.11 or later and Lean 4.33.1. The six cases are the empty graph, an isolated vertex, a loop, repeated and reversed edges, the triangle and the complete graph on four vertices.

```sh
LEAN_NUM_THREADS=1 lake env python3 -B - <<'PY'
from itertools import combinations
from subprocess import run

def lam(x,t):
    return ("lam",x,t)

def ignore(n,t):
    for _ in range(n):
        t = lam("_",t)
    return t

def apps(t,*args):
    for u in args:
        t = (t,u)
    return t

def encode(t,scope=()):
    if isinstance(t,str):
        return "v"+str(scope.index(t))+"."
    if len(t)==3:
        return "l"+encode(t[2],(t[1],)+scope)
    return "a"+encode(t[0],scope)+encode(t[1],scope)

I = lam("i","i")
def check(t,u):
    return (lam("_",t),u)

def block(slots,supplier,entries):
    t = lam("h",apps("h",*reversed(entries)))
    for name in slots:
        t = lam(name,t)
    return lam("o",apps(t,*([supplier]*len(slots))))

def translations(n,m,edges):
    ids = [I]*(n-1)
    P = lam("p",ignore(n-1,"p"))
    def meet(t,u):
        return (lam("g",check(apps("g",t,*ids),("g",u))),P)

    f = ["f"+str(i) for i in range(3*m)]
    def chain(x,cs):
        if not cs:
            return meet(x,lam("_",x))
        y = "y"+str(len(cs))
        return (meet(cs[0],lam(y,check(x,chain(y,cs[1:])))),ignore(n-1,"o"))
    groups = [(lam("x",chain("x",f[i:i+3])),ignore(n,"o")) for i in range(0,3*m,3)]
    pairs = [(f[3*w+j],(f[3*v+j],"o")) for v,w in edges for j in range(3)]
    yield "threeTerm",block(f,I,groups+pairs)

    p = ["p"+str(i) for i in range(4*m)]
    def read(i):
        return apps(i,"o",*ids)
    def U(i,x,t):
        return (i,lam(x,check(I,t)))
    def V(i,x,t):
        return (read(i),lam(x,check(x,t)))
    def K(i,t):
        return (meet(read(i),lam("x",check(I,t))),I)
    def exclude(i,j):
        return U(i,"x",U(j,"z",meet(("x","o"),("z","o"))))
    entries = []
    for i in p:
        entries += [U(i,"x",("x","o")),K(i,("x",i)),K(i,("x",lam("_",i)))]
    for v in range(m):
        a,b,c,h = p[4*v:4*v+4]
        entries.append(V(h,"y",V(a,"w",meet("y","w"))))
        entries.append(V(b,"y",V(c,"w",K(h,check(("x","y"),("x","w"))))))
        entries.extend(exclude(i,j) for i,j in combinations([a,b,c],2))
    entries += [exclude(p[4*v+j],p[4*w+j]) for v,w in edges for j in range(3)]
    yield "graphTerm",block(p,P,entries)

def mark(t):
    if isinstance(t,str):
        return t
    if len(t)==3:
        return lam(t[1],mark(t[2]))
    return apps("a",mark(t[0]),mark(t[1]))

def wrappers(n,t):
    H = lam("a",lam("b",lam("c",("c",mark(t)))))
    D = ignore(2,I)
    def proj(i):
        return lam("x",ignore(i-1,"x"))
    short = (lam("p",apps("p",D,*([I]*n),("p",H))),proj(n))
    F = lam("r",apps("r",proj(3),proj(2),apps("r",proj(3),lam("x",I))))
    if n<=3:
        V = lam("p",lam("q",lam("c",apps("q",H,H,apps("p",I,I,I)))))
    else:
        V = lam("p",lam("q",apps("q",H,I)))
    return short,(F,V)

# Every contracted argument in the short example is closed.
def subst(t,x,v):
    if isinstance(t,str):
        return v if t==x else t
    if len(t)==3:
        return t if t[1]==x else lam(t[1],subst(t[2],x,v))
    return (subst(t[0],x,v),subst(t[1],x,v))

def steps(t):
    if isinstance(t,str):
        return
    if len(t)==3:
        for a in steps(t[2]):
            yield lam(t[1],a)
        return
    f,v = t
    if isinstance(f,tuple) and len(f)==3:
        encode(v)  # Check closure before capture-free substitution.
        yield subst(f[2],f[1],v)
    for a in steps(f):
        yield (a,v)
    for a in steps(v):
        yield (f,a)

def lengths(t,fuel):
    us = list(steps(t))
    if not us:
        assert encode(t)==encode(I)
        return {0}
    assert fuel>0
    return {1+j for u in us for j in lengths(u,fuel-1)}

def size(t):
    if isinstance(t,str):
        return 1
    if len(t)==3:
        return 1+size(t[2])
    return 1+size(t[0])+size(t[1])

src = """import FrontierResearch.CopiesChainChecks
import FrontierResearch.CopiesShort
open FrontierResearch FrontierResearch.Copies
def showRaw : Term → String
  | .var i => "v" ++ toString i ++ "."
  | .lam t => "l" ++ showRaw t
  | .app t u => "a" ++ showRaw t ++ showRaw u
"""
cases = [(0,[]),(1,[]),(1,[(0,0)]),(2,[(1,0),(0,1),(1,0)]),
         (3,list(combinations(range(3),2))),(4,list(combinations(range(4),2)))]
expected = []
for n in [2,3,5]:
    for m,es in cases:
        for fn,t in translations(n,m,es):
            expr = f"{fn} {n} (m := {m}) {es}"
            src += f"#eval IO.println (showRaw ({expr}))\n"
            expected.append(encode(t))
            if fn=="threeTerm":
                z,u = wrappers(n,t)
                assert len(list(steps(z)))==1
                assert lengths(z,n+4)=={n+3,n+4}
                assert size(t)==3+(61+20*n)*m+18*len(es)
                assert size(z)<=3*size(t)+21+4*(n-1) and size(u)<=6*size(t)+50
                src += f"#eval IO.println (showRaw (Hide.hide {n-1} ({expr})))\n"
                src += f"#eval IO.println (showRaw (.app Universal.receiver (Universal.code {n} ({expr}))))\n"
                expected.extend([encode(z),encode(u)])
out = run(["lean","-j1","--stdin"],input=src,text=True,stdout=-1,check=True).stdout
assert out.splitlines() == expected
print("PASS",len(expected),"terms")
PY
```

The observed output was `PASS 72 terms`. Each combination of order and graph supplies four terms. This checks marker sharing, the exact graph size and both promise size bounds. The 18 short computations each started at one redex and had exactly the two stated maximal lengths. Every path ended at the identity. The comparison includes the first construction at order two, where it fails as a reduction. This is a bounded check of notation. The [checked equivalences](../formal/README.md#complexity-at-fixed-order) cover the mathematical claims for all inputs in their stated ranges.
