"""Audit the estimated number of eligible graphs. All bounds below are strict."""
from math import isqrt
import json,sys,hashlib,platform
from pathlib import Path

def graphs_below(limit):
    # m is the largest permitted pq. S[v] eventually equals pi(v).
    m=(limit-1)//2
    if m<9: return 0
    r=isqrt(m)
    keys=list(range(1,r+1))+[m//j for j in range(m//(r+1),0,-1)]
    assert keys==sorted(set(keys))
    S={v:v-1 for v in keys}
    primes=[]
    for p in range(2,r+1):
        k=S[p-1]
        if S[p]==k: continue
        primes.append(p)
        for v in reversed(keys):
            if v<p*p: break
            S[v]-=S[v//p]-k
    return sum(S[m//p]-S[p-1] for p in primes if p>=3)

def segmented(limit):
    # Independent odd-only sieve. Count eligible q from successive prime ranks.
    m=(limit-1)//2
    ps=[p for p in range(3,isqrt(m)+1,2) if all(p%d for d in range(3,isqrt(p)+1,2))]
    start=3
    result=rank=0
    for i in range(len(ps)-1,-1,-1):
        bound=m//ps[i]
        while start<=bound:
            n=min(1<<20,(bound-start)//2+1)
            stop=start+2*n
            flag=bytearray([1])*n
            for p in ps:
                if p*p>=stop: break
                a=max(p*p,((start+p-1)//p)*p)
                if a%2==0: a+=p
                j=(a-start)//2
                if j<n: flag[j::p]=bytes((n-1-j)//p+1)
            rank+=flag.count(1)
            start=stop
        # i counts the odd primes below ps[i]. This includes squares once.
        result+=rank-i
    return result

def check_small():
    primes=[p for p in range(3,1400) if all(p%d for d in range(2,isqrt(p)+1))]
    sizes=sorted(2*p*q for p in primes for q in primes if p<=q and 2*p*q<=8200)
    for limit in [18,19,30,31,50,51,98,99,114,115,130,131,2049,8193]:
        assert graphs_below(limit)==segmented(limit)==sum(n<limit for n in sizes)
    assert graphs_below(8193)-graphs_below(2049)==608

if __name__=="__main__":
    check_small()
    data={str(x):graphs_below(x) for x in [115,10000,100000,10**6,10**8,10**9]}
    assert all(v==segmented(int(k)) for k,v in data.items())
    out=dict(crosscheck="odd segmented sieve",python=platform.python_version(),source_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
             strict_upper_counts=data,remaining=data["1000000000"]-data["115"],
             lower=data["100000000"]-data["115"],upper=data["1000000000"]-data["100000000"])
    record=Path(__file__).with_suffix(".json")
    if "--record" in sys.argv:
        record.write_text(json.dumps(out,indent=2)+"\n",encoding="utf8")
    assert json.loads(record.read_text(encoding="utf8"))==out
    print(out)
