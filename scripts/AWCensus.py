"""External census for the AW equivalence. No sampling, no Lean proof of the grand total."""
from math import isqrt
from bisect import bisect_left
import platform, json
from CrewAPCount import graphs_below, segmented

def check(ok):
    if not ok:
        raise ValueError('AW count mismatch')

def compute():
    limit=833334
    sieve=bytearray([1])*limit
    sieve[:2]=bytes(2)
    for d in range(2,isqrt(limit-1)+1):
        if sieve[d]:
            sieve[d*d::d]=bytes((limit-1-d*d)//d+1)
    primes=[i for i in range(3,limit) if sieve[i]]
    def below(N):
        return sum(max(0,bisect_left(primes,1+(N-1)//(2*p))-i)
                   for i,p in enumerate(primes) if p*p*2<N)
    for n in [183,500000,1000000,5000000]:
        check(below(n)==graphs_below(n)==segmented(n))
    rows={}
    for N in [500000,1000000]:
        count=dict(tiny_q=0,small_q=0,p3=0,others=0,removed=0,balanced=0)
        families=set()
        first=5000000
        for i,p in enumerate(primes[:bisect_left(primes,1582)]):
            for q in primes[i:bisect_left(primes,1+2499999//p)]:
                n=2*p*q
                if n<=182 or p==3 and q>=25000:
                    continue
                if q<1582:
                    count['tiny_q' if q<256 else 'small_q']+=1
                    count['balanced']+=int(n>=N)
                elif p==3:
                    count['p3']+=1
                elif n<N:
                    count['others']+=1
                    families.add(p)
                else:
                    count['removed']+=1
                    continue
                first=min(first,n)
        remaining=sum(count[k] for k in ['tiny_q','small_q','p3','others'])
        cutoff=bisect_left(primes,1582)
        check(count['tiny_q']+count['small_q']==cutoff*(cutoff+1)//2-17==30859)
        check(count['p3']==2513 and remaining+count['removed']==344237 and first==186)
        check(remaining==below(N)-17-(bisect_left(primes,(N+5)//6)-bisect_left(primes,25000))+count['balanced'])
        rows[N]=dict(**count,first=first,remaining=remaining,families=len(families),largest_p=max(families))
    return dict(python=platform.python_version(),cutoffs=rows)
if __name__=='__main__':
    print(json.dumps(compute(),indent=2))
