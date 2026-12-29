"""Re-read the actual LaTeX tables, checking their exact values and compatibility with Lean."""
from fractions import Fraction as Q
from pathlib import Path
import re
here=Path(__file__).resolve().parent
root=here.parent/'lean'
text=(here.parent/'manuscript'/'GCDAtlas.tex').read_text(encoding='utf8')
def require(ok,why):
    if not ok:
        raise ValueError(why)

tables=[]
for block in text.split(r'\begin{tabular}')[-3:]:
    rows=block.split(r'\midrule')[1].split(r'\bottomrule')[0].strip().splitlines()
    tables.append([list(map(Q,row.split(r'\\')[0].split('&'))) for row in rows])
require([len(t) for t in tables]==[15,11,13],"table lengths")

previous=Q(1,128)
for no,(row,l,h,j,k,u,F,z1,z0) in enumerate(tables[0],1):
    require(row==no and previous==l<h and j>0 and k>=0 and 0<u<=1000,"lower interval")
    previous=h
    require(j==int(j) and k==int(k) and 2*h*j<=1 and 2*u**int(j)<=1000**int(j),"harmonic powers")
    require(17+Q(7,10)*j*k<=F*(1+j*(u/1000-Q(1,2**int(k)))),"fee")
    b=Q(13,5) if no==1 else 3 if no==2 else Q(19,4) if no<=11 else Q(33,10)
    r,s=(1-2*h).as_integer_ratio()
    for z,N,c in [(z1,500000,Q(31,5)),(z0,150000,b)]:
        require(0<z and z**s<=N**r,'lower root')
        require((2*c*F/z+Q(1,49000))*(1-l)**4<=(2-4*h)*l*l,'lower gap')
require(previous==Q(1,4),"lower endpoint")
print("30 lower comparisons on 15 closed intervals passed.")

for name,fn,tab,first in [('awl','AWLMiddle',tables[1],Q(1,4)),('avm','AVMiddle',tables[2],Q(1,5))]:
    code=(root/(fn+'.lean')).read_text(encoding='utf8').split('apply '+name+'Band ')[1:]
    require(len(code)==len(tab),'certificate count')
    margins=[]
    for idx,(block,row) in enumerate(zip(code,tab),1):
        a={k:Q(v) for k,v in re.findall(r'\((\w+):=([\d/]+)\)',block.split('all_goals')[0])}
        keys=['t','s','k','w','b']+(['F','G'] if name=='awl' else [])
        require([a[k] for k in keys]==row,'Lean table drift')
        T,U,k,w,b=row[:5]
        require(first==T<U and k%2==1,'middle interval')
        first=U
        require((4*U/(1+U)**2)**2<=Q(999,1000)*w*w,'retention')
        h=Q(713,1000)*(1/(T*a['y'])-1/(U*a['c']))
        # Recompute every row-retention condition, including the auxiliary
        # powers and the finite tail, using only exact rationals.
        m,r=T.as_integer_ratio()
        i,j=U.as_integer_ratio()
        require(all(a[key]>0 for key in a),'positive certificates')
        require(k>=7 and all(0<=l<=1 for l in row[3:]),'retention range')
        require(a['y']**r<=k**m and a['c']**j>=5000000**i,'tail powers')
        require(a['l']**j<=2**(j-i) and a['u']**r>=2**(r-m),'base 2 powers')
        if name=='awl':
            require(a['B']<=(1+a['l'])/2 and (1-a['R'])*a['u']<=1,'binary rate')
            require(min(row[5:])>=w,'block credit')
            N,indices,roots=500000,[k,1,3,7],'xzfg'
        else:
            require(a['g']**j<=3**(j-i) and a['h']**r>=3**(r-m),'base 3 powers')
            require(a['B']<=(1+a['l'])*(2+a['g'])/6,'six-label base')
            require(a['R']>=(2-1/a['u'])*(2-1/a['h']),'six-label rate')
            require(a['f']**r<=25000**m and (a['H']-1)*a['f']>=1,'prime factor')
            N,indices,roots=150000,[k,1],'xz'
        for fraction,di,rootkey in zip(row[3:],indices,roots):
            z=a[rootkey]
            require(z**r<=(Q(N)/di)**m,'retention power')
            if name=='awl':
                lhs=(1+3*fraction)*(1+a['R'])+U
                rhs=(1-fraction)*a['B']*z
            else:
                lhs=a['R']+U
                rhs=(1-fraction*a['H'])*a['B']*z
            require(lhs<=rhs,f'{fn} retention row {idx} d={di}')
            margins.append((rhs/lhs,idx,int(di)))
        extra=0
        if name=='awl' and U<=Q(3,10):
            F,G=row[5:]
            extra=Q(28,100)*(F*F-w*w)+Q(14,100)*(G*G-w*w)
        require((1+h)*w*w<b*b+extra,'middle gap')
    require(first==Q(1,2),'middle endpoint')
    require(len(margins)==(44 if name=='awl' else 26),'retention count')
    ratio,idx,di=min(margins)
    print(fn,len(margins),'retention tests passed. Smallest rational ratio',ratio,'row',idx,'d',di)
    print(fn,len(code),'closed intervals match the Lean certificates. Strict gaps passed.')
