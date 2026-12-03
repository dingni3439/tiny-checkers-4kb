import json,os,urllib.request as u
E=os.environ['MAKEFUN_ENV_URL']
def P(p,b):return json.load(u.urlopen(E+p,json.dumps(b).encode()))
R,F=zip(*[(i//4,i%4*2+i//4%2)for i in range(32)])
NB,JP=([[None]*4 for _ in range(32)]for _ in range(2))
for s in range(32):
 for d in range(4):
  dr=1-2*(d>1);df=d%2*2-1
  r=R[s]+dr;f=F[s]+df;a=r*4+f//2 if 0<=r<8 and 0<=f<8 else -1
  r+=dr;f+=df;l=r*4+f//2 if 0<=r<8 and 0<=f<8 else -1
  NB[s][d]=a
  if a>=0 and l>=0:JP[s][d]=(a,l)
K=[int(c)for c in'75465346532431244213423564356457']
W=[[100+3*R[i]+5*(i<4) for i in range(32)],[306-K[i] for i in range(32)],[-121+3*R[i]-5*(i>27) for i in range(32)],[-306+K[i] for i in range(32)]]
LIM=12000;N=[0];TT={};H={}
def V(b):
 s=0
 for t in range(4):
  m=b[t]
  while m:s+=W[t][(m&-m).bit_length()-1];m&=m-1
 return s
def J(b,side,sq,cap,king,oc):
 o=[];e=2-side*2
 for d in(0,1,2,3)if king else(0,1)if side==0 else(2,3):
  j=JP[sq][d]
  if not j:continue
  m,l=j
  if(b[e]|b[e+1])>>m&1 and not oc>>l&1:
   c=list(b)
   if c[e]>>m&1:c[e]-=1<<m
   else:c[e+1]-=1<<m
   nc=cap|1<<m
   if not king and(l>=28 if side==0 else l<4):o.append((l,nc))
   else:o+=J(c,side,l,nc,king,oc-(1<<m))
 if not o and cap:o.append((sq,cap))
 return o
def G(b,side,oc):
 om=b[side*2];ok=b[side*2+1];e=2-side*2;en=b[e]|b[e+1];cp=[];mv=[]
 for t,king in((om,0),(ok,1)):
  m=t
  while m:
   x=m&-m;m-=x;s=x.bit_length()-1
   for d in(0,1,2,3)if king else(0,1)if side==0 else(2,3):
    a=NB[s][d]
    if a>=0 and not oc>>a&1:mv.append((s,a,0,king))
    j=JP[s][d]
    if j:
     md,l=j
     if en>>md&1 and not oc>>l&1:
      c=list(b)
      if c[e]>>md&1:c[e]-=1<<md
      else:c[e+1]-=1<<md
      nc=1<<md
      if not king and(l>=28 if side==0 else l<4):cp.append((s,l,nc,king))
      else:
       for z,cc in J(c,side,l,nc,king,oc-(1<<md)):cp.append((s,z,cc,king))
 return cp or mv
def A(b,side,a,z,c,king,oc):
 n=list(b);n[side*2+king]-=1<<a
 t=side*2+king;d=-W[t][a];e=2-side*2;y=c
 while c:
  x=c&-c;c-=x;i=x.bit_length()-1
  if n[e]>>i&1:n[e]-=x;d-=W[e][i]
  else:n[e+1]-=x;d-=W[e+1][i]
 k=king or z>=28 if side==0 else king or z<4;t=side*2+k;n[t]|=1<<z
 return tuple(n),d+W[t][z],oc^(1<<a)^(1<<z)^y
def neg(b,side,dep,a,be,q,ev,oc):
 N[0]+=1
 if N[0]>=LIM:raise Exception
 k=b+(side,);e=TT.get(k)
 if e and e[0]>=dep and(e[2]==0 or(e[2]==1 and e[1]>=be)or(e[2]==2 and e[1]<=a)):return e[1]
 mv=G(b,side,oc)
 if not mv:return -9999-dep
 if dep<=0:
  cp=[m for m in mv if m[2]]
  if not cp or q<=0:return ev if side==0 else -ev
  mv=cp
 if e and e[3] in mv:mv.remove(e[3]);mv.insert(0,e[3])
 elif mv[0][2]:mv.sort(key=lambda m:-m[2].bit_count())
 else:mv.sort(key=lambda m:-H.get((side,m[0],m[1]),0))
 best=-99999;bm=None;al=a
 for i,m in enumerate(mv):
  nb,d,o=A(b,side,*m,oc)
  w=dep-1 if dep>0 else 0
  v=-neg(nb,1-side,w,-al-1,-al,q-(dep<=0),ev+d,o) if i else -neg(nb,1-side,w,-be,-al,q-(dep<=0),ev+d,o)
  if i and v>al:v=-neg(nb,1-side,w,-be,-al,q-(dep<=0),ev+d,o)
  if v>best:best=v;bm=m
  if best>al:al=best
  if al>=be:
   if not bm[2]:H[(side,bm[0],bm[1])]=H.get((side,bm[0],bm[1]),0)+dep*dep
   break
 f=2*(best<=a)or(best>=be)
 if len(TT)<1e5:TT[k]=(dep,best,f,bm)
 return best
def root(b,side,legal,ev):
 cd=[]
 for mv in legal:
  p=[(int(mv[i+1])-1)*4+(ord(mv[i])-97)//2 for i in range(0,len(mv),2)];a=p[0];z=p[-1]
  king=bool(b[side*2+1]>>a&1);c=0
  for i in range(len(p)-1):
   if abs(R[p[i+1]]-R[p[i]])==2:
    mr=(R[p[i]]+R[p[i+1]])//2;mf=(F[p[i]]+F[p[i+1]])//2;c|=1<<mr*4+mf//2
  nb,d,o=A(b,side,a,z,c,king,sum(b));cd.append((mv,nb,ev+d,o))
 if len(cd)==1:return cd[0][0]
 N[0]=0;sc=None
 for d in range(1,11):
  try:sc={mv:-neg(nb,1-side,d-1,-99999,99999,6,e2,o)for mv,nb,e2,o in cd}
  except:break
 sc=sc or{cd[0][0]:0}
 return max(cd,key=lambda c:(sc[c[0]],-cd.index(c)))[0]
g=P('/game',{})
while g['status']!='done':
 while g['status']=='your_move':
  p=g['position'].split();bd=[0]*4
  for i,ch in enumerate(p[0]):
   if ch>'.':bd['bBwW'.index(ch)]|=1<<i
  side=1-(p[1]=='b')
  mv=root(bd,side,g['legal_moves'],V(bd))
  g=P('/move',{'game':g['game'],'move':mv})
 g=P('/game',{})
