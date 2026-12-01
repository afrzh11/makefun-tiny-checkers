# Tiny Checkers: a deterministic alpha-beta checkers engine in 4 KB of Python.
# Original implementation, written for make.fun's tiny-checkers-01-run-20261201.
# Search structure follows the house engine published in the kit (MIT):
# bitboards, compulsory captures with multi-jumps, quiescence through captures,
# transposition table, killers and history ordering, iterative deepening under a
# fixed node budget per move (never a clock), so a replay plays the same moves.
import json,os,sys,urllib.request,urllib.error
MATE=100000
BUDGET=12000
MAXD=64
F="abcdefgh"
R=lambda s:s>>2
Q=lambda s:(s&3)*2+(s>>2&1)
STEP=[-1]*128
JUMP=[-1]*128
DR=[1,1,-1,-1]
DF=[-1,1,-1,1]
for s in range(32):
 for d in range(4):
  r=R(s)+DR[d]
  f=Q(s)+DF[d]
  if 0<=r<8 and 0<=f<8:
   STEP[s*4+d]=r*4+f//2
  r+=DR[d]
  f+=DF[d]
  if 0<=r<8 and 0<=f<8:
   JUMP[s*4+d]=r*4+f//2
NM=[""]*32
for s in range(32):
 NM[s]=F[Q(s)]+str(R(s)+1)
ADV=[0,0,2,4,7,11,16,0]
MAN=[0]*32
KING=[0]*32
for s in range(32):
 r=R(s)
 f=Q(s)
 m=ADV[r]
 if 2<=r<=5 and 2<=f<=5:
  m+=3
 if f==0 or f==7:
  m-=1
 if r==0:
  m+=8 if f in(2,6) else 4 if f==4 else 0
 MAN[s]=m
 KING[s]=3*(min(f,7-f)+min(r,7-r))-6
CROWN=[15<<28,15]
class A(Exception):
 pass
N=[0]
LIM=[0]
TT={}
KIL=[]
HIS=[0]*2048
def gen(b,w,k,side):
 us=b if side==0 else w
 them=w if side==0 else b
 occ=b|w
 out=[]
 seen=set()
 def add(path,caps,crown):
  key=(path[0],path[-1],caps)
  if key in seen:
   return
  seen.add(key)
  cv=0
  c=caps
  while c:
   l=c&-c
   s=l.bit_length()-1
   c^=l
   cv+=130 if (k>>s)&1 else 100
  out.append((path,caps,crown,cv))
 def jumps(sq,path,caps,oc,th,king,dirs):
  anyj=False
  for d in dirs:
   land=JUMP[sq*4+d]
   if land<0:
    continue
   mid=STEP[sq*4+d]
   if mid<0 or (oc>>land)&1:
    continue
   if not (th>>mid)&1:
    continue
   anyj=True
   nc=caps|(1<<mid)
   if not king and (CROWN[side]>>land)&1:
    add(path+(land,),nc,True)
   else:
    jumps(land,path+(land,),nc,oc&~(1<<mid),th&~(1<<mid),king,dirs)
  if not anyj and caps:
   add(path,caps,False)
 m=us
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  king=(k>>s)&1
  dirs=(0,1,2,3) if king else ((0,1) if side==0 else (2,3))
  jumps(s,(s,),0,occ&~(1<<s),them,king,dirs)
 if out:
  return out
 m=us
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  king=(k>>s)&1
  dirs=(0,1,2,3) if king else ((0,1) if side==0 else (2,3))
  for d in dirs:
   t=STEP[s*4+d]
   if t>=0 and not (occ>>t)&1:
    add((s,t),0,not king and bool((CROWN[side]>>t)&1))
 return out
def hascap(b,w,k,side):
 us=b if side==0 else w
 them=w if side==0 else b
 occ=b|w
 m=us
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  king=(k>>s)&1
  dirs=(0,1,2,3) if king else ((0,1) if side==0 else (2,3))
  for d in dirs:
   land=JUMP[s*4+d]
   if land<0:
    continue
   mid=STEP[s*4+d]
   if mid<0 or (occ>>land)&1:
    continue
   if (them>>mid)&1:
    return True
 return False
def hasmove(b,w,k,side):
 us=b if side==0 else w
 occ=b|w
 m=us
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  king=(k>>s)&1
  dirs=(0,1,2,3) if king else ((0,1) if side==0 else (2,3))
  for d in dirs:
   t=STEP[s*4+d]
   if t>=0 and not (occ>>t)&1:
    return True
 return False
def ev(b,w,k,side):
 mat=0
 pos=0
 m=b
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  if (k>>s)&1:
   mat+=130
   pos+=KING[s]
  else:
   mat+=100
   pos+=MAN[s]
 m=w
 while m:
  l=m&-m
  s=l.bit_length()-1
  m^=l
  if (k>>s)&1:
   mat-=130
   pos-=KING[31-s]
  else:
   mat-=100
   pos-=MAN[31-s]
 pc=b.bit_count()+w.bit_count()
 s=mat+pos+int(mat*(24-pc)/96)
 return s if side==0 else -s
def apply(b,w,k,side,path,caps,crown):
 f=path[0]
 t=path[-1]
 if side==0:
  nb=(b&~(1<<f))|(1<<t)
  nw=w&~caps
 else:
  nw=(w&~(1<<f))|(1<<t)
  nb=b&~caps
 nk=k&~caps&~(1<<f)
 if crown or (k>>f)&1:
  nk|=(1<<t)
 return nb,nw,nk
def search(b,w,k,side,quiet,rply,ply,depth,alpha,beta):
 N[0]+=1
 if LIM[0] and N[0]>=LIM[0]:
  raise A
 if quiet>=40:
  return 0
 if depth<=0:
  if not hascap(b,w,k,side):
   if not hasmove(b,w,k,side):
    return -MATE+ply
   if rply+ply>=400:
    return 0
   return ev(b,w,k,side)
 moves=gen(b,w,k,side)
 if not moves:
  return -MATE+ply
 if rply+ply>=400:
  return 0
 if ply>=128:
  return ev(b,w,k,side)
 if depth<0:
  depth=0
 left=400-(rply+ply)
 key=(b,w,k,side,quiet,left if left<=128 else 0)
 e=TT.get(key)
 ttm=-1
 ttc=0
 if e:
  ttm=e[3]
  ttc=e[4]
  if e[0]>=depth:
   s=e[1]
   if s>MATE-128:
    s-=ply
   elif s<-MATE+128:
    s+=ply
   if e[2]==0 or (e[2]==1 and s>=beta) or (e[2]==2 and s<=alpha):
    return s
 def okey(mv):
  path,caps,crown,cv=mv
  fid=path[0]|(path[-1]<<5)
  tt=0 if fid==ttm and caps==ttc else 1
  kl=2 if fid==KIL[ply][0] else 1 if fid==KIL[ply][1] else 0
  return (tt,-cv,-(1 if crown else 0),-kl,-HIS[side*1024+fid])
 moves.sort(key=okey)
 a0=alpha
 best=-MATE-1
 bm=moves[0]
 bc=0
 for mv in moves:
  path,caps,crown,cv=mv
  nb,nw,nk=apply(b,w,k,side,path,caps,crown)
  s=-search(nb,nw,nk,1-side,0 if caps else quiet+1,rply,ply+1,depth-1,-beta,-alpha)
  if s>best:
   best=s
   bm=mv
   bc=caps
  if s>alpha:
   alpha=s
  if alpha>=beta:
   if not caps and not crown:
    fid=path[0]|(path[-1]<<5)
    if KIL[ply][0]!=fid:
     KIL[ply][1]=KIL[ply][0]
     KIL[ply][0]=fid
    HIS[side*1024+fid]+=depth*depth+1
   break
 st=best
 if st>MATE-128:
  st+=ply
 elif st<-MATE+128:
  st-=ply
 TT[key]=(depth,st,2 if best<=a0 else 1 if best>=beta else 0,bm[0][0]|(bm[0][-1]<<5),bc)
 return best
def rootmove(b,w,k,side,quiet,rply):
 global TT,KIL,HIS
 TT={}
 KIL=[[-1,-1] for _ in range(128)]
 HIS=[0]*2048
 moves=gen(b,w,k,side)
 if len(moves)==1:
  return [(0,moves[0])]
 N[0]=0
 order=moves[:]
 scored=[(0,mv) for mv in order]
 for d in range(1,MAXD+1):
  LIM[0]=0 if d==1 else BUDGET
  try:
   alpha=-MATE-1
   sc=[]
   for mv in order:
    path,caps,crown,cv=mv
    nb,nw,nk=apply(b,w,k,side,path,caps,crown)
    s=-search(nb,nw,nk,1-side,0 if caps else quiet+1,rply,1,d-1,-MATE-1,-alpha)
    sc.append((s,mv))
    if s>alpha:
     alpha=s
   sc.sort(key=lambda x:-x[0])
   order=[mv for _,mv in sc]
   scored=sc
   if sc[0][0]>=MATE-128:
    break
  except A:
   break
 return scored
ENV=os.environ.get("MAKEFUN_ENV_URL") or sys.exit("MAKEFUN_ENV_URL is not set")
def post(p,body):
 req=urllib.request.Request(ENV+p,data=json.dumps(body).encode(),headers={"content-type":"application/json"})
 try:
  with urllib.request.urlopen(req) as r:
   return json.load(r)
 except urllib.error.HTTPError as e:
  sys.exit(p+": HTTP "+str(e.code))
def choose(g):
 pos=g["position"]
 parts=pos.split()
 b=w=k=0
 for i,ch in enumerate(parts[0]):
  if ch=='b':
   b|=1<<i
  elif ch=='B':
   b|=1<<i
   k|=1<<i
  elif ch=='w':
   w|=1<<i
  elif ch=='W':
   w|=1<<i
   k|=1<<i
 side=0 if parts[1]=='b' else 1
 quiet=int(parts[2])
 rply=g["plies"]
 legal=g["legal_moves"]
 sc=rootmove(b,w,k,side,quiet,rply)
 lset=set(legal)
 for s,mv in sc:
  st="".join(NM[x] for x in mv[0])
  if st in lset:
   return st
 return legal[0]
while True:
 g=post("/game",{})
 if g["status"]=="done":
  break
 while g["status"]=="your_move":
  g=post("/move",{"game":g["game"],"move":choose(g)})
 print("game",g["game"],g.get("outcome"),g.get("reason"),file=sys.stderr)
print("done",g.get("wins"),"won",g.get("draws"),"drawn",g.get("losses"),"lost",file=sys.stderr)
