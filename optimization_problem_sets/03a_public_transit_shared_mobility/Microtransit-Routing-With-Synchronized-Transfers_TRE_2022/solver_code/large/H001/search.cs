using System;
using System.IO;
using System.Diagnostics;
using System.Collections.Generic;
using System.Linq;
using System.Globalization;
partial class Transfer {
    const int N=39,M=84,K=16,INF=1000000;
    static int[] C,T,P,D,Q,O,E,U;
    static int[] data;static int offs;
    static int[] Take(int n){int[] v=new int[n];Array.Copy(data,offs,v,0,n);offs+=n;return v;}
    static Random rnd;
    struct Leg {
        public int r,p,d;
        public bool first;
        public Leg(int r,int p,int d,bool first){this.r=r;this.p=p;this.d=d;this.first=first;}
    }
    struct Move {
        public int value,k,rankP,rankD;
        public Leg leg;
        public Move(int value,int k,int rp,int rd,Leg l){this.value=value;this.k=k;rankP=rp;rankD=rd;leg=l;}
    }
    class Route {
        public int k,n,val;
        public int[] path,tm,fare,load,pending,pos,board;
        public Leg[] legs;
        public ulong[] mask;
        public Route(int k,int[] path,Leg[] legs){
            this.k=k;this.path=path;this.legs=legs;
            n=path.Length;
            pos=new int[N];tm=new int[n];fare=new int[n];load=new int[n];pending=new int[n];board=new int[n];
            mask=new ulong[legs.Length];
            int wait=0;
            for(int a=1;a<n;a++){
                int j=path[a],edge=path[a-1]*N+j;
                pos[j]=a;tm[a]=tm[a-1]+T[edge];fare[a]=fare[a-1]+C[edge];
            }
            val=2*fare[n-1];
            for(int a=0;a<legs.Length;a++){
                Leg l=legs[a];int w=Q[l.r],i=pos[l.p],j=pos[l.d];
                if(i<=0||j<=i)throw new Exception("precedence");
                val+=w*(fare[j]-fare[i]);
                if(l.first){board[i]+=w;wait+=w;val+=3*w*tm[i];}
                for(int g=i+1;g<=j;g++) {load[g]+=w;if(load[g]>U[k])throw new Exception("Capacity");}
                if(!l.first||l.d!=D[l.r]) {
                    ulong m=0;
                    for(int g=l.first?i:i+1;g<=j;g++)m|=1UL<<path[g];
                    mask[a]=m;
                }
            }
            for(int g=1;g<n;g++){pending[g]=3*wait;wait-=board[g];}
        }
        public Route Minus(int r){
            int rm=-1;
            ulong used=0;
            for(int g=0;g<legs.Length;g++){
                Leg l=legs[g];if(r==l.r)rm=g;else used|=1UL<<l.p|1UL<<l.d;
            }
            if(rm<0)return this;
            Leg[] list=new Leg[legs.Length-1];
            Array.Copy(legs,list,rm);
            Array.Copy(legs,rm+1,list,rm,list.Length-rm);
            int count=2;
            for(int g=1;g<n-1;g++)if((used>>path[g]&1)!=0)count++;
            int[] p=new int[count];p[0]=O[k];p[count-1]=E[k];
            for(int g=1,i=1;g<n-1;g++)if((used>>path[g]&1)!=0)p[i++]=path[g];
            return new Route(k,p,list);
        }
        public Route ChangeBus(int other) {
            for(int i=1;i<n;i++) if(load[i]>U[other])return null;
            for(int i=1;i<n-1;i++) if(path[i]==O[other]||path[i]==E[other])return null;
            int[] path2=(int[])path.Clone();
            path2[0]=O[other]; path2[n-1]=E[other];
            return new Route(other,path2,legs);
        }
        public Route Add(Move m){
            Leg l=m.leg;
            int[] p=new int[n+(pos[l.p]==0?1:0)+(pos[l.d]==0?1:0)];
            int j=0;p[j++]=path[0];
            for(int i=1;i<n;i++){
                if(m.rankP==2*i-1)p[j++]=l.p;
                if(m.rankD==2*i-1)p[j++]=l.d;
                p[j++]=path[i];
            }
            Leg[] list=new Leg[legs.Length+1];Array.Copy(legs,list,legs.Length);list[list.Length-1]=l;
            Route v=new Route(k,p,list);
            if(v.val!=val+m.value)throw new Exception("mismatch "+v.val+" "+val+" "+m.value);
            return v;
        }
        public Move Insert(Leg l,int avoidP=-1,int avoidD=-1) {
            int p=l.p,d=l.d,w=Q[l.r],a=pos[p],b=pos[d];
            int lo=a==0?1:2*a,hi=a==0?2*n-3:2*a;
            int lj=b==0?1:2*b,hj=b==0?2*n-3:2*b;
            int best=INF,rp=-1,rd=-1;
            for(int i=lo;i<=hi;i+=2) {
                int gi=i/2+1,L=path[gi-1],R=path[gi];
                int du=a==0?C[L*N+p]+C[p*N+R]-C[L*N+R]:0;
                int dt=a==0?T[L*N+p]+T[p*N+R]-T[L*N+R]:0;
                int v0=du*(2+load[gi])+dt*pending[gi];
                int f0=a==0?fare[gi-1]+C[L*N+p]:fare[a];
                int wait=l.first?3*w*(a==0?tm[gi-1]+T[L*N+p]:tm[a]):0;
                for(int j=lj;j<=hj;j+=2){
                    if(i>j||i==avoidP&&j==avoidD)continue;
                    int gj=(j+1)/2;
                    bool fits=true;
                    for(int m=gi;m<=gj;m++)if(load[m]+w>U[k]){fits=false;break;}
                    if(!fits)break;
                    int value;
                    if(i==j) {
                        int dc=C[L*N+p]+C[p*N+d]+C[d*N+R]-C[L*N+R];
                        int dw=T[L*N+p]+T[p*N+d]+T[d*N+R]-T[L*N+R];
                        value=dc*(2+load[gi])+dw*pending[gi]+wait+w*C[p*N+d];
                    } else {
                        value=v0+wait;
                        if(b==0) {
                            int s=path[gj-1],t=path[gj];
                            int dc=C[s*N+d]+C[d*N+t]-C[s*N+t];
                            int dw=T[s*N+d]+T[d*N+t]-T[s*N+t];
                            value+=dc*(2+load[gj])+dw*pending[gj]+w*(fare[gj-1]+C[s*N+d]+du-f0);
                        }else value+=w*(fare[b]+du-f0);
                    }
                    if(value<best){best=value;rp=i;rd=j;}
                }
            }
            return new Move(best,k,rp,rd,l);
        }
    }
    static int[] firstK=new int[M],secondK=new int[M],hub=new int[M],listX=new int[M];
    static ulong[] seenNode=new ulong[M];
    static int[] seenBus=new int[M],nextBus=new int[M*N],nextStop=new int[M*K],numLegs=new int[M];
    static int[] xfA=new int[M*3],xfB=new int[M*3],xfR=new int[M*3];
    static int[] when=new int[K*N],need=new int[K*N];
    static int Evaluate(Route[] state){
        int score=0,nx=0;
        Array.Clear(seenNode,0,M);Array.Clear(seenBus,0,M);Array.Clear(numLegs,0,M);
        for(int k=0;k<K;k++) {
            Route rt=state[k];score+=rt.val;
            for(int j=0;j<rt.legs.Length;j++) {
                Leg l=rt.legs[j];int r=l.r;
                if((seenBus[r]&(1<<k))!=0||(seenNode[r]&rt.mask[j])!=0)return INF;
                seenBus[r]|=1<<k;seenNode[r]|=rt.mask[j];numLegs[r]++;
                nextStop[K*r+k]=l.d;
                if(l.first) {
                    firstK[r]=k;hub[r]=l.d;
                }else {
                    secondK[r]=k;nextBus[N*r+l.p]=k;
                }
                if(l.d!=D[r]){xfA[nx]=k*N+l.d;xfR[nx]=r;nx++;}
            }
        }
        Array.Clear(need,0,need.Length);
        for(int x=0;x<nx;x++){
            int j=xfA[x]%N;
            xfB[x]=nextBus[N*xfR[x]+j]*N+j;
            if(xfA[x]==xfB[x])return INF;
        }
        for(int round=0;round<=2*nx+2;round++) {
            int extra=0;
            for(int k=0;k<K;k++) {
                Route rt=state[k];int lag=0;
                for(int g=1;g<rt.n-1;g++) {
                    int ix=k*N+rt.path[g],arr=rt.tm[g]+lag;
                    when[ix]=arr;
                    extra+=3*lag*rt.board[g];
                    if(need[ix]>arr)lag+=need[ix]-arr;
                }
                extra+=2*lag;
            }
            bool done=true;
            for(int x=0;x<nx;x++){
                int a=xfA[x],b=xfB[x];
                if(need[a]<when[b]){need[a]=when[b];done=false;}
                if(need[b]<when[a]){need[b]=when[a];done=false;}
            }
            if(done){
                for(int x=0;x<nx;x++){
                    int a=xfA[x],b=xfB[x];
                    if(need[a]-when[a]>40||need[b]-when[b]>40)return Delay(s:state,nx:nx,score:score);
                }
                return score+extra;
            }
        }
        return INF;
    }
    // Least feasible arrival times under upper bounds on dwell. A long
    // transfer may need some of its wait shifted to an upstream handoff.
    static int Delay(Route[] s,int nx,int score) {
        int limit=1;
        for(int k=0;k<K;k++){
            when[k*N+O[k]]=0;when[k*N+E[k]]=0;limit+=s[k].n;
        }
        for(int it=0;it<=limit;it++){
            bool changed=false;
            for(int x=0;x<nx;x++){
                int a=xfA[x],b=xfB[x];
                if(need[a]<when[b]){need[a]=when[b];changed=true;}
                if(need[b]<when[a]){need[b]=when[a];changed=true;}
            }
            for(int k=0;k<K;k++){
                Route rt=s[k];int start=k*N;
                for(int g=1;g<rt.n;g++){
                    int i=start+rt.path[g-1],j=start+rt.path[g];
                    int value=Math.Max(need[i],when[i])+rt.tm[g]-rt.tm[g-1];
                    if(value>when[j]){when[j]=value;changed=true;}
                }
                for(int g=rt.n-1;g>0;g--){
                    int i=start+rt.path[g-1],j=start+rt.path[g];
                    int value=when[j]-rt.tm[g]+rt.tm[g-1]-(need[i]>0?40:0);
                    if(value>when[i]){when[i]=value;changed=true;}
                }
                if(when[start+O[k]]>0||when[start+E[k]]>4000)return INF;
            }
            if(!changed){
                for(int k=0;k<K;k++){
                    Route rt=s[k];
                    for(int j=1;j<rt.n-1;j++)score+=3*rt.board[j]*(when[k*N+rt.path[j]]-rt.tm[j]);
                    score+=2*(when[k*N+E[k]]-rt.tm[rt.n-1]);
                }
                return score;
            }
        }
        return INF;
    }
    struct Pair {public Move one,two,middle;public int estimate;public bool transfer,via;}
    static Move[] a1=new Move[K],a2=new Move[K];
    static Pair[] shortlist=new Pair[25];
    static bool deep;
    static int[] newA=new int[K],newB=new int[K];
    static int count;
    static void Consider(int est,Move a,Move b,bool transfer,bool via=false,Move middle=default(Move)){
        if(count==shortlist.Length&&est>=shortlist[count-1].estimate)return;
        int j=Math.Min(count,shortlist.Length-1);
        while(j>0&&shortlist[j-1].estimate>est){shortlist[j]=shortlist[j-1];j--;}
        shortlist[j]=new Pair{estimate=est,one=a,two=b,transfer=transfer,via=via,middle=middle};
        if(count<shortlist.Length)count++;
    }
    static int[][] hubs=new int[M][];
    static Move[] fromP=new Move[N*K],toD=new Move[N*K];
    static int[] minIn=new int[N],minOut=new int[N];
    static long viaTest=0,viaChosen=0,viaCandidates=0;
    static bool suppress=false;
    static int penalty=0;
    static void Bridge(Route[] s,int r){
        // A second transfer uses an existing segment of a third vehicle.
        // Its load is checked independently, then all three buses are retimed.
        int p=P[r],d=D[r],w=Q[r];
        for(int k=0;k<K;k++){
            Route t=s[k];
            for(int a=1;a<t.n-2;a++){
                int x=t.path[a];
                if(x>=32||x==p||x==d||minIn[x]>=INF)continue;
                for(int b=a+1;b<t.n-1;b++){
                    int y=t.path[b];
                    if(y==p||y==d||t.load[b]+w>U[k])break;
                    if(y>=32||minOut[y]>=INF)continue;
                    int cost=w*(t.fare[b]-t.fare[a]);
                    if(count==shortlist.Length&&minIn[x]+minOut[y]+cost>=shortlist[count-1].estimate)continue;
                    Move middle=new Move(cost,k,2*a,2*b,new Leg(r,x,y,false));
                    for(int i=0;i<K;i++){
                        if(i==k)continue;
                        Move u=fromP[x*K+i];
                        if(u.value>=INF||count==shortlist.Length&&u.value+minOut[y]+cost>=shortlist[count-1].estimate)continue;
                        for(int j=0;j<K;j++)if(j!=i&&j!=k){
                            Move v=toD[y*K+j];
                            if(v.value>=INF)continue;
                            viaCandidates++;
                            Consider(u.value+cost+v.value,u,v,true,true,middle);
                        }
                    }
                }
            }
        }
    }
    static int InsertOne(Route[] state,int r,int noise,bool useX,List<KeyValuePair<int,Route[]>> choices=null) {
        count=0;int old=0;
        bool timeAware=useX&&rnd.Next(100)<70&&Evaluate(state)<INF;
        for(int k=0;k<K;k++) {
            old+=state[k].val;
            Move m=state[k].Insert(new Leg(r,P[r],D[r],true));
            if(m.value<INF)Consider(m.value,m,new Move(),false);
        }
        if(useX) {
            bool bridge=!suppress&&(deep||rnd.Next(5)==0);
            int nh=bridge||rnd.Next(6)==0?30:11;
            for(int g=0;g<nh;g++) {
                int h=hubs[r][g],b1=INF,b2=INF;
                for(int k=0;k<K;k++) {
                    a1[k]=state[k].Insert(new Leg(r,P[r],h,true));
                    a2[k]=state[k].Insert(new Leg(r,h,D[r],false));
                    if(timeAware){
                        Route rt=state[k];
                        int x=a1[k].rankD,y=a2[k].rankP;
                        if(x>=0) {
                            int previous=rt.path[x/2];
                            int time=rt.tm[x/2]+(x%2==0?0:T[previous*N+h]);
                            if(x/2>0)time+=when[k*N+previous]-rt.tm[x/2];
                            if(rt.pos[P[r]]==0){
                                int g1=a1[k].rankP/2;
                                int l=rt.path[g1],next=x==a1[k].rankP?h:rt.path[g1+1];
                                time+=T[l*N+P[r]]+T[P[r]*N+next]-T[l*N+next];
                            }
                            newA[k]=time;
                        }
                        if(y>=0){
                            int prev=rt.path[y/2];
                            newB[k]=(y/2==0?0:when[k*N+prev])+(y%2==0?0:T[prev*N+h]);
                        }
                    }
                    b1=Math.Min(b1,a1[k].value);b2=Math.Min(b2,a2[k].value);
                    if(bridge){fromP[h*K+k]=a1[k];toD[h*K+k]=a2[k];}
                }
                if(bridge){minIn[h]=b1;minOut[h]=b2;}
                if(count==shortlist.Length&&b1+b2>=shortlist[count-1].estimate)continue;
                for(int i=0;i<K;i++)if(a1[i].value<INF&&(count<shortlist.Length||a1[i].value+b2<shortlist[count-1].estimate))
                    for(int j=0;j<K;j++)if(i!=j&&a2[j].value<INF) {
                        int penalty=timeAware?Math.Max(0,Math.Abs(newA[i]-newB[j])-2)*2:0;
                        Consider(a1[i].value+a2[j].value+penalty,a1[i],a2[j],true);
                    }
            }
            if(bridge)Bridge(state,r);
        }
        int best=INF,rank=INF;
        Route bestA=null,bestB=null,bestMid=null;
        for(int t=0;t<count;t++) {
            Pair p=shortlist[t];
            if(choices==null&&!timeAware&&old+p.estimate>rank)break;
            int k=p.one.k,l=p.two.k;
            Route a=state[k],b=state[l];
            Route mid=p.via?state[p.middle.k]:null;
            if(p.via){state[p.middle.k]=mid.Add(p.middle);viaTest++;}
            bool alternatives=(deep&&t<12)||(t<3&&rnd.Next(5)==0);
            Move alt1=alternatives?a.Insert(p.one.leg,p.one.rankP,p.one.rankD):new Move();
            Move alt2=alternatives&&p.transfer?b.Insert(p.two.leg,p.two.rankP,p.two.rankD):new Move();
            int na=alternatives&&alt1.value<INF?2:1,nb=alternatives&&p.transfer&&alt2.value<INF?2:1;
            for(int aa=0;aa<na;aa++)for(int bb=0;bb<nb;bb++) {
                Move m1=aa==0?p.one:alt1,m2=bb==0?p.two:alt2;
                if(choices==null&&old+m1.value+(p.transfer?m2.value:0)+(p.via?p.middle.value:0)>rank)continue;
                state[k]=a.Add(m1);if(p.transfer)state[l]=b.Add(m2);
                int f=Evaluate(state);
                if(choices!=null&&f<INF)choices.Add(new KeyValuePair<int,Route[]>(f,(Route[])state.Clone()));
                int rating=f+(noise>0?rnd.Next(noise):0)+(p.via?penalty:0);
                if(rating<rank){best=f;rank=rating;bestA=state[k];bestB=p.transfer?state[l]:null;bestMid=p.via?state[p.middle.k]:null;}
            }
            state[k]=a;if(p.transfer)state[l]=b;
            if(p.via)state[p.middle.k]=mid;
        }
        if(bestA!=null)state[bestA.k]=bestA;
        if(bestB!=null)state[bestB.k]=bestB;
        if(bestMid!=null){state[bestMid.k]=bestMid;viaChosen++;}
        return best;
    }
    static Route TryRoute(int k,int[] path,Leg[] legs) {
        int[] pos=new int[N],load=new int[N];
        for(int j=1;j<path.Length;j++) {
            if(pos[path[j]]!=0||path[j]==path[0])return null;
            pos[path[j]]=j;
        }
        foreach(Leg l in legs) {
            int a=pos[l.p],b=pos[l.d];
            if(a==0||a>=b)return null;
            for(int t=a+1;t<=b;t++) if((load[t]+=Q[l.r])>U[k])return null;
        }
        return new Route(k,path,legs);
    }
    static int Reorder(Route[] s,int k,int first,int second,bool swap) {
        Route rt=s[k];int[] path=(int[])rt.path.Clone();
        int v=path[first];
        if(swap)path[first]=path[second];
        else if(second>first)Array.Copy(path,first+1,path,first,second-first);
        else Array.Copy(path,second,path,second+1,first-second);
        path[second]=v;
        Route other=TryRoute(k,path,rt.legs);
        if(other==null)return INF;
        s[k]=other;
        return Evaluate(s);
    }
    static int LocalOrder(Route[] s,int k,int noise) {
        int score=Evaluate(s),rank=score+noise;
        Route original=s[k],best=original;
        for(int a=1;a<original.n-1;a++)for(int b=1;b<original.n-1;b++) {
            if(a==b)continue;
            for(int swap=0;swap<2;swap++) {
                if(swap==1&&a>=b-1)continue;
                s[k]=original;
                int val=Reorder(s,k,a,b,swap==1);
                int v=val+rnd.Next(noise+1);
                if(v<rank){rank=v;best=s[k];score=val;}
            }
        }
        s[k]=best;
        return score;
    }
    static int LocalSwap(Route[] s) {
        int best=Evaluate(s),a0=-1,b0=-1;
        Route one=null,two=null;
        for(int a=0;a<K;a++)for(int b=a+1;b<K;b++) {
            Route u=s[a],v=s[b];
            if(O[a]==O[b]&&E[a]==E[b])continue;
            s[a]=v.ChangeBus(a);s[b]=u.ChangeBus(b);
            if(s[a]!=null&&s[b]!=null){
                int score=Evaluate(s);
                if(score<best){a0=a;b0=b;best=score;one=s[a];two=s[b];}
            }
            s[a]=u;s[b]=v;
        }
        if(a0!=-1){s[a0]=one;s[b0]=two;}
        return best;
    }
    // Split two routes and exchange suffixes. Mark every order crossing
    // either split, plus orders whose two legs would end up on the same bus.
    static bool[] del=new bool[M];
    static int[] movedTo=new int[M];
    static void Mark(int r,int[] rm,ref int m) {
        if(!del[r]) {del[r]=true;rm[m++]=r;}
    }
    static void Tag(Route rt,int at,int other,int[] rm,ref int m){
        foreach(Leg l in rt.legs) {
            if(rt.pos[l.p]<=at&&rt.pos[l.d]>at){Mark(l.r,rm,ref m);continue;}
            int k=rt.pos[l.p]<=at?rt.k:other;
            if(movedTo[l.r]==k+1)Mark(l.r,rm,ref m);
            movedTo[l.r]=k+1;
        }
    }
    static Route Join(Route a,int ax,Route b,int bx) {
        List<Leg> legs=new List<Leg>();
        ulong used=0;
        foreach(Leg l in a.legs)if(!del[l.r]&&a.pos[l.d]<=ax){
            legs.Add(l);used|=1UL<<l.p|1UL<<l.d;
        }
        foreach(Leg l in b.legs)if(!del[l.r]&&b.pos[l.p]>bx){
            legs.Add(l);used|=1UL<<l.p|1UL<<l.d;
        }
        List<int> path=new List<int>();path.Add(O[a.k]);
        for(int i=1;i<=ax;i++)if((used>>a.path[i]&1UL)!=0) {
            path.Add(a.path[i]);used&=~(1UL<<a.path[i]);
        }
        for(int i=bx+1;i<b.n-1;i++)if((used>>b.path[i]&1UL)!=0){
            path.Add(b.path[i]);used&=~(1UL<<b.path[i]);
        }
        path.Add(E[a.k]);
        return TryRoute(a.k,path.ToArray(),legs.ToArray());
    }
    static bool Exchange(Route[] s,int[] rm,ref int m) {
        int a=rnd.Next(K),b=rnd.Next(K);
        if(a==b)return false;
        Route u=s[a],v=s[b];
        if(u.n<3||v.n<3)return false;
        int ax=rnd.Next(u.n-1),bx=rnd.Next(v.n-1);
        if(rnd.Next(2)==0) {
            int pick=u.path[ax];
            if(v.pos[pick]>0&&v.pos[pick]<v.n-1)bx=v.pos[pick];
            else for(int it=0;it<4;it++){
                int y=rnd.Next(v.n-1);
                if(C[pick*N+v.path[y+1]]+C[v.path[y]*N+u.path[ax+1]]
                   <C[pick*N+v.path[bx+1]]+C[v.path[bx]*N+u.path[ax+1]])bx=y;
            }
        }
        if(ax==u.n-2&&bx==v.n-2)return false;
        Array.Clear(movedTo,0,M);
        Tag(u,ax,b,rm,ref m);Tag(v,bx,a,rm,ref m);
        if(m>7)return false;
        s[a]=Join(u,ax,v,bx);s[b]=Join(v,bx,u,ax);
        return s[a]!=null&&s[b]!=null;
    }
    static void Group(Route[] s,int[] rm,ref int m,int mode) {
        int k=rnd.Next(K);
        Route rt=s[k];
        if(rt.legs.Length==0)return;
        Leg pivot=rt.legs[rnd.Next(rt.legs.Length)];
        int limit=1+rnd.Next(6);
        if(mode<3) {
            for(int it=0;it<10;it++) {
                if(!pivot.first||pivot.d!=D[pivot.r])break;
                pivot=rt.legs[rnd.Next(rt.legs.Length)];
            }
            int h=pivot.first?pivot.d:pivot.p;
            Mark(pivot.r,rm,ref m);
            int other=-1;
            foreach(Route u in s) if(u.k!=k) foreach(Leg l in u.legs)if(l.r==pivot.r)other=u.k;
            int start=rnd.Next(K);
            for(int j=0;j<K;j++) {
                Route t=s[(j+start)%K];
                foreach(Leg l in t.legs){
                    if(mode==0&&(l.first?l.d==h&&l.d!=D[l.r]:l.p==h))Mark(l.r,rm,ref m);
                    if(mode==1&&(l.p==h||l.d==h)&&rnd.Next(10)<7)Mark(l.r,rm,ref m);
                    if(mode==2&&(t.k==other||t.k==k)&&rnd.Next(10)<6)Mark(l.r,rm,ref m);
                    if(m>=8)return;
                }
            }
        }else if(mode==3){
            int l0=1+rnd.Next(rt.n-2),l1=Math.Min(rt.n-2,l0+rnd.Next(4));
            foreach(Leg l in rt.legs)if(rt.pos[l.p]<=l1&&rt.pos[l.d]>=l0)Mark(l.r,rm,ref m);
        }else if(mode==4) {
            int r0=pivot.r;
            Mark(r0,rm,ref m);
            while(m<limit) {
                int best=-1,cost=INF;
                for(int x=0;x<19;x++){
                    int y=rnd.Next(M);
                    if(del[y])continue;
                    int w=C[P[r0]*N+P[y]]+C[D[r0]*N+D[y]];
                    if(w<cost){cost=w;best=y;}
                }
                if(best==-1)break;
                Mark(best,rm,ref m);
            }
        }else if(mode==5) {
            foreach(Leg l in rt.legs)if(rnd.Next(10)<7)Mark(l.r,rm,ref m);
        }else {
            int n=mode<8?1:limit;
            for(int x=0;x<n;x++)Mark(rnd.Next(M),rm,ref m);
        }
    }
    static int Repair(Route[] s,int[] rm,int m,int noise) {
        for(int j=0;j<m;j++)for(int k=0;k<K;k++)s[k]=s[k].Minus(rm[j]);
        int value=Evaluate(s);
        int order=rnd.Next(4);
        for(int j=m-1;j>=0;j--){
            int t=rnd.Next(j+1);
            if(order==0)for(int x=0;x<=j;x++)if(Q[rm[x]]>Q[rm[t]])t=x;
            int r=rm[t];rm[t]=rm[j];rm[j]=r;
            value=InsertOne(s,r,noise,deep||rnd.Next(100)<91);
            if(value>=INF)return INF;
        }
        return value;
    }
    static int PairRepair(Route[] s,int[] rm,int m,int noise) {
        int a=Weighted(reqWeight,0,M,4),b=rnd.Next(M);
        if(m>=2) {int i=rnd.Next(m);a=rm[i];b=rm[(i+1+rnd.Next(m-1))%m];}
        if(a==b){b=(a+1+rnd.Next(M-1))%M;}
        if(rnd.Next(2)==0){int t=a;a=b;b=t;}
        for(int k=0;k<K;k++)s[k]=s[k].Minus(a).Minus(b);
        List<KeyValuePair<int,Route[]>> paths=new List<KeyValuePair<int,Route[]>>();
        InsertOne(s,a,0,true,paths);
        paths.Sort((i,j)=>i.Key.CompareTo(j.Key));
        int nt=Math.Min(paths.Count,deep?9:4);
        int best=INF,score=INF;
        for(int t=0;t<nt;t++) {
            Route[] candidate=paths[t].Value;
            int f=InsertOne(candidate,b,0,true);
            if(f==INF)continue;
            int val=f+rnd.Next(noise+1);
            if(val<best){best=val;score=f;Array.Copy(candidate,s,K);}
        }
        return score;
    }
    static int Cycle(Route[] s,bool four) {
        int best=Evaluate(s);
        Route[] next=(Route[])s.Clone(),verified=(Route[])s.Clone();
        Route[,] choices=new Route[K,K];
        for(int k=0;k<K;k++)for(int j=0;j<K;j++)choices[k,j]=s[k].ChangeBus(j);
        for(int a=0;a<K;a++)for(int b=a+1;b<K;b++)if(choices[a,b]!=null)
            for(int c=a+1;c<K;c++)if(c!=b&&choices[b,c]!=null)
                for(int d=four?a+1:a;d<(four?K:a+1);d++) {
                    if(d==b||d==c||choices[c,d]==null||four&&choices[d,a]==null)continue;
                    next[b]=choices[a,b];next[c]=choices[b,c];next[d]=choices[c,d];
                    if(four)next[a]=choices[d,a];
                    int f=Evaluate(next);
                    if(f<best){best=f;Array.Copy(next,verified,K);}
                    next[a]=s[a];next[b]=s[b];next[c]=s[c];next[d]=s[d];
                }
        Array.Copy(verified,s,K);
        return best;
    }
    static int PairSweep(Route[] s,int score,Stopwatch clock,double budget) {
        int[] rm=new int[2];
        int[] ranked=Enumerable.Range(0,M).OrderByDescending(r=>reqWeight[r]).ToArray();
        deep=true;
        int nt=0;
        foreach(int a in ranked) {
            for(int b=0;b<M;b++){
                if(a==b)continue;
                if(P[a]!=P[b]&&D[a]!=D[b]&&P[a]!=D[b]&&D[a]!=P[b]&&
                   C[P[a]*N+P[b]]+C[D[a]*N+D[b]]>60)continue;
                if(clock.Elapsed.TotalSeconds>=budget){deep=false;return score;}
                rm[0]=a;rm[1]=b;
                Route[] test=(Route[])s.Clone();
                int value=PairRepair(test,rm,2,0);
                if(value<score+110) {
                    for(int i=0;i<K;i++)if(s[i]!=test[i]) {
                        value=LocalOrder(test,i,0);
                        value=Waypoints(test,i);
                    }
                }
                if(value<score){score=value;Array.Copy(test,s,K);nt++;}
            }
        }
        Console.WriteLine("pair sweep gains {0}",nt);
        deep=false;
        return score;
    }
    // Residual-guided destroy/repair. These diagnostics rank neighborhoods.
    // The score always comes from the full synchronized event evaluation.
    static int[] fleetWeight,reqWeight,gapWeight,targetWeight;
    static int Weighted(int[] w,int start,int size,int floor){
        int sum=floor*size;
        for(int j=0;j<size;j++)sum+=w[start+j];
        int x=rnd.Next(sum);
        for(int j=0;j<size;j++)if((x-=floor+w[start+j])<0)return j;
        return size-1;
    }
    static void PriceGroup(Route[] s,int[] rm,ref int m,int mode){
        int k=Weighted(fleetWeight,0,K,10);
        Route route=s[k];
        if(route.legs.Length==0)return;
        int pos=0,priority=-1;
        for(int j=0;j<route.n-1;j++) {
            int merit=gapWeight[k*N+route.path[j]]*rnd.Next(1,16)+rnd.Next(15);
            if(merit>priority){pos=j;priority=merit;}
        }
        int i=route.path[pos],j1=route.path[pos+1];
        if(mode==16) {
            int pivot=Weighted(reqWeight,0,M,2);
            Mark(pivot,rm,ref m);
            for(int a=0;a<K;a++){
                int pp=s[a].pos[P[pivot]],dd=s[a].pos[D[pivot]];
                if(pp==0&&dd==0)continue;
                foreach(Leg l in s[a].legs)if((l.p==P[pivot]||l.d==D[pivot]||l.d==P[pivot]||l.p==D[pivot])&&rnd.Next(100)<60&&m<6)Mark(l.r,rm,ref m);
            }
        } else {
            int start=(k*N+i)*M;
            for(int a=0;a<M;a++)if(targetWeight[start+a]>0&&rnd.Next(100)<80&&m<6)Mark(a,rm,ref m);
            foreach(Leg l in route.legs){
                bool crosses=route.pos[l.p]<=pos&&route.pos[l.d]>pos;
                if(m<7&&(crosses||l.p==j1||l.d==i)&&rnd.Next(100)<65)Mark(l.r,rm,ref m);
            }
        }
    }
    static int Waypoints(Route[] s,int k) {
        int score=Evaluate(s);
        Route a=s[k],best=a;
        ulong essential=1UL<<O[k]|1UL<<E[k];
        foreach(Leg l in a.legs)essential|=1UL<<l.p|1UL<<l.d;
        for(int g=1;g<a.n-1;g++)if((essential>>a.path[g]&1UL)==0) {
            int[] small=new int[a.n-1];
            Array.Copy(a.path,small,g);Array.Copy(a.path,g+1,small,g,a.n-g-1);
            s[k]=new Route(k,small,a.legs);
            int f=Evaluate(s);
            if(f<score){best=s[k];score=f;}
        }
        for(int g=1;g<a.n;g++){
            int i=a.path[g-1],j=a.path[g];
            for(int x=0;x<N;x++){
                if(a.pos[x]!=0||x==a.path[0])continue;
                int dc=(2+a.load[g])*(C[i*N+x]+C[x*N+j]-C[i*N+j]);
                int dt=T[i*N+x]+T[x*N+j]-T[i*N+j];
                if(dt>=0&&dc>=2*dt)continue;
                int[] path=new int[a.n+1];
                Array.Copy(a.path,path,g);path[g]=x;Array.Copy(a.path,g,path,g+1,a.n-g);
                s[k]=new Route(k,path,a.legs);
                int f=Evaluate(s);
                if(f<score){best=s[k];score=f;}
            }
        }
        s[k]=best;return score;
    }
    // Relocate an entire handoff, preserving the two endpoint legs of each
    // participant. Include all feasible positions for each affected route.
    static List<Route> HubOrders(Route orig,bool[] group,int h,int y) {
        List<Route> options=new List<Route>();
        List<int> demandStops=new List<int>();
        Leg[] legs=(Leg[])orig.legs.Clone();
        ulong used=0;
        for(int g=0;g<legs.Length;g++){
            Leg l=legs[g];
            if(group[l.r]) {
                if(y==P[l.r]||y==D[l.r])return options;
                if(!l.first&&l.p==h)l.p=y;
                if(l.d!=D[l.r]&&l.d==h)l.d=y;
                if(l.d==l.p)return options;
                legs[g]=l;
            }
            used|=1UL<<l.p|1UL<<l.d;
        }
        if(y==orig.path[0]||y==orig.path[orig.n-1])return options;
        foreach(int x in orig.path)if(x!=y&&(x!=h||(used>>h&1UL)!=0))demandStops.Add(x);
        for(int g=1;g<demandStops.Count;g++){
            demandStops.Insert(g,y);
            Route r=TryRoute(orig.k,demandStops.ToArray(),legs);
            demandStops.RemoveAt(g);
            if(r!=null)options.Add(r);
        }
        options.Sort((a,b)=>a.val.CompareTo(b.val));
        return options;
    }
    static int newHubValue,hubSteps;
    static void TryHubs(Route[] s,List<Route>[] options,int g,int partial,int noise,Route[] best) {
        if(partial>=newHubValue||hubSteps>90)return;
        if(g==options.Length){
            hubSteps++;
            int val=Evaluate(s)+rnd.Next(noise+1);
            if(val<newHubValue){newHubValue=val;Array.Copy(s,best,K);}
            return;
        }
        int k=options[g][0].k;
        Route old=s[k];
        int tried=0;
        foreach(Route rt in options[g]){
            if(++tried>4)break;
            s[k]=rt;
            TryHubs(s,options,g+1,partial+rt.val,noise,best);
        }
        s[k]=old;
    }
    static int ShiftHub(Route[] s,int noise){
        if(Evaluate(s)>=INF)return INF;
        int nx=0;
        for(int r=0;r<M;r++)nx+=numLegs[r]-1;
        if(nx==0)return INF;
        int eventIndex=rnd.Next(nx);
        for(int it=0;it<3;it++){
            int probe=rnd.Next(nx);
            if(reqWeight[xfR[probe]]+rnd.Next(75)>reqWeight[xfR[eventIndex]]+40)eventIndex=probe;
        }
        int pivot=xfR[eventIndex],h=xfA[eventIndex]%N,a=xfA[eventIndex]/N,b=xfB[eventIndex]/N;
        int level=rnd.Next(4);
        bool[] group=new bool[M];
        HashSet<int> touched=new HashSet<int>();
        for(int t=0;t<nx;t++){
            int r=xfR[t],x=xfA[t]/N,y=xfB[t]/N;
            if(xfA[t]%N!=h)continue;
            if(level==0&&r!=pivot)continue;
            if(level==1&&(x!=a&&y!=a||x!=b&&y!=b))continue;
            if(level==2&&x!=a&&y!=a)continue;
            group[r]=true;
            touched.Add(x);touched.Add(y);
        }
        Route[] best=new Route[K];
        int initial=0;
        for(int k=0;k<K;k++)if(!touched.Contains(k))initial+=s[k].val;
        newHubValue=INF;
        List<Route>[] options=new List<Route>[touched.Count];
        for(int y=0;y<N;y++) {
            if(y==h)continue;
            // Depot classes are allowed for through visits. Keep new handoffs
            // at passenger stops so downstream insertion handling stays uniform.
            if(y>=32)continue;
            int g=0,min=initial;
            foreach(int k in touched){
                List<Route> other=HubOrders(s[k],group,h,y);
                if(other.Count==0)break;
                min+=other[0].val;
                if(min>=newHubValue)break;
                options[g++]=other;
            }
            if(g==options.Length) {
                hubSteps=0;TryHubs(s,options,0,initial,noise,best);
            }
        }
        if(newHubValue==INF)return INF;
        Array.Copy(best,s,K);
        return Evaluate(s);
    }

    static bool AddPart(List<Leg> output,Leg l,int h) {
        for(int t=0;t<output.Count;t++)if(output[t].r==l.r){
            Leg u=output[t];
            if(u.d==h&&l.p==h)output[t]=new Leg(l.r,u.p,l.d,u.first);
            else if(u.p==h&&l.d==h)output[t]=new Leg(l.r,l.p,u.d,l.first);
            else return false;
            return true;
        }
        output.Add(l);return true;
    }
    static bool PartitionAt(Route a,int ax,int h,List<Leg> left,List<Leg> right) {
        foreach(Leg l in a.legs) {
            if(a.pos[l.d]<=ax){
                if(!AddPart(left,l,h))return false;
            }else if(a.pos[l.p]>=ax){
                if(!AddPart(right,l,h))return false;
            }else{
                if(!AddPart(left,new Leg(l.r,l.p,h,l.first),h))return false;
                if(!AddPart(right,new Leg(l.r,h,l.d,false),h))return false;
            }
        }
        return true;
    }
    static int[] Attach(Route a,int ax,Route b,int bx){
        int tail=b.n-bx-2;
        int[] outpath=new int[ax+2+tail];
        Array.Copy(a.path,outpath,ax+1);
        Array.Copy(b.path,bx+1,outpath,ax+1,tail);
        outpath[outpath.Length-1]=E[a.k];
        return outpath;
    }
    static int RewireAt(Route[] s,Route a,Route b,int h) {
        int ax=a.pos[h],bx=b.pos[h];
        if(ax==0||bx==0||ax==a.n-1||bx==b.n-1)return INF;
        List<Leg> lead=new List<Leg>(),trail=new List<Leg>();
        if(!PartitionAt(a,ax,h,lead,trail)||!PartitionAt(b,bx,h,trail,lead))return INF;
        Route u=TryRoute(a.k,Attach(a,ax,b,bx),lead.ToArray());
        if(u==null)return INF;
        Route v=TryRoute(b.k,Attach(b,bx,a,ax),trail.ToArray());
        if(v==null)return INF;
        s[a.k]=u;s[b.k]=v;
        int f=Evaluate(s);
        if(f>=INF)return INF;
        for(int r=0;r<M;r++)if(numLegs[r]>(suppress?2:3))return INF;
        return f;
    }
    static int Rewire(Route[] s,bool all){
        int score=all?Evaluate(s):INF;
        Route[] next=(Route[])s.Clone(),winner=(Route[])s.Clone();
        for(int t=0;t<(all?K:1);t++){
            int a=all?t:Weighted(fleetWeight,0,K,40);
            Route u=s[a];
            if(u.n<3)continue;
            int start=all?1:1+rnd.Next(u.n-2);
            for(int g=start;g<(all?u.n-1:start+1);g++){
                int h=u.path[g];
                if(h>=32)continue;
                int offset=rnd.Next(K);
                for(int b0=0;b0<K;b0++){
                    int b=(b0+offset)%K;
                    if(b==a)continue;
                    Route v=s[b];
                    int lo=v.pos[h]!=0?v.pos[h]:1;
                    int hi=v.pos[h]!=0?lo:v.n-1;
                    if(v.pos[h]!=0&&all&&a>b)continue;
                    for(int q=lo;q<=hi;q++){
                        Route sink=v;
                        if(v.pos[h]==0){
                            int[] path=new int[v.n+1];
                            Array.Copy(v.path,path,q);path[q]=h;Array.Copy(v.path,q,path,q+1,v.n-q);
                            sink=new Route(v.k,path,v.legs);
                        }
                        int value=RewireAt(next,u,sink,h);
                        if(value<score){score=value;Array.Copy(next,winner,K);}
                        next[a]=u;next[b]=v;
                    }
                }
            }
        }
        Array.Copy(winner,s,K);
        return score;
    }
    static int Polish(Route[] s,int maxPass) {
        deep=true;
        int score=Evaluate(s);
        int[] one=new int[1];
        for(int pass=0;pass<maxPass;pass++) {
            int before=score;
            for(int k=0;k<K;k++)score=LocalOrder(s,k,0);
            score=LocalSwap(s);
            score=Cycle(s,false);
            score=Rewire(s,true);
            for(int k=0;k<K;k++)score=Waypoints(s,k);
            for(int r=0;r<M;r++) {
                Route[] next=(Route[])s.Clone();one[0]=r;
                int val=Repair(next,one,1,0);
                if(val<score){score=val;Array.Copy(next,s,K);}
            }
            if(before==score)break;
        }
        deep=false;return score;
    }

    static string Plans(Route[] state) {
        Evaluate(state);
        string[] plans=new string[M];
        for(int r=0;r<M;r++){
            int k=firstK[r];
            string trip="["+k;
            int t=0;
            while(nextStop[K*r+k]!=D[r]){
                int next=nextStop[K*r+k];k=nextBus[N*r+next];
                trip+=","+next+","+k;
                if(++t>2)throw new Exception("too many transfers");
            }
            if(t+1!=numLegs[r])throw new Exception("broken legs");
            plans[r]=trip+"]";
        }
        return "{\"routes\":["+string.Join(",",state.Select(x=>"["+string.Join(",",x.path)+"]"))+"],\"plans\":["+string.Join(",",plans)+"]}";
    }
    static int Doubles(Route[] state){
        Array.Clear(numLegs,0,M);
        int doubles=0;
        foreach(Route rt in state)foreach(Leg l in rt.legs)if(++numLegs[l.r]==3)doubles++;
        return doubles;
    }
    static int[] frontier=Enumerable.Repeat(INF,M+1).ToArray();
    static void Archive(Route[] state,int value) {
        int n=Doubles(state);
        if(frontier[n]<=value)return;
        for(int i=0;i<n;i++)if(frontier[i]<=value)return;
        frontier[n]=value;
        string path="simple_"+n+"_"+value+".json";
        if(!File.Exists(path))File.WriteAllText(path,Plans(state));
    }
    static int Condense(Route[] state,bool pair){
        suppress=true;deep=true;
        int score=Evaluate(state);
        Archive(state,score);
        while(true){
            int count=Doubles(state);
            if(count==0)break;
            int[] targets=Enumerable.Range(0,M).Where(r=>numLegs[r]>2).ToArray();
            Route[] chosen=null;
            int best=INF;
            foreach(int r in targets) {
                bool[] partners=new bool[M];
                foreach(Route bus in state)if(bus.legs.Any(l=>l.r==r))foreach(Leg l in bus.legs)partners[l.r]=true;
                for(int y=-1;y<(pair?M:0);y++){
                    if(y!=-1&&(y==r||!partners[y]))continue;
                    Route[] trial=(Route[])state.Clone();
                    int val=y==-1?Repair(trial,new int[]{r},1,0):PairRepair(trial,new int[]{r,y},2,0);
                    if(val==INF||val>best+220)continue;
                    for(int k=0;k<K;k++)if(trial[k]!=state[k]) {
                        val=LocalOrder(trial,k,0);val=Waypoints(trial,k);
                    }
                    int nm=Doubles(trial);
                    if(nm>=count||val>=best)continue;
                    best=val;chosen=trial;
                }
            }
            if(chosen==null)break;
            Array.Copy(chosen,state,K);score=best;
            if(pair)score=Cycle(state,false);
            Archive(state,score);
            Console.WriteLine("simplify {0} double transfers {1}",score,Doubles(state));
        }
        deep=false;suppress=false;
        return score;
    }
    static void Save(Route[] state,int value) {
        string filename="plan_"+value+".json";
        if(!File.Exists(filename)) File.WriteAllText(filename,Plans(state));
    }
    static void Main(string[] args){
        double stop=double.Parse(args[0],CultureInfo.InvariantCulture);
        rnd=new Random(int.Parse(args[1]));
        data=File.ReadAllText("arrays.txt").Split(' ').Select(int.Parse).ToArray();
        C=Take(N*N);T=Take(N*N);P=Take(M);D=Take(M);Q=Take(M);O=Take(K);E=Take(K);U=Take(K);
        data=File.ReadAllText("priority.txt").Split(' ').Select(int.Parse).ToArray();offs=0;
        fleetWeight=Take(K);reqWeight=Take(M);gapWeight=Take(K*N);targetWeight=Take(K*N*M);
        for(int r=0;r<M;r++)hubs[r]=Enumerable.Range(0,32).Where(h=>h!=P[r]&&h!=D[r]).OrderBy(h=>C[P[r]*N+h]+C[h*N+D[r]]).ToArray();
        data=File.ReadAllText(args[2]).Split(' ').Select(int.Parse).ToArray();offs=0;
        Route[] cur=new Route[K],cand=new Route[K],elite=new Route[K];
        for(int k=0;k<K;k++) {
            int[] path=Take(Take(1)[0]);
            int size=Take(1)[0];Leg[] legs=new Leg[size];
            for(int j=0;j<size;j++){int[] x=Take(4);legs[j]=new Leg(x[0],x[1],x[2],x[3]==1);}
            cur[k]=new Route(k,path,legs);
        }
        int score=Evaluate(cur),best=score,last=best;
        Console.WriteLine("start {0}",score);
        Array.Copy(cur,elite,K);
        Stopwatch watch=Stopwatch.StartNew();
        int iter=0,cycle=0;
        int[] rm=new int[M];
        double period=Math.Min(stop,args.Length>3?double.Parse(args[3],CultureInfo.InvariantCulture):18);
        int[] attempts=new int[20], accepted=new int[20], improvements=new int[20];
        Route[] simple=(Route[])cur.Clone();
        int easy=Condense(simple,false);
        if(stop<=0){TestBlocks(cur);return;}
        if(easy<best){best=easy;Array.Copy(simple,elite,K);Save(elite,best);}
        score=Polish(cur,3);
        score=Cycle(cur,true);
        if(stop>1)score=BlockSweep(cur,score,watch,Math.Min(10,stop*0.26));
        if(score<best){best=score; Array.Copy(cur,elite,K); Save(elite,best);Console.WriteLine("initial polish {0}",best);}
        while(watch.Elapsed.TotalSeconds<stop) {
            double ph=watch.Elapsed.TotalSeconds/period;
            if((int)ph>cycle){
                cycle=(int)ph;Array.Copy(elite,cur,K);score=best;
                suppress=cycle%6==5;
                penalty=suppress?0:cycle%4==2?5:cycle%4==3?12:0;
                if(suppress){Array.Copy(simple,cur,K);score=easy;}
                if(stop-watch.Elapsed.TotalSeconds>5){
                    score=BlockSweep(cur,score,watch,watch.Elapsed.TotalSeconds+1.6);
                    if(score<best){best=score;Array.Copy(cur,elite,K);Save(elite,best);}
                }
            }
            double temp=(cycle%3==0?14:cycle%3==1?26:35)*Math.Exp(-3.4*(ph-cycle));
            iter++;
            Array.Copy(cur,cand,K);
            int m=0,mode=rnd.Next(20),next=INF;
            attempts[mode]++;
            if(mode==0||mode==1||mode==3||mode==4||mode==8||mode==11||mode==17){
                next=BlockMove(cand,score,(int)temp);
            }else if(mode==19) {
                next=Rewire(cand,false);
                if(next<score+100&&next<INF)
                    for(int k=0;k<K;k++)if(cur[k]!=cand[k])next=Waypoints(cand,k);
            }else if(mode==18||mode==17){
                next=ShiftHub(cand,(int)temp);
            }else if(mode==14){
                int a=rnd.Next(K),b=rnd.Next(K);
                if(a==b)continue;
                cand[a]=cur[b].ChangeBus(a);cand[b]=cur[a].ChangeBus(b);
                if(cand[a]==null||cand[b]==null)continue;
                next=Evaluate(cand);
            }else if(mode==13) {
                next=LocalOrder(cand,rnd.Next(K),(int)(temp*2));
            }else{
                Array.Clear(del,0,M);
                if(mode==15||mode==16){
                    PriceGroup(cand,rm,ref m,mode);
                    if(m==0)continue;
                }else if(mode>=10) {
                    if(!Exchange(cand,rm,ref m))continue;
                }else{
                    Group(cand,rm,ref m,mode);
                    if(m==0||m>9)continue;
                }
                if(m>=2&&m<=7&&(mode==15||mode==16||mode==2||mode==5)&&rnd.Next(10)<7)
                    next=BeamRepair(cand,rm,m,(int)temp);
                else if((mode==15||mode==16||mode==6)&&rnd.Next(10)<7)
                    next=PairRepair(cand,rm,m,(int)temp);
                else next=Repair(cand,rm,m,(int)(temp*(mode==6?4:1)));
                if(next<score+130&&next<INF) {
                    bool doOrder=rnd.Next(3)==0;
                    for(int k=0;k<K;k++)if(cur[k]!=cand[k]){
                        if(doOrder)next=LocalOrder(cand,k,0);
                        next=Waypoints(cand,k);
                    }
                }
            }
            int diff=next-score;
            if(next<INF&&penalty>0)diff+=penalty*(Doubles(cand)-Doubles(cur));
            if(next<INF&&(diff<=0||next<best||rnd.NextDouble()<Math.Exp(-diff/temp))) {
                accepted[mode]++;
                if(next<score)improvements[mode]++;
                score=next;Array.Copy(cand,cur,K);
                if(score<easy&&Doubles(cur)==0){easy=score;Array.Copy(cur,simple,K);Archive(cur,score);}
                if(score<best+125)Archive(cur,score);
                if(score<best) {
                    score=Polish(cur,2);
                    best=score;Array.Copy(cur,elite,K);
                    if(best<last) {
                        Save(elite,best);Console.WriteLine("{0:F2} {1} {2}",watch.Elapsed.TotalSeconds,iter,best);last=best;
                    }
                }
            }
        }
        Save(elite,best);Console.WriteLine("best {0} it {1}",best,iter);
        Console.WriteLine("order combinations {0}, jointly priced {1}, group beams {2}",ordered,combined,beams);
        Archive(elite,best);Archive(simple,easy);
        Console.WriteLine("two transfers generated {0} retimed {1} chosen during repair {2}",viaCandidates,viaTest,viaChosen);
        Console.WriteLine("counts "+string.Join(",",attempts));Console.WriteLine("improvements "+string.Join(",",improvements));
    }
}
