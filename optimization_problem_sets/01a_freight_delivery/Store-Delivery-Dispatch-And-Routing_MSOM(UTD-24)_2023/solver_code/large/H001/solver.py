"""P0067 large H001. Reoptimize a pool of unordered customer sets.
Uses Python 3.10+, NumPy, SciPy with milp (HiGHS).
The sets constrain the search only. No visit order, dispatch vector,
assignment of groups to vehicles or solution objective is read from a file.
"""
from pathlib import Path
import zlib,base64,json,sys,hashlib,bisect,warnings
import numpy as np
from scipy.optimize import milp,LinearConstraint,Bounds
from scipy.sparse import csc_matrix

universe='c-obkS(+oO4um(956r__`aApI#*IH9Z9G(U--qh9k&*<VAr$z}pKzr%uUh9dOaAZr6R$YuHA23|OxGOwnzMPlrGB**^p}unO!9EWQLo(RRige{zG^8~>*MM})0AShSkuxg{i^!E7yY$*jntN0V}4%Cs3kt1Pg+(Vzw2lXA37TQo6bWX+nY|llD3`nJtyraq^oKD9h0PZjZtKh@}k#beAVgc(33r`sJCUksl;@Z5j@IRYVAtBUnPyJjs7y8TRg_K>ZVDr*!4v1dUv==XqMc=GS@B2VZMl-!}}@CuSI6RrKWK8Jg?r1hQ>AOSQ^h2Yk&QkiIr%zMMvJRuC0%u&4n;L9<~3Z6_;2vr<U8$A9}m=WtzsuwSb{_Yt~TxwaN#xX3UWx8E-BveQtWHchsWRuEoj*RpVW{Lx(f{V##8k7F3;N)9YGoD18wk2#2urXd!|&ho_#=Laj&VuWd{Pg?3h@mAk&O<s6nuYDK4njij5=utC^^E$6K^IerhC+ySBSs9;L6c-7}7Yc*NAX(cn|tsvJdygLwSF>65f<-Byrc}7j8l~kQq_d?`0y~>rCig$TXX0Mo@6)N)TxT<`iYL<q_kMvYJ6`I0>jc%pKW?9Xp&C5!7L+7yc_-I2zlC1e|ttdz0C_3l#MWk6|XZ`sI<y6|A;wH&{<cSsM+K&DwU(6O?^nTD`u}{T&vQtS(=}l2?d}a-lQQ8^dQ2cFu&Q<M;;_vVNX)AlWb2~fnb<TITkL8U!Knhtaw{<RIosE?0Qj*z8I3J3U0}M+i>ZEe6R_JvJpEKN2&L1g0aB7f**wnbc$eUD4dL~|-@RdzeI|vaa%OvM6l~AEDXxE&`aN&^aO)ZsGhhv}ySuy!>#f7F%k(kglGG<kY>Y8${+C$(dx74^4RNK1#AAw~PYDux7@Fr!P^^JlRoCTy16>e$b7%~SQ97uKcTP3-u3|PBd$8|DUq%5eH7Uir;hQ-V}v`V_9(#T$p+FN<ne^>q|MbCIBwV18g70pt*6O>YQ(g|e6d?w%MsVYm%RhFN^TR@%LLK!^g^`TBzP0gymMpbcQR~~I-b$KqOUP~X9Hz(G(Y7cd%%CJo*{H#0piB6q&<AchI4^QJbmzSY5UcETw)8)}A7Z2N)G6v!3w7tO&NYh29EDJ>;pv(ydqLppxbvETgNeUH=qxIAmCB4$KX_wl(f}>IHwC_OiR$^&nWF`3-w_1Ex%OhH?%9c_^Z7^FFg2-~NET=8bn4|-jV0}YcI1}Ehqi&N-{M3+B%aQvadKFaD-eZ6v9l}AlrpQ87`|CcFLe5eRk&jfFw@IlrQepfQ?m;3~`2ZAHB%|2LQ&jZo)V3Stqb@xcP$n5b4EcggI|Cl1q?fdZ!V?6T{B1@*rKvPKJCTJ_r+DKhTXw$I{{H>djXHoOWwR;=?b`oP0vVBofN9E78)YTqf6#Mk|DrcZ7Qs1gDgH9q|D%}FQjBuvyR=X!C=zH5*=H4tr{+`3#o`A|yn;i~$xd>%%sA^RHA0|s`Nemo8p5fxfsXdFfsTBRaCes7DYj}=O+hh0It_b*{S<Wz`zep+vhm*`*n`S&_#9rT1sOvrMnDnk0b)#x(?o?tkUqv{BfC^`xI)+Er(#_qO#X*w8^bF_*7#kx1&3G0@#dKuFS7oPy-2=b#+hvQ@}YDpOqu>x()KZdq*?AzGBvbr0Yx(>N52M%d<4U#w<wo4AF|^}qvr_IyKPY2Bswa&T^6nwMD=eZ9zvPDWe#2@2kLi_ZFFU9hYB$#?1@SjviML_de-Yl^Zb}j$EO%AvTx}$i~w2fywo>^Ed-7p3Yy(;I5-@#5_$=JwHz44E!<y}x=ZyprKbYn@~VWw>Yp|k`}Vr?RX-?^%ko3f3iZa0htiit6TUQBI3#dgzBS1cIBLXYI=!|$BT-Fs<OQ2|npDl>@ae^8nyF+0FO8a`v96e!6$D|ppO)sWRRcZJwDzreYv~!SSB{hdMG34&s-cF*7df&T@>8BHryWy~rcoFq8UsCg9iUYM9DzT;3R;8SJp%5P##8Gz4Y{Y*o#t5SMQ`Z&P4F>T-ES+XlUA7;jgE{glg@w>wk6DZYu6h)31xy!SU4#m5QSO}!~i%GOzVR{s2pkGcvI-^l$BwqhQv31rp49#GQP+3W)^%G4l?m)DLNFk&@S|<P~9Czy#c`GW_WPOVF^<OZOZu+e|t~{7eddyF1LuBs7zt1V+$E{u3rL0FGk~dsoTm&aX=zy)nHO7P8MYUJd})kwo;W7w=kEo6)7%t6**H%i%!~<(-u0ueiV|J5JCVw$fzxRd+Kho=IZxTr`k2AutsH~Wud0|6almv>|jy^K6@3;NPjkfOfnl~Y;cAXB%@5K(2Bq@x{x(Z^+181OZ}kYfO7l1Zh$-<J+_25r}W^DYTq0ZSpeEdZc!T)0$Gl#2GeIUW_5RFq?Fc;yLS(`yF8O7)MlDnMU}fP4l&*m+Py$it%6p%N8<-Zq>C|Q@&edQn*0tmZsc-PO$kUnPrB)pFse{_lN|axqecZq&*o;>GDq4?#L(#_8cQtznkE2HX;i4#f*zV}ZYF7I{!L2;1}b&9B@!zANxmg@J|wiTqbzenKapRlPg;Gc%Xh5>1@lb{X_eO20091r);#BWf7_wCwU{Th@G@70EbKm`xY*=8?bEQz9;Kd{9DsX*7S>T$LqeC8cM){mi>TTE?V$90IHr5P^-cwV5^9!16<N0hx)^BQpQMtIe=G$ot23p|U0en+M#@d3pR!2Oiieaft&|ncov25nuIJ>$%8(fd9)RC{k1_(F{T$sR8|KDDnt?P10W7`ml%ae2O&jXG@>)~(X_DsaA!$IxW0Yb?{CoaPv6Zi5u|@c0k{0JrB&F4$G7DK7QpWfWt*pNSUpj_?LZ!=F!B68&1Zh3YaXvq6`85Z0G!!qWN!s-Bb*(|sf``@cWD^%7Tvn?7eyM=e-s${ck2G_p^ifZ7yG8Ar_!MzTaEh6j;P^hd+u5I<23Ba{>H>;frbddc@^p5H(hnyPCi#~K<rW5zx8!|PnVzSsU9yaoROBE^EHd%DvoI(ll>5_42UK@Ba34%_$=b~a6hSgg&{y{Xm$8-)ZV!+hVA8l+OIWc*_`OS)<nDH(f(Hy#8Vwcfg${bAEnzLLt4M*0hm@)mOw*JMtpXlVn68?ECBdpl==N&2#x3oJ=H21F6WxgW>S9$Bu15gn&@ftYmAINK^p0D2=i?jopso9fOlws3XiLKlu<1C{Sq8E4=c)zP2q;g^NMk}$E@B;rfV~IILi*6ymd!_jBorsv<^y~*XkM6Np!Iq$eoiN*XVb!F9Y>+rcmIt>&cQs{<D#Rs`=W!(Ca>8f(cD8t(-k1XIc!&wF`;Zs*I?8KWpfe~^ew-T6sSd76YiJ-g_9Z&g8(Fpi~R^Nc1wF{`lj)V_Ngfo;YV^_)4eb$bdbx`AU7?$ktlQ!)9l>~1O|}|Xy~!;yP}RG^<>Yguzv%<NCV>@HykQYar{(K5roN5(i=L)*}-!<LK6{jn8^2O>g6eMqFhG+puGsCnUnyK-SBD=9QWvy?xd%Z7tAe*?#zqR6tp-%E4f35zn-f?yYk9YXzVhy&Evl9lrReXTIk?AlLvEQsl2?c8QM#d1UZlm?<`19rmuBUPE92T(x#jfnBh$@(&$_EH%^BF2<J@6l^NUzS<;`9dlY^|^XYIpH)R9%IGFvemg7@ADMuZ=MIq3+GNr@ignWY#VDhI~+Dee5bc~)O&4*(|obyJ+a9F;UCE!}y#U20T&f>nW7+TaQzO&Hr*%o+-3h5k6zbvLn=FW|)lIFX{Y7WiPE%99+()vyMF0mC7m>nh{yUUxzojVgGnQqbPr+cIr)+AWzv92{6nYGZx)~!LB^o6IKA0BX}%#@meV5wt&D{`^o+_EO$-F6i=YpuEKR=2IAut9QpzP5)&G_Kd)BqJ%Xxc)87*txNOL@^1=)&3)CCEv}*1yNW#q&Ih!?M2GcC;*4#H3-J2M<66uc?u}qD{#mWzV4hL{+n}kgE<@dk*|ld^3sBC;=-4X1$^smtcKj5qOS)EIUQ04G-dA1rDC0_&v{wg1tvU;49&(}Xm*hq1o?Wp4QDHE7Cy6;p)GfAFp=1$;J?22w!1>4fcv4LBAMR{;F{ykMxfN4k<Pm|;)h6t4>Q@4_UMCYF`qpi60e4<IbbCy<~C=2UeUd-<fcFG`wz@lU6OfAxXoyd;u_d|*TI2t0SJH1CE%08&XH6({fXNK7)!wS8X3O)9KMi0ZRVEp)oxVi8|%^!xkC5)CNT;=BntXA*8Sa$z(+Buw-9*F{D{R1&2&C^4BZTdqEbPwS`Q;|2}j7RE4^JP3FK$7%pg2|=-|FOZ<NER5fS)@YV<m~anh<S?<SyYJk0=M4cjQ&cN%zZIkA*mD<B#_K6yg4aQ^@$x9Xp(wD|b;Jd92MW2-{nqvIdlgd^_f&NNfx`Tau&=dD|`W&#GMyz>%2?pZmh;6i2HsrftoQH>w-78CS&qr~DgHC?_s%uC}p5uSx?w<@`BaeO_5LkAL?cEF`W@a41NJ0*{6zhjm=`frM7Q#(7O7wB1#lKHqh|JL;r53gW0bNQ<yyb<e7zJXl19(f|yN+|j&neySnZGN<wEnVaI82oAQT|oA~^}K~&rO#!r@goi;+&TSi|I6{4YhIM4d(+`&Y0{wv6Uk5LGu!5o7Ox`3|NaLkcp$+'
def schedule(visits,T,n,clocks,limit):
    # Pareto labeling. For a fixed visited set and last vertex a label
    # with both a later arrival and larger sum of arrivals may be dropped.
    m=len(visits)
    end=(1<<m)-1
    dp=[{} for i in range(1<<m)]
    dp[0][n]=[(0,0,())]
    choices={}
    for mask in range(1<<m):
        remaining=[(visits[j],mask|(1<<j)) for j in range(m) if not (mask>>j)&1]
        for i,labels in dp[mask].items():
            incumbent=float('inf')
            for time,value,path in sorted(labels):
                if value>=incumbent:
                    continue
                incumbent=value
                if mask==end:
                    h=bisect.bisect_left(clocks,time+T[i][n])
                    if h not in choices or (value,path)<choices[h]:
                        choices[h]=(value,path)
                for j,next_mask in remaining:
                    arrival=time+T[i][j]
                    if arrival<=limit:
                        dp[next_mask].setdefault(j,[]).append((arrival,value+arrival,path+(j,)))
        dp[mask].clear()
    incumbent=float('inf')
    for h,(value,path) in sorted(choices.items()):
        if value<incumbent:
            yield value,h,path
            incumbent=value

def solve(f):
    x=json.loads(f.read_bytes())
    a=f.with_name(x['data_file'])
    assert hashlib.sha256(a.read_bytes()).hexdigest()==x['array_sha256']
    data=dict(np.load(a))
    n=x['customers']; K=x['fleet']; H=x['periods']
    T=data['travel'].astype(int)
    T[:n]+=x['service']
    T=T.tolist()
    group_list=json.loads(zlib.decompress(base64.b85decode(universe)))
    clocks=data['clock'].tolist()
    routes=[]
    for subset in group_list:
        if sum(data['demand'][subset])<=x['capacity']:
            routes.extend(schedule(subset,T,n,clocks,x['latest_delivery']))
    # Exactly one cover of every customer, one count per future wave.
    # Every full fleet constraint includes all current nonreturned trucks.
    size=n+H
    row=[];col=[];val=[];objective=[];options=[]
    def coef(i,a=1):
        row.append(i);col.append(len(objective));val.append(a)
    for value,h,path in routes:
        for i in path:
            coef(i)
        for j in range(h+1):
            coef(size+j)
        objective.append(value)
    for p in range(H):
        for k in range(int(data['minimum'][p]),K+1):
            coef(n+p)
            for j,r in enumerate(data['retention'][p,:,k]):
                if r:coef(size+1+j,int(r))
            options.append((p,k))
            objective.append(int(data['costs'][p,k]))
    rhs=np.r_[np.ones(size),K-data['occupied'].astype(int)]
    lhs=np.r_[np.ones(size),np.zeros(H+1)]
    A=csc_matrix((val,(row,col)),shape=(len(rhs),len(objective)))
    with warnings.catch_warnings():
        warnings.filterwarnings("ignore",message="Unrecognized options detected")
        result=milp(np.asarray(objective,dtype=float),constraints=LinearConstraint(A,lhs,rhs),
                    integrality=1,bounds=Bounds(0,1),options={'threads':1,'mip_rel_gap':0})
    assert result.success
    y=np.rint(result.x).astype(int)
    assert np.all(A@y>=lhs) and np.all(A@y<=rhs)
    seq=[list(path) for (_,_,path),take in zip(routes,y) if take]
    pc=[k for (p,k),take in zip(options,y[len(routes):]) if take]
    arcs=[[p[i+q] for p in seq for i in range(len(p)-1)]for q in (0,1)]
    z=dict(starts=[p[0] for p in seq],ends=[p[-1] for p in seq],
           arcs=arcs,dispatch=pc,integer_error=[0.0])
    return dict(decisions=z,objective=int(y@objective))
if __name__=='__main__':
    out=solve(Path(sys.argv[1]))
    Path(sys.argv[2]).write_text(json.dumps(out,separators=(',',':')),'utf8')
