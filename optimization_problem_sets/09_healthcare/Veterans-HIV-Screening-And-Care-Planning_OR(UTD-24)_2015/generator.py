"""Input-only generator. Seeded independently of the solver and output files."""
import random


def _input_template(index):
    """Return a new copy of the model inputs for this draw."""
    import base64
    import json
    import lzma
    return json.loads(lzma.decompress(base64.b85decode(_INPUTS[index])))


def generate(seed, scale="large"):
    r=random.Random(seed)
    j,y,k=dict(small=(8,2,2),medium=(5,3,4),large=(2,6,6))[scale]
    d=_input_template(j)
    d.update(metadata=dict(seed=seed,size=scale,generator="population_v2"),T=y,M_part=k)
    d["B"]=[d["B"][t%2]*r.uniform(1.,1.09) for t in range(y)]
    for state in d['N']:
        for risk in state:
            risk[:]=[risk[t%len(risk)]*r.uniform(.76,1.22) for t in range(12*y)]
    for x in d['initial'].values():
        for row in x:row[:]=[v*r.uniform(.9,1.05) for v in row]
    for key in ('theta_untreat','theta_treat'):
        for mat in d[key]:
            for row in mat[:-1]:
                v=[z*r.uniform(.94,1.06) for z in row]
                row[:]=[p/sum(v) for p in v]
    d["C_S"]=[v*r.uniform(.85,1.2) for v in d['C_S']]
    for loc in d['A'].values():
        for worker in loc:loc[worker]*=r.uniform(.91,1.15)
    total=[sum(row[i] for x in d['initial'].values() for row in x)+sum(sum(row[i]) for row in d['N']) for i in range(2)]
    d['K']=2*d['alpha']*d['beta']*max(total)+1
    return d,{}

# Input parameters only, stored as LZMA-compressed UTF-8 JSON.
_INPUTS = {
    8: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;4@tdI9&ieh>50@WUijo8U~UI+NWWo<3`IL#v>Ay<#LAb2%QWB(-ovK<56|MH+JNVFe->H"
        b"iq$G&Acd}%b|-{I)w1}EQR(LuWsTk1F1YIaPl*tFj1oqb<i7*NnTox@aoF|4mK6ye8!u$!$@h2BiV^C$RRsR<o>Bzg+fung!GqZR"
        b"nN5B8)4Fl@X>I*?|K!!2C7~0uxGJo0?P4_Jwm?ccuY9CkbGaa!LVE*@%^yJG!|1#b!mi>yM?P~_;mQWu)rM6cNdzv|(O+%s6@<R|"
        b"`CdgUPxUpnvW~o)=>0VgBKF1&<<yioq#Yh-f-LKsbK4KIfkl5ch#a6{xoE)V5jN-cM{sBPOjHUB{hP#1&$EIW7hj?(7ah>Olt8bl"
        b"c>&P1A#@g;?`|V;i9*s#`NJ1O7Yw|c8M&G)aq@4wh4j0%xy)%LLHim$FQpcd9pDn@tWyni$WgtG2C;+98@L4!d`d^~D^|F8g>xr$"
        b"m@z2UeR(6pfrr>F+VrjrZ@zC}hz$)}QPg~}12;%n^UWKC1}-&fEq@z5x(JtfIXP+0L`sl49lqMb#i>6bR&#X(5WCM0cRkd;!hX&x"
        b"6o02~U0uUSc2AIDyu9g_5x#JmQa$U`8#+8r5l<1CS!w<ny+o?H$&6|%04!B$aC{N85}9KQgGeIO2s%(~ha>c{u?b!(<x#rPZwh?q"
        b"N@-$)H;mSj-F*^Hkl1IIE3LRc0pDE}XTDPLa%$qho^gDs<7Q;Crvt5#%d6jym6gk@a>XD1+6AwV5Uz>qwUEarIyCZc9%p*rQ2alF"
        b"(Hku_#gf}(^Emo2D8UA$;`W^TqTx<Vs9=ZP8mp$<>Y(8o28tTmiE*=Ktt+kixhQK1cGyx7I8u%$Sb1BLB58?cHICo%My^|RK#)M}"
        b"|2=ldNT*1bK`uO!3$qJJ*$U1c{bMz4lOaH4?3wRUZ;#gnxZvkOF4;L@+@g&@@#h@kg-xTjhSpHv?U$-ji$8)k|HiBGMlfB9A6`}|"
        b"y{AF*?1#XW>&P4%9ByTuiYphs(k3x7#Ml6`yyE=2ha5q^?DfI$@`|?aoff7j4w6X!H2W0+35ZBZSFY0iEiLEN-UsJhx@jH!OMh>c"
        b"ulFM^ETp%JzerR%j<PP2wny&3F$5W>-*+RnbK_($c(oWJRHckWpmC3ZzplQXBFiZMe=b{ICCoHvg8aV}BPcapPNSOz;zCQA*A1BH"
        b";aUyn5GXuSViuo^vLip>L%~}<=~n7AvAjiBYpagY%hJNyzi2XC61gZ>x9m7d(sps_bj9l5@~<hF%F1Y55n$AyzW)0ka+U7ZsD-~A"
        b">3uH!^laKN!_EME56EFTM})k+v#b&9-pw}0Z$jZSy<7E6Tf8S;&S$E>T%GKp^}`U$=dRo!iSg_GS<e`Ah4qC`q^$=aj^K3qXJWS@"
        b"%KdU$5CRY!z%bYZ_4wDyW=rK$*>bDO!T`4*5?`A0Z(LTj|92Wf03b$wSMo2oV-H`q5R>XcqyUa63`oeh>>d9&D=v>ixDkVl6EAO6"
        b"azG%5fLP`={2gNh=m3kv1FR$h#g?8iFsa<tFCpiz<kv}7KWX|B+L<VJxiCSvtW~uTeCZs;)eC?5;EH|CdH=q|HH}6y?ryViVF>Yc"
        b"5$$=19LGFv?c61iBR)&#=>epGr_||rz_$lz(deeyGFTQ*@Zk?_YMMNAp1fMMxA6WU2DOpdGf~=FMhSC{minQDATy&1c|J1ltacT&"
        b"+;1L5sdy@~4buV!vRp7?TE-(2*85L5RNqol{%&Slv_nSaIOU;)ostzmYM`1@gvYr0`eCNF1nxrwFr!rQd|{ed#kOf8rWQ0;=mNIE"
        b"Hb&mDj8OkrlR2d1_a(e2Dc0qIIQ_Q6$RXFfwSboG5&}*^`L(=_&G0`^SAd&CY||WKf)h><=m4t(q0Lde2*F6<##3sejGm=LyxFZ;"
        b"pp+w_<Vgbud<?N#JvVxe9gl-U0p8&QRULko^Yq)Vo5CV6SD0T!*;2_%{&R_(Br?-a%iY=M?4zF;M?))8ZoAkx_BgX2cnoO8-f_H6"
        b"rlPd&^1!E&82Y~7x~X}5--ia;*l}}yxeKE&4(nZhv-moX{+aH7R^duJNBTxRQQlyPaOUzlCrbUN9+cX{=QGK-#1MSE2mngCPBtQk"
        b"H6CQ(y(?}fnMXKCOfOg_h-n=*`d#UZFF%P@!WY*~=+?}dyZY0v&*Y$|ZunqT&rEhZ_QSe1DtY}3`5~;o&C3!t2#?Y*--0OS&j@K!"
        b"FI;SlMs%IzeLetCaSaQstyn-F*jPkdx|JT9GOPvO3G&>qx49rm;^KW-(JS*EH?~?|j&YgA&Uc64NLj6x+xIyZZfz8B+7lh7le3w="
        b">cG?HuJMrn4CvYN8>I*sSSXY+y9~EMtkXOgX+H#NiM04Cd^cDTHbaDrj?7e(2vwwzl-bz)>Sv`p;;sOqHYU+93N5uxA!(W8YKysD"
        b"TFy9*2{p#8jMBe6Clk3RmpsF^0gtjHo8}BdbO*t$3zi@bn4`pN(hf`AUM#5LlylFr{#k*YCiQw4SH0@5qi-Y1vJT5KzdOj@)yx9H"
        b"Kje;9SGU)??Q5Mgq|U0kcJLHj%iUo@Fz8!Cz{>Cm_2#^P@yP4Ws35DHR$EnzNtN-M32?38dy%?b<yNEwyy623Mbr+pr_B#5GD2~3"
        b"Irh6$Bq6;|YgsL_!yuscmbNfm^IaPh|3?yxE}|QI^Ng0B#x@tMbiqtHxtj!+wGPV*ge(5H)CS~v5SV2rw^O@c^p&J3DI=8Qk{7(Z"
        b"siIci2D~htG1PU*$|QW8DxknAy+L@{q+&WXrqVBH@O$0OeWgofuew*j;+{0`k)YBmc82+ypYN;aZcRhq0kq`ssrdIr#)u<3yxun)"
        b"4+>Y;er~L;TC%{-D$LQZC>>DQv2}_!EawcVemniK1YB4@yZQ$0HVn3Fmzds$>N*zpnoID4_-r8m?tn5N@8R=_cg+;+r|p#g@FvN&"
        b"a{E<vH13Pxh3$dHcdW|lIRPn2x}Z`=k5Cru*TP8HRH@TMk^UU<(S`a8?+1oY0TM5pGg92`@D+1lRKu6I#qktzk@Y`QfhCdZMAuZK"
        b"Wf4{Wx%Jn010t){UX4-Q2)E`spW(}ynkP<qeZ0!uj9%AfZ%F3lq6dET8hN824(EM)PNWycQ=i7~WPaGTzeDOa1Dq=F<O`7VTK~(Q"
        b"`gnU|fCOBj@deCb5}K_06Wo`=yeNe^x;cq}sKzIAq{4tZpNvWe2jV;}g?9TQZ{K+Evi&6h{EF$BRr!xLC4<XhLqi9=08Ls}FV7n$"
        b"vu0c0Ym^R$<ZnjhHHz&FcW5d=E1PRPkAK0@8SolIKlQiZ^9LjPe#V?hyalR+p2#UlnS87sC-g8|B6DDJ?)>798uCm&s3Q2*7Tf_b"
        b"Vr&NF8FqW=WRD=92eF_pNAhV-Of=`>jEVd|P6{P(3ET!<csr&NTCreEvb2*R2m(l$KoRHvku|~en=Naz_2J~0I&ooLHdr?VyQM^}"
        b"RdrywON1`_ACc~6%jIe`yd`koIt&p-ZmM8<`Qm3v)=SbuL|6+_&RPu*+N07)v6r9l9d>Q-;0P<jcw(wvkG~fjwFOain@>GcW#S;4"
        b"EP>4v!0IwjV}EMtcnMHYXsP1)#s!MG-|g4r&`}N{Ia4OY$wZ;d$Q>ULxKD&(h*qs{R+|75J5?4Z0*R~5d9a*K7@jhpu-d(i#Z}}v"
        b"zY<C>(*SPuW=}Di^$!9@Ah~3Cm}vk2UN%c7S$>&%00Gn%-ev#*{*j9>vBYQl0ssI200dcD"
    ),
    5: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;4wlAE?odUh>50@WUijo8U~UI+NWWo<3`IL#v>Ay<#LAb2%QWB(-ovK<56|MH+JNVFe-*e"
        b"Wb^@QqeLX_fo{91<%eC|TlImj7jZ7cR!q{oiDL}(Y*?T|5>9|>z4pwxPG=H(eRD<=6klB4gZHf7J)Bwc=R&|&YHO)1rc0J?K<g@y"
        b"s4bDv2Q@aGqyfod1?ryU>NNR11ul7BD9B)u6mYUrY2Y)1`KgPx$!~pbsV6avHYS1O9p4rYv4bdVrjoW%jQVoqymj|Y^RYSh#k^po"
        b"LO1Psg$!a@AoCE!9Ls(Z$rT0OResky+d8%DkILB*h!y>DAFlH!bI<PJ)IUTCg6==bmY;E&Id8kMZiwLB%+A$rtm5rHo)dQ3qi(cO"
        b"Zc-^tHi@l&!6Wjhav+54W3SnOxeOSu2SlW|eCyO_`i>A=Fc`x42BUk-sSCIo_gx;zbD`-<tmHZy4Ms_A<o-S*T&U&SQEfejzh$i@"
        b"8X_Wmj`LXy%+vMNV441p`603jm~uh2skZ2KE06v1${oSFtX&*S@>d~Gr0v8Qpsgd%%uhP>*zj{JfJM%xqV!42pvSUg?P28DKFsIH"
        b"z|HNlu0al4k!{sKeAQ@1zpR)R>h(%w|2xL}#HOAP3t5fXlo~$Rq-JRYlG$Do#{=P+C)Q)d`qnXOqHhq^B@^v<QQfQuB=+2+J=3DS"
        b"LGOEz$_=E5%IBw;30WfVDobIqR;;CH<^f8CuiS<}JH?mDwd@-v5`Tm=9Ds>@+_=lBV(zJ;hs7zRXMO4uo*UM&HrA08F*PlJU;kVe"
        b"+ClIA$ym>MwS2m1XLWitn8k@dx5UUpG`KVpU5stSehtMlPYfC&NY5-JeH9x|=m|}maD|X9?>>XIx!GVqkd)5Iv9!deK(6m9By{OI"
        b"k2Jnh9`D0pN?7cuQ#5bDB^Qnh<eZ|gg46b0)IO$Esp7{cEx-BBtIx<h`>EqgH;Sr^PEWE-gdj{eWOuivP*Zh=B0IBFl@P6gO%0^y"
        b"rb-Tt$I#iq^p!7%P4RtBdZhSvmn2!I(|}8=<>3C;s|JG-vE6)hszLNm+JY1xz*~vW=B``@)n6B1ZUOv{Bx8WEr`;LuA}dpM2MTcE"
        b"4Ko<Xy+$gI>cYL6fe<De)0Hd!-^<e$Y1}kzm%4r2LyBD^f<Em@a?7PNtD)b^@ixC!KpfeRdWii)+oQnZUZysL;f}3uS~TYI;2L2I"
        b"5-b_eJm@B5E6n`L=0{*^Z5NoyXEl%9$^w-^kO6hAt_(H&#q_$Az_<t>pW$?m5Wg;kMJ2*$14~KrZ9NRpQL4&xImBf5w#qFV&q!at"
        b"vcSBttizKk2`j?u!2-cPPs5OJr@7Bo_X$ns4LK3y?TAMFuQCRZ!~f|zy{`2;-wtX+{Wh+`d>etyCkkg3uQo14(T|h}_Ib)UCQiy_"
        b"Q(K=_VSn`uMMd~QZkjS@mR6omSoFiSLJo?#$w>#smPtFoW4Jxw=Mer6OR@biA9-fMLy;Z)*J^XHrTke{R>qx`wujYv8FeuVTNxaP"
        b"y>+J@mthnn!}4fd0*xUE_nb8yQIrzEYT^)AH3Zmr{05YGqLbU0kuD-;Y$mg<+gO!h(S05{KhaJr5%_^GKbB0IRNp8i%wY}`V=vdu"
        b"G_sqhVZDszUMX~9Lo1akr>(>b(o3F(;5O7fu4LbsFU)0HCid-e+UEDZAlb<5W`vI_@wNPPA4}SEqgil?!5`d8)(I27quHX3by2zQ"
        b"IGjRaWgp80W{0uNz};<H$P>y6hJV$bB>eMYfUr{2@PQdoPWojr(NxBhZSqJsH8s2VquTI7c6*enRdbtp5l4=`FUHc!hnUs5Cn3u="
        b"QU)&b;x%_|Tj<9uU3b2rZ%BQxq>?umgSgonAoWmR_>Fsj0r;>Pl@pAE(c6o~aAe?}8}v-@t_quRz8n8;lE18cdEf>qOKk18{De7@"
        b"A-c=t>k-QS>|2;x0i2BK61&aPLm~XO9eA_NNjg2~rb1dD{BzP!MKk&%(|zEgcNB}&V-R_hA+%qt=eC)Y?(hA+7|yv9zmuF0MpLHB"
        b"M7CKSz80Wyp(m*6E7iYs8Le<n(Qz2hU2ArtCsrIKg^ErmHJmQEyGCC*-0yY9phK<m;u)>Y=+dy`j6fky1l67zg|N2@LcX_IG#O^l"
        b"hJ=z8RlorjhGJ%tC49-l_?r0Vm@m}it!KD%S2g(4#t3S~7vzTmq=WJoTHg%nDxdRGdht{xl~(q)pmUyPtGl*9g*~e3MYp*LYU~vS"
        b"I#^%J7gy%c7t&?0-$qE6v*G)0*%i;|#e3;&p_vxaG9S88K*CD5EXo~%-@aE68raSxJ=*8^ZoVW(!+#mAG?tWjRql2B#+6d7UM57s"
        b"l6^H|QYu}5-(VG<!#<c40YK8;D1eKQSl4bazG!#?fyN9qzGIvlZVc#vdUJqh<WhAT#oP)zgr6#(t?<CuZ2HE}V*g{8#dpD)H<{z;"
        b"gi4+lg>0vqOgg3b;(M}&F<kQ-d$qSSj=}XR>*mwb_pD!S$@T~YQjk(?cw@>_Ta(7e-%`?y1$7@68Yg`v_|L!)m{O4LG2Y`azCa}c"
        b"`fGurb2dd=CY-}<b$WIJ*MVg)5TPmK+l+&E5BB9}*k#y0hPip@-GuU>x}Zybw;u`dSPQu}XJh}Af(HygWxvysZ$RMhb_%SV5@FSO"
        b"HD|X6M;67HQwRL+P|P0v(=DQ*7vLFG@)KuP@g-U>a9%zyKNh>dQ23<flfT;&mox*>wPXsyiRD7c2~ohZ14)5NF_p~rLK%vnrj6^H"
        b"{O5FWBlg87{Yf3#<b;o`7+t2^Ib>tiNTRb^ai!p()Bqynv9a52n4E{-E>;BUM1PjUz_0iQ#`P`jNDn4GRdA`S6F~+d#lT$v7vrl~"
        b"RZT?F<Gjsyl+{&!6n!PR74wY{ApQHVE;zne8pxGjErbS4(ZKmYt>K~Sw&bd5Sc6(LTU$c!d||^T%pTDYgVZ5#NJ(%?>3P{aZ;ZCO"
        b"q1~edM<+hO_bQYbp*gRvWkX+o7=(K6VNV+JJbZz^=HFSp_lPdPRL?%0yXnyUXTSmM2Csvuk~&XQT%)f`--Fs|B4ojSayt33qc%1G"
        b"*?VtCLe(t02|}a5S_s80$1zY3KWP9)K3IK6bpR*IvxC=cH9x}Dw9}*+vK!p-CYuzG?9Vw-aFc?psE4lQGw;|B0h6Hg@v2N;z+8Zm"
        b"&Rldu*PbP)#xt1{%MIyr0IwQ^exknPq&&tVd`)^y03!#&Nds~SaLo8nMyOdE%NQPp7KF3_Us2A<uu<w`D*L(p*mG&0_10UzcH~yl"
        b"yfxTyP8QPltEC9NRRLDxQyArcsevV|i8~cg=!Fn32h9HK+P#dctB#DAVIv}>Pm-b5$@BozHfj}e_k0(#uB}Ho;^ab<=d(!9C6c(U"
        b"c!Ejcrq0Fb-2C8%4uh8UtoIwCkBX|C2+Ojy*Jlk`i$id#APTD<ZHnJ(aky{Alwr>ugCS@{K*Wmn_jl><Clmu=+1}lHPAa*20Z=yW"
        b"7XwAwdrjd<GG7l}q&W{s(<Q3^w>268V&!&m2kk)r5ea3)`l}UE1Yb{Ni=jmt(W9?!Zek}s6Zzl%I}*3X%_?&T!T-kyTzsg7HdCqQ"
        b"v^Iz2b;~2*!Azd!{DO-c7`dXpKEQr!@~9&st(qs&7+k(L6?*$i*%+>5@onlw_X>LD&g_Llb#}5NN@gG+!33DNIvtv8g?5!~F|ik4"
        b"c8a7F`@VDy@p0{pfB*mh@-u864u!bC00GJt!(spci`6Z&vBYQl0ssI200dcD"
    ),
    2: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;4vEuNL>Iuh>50@WUijo8U~UI+NWWo<3`IL#v>Ay<#LAb2%QWB(-ovK<56|MH+JNVFe--W"
        b"W>Py=5VZaE>8r9AmtMNVpQGzZyN)is79f;eT<Wa7MS96GFD$6h=(?9uB?r!3f#nsz8Yp*`J;pHLFAgKsJVdGRLfn?$qdC=1iBd!s"
        b"NQfl#%}CgzZ@+azxAx%EEoX2^9&U-8KUJi61z)cnY`~O-mcNff-dpr!1#d3&tY7LCK+%9Wsz%pmEm;PvawMS&h$GpK#_6dNzH3gk"
        b"i|$Bi`uhQZUpV(uiINVjkX`M3l3eQ@R2DRZ8=;(2W~lWieCC%veb*#L^2#NF6D7Kt6*LhelZPBd#ri3_mU4qvgaePlB7b?@yOqlL"
        b"0xCd23AmP9ovb1BQMbE4)>e-^l_!R6n+Du_(b6=Q<4*fInjdbUm}Q~Xoo!T7RRf+jkAmh`9BX`MwB)@xA3~Eu^k6q+&5rNDDAq+$"
        b">K&2k6F3$l{Q~`jkp9{kU>%qs$sQ8!bPJdeY#Chfd3V48_$+Gt)CM6lqtI?J`tCMAOO7PXI4?-16l-KV5Qw|wFuMw0!cr%2ofey)"
        b"u8aQk{f;XQk&=uOQnop-Q0%N-HHc;Ap+NWZx;~<GQEKta;gB=USejR=DK90+jMBOeu|xpHvQYl|tw^6Cux3MP%#5nLl(1Y+wUFV)"
        b"&$1H`LoI?ec3yCCgi7a158z21)0FP3CWSyHrM>mmd!*=riJkEC1Qz=*XZ{xCOdIU_{P(a5b$m3W3JVC+YTlszyaW{S@%g+qpQsZ>"
        b"nkhC=ENEIT$V4!TCi_{KVr&EuaWp~ME_j&td$7Kw5lO}=AkmeST_J)u3)`Eb9>;EkhrAhwVWtv|aPq557-UFd7wuxHs#a_;)0I&6"
        b"oYUYlRBM*%qxndJEO3$K^JEd?b5P_gOz&HIJt?W)u84=Bt7QJ5jkM?nCsbQ}|H$7o`9-y9NQ@g->lG3&;S`YqcZHJ}A3krnMaW$G"
        b"TbZOKE9)vDRey8%jiLB8q1OP0twCzKG(<$XA94}P{q94rMHJtYeW?6{p);R}#(N1)vJU&v0S7LB>cJQu>N+4^q2NC2knm4vClMyX"
        b"IqXeH9Y>m4_b4pe3*Td*;Ln&a(91)G*kd`Lw7~#HVgoW|ZWb#AKeSVh(zOEP7AqfG$BKyi9Kwfz>Ex}YyLJ$aMskfuYr+>W&4XfC"
        b"7Ec_w5_KSg!a$YMOW0P6ZuO$~l?`$YWoD;n`#b?FhIvEKwMV%Q&#jbtH6a>Lt<Rm>Ua)5#qa?8P3@N_|lt6d{Ng1g<iFAC3P%M+a"
        b"?VQJ+8Gav{x||W={5Q7x;lc}y3F{XXIX?bUfX#SHg(gNRml8`ph78x(gV_11ZD|$ReqP23k)F(qi)EG^H4bi}!fx75-{-;fr%`;l"
        b"it#FXGjx4ew^t!5nS_u>i}jkmtxoTadq{@bL5|D{X41sudoum_n$0S&HnS_NDw4%JIz8(;8KSrr+l97QNH<(#Sa;@h`BGy}$0r5a"
        b"yZMPE1!=dxIP^qT0NG;%)YGFr^bN>sy5ZXSt{o?WijT6d6gz9bEr%u&qC{*;7?RXR!a_-vzlzBJeyls=xj~kF`VLGKQ)+3`r3b5Y"
        b"5e&UB$-)ZgE8#33q0<e{CL<X9oJ%;`{b436@4{o{Y(1ZC;GbqM?P;s|UOhlxY6wI+CLrs}SRHQA*c59vI!o6h<dkr3qKuR)Bz#h`"
        b"qS*63!Bh7Bq&=%FQrtMF-{Nf`yZQRN(#TLrwE!P#owF@-l`lc+0BO{|j>Gy@Dis0fVtgNgIqBYrzd|>LkXwiV%?XwFL{7{9B|Eo%"
        b"Mv5H3T%4g8Z=e;PAyWdic|(dykfg*vNXPpyHK;TL@x(JMo*RDd3_5H0cPm9%FO=ap@@XcIxMxZ4$o1om99cvJ>nQh?u17o?3hD@n"
        b"UL(c<l`_cC=kV`Ek9YL)(VxrEzqcUn|F#b)7ES%NRp#|A7bmXt5>@akVVb15{?6Ztxr7Fm3K5H48pT^+m0OO2n`~MV%Y^-_DaSS1"
        b"Hg61Lh7r;ZqprZ<7Bk_i?-0H9ieVIfDdJp2%pD{hkoX13VO=1DL~x%ok(Rp8>9-iWQ?szsfWvb>L2KZ`7Wxn^TvL*)R2G{JuNOaK"
        b"wY9g7d)SrjGqE3tO1C1^)3#t<ai;8vSJc1>Ki+_E{6C-*)$AAju`z>Gb%Ywe_^AAxq+RHA?$|8~P+QttRSZ85j$F%*E=DM#fmWKS"
        b"Yq5wO7o!N%iSXyA+d_B2nE%^6GUH@NFsfCZ{)d=-w&|CTIfw{#nfn6+hPnGruwqefU9}mDc_g6`0n>WIjO4dN3xhRQad$Fd%$Y*q"
        b";dQXelSaiodyzy&46Cf1x?9pW19WP0O&2cO>FBY*`(|u3E42`F{@f!`^4_KSZ!1H_V9H!qqiDwrA3TQ*H7AjXOO<X_8QY3-*Fg)="
        b"^-&}%!I)t{Dc9h){0d;Tt*iAJlX?gDMY8je)$r7U8iR1(re;oc{rg`vM)UiaK)!q2i|<Om-cn3oP#j><Dt@||RP(75-+n&NfiPm7"
        b"c=tGCkdr<+{>H|guARJ;NBUX3FK+*9VIxS|GWR_=vVA$069_1^yBc-BGwCEAU?=96uG#o_a^@6QB0^?3X`q{BZ{;5-O38M$=8te<"
        b"t=_fdn~nttJgQGX`?-h&!*WwR-@<71u|7^!!*{*zK-)ly^QEL}*|+#`PKX5Bs2DIrOArG>i5$b?aNc;F#N90;aboLu2oB}mPJ?+U"
        b"bIfoti~rOI`zj~`=KdOJ9K$Q6cR%vBl);UZVXpk}O=0SqnsI|G9s;faOy2-AxD)V=n;L<^q9+(F??x8-TU#x4VkD$IPb=p%;6fK?"
        b"o?B$Z-=m}zWHJPODk2?H&)wQ{W7VYZJd^KrLC|N$60hY~4l71wBJue!B3+n}z!k2Hpx1K|J#8FAf}@ciRDvg>;sIxjkM0Wby0;eZ"
        b"l@cOhy+#poH(!mBA=SMP7&*9_Fbvm0=4Yf$6orUt+gLV3NmULfpTZ?{ki#}i2y3v<S8~5A%lyN_`>VmS)p&#ylakDo+X`ox5ChL+"
        b"YNF}4UXAd~Fb>(#Ih`kLaRlB#Kyt0S^&a6$xSv-<)d+~YSTKnT=%n6MhJK&y%p*8ho|U`LQW=|6Bi2)Xvuo*4u`|9maO`VN3+r=U"
        b"x(513$P?LWhQYm1?x)_}q?SBi#P+wXC2HZ^2Hx?E@Gnq`ewVN!lJxnR2q$$Qc-0QzsBKL-yZyZI2BPCWFbDS}cU+|AGR^>WY59a{"
        b"oQFDoQFf`oGL;Tj3R`s#=E~>f(UOm5)3YKn18(df$-Qbb`p!EWbMQg3=%JievrmU+xT!-57AVE=luD>nPgke8vVvq&^IV`hLX0jA"
        b"AYSccWhDZH*P>9(ET`5qxIDB-&g5$CssmF-M2uyYtme<I^^!uqncf*g{y0`z4~_z_GmpS+;}n$kcwm=RDz6$x^-&3~np9CG>)KgK"
        b"n=zY$M2hs?JuIN(2rtB#66Kz;Sq|Gm92(pus^wk!BfBc2r@IND>-S_p=S3GVM6P!OEA|ZHU$Z^Dm%5MV2mUD%|CYpubK=X2T9X$m"
        b"L#q=bo@ICy4#y{^dZdNLaD=Y^6{PphXxk%=*)5URMQOA<*Jlu6tt<6Hz||3-rfC>+M-~Be);D$KM*zoy%xLI62v-7xk+el_k97xI"
        b"30}HP5+&8-;xJy*E(C0pj4uw)M82D-B3B^3wnXYY87<c_Fu5WCoVhA&j<}fs00HC{oMHd~Ij-d$vBYQl0ssI200dcD"
    ),
}


PROBLEM = "P0172"
RETIRED_OPTIONS = {}


if __name__ == "__main__":
    import importlib.util
    import sys
    from pathlib import Path

    path = Path(__file__).resolve().parents[3] / "tools" / "generators" / "structured.py"
    spec = importlib.util.spec_from_file_location("ortopia_structured", path)
    shared = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(shared)
    shared.main(sys.modules[__name__])
