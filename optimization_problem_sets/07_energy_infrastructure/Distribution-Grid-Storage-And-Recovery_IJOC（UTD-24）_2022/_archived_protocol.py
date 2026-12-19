#!/usr/bin/env python3
"""Standalone parameterized benchmark generator, optional native solver, and checker.

Default generation uses Python's standard library only. It constructs fresh data,
checks a complete feasible witness, then exports answer-free business inputs.
Gurobi is used only with --solve. Run --extract-source DIR to inspect the exact,
SHA-256-verified reviewed source files embedded below (not a fixture archive).
"""
import argparse
import base64
import copy
import hashlib
import importlib.util
import json
import math
from pathlib import Path, PurePosixPath
import subprocess
import sys
import tempfile
import zlib

PAPER = 6
SOURCE_SHA256 = {'04_instance_generator.py': '4b2cff0a4cffddcf4b1858d37e83f8999ee5b601e4ab21547c3352f6a91d7c3b', '05_solver.py': '16f130cbc9d7097fbce932baea60a5788d61f0e20dc9d8d243000325448ea93f', 'check_feasibility.py': '26dce2285901c428b48e61baf95d916c60babc0645518ec3fde3d71c55a9b286', 'paper06_equations.py': 'fba60b7727b192672faab09af7e52d77d290dabea163d525f8c61a50b96f2be7', 'row_values.py': '7ec925045944c4b7f1940064874ad7969ec76c827d14eba0bcc521e69615e38a', '02_mathematical_model.tex': '21bd23635431b49308f7ca8882a8087c67bc69744489b1d36627ee0ad8e34da2'}
_BUNDLE = 'c-pkRS##pdvM&5z*6luVLITs>IuYl>VCKPQ5<)jSK(d*HP+Qmx-=F{T$*Ph{LfC%SUgyHyHb^yQWj;C9|MxGW^xyl%as5jFY`jJA-}{6A8vO6$>-k^*=U+~9^f@ovM|V~+=B4x6D-V|aN%iD6%-?gTV=QKa*maCSEjXKA$v(|zgZKH&4_-@+qgOK5esdMiXXe!_2gmv5e4IO@gWt41m#u;IG>kmo83bOlv0aoJp=%%M`%bu+Jy`wPLwPU@J{;#5x-;wOI-|?0=x4obo<IH4DDukHc<uxnZ*Q*`<vzaKxHCUmhR5BqG%%Ml`@?V1J1e8>v<AVvJc^d3hrh3eYc89o)pBoN{ieNZH%)WdLVKgNTbi!u|Ic}8O>-SZ^GkKNa0VCOsnT4nkKU|NrZEQXx-}eyJf5pR>s;O0fWPmC$L7N6T>Y9!ZPT2_)sJP#jF$UGO#OViO*?MaR_CsmiyCj>IX10T@VN{#pVM4}kjA-t8yel$;NkC!eLgN`6|Y@$J&*RqDIYgZlh&z;wO()Mv(suAnp>yTc^z)5rc-La)7;IaZT<G2jPsja`E9pM^{z)_3*1t}Lz@%vyX7@3!wJrxw0_~-KGzmAKb{$bx7TYuru95{X64kYpI=|gkMD2ebKeP%r=DZPlSbvYH$Gb8yZZ5MOw)Qax}D&BpuJkpOZM-<)8M#tjCVJ%e)q>mgT^DrP^WgS-%fL|Tb73_zh%C9wR0I`oR>zQeywUyUuIW~=i-bXuuj2pKl(kNog=qY30#^N*8KI_SYy4Mrv2fz@@qRV=lh6gf%<6vxn1jIPtCX2Qis=NIcpe;=3u?7RclTuuwH5G^KfK2;bXG4u6d4@fuQesiT1kgzbzc|O5+d3T+AK)9*N(Nef7IoLsS2o)@^R7b{DfKKZeGeU8S)Fe`zmPosH|cd+S1LK=c*lpMCB%PAk8W8(U*YKWBr^>F@rmV>yk}KbUj<=W`xwa~|t+uIJ`l|G}Ia|G_yA#GE(lA;z$vd3EiFOZT!K>3<X55^t-oY?H@iIoo!=@4xx8HyWS4c59R$)3jHsD%#w=*=LV<-;DageD*K4i@6bf8<%dQ!}HYk_<hz8{ZGZ(&~v;0#5e*uj<HknUq=lwSDZn&%(Q*v-!EsQH)-JSz0*7g-nh!o+vCSQt<Qd0?ySK}Z)w4c9XhiwlXgt+(U~4ydzn3O72TP1h68U;@9*v3UfFzeiNDCcwDaS7%cgyHnw_;59<Oh<71Ee;>)_|-+xngs{IAAwz8S~3XdLzbz&O?g<Cw1Oz>4G;X5zdUVjt}DX7054`*v+kpShnN$r$P@%G1JR^DQkzk`};kH%ya`PxRN0{Tj)Pu~`wHo8E}z7rpc5*RuOR5Ayrp=Kar)#jc%JPK)GhIX*8!ljTFV6@l+S7M$cc{3ZLN^$uS98?ol?mi;yl9xl20-par4=ld?_oA#5?S0nbC>ow#j$q%$I=We{yo(GuwJg9gs_W38{XpoF*p7UerlU)9GeU>e;K7DyMeN*sY!Iv7|eBZdV>%rT6^FQB<rIYK+wl<l5u=YRbC#C0#py%CL@HWC7B=>*~w7<>l-{ai(V-s@?X*{QYo5nZEo_}hXAeHq38=CV_$A^PYI)f2o2F7jlcSzrb5=U&R$7N|0ENhR4{w4s9Z7m!(pwHLz^NF^+&<)&L7CW|UBVJ3VNqBbVuRFEs8n|XLGXwh0aE#%OXteC@1H+}UcAC+f`()ztckGi-Yr=d-VKd;U+VG>@7##>_0)Jl!pPsx{=hNQ<*V+$+OHG>pX4#ys7{Bj>Jz;h+51M=TseS5i=g0n}PCxyq-DDh0yvH|b><8EB6HZzOv<9XZc7kO%TzRDd;jYGIG5fP}!_Mb&Omm?2iElp8d}z(4zku!Mdz-L)<u}ogNi;%hTe0-dQ`|=TuqPQ<9=(l#2Tbs`j>4u^w{bqq9qRW&=cw5*+AWeTbVjK!vpX?qzlj!Vj~a#<T73uYj1o+dthta=FJk@7lT)I08<q6?vcTU7=Eaz5XYQkm{UClwax8iqA9XrwLY6xv$W4W*>ml)&jlimBK3f_2On8d;ALc6da_n0#OrITkH~4rh4c4@u*SDGbwg@ug({XaV*f6F)^;*QQ&GXi6T1KyVAh2b`{&*L6_L1P7By0FQZXfBh!++T|@UY4*=_h|SpmW&rEbkk<Z{m6T>|@?U&v<9D|Fc?_ZKF4{_PyDf&S&t8&Jc7cn(K7sGo1+fTM#WlS95C*tMTkX(v|xu^ts@}y;QeEBXnk%R@O^evw6w-pteY^2BgdNW1JzmzE<WejE5`Itv(261l~o`V~O-Kr&Drg8Jhi|xlBlB`wN|oc*bV|P4ay2>Q^Ll-yBV5nTqai<vy^pj;UN=IY;OYljQf~sarOV`ro8a5iV5i7T`O_Ot9<Ec;nFW8&<ss{!TPPXGxQXosE=-Kb`aW=X0)WbFS-iKIi6q{=u9_|G_zL#hed^X+z;^V2${Y;_MWAbf4<SVIV)Z)ALBrIATmDJ)4z}MS2Y5K*7_Caq)g6aUgU8jKR#}zMty|?}g)?8b8z>zFfN?r^6iWK<uNG*T?>5J(lZ|>R9GljyuuiqTaM4f7f`SV-E8BySTv`Q=wltl0P>`pWqJ~rn$HhUw*CA_=!$4s+l!~^S>BNc(Y!YZ`Ui7>!sTR`1f9Gc!aD{__IxWOL~XhHLx!JH+y$S&-jwQ)?eyfiq6G)9a9->-{^;$9@6>#{h#WKU+m{XVpOL^a;j-xNKSpYPNIVy`s1SgGol~raChJT5A6S6#b14rp(K-H+P9$HAlWY0RXaZ^=EnEAb))BV>-O;dx|PMcCHlkGWIa#No^gD&rERB9n3mpg%EKI;-P(k{r?a!Nv1mG$;IEo3DRQ=LWmhnvbM=3y%X~ForORk`Iz_ANWvhCalWya{c1Z23xsyEGxXwt^`+hVI)&p;3Ps7@Lzdlkw+E%4*>kHYc)8?kyAwBUwuoqUYFX(cae#{^BlhX4^(sRy^dCu7}&pDglIcM{u{s>R@YyWc^_Z*Ga6Mv_*kbHG+NnJtmTeKlC^Y`akYd_S^&_=b-c!hP7+~@yfEw6Gdu?J~;M5Eu^7ao%Fv7aMr4<`(Jz-K4o&-4uKb94QB<g8D`H@6Gw!*$lA^V&i;WgVAv*pRXJwcXV9NcujjCo=Z8f!|w$Pv7ZmN&mdKj(r8zruXsrmh=Vao1bm)Y0^c3^@-LDzx0Rn04s)Wxgb5D`_x%?#}6yfUME;Ek6e>n@<=Zv-J$H#=hSwhi&`7#x;!>|o^*r~@ze_Gt|qOOoKNG!tqDCqv{%L2u>LCaRP#D7*&nnv(egxeLvtmbOZwWG=yUhcuG_Lrn|QS!&G%>OcMaY6(+hXNO&_FBn{Jc!mS6PjXV0l#NatA3_d!g&yplY>4@f7W^S2MK7%%NRWbUrFsWzA8w$g(lFB}*>XMi&s6xbZ1<>v9wpVcFxoi*t#B)g3j=}pF>_PB#D<s}&Ih>jvpj)!<kL~YalV6R=`ecTqtOYc)Z&IoI1`mI6aLRaH)Bsv`Qq^Vp#*g`<JSHB6G#`tJ1O=^E{e_$=VmTf%4meM$~Z0WZQi_XM`F#zbk)j1N*`+#mo^l1?<@I2TBh+Z`N*8S)0yv?iPIYfh_S!27XRZojnaD`oi#u&IwjBmZBb$~5mCH8>nnDjsUgVta8@`%6Ex_&H6BQdv`dF{bp)%cm-)u~kpmo+}nkME4arO;t{jc^X!J?XXO{tC7OpJ~0a6}~{CYuan#cd!xdmrbkeUE>v<%XioDBd;`Ffp?IuJL-_GJl!)bUfr=t=cx~!I`(Ha&gjKWZ7(5gEVLij9__=3Xq(<yV=V0^@zYsAnB*kag8h<2*Cx?=e>JD`kvT^#qC0NiT)&R18+!IYvXSV`3h7J-r0-v!>CAv$yuHxtm-{~}djGh@x;muOx7e2oU!}ogm;O=o<2iOj`@ueCjFt7ylD!pl9{nEkd0mmtZu6Mkeel5RN&7Y*pTu~ZBN{LEoZI{)S$0i$lCWXXUUy7+c4#d|Wm@ldrrQ?V%R*X*6V6Vzk&`tUU1+y^-aPKIy5*4P><j)Ez~<#{svGuYUrv(Wtg*M7*YV?SF(z5e{3zSbXk6G1W5dFBW`~{Pp}glf%h(^9n>)if?7#+iCAx`VTU_o5$2AY&GklJTS6%&9Cz^+f=T`#1<r6)`Vh_vJ0Q{5fCHn^TM{)<eP}moF@9{l&7WRhM680EP|LD|i$L(Hd{>+P3t4<^5FSMoq9Q0*p^nsn)r?lS=Xx`v?UU*#vEzo?OTRX&ar>54)+6w#Q1IecO%GJ+CZ4}~+3A&-rz*ocFz4_IO<~QHmn_uUP`L)&jNPimPj6{%cko~kjxjiI)cY{A4)cf(WG*B{v=}@*;p*A+j-1tmSj~?kwwD&tnZxPlp;}du?J^1-k969pd#>3xO2N54o-)Uzk8yn$hG9T?f#cF@@z7M?(TALy7i`NY3OoQ)OdwnlD&GxQCeAJz}uw6&g$Cmig)`x9xe7he4zYiH(NZU2Z(t$xVMDlcWl{`nB3CUYL;-&MMNwV3#5I?6mWNp|ahXUfEzhtZn?X`WRd1*fVv*zm_{sMnOTj2e)MzlWQv-H11SVmwIk`WE?yb{*YoteDXG~NsG*Kh&3tndrumJ@wK{!eU=_THQgopywIkbI)^N_bP*gvRH&kWU8jEx}8e=Mt|Zxks2~n)3S@uttTj+v7pet+zLSLtj*T-JQhLwlCYpya*RU?tphYB=-o1@jg18Bj|^C(h=CQi!qLOzz`m<9ri`n+u_eF?P95a;CCMHvg`-mM$kRc)yZ|*tNGr7t>Vf!v^9YJndPfb7*fR8(D-X>4L2NT!ge>ztx?vuO1c7k$Z8B%*nnssvpRZfz<yxT>)GEb-l^Xo>-{}W_?Y0mgsrI`I)9lxeWvp`4XBS`8uS0VA^I{s$qQV<3Utmvt0&q+I=A2z>w$f-4qXuwqi9pZO4v7&<+L|Gtpj~-fHvt25hk`TZh3dqZ~^g3#OeeFoh2HZe-Jbv=Ffh?r$cUUaDE?%cU7Tl0AmxMvC8-!z5!rEI)iJD^8zl$cz1Q4>#e`_j5B9wIy&ZmB_4jFvGE#6OtB?QZwOvt@97+Gf$iqyo#Z1^j9I*oep1^8+7muE!oaTcxau}nSvqMB;Nz`fp4wWiy%zWa;m4YJl6$YMRdu^84-A@{*Qr^_{N`pQMmseAwOcdkYz%PD7_)*`(wHjAJJ2_4!_SHBR=v#*Ja@}F>r=z((U@LKUfkEt^_=MqXBjwpbb*YU6Yqi_)89{zshnfkAjU_$P~)Qp=uh-XG}t)pdY9or%7e?&IS%Zy0UOOOPg`{EOegid{JO=DQ^|jWBX~T$cOt&J7uX^7AJQJFHhwD~=<`=TRM9q`O>A|_KH96Nw&cWLMr)tq$KdLP_9@Y)_OxClfh(|AnYcIRbuK+aG%+@>pm%!C5ZIFNM@!&|oZd)Szi|bY@6>sp)`Y!@W}uH$%;k*u@CH26-V<+M&xK6d`Yg8uulGt8>9B)9&?Ecfc+H9b2L(De@u|U<<n0F7L7mYt&M37{>m9H!cP22M^wma72lNAdNbw-}j#+mBMn>!+(e;4(VVx2FG|1vLXwKEf`aj_Tq{D8YmwIKQ3(`+qsY585T|zG^cZgq|*D2-&_Cw5OfHM^6avXj_=(hfh){pct;2g$$dk=m=>T{s%8l*GPUZ-~KSo2j8R#~g_1D#R*zRI4Z9sH2WFN1fkh%saxvz6#Rq^A=vPkc+~QK~mS9+aHum4zG@GDFBE)*CO}hl<BRA1SU&b$8-@g9Bn_-7!C}*;>z93=PR+T6drHf7p?dcA82yS-PBpE_<TA;qfc`s6J+4GpGWeY>1b9LI))Nc7^WIRr*<N^o4B@w!mT0bH`g7A;y0GoU;#?FkVyasn7w%=g>Q8zdyW^)axO4ox#bK<0Ty?QaTXPF!3nTy<rEa0e1~Z-^QLk?tF1>BF2BWyk4yf_18e0GtN8dbrr;>Dmkiu_d&9k_^aZ(u$KfRp9o*FErN7^((#r4PCV-3aZD=n%M<j0Whv1c5B+c$fgim>-jkdXdJwly>j6DHFa#!oZ9wo|m*x)qoSqGdJz8w1ib>Wf-HvEz#N%t%Ru_^z$KH5#@oT%pr!M<OOv#7OIz%O8TNTqGeEoG{vmh+UIt=wm{FeIzE);x{<Z)u>bD<}!g<UP-LoDByd+Q^$XRvI=eiE+?gpDACp415t-vXMX{RM9RWV;D?Jn`ID=5NAw_<X5;EU9hKP7>1tn-};uV!)vjmq!|ZU>-^BN!zD>F3TK)P=Ou@S*GCwNgs)RQKddA#PdJt%$14f9l!_Mv`)nHHY5WH(*wT{F4<cK>we>E2{cRX67AH1^$gyVn|B6?nLxaf(xHgPI!yB%KS6uL&p5DuF`Y|UXJ30YA%jU@T0;&X&d6!Rut%lwBg!WUU9c>0hc9jBgbgCM$X0HiEtXjg=tn%JH154sjpsy<!q!`l<XNCIOZ33@II+&WkAz7U)Shk=&B<I|8|-mn6W#3CenFV-M6#9bO41G;)4rH&N3CUIl(KrO<PFeE7KsgyWG2?NWS)rb*!G<AKcCOLv?;_HyMc^*fj-MQ1SI==wFI}K-FV6KP2VY!nK~blc6>d@;6;~jbk;~_pLAM0!M;XwO#04YpLp*0mXe*c=ENIJ!VqkaB%Ua6kI++?UmRXZezM(x_#$#72DJ9xNsm{`#s#IHH()>iaAza*_e8wiaF9pP_;Yz1udk55oHtNYc>_`gi1-khQ(#(MYV*Z8!api(vt{^O|D1(?+=Ol9H`-)-g=2b*u^LAe&vF|df*gtcSv*%;=Va9}CzJBA>&L8&vd_d1{exc%Jff9w(HedT-={0vuXu~r0Q(udUi;_e%(T9WpJ7|~%r&|x=09k71$g{@&VH`b`OO)qIDwNxe9SGa2_(w#G>nflZY$jf;WIiu-OZ8MRX*wL0s9c{%IZ!+|0k>y_LY4F@)Bo6p5wtM<QU0~z4RLpy*;cZsck!!JWJ`YY$Nxe^UZ<}{%#grAfp!Y920$$taOR~0{Ew{x?h9z9?9?OQg)iGYoz0U;22L^@)IG$GUxXw?8@nxku)#pye8=!JTfS>A6WgG@@0&^j?KvO#{`G<W?B6e7{Qlzb!ihTi*a$R##-4N2um~O!kT%6!QIkI`Ny#T#2bOn25X<OJllG9bK*CQ)h-g}lsQjo2V1aPg5NMete(OJ#B*5AfG^0H*Q%-d1Ws9&&XonNsmFYtcv!RXplq!iyT^7X=BcnvG7ko?n}aX&T0)N<9TMCi<__E=@JQW_T>6YK`#HfvvlFoCp}&8CFAV#50MDekLne?eR#`JImUaLdZ>)GH@%kbAub%2B;0F)3vGO2|87$)r1&op0naRGGxx=|-OFm0q`r*&ufv`V5z~<+f_hP?09?qNFIMe>G4U)0uT<qN%G4}GiY&^n~amvxp8fSv(P}xme1Hu^oN5Q(W&ht-V+hI3GY$wO=O5N6P{sBhOY2rjQ3q6!+iSQMDCeGV1XB*b+y?Z+6vCsGo`U}Z&$lTI7(SI19Xf}G<voY--e9@3?B)bNN+AqzPK<C(oO=So9uWS$<#6UQ9Y7Zbe>9z!ZB|dUk%mxQ(zmz^r@V>@Q$F5n~seA?SX$SBtKsRL{JDnr;brD^G4r1^T%$ISZoVT0kEA$=4DeQ#8UrX4F&eFxFGvkg$j4W)e)bAF0Fl-0HSCsNbVM{gBHEnfF8EdO(wkGt>VW{QWS$)m_>esw{?2;aHuHK13|M0o`q=zk)ZMimz7P>zy#cH4r#!rX`AZ+uy-Q+liPxc$C_r?4(z9rc6MU1+oZ1JmC+IzzAJ0E%xVIGC|l|RF~D7_-Fja=d1Bz|;ZT*<z<$6XSertCZu;|xC$wM}#cT^77DqOts073=63*^$`N!S`T~B}^@B4$y^ICu&5?tjvK-N@5+-*aeoK7oYPDRBQosJ(7>j74#?gF0iJEV>rRr?6>-gPk(@q<ZV-g*MQ%);He5<&k0w6S9UlK=9stR39Px3etmIXi9f>@PI^)eHn0J$E9s8oLc1KbI}CBgI<4xP-$-aj_xF&TwKnq^&8Nw_9pr+t_wm}@u@ACuOvrfB)ob3nUrYUNeyI@&Ib$l@F0BLUaN!VRVtP;GhLW6#GMyVk@B(SG1kTUsu4m{F5zDG3`!7DEpH}*20`~XQGoi=<;j!&RYyrtA*kvT&6M4Y}d=a{QZAf@`_=T?)&k;^*0rPb59pM`~Q*w`9TT<5(aT>|IdXAV^zCDtgB!2_8vE_8d%>H2Cd*U1)mqK6OLZ^m&<-KtF(ne8*4gos^<7-V9*%8gJIeurR`{YRW^4T>7rW1Pi2XcQ|k0Y5(Z8BdjiV>LR?5^S*3VUU5=F;2-Dh}uh9YCCkiWVcFJyRR)o$@G=5#3gSE}Y3l7V*Qq)-;m#B8eT?ufQ=Vv>!@Fe%|V8)jh2-?C6H%Jvl$$>BfE{eAgnMLC~w_YfW<^c7m3;UFA;<beoN`9TJ^263j1kXo=Y+76QH9#2_(kK*yFC92he<_6M0$1-{)7F&3?3wYRNnF=PIEA=cw4?Og)T>Ul*udR1~D7t8gF=6Vu($(Q_Pt@WvFZ1g$K>QIv*(%;^yYIq^t-y2&$eAdOhiusH0^zY~RhZ+9JIrnX?Utmdz1CzK&<nL$ViyNnvdY<*$x_mbfai7ES!})$5d^RqSp1t%~_mjN8Hq7K1Df>?*&q%}%BhLtVYr>96`z5fQ)B{84G(sMAn(nPkXl8TmAfs;L^{~!}n<H9B990I7g(`kY#3Lm3+%U!LNgf*P!?f4J7IDbd8>sn-FChC_Jw|M{{#mb4P1c}I@=n_JlR5>RvJt-qw{72kR*zrpT-)0Eine7ArT&?oOL_CTS^W9<&hxOXB>8Dctf|qtW@wH0U0bsy_-hgSCF)WLo#cj|u1rsXI+M~qz;TPJ9)`B}-`JDfK=;k9uX$dK_4V`gih2<f(wlD1(z&4SMP0-g2g6v}M~G()?&iHMX7g|8E6V0~aPIf9D7N5~jV-A9sUG=t&Vj`5#7neXZH}FelQ!WCbQtSrc}ZbBJ8V{=En|(+HvFHr@ePgSX~7MIjmF&3eyo8Fyb|I1klJJaP9Wlt;UCQDO-e@^?(GU}-tzn(pufNF8Q&OLzhFbdQFe)N9dc43pVvveEb#Ll7~>58q-L|1@k1fw57;u`KQ~yOlv(d)nMyiH(K#@B;TN@D_R7X*%2@ax+LBTpZ~OxuZwel-)uCbE5BnbW?yRA({e{O$JX^#U!;f77J_L@cNPS1@LxIE=q^Ij~RU$@%WxTS96E8Um8()eACxj)Iv-+w({;54VM^~BH{(pYfoR-jm3-gg$4L*k)!^C;V-<&gBoZCCLAuny`&Kdja{WKmR6!xx;R`2FMpBk|qDr4CR7or|V|B~oJyEHEK7Dqsj^K&{i`$dGVFLKvOM-_gOByU&wb}AUt>~zDs<r)-X>~x)T7$eR1KD}d%ZaAtW_ON_?ClkI^@Zri<#9`ZO!UU<VAaja+X%j>Y4192H#25)5e@V`X^{fTQ$#9;3ikS&_fY^Iu<1m1ZSLi1p-te?L_9pd{(4n|J6Sarbm|&|Ro)!rmDEQDYEbGPe(|2d)aXx-L3*FGJz*f7EHcvVSCpwE;p*yuzJVhY=+X9m%@edEHTs}2pEBNFv57GfX+VykbgB}Rq(|fc&=N)48h)&Ck8DbiP7`Xyd#L1NcI$yNr%~8;9)OU$5b6hPgOU$1Fg{f66yo^CXOh+)sTEYKI^hJ7`@;B`TUn1HoNuRF6c@)(4Ak7y~+aftVm39l4{T2R`Ib}OviS}^@8_k2xj}jjp#|t=v{p$=oophi}qN`ttuU|M;Qlk|Si;nXInSA%m{NuV_?AtL#p4y9@Ji{?KUYYPq&82g0KlrU<MD$>>4a>~hu)ts1s!oE)fto5@)Cr`Wxun?_`AjiCQT+^RoB1joOZ|U3mI7Z%{pVu|eu9C%ssT3oq6XN#{oy)H)3=G4qiy;5xJWh^)Sr^FdC=_K<;(xjZz^(50?yq`YZa6lv~~llUpwsyvj(rN(Qm?~t2dcbZEJCGFB8JIjr^Id%IA!KKqKzx|IJt$|9mXBG*Xl&{)G=THs<9tZ|+{5lHBJUlSSiHd4(dEwjt$|#0+gw(`X8v`Nc_oKfgGE_+8gaYMg(m+B3N}kZkAc{J)B#_1!<G^<rM+kPKU(hJY>k(QG7WAG*K&gPIR!wl3aR_3N<LG8g@{Xa=gEGtm{t(%Yhjoburp#GIfe1^d6J*_sqz)Q%v!EwZf?<eYv<H!=_4OS;i&iS*TcIKF^u)-)cR*3lze9wl?FolZ_mqajfXX{z*koHy}ae9Y}r+;5z%-VbVGNP5}p`Mb7?Yq&SA@fYJ7e>JZ9566|zaadTRDac?V#E-Hsr~eOdekX~0a%E1*Ee&UFril+d7Z)Jx?MXbseozs$kz8e`)^a*K>v`#jdZD`>Fh)z+uSGmGVZy{`(A8wOX2ZDfxof03#+mQN3NN!A`U)EKN^XViytUPpbi1{m>cNORyt4i*bXeHkVXw#U>@!h1vx-5^=)I`DBjRxRyd<_xTdSuu9>zbZ`&48nkv1~xrvA}H$1lOY-4Zn#l+KWsDT!_&V%Eg^rI<zd9z(>T*x&;KJ4o5ZJ_hL%74bG~BRl^X2dTOuIV_aRdl7ji<5W&A%dF3Fj0g5KQ<q8BjY#lDYZ$&bH1~`@i}2RHc$2$2qy6vVBiJ{synev(P;475uv^2wT)VYh7x7%lU(I>=kLB_``Whzw@5#^c3e)4wK4#{ew)@k)Wcez2sKh(y=cn|AIPy;UXE=)Y;)irEW$^d=RaDRDYZ}}BV;T!Z9So*19be(Rhd20&*TZ`<MXbB9saqmu9s6Bm`@KKEB73HyN4NEl>G6Mv>FnSKYp2&NRv7B9<fRI`i8ZSI2uI0h)40i7JZ)Plr=cTs#(marU=k0kXX=nRUt$q^pVS_cm_x>@Bsfs+>+wf*hsCq+KdL2MLk#R8Q+wp!;Z<(AsP@J`=2QK2u3Qh!!g{?n&c72(CC~pIoXFpCyy~O?kLBO}>6!l$7i+dySu1cbTmKJq-mGm`)P_s_S1+7Dz4l(sJgrNdnd(#eTB5F8vX-R7+<W(ja<)L<|C$Fz_s?<8AA(q_5b-lr&KaMVJCWCtd9Sq*pAYz>;jbUe=EC+k+eI>V;(~ZVk)wqioU?%(V#I{XICy~rL(U%&^;krXIsDt$5BN#;A}>tDSq_?0(MQvZ*k+F!1a=yuqUA^Ba}77d4?gClb-?*47;h7C|FYd#UAC9x=a=<7vf@15I(*FV)sz;>ZkXCjKRNCi`INQlN!BMh3j5<jfqhujSjpHRgR~Y#Q5?yLumJMM;XfG>{ui}LU{mc=|Iia;T<N(WKSTFRXW~f<YoUhgH~+~vbhMldYUkEJ&AQonmaCCJ%>6ye{rxNRH~aLXTt7L#H1P}H%>6BW#+{6BI;mwD<Lv6=)N;G@z6<=)NiE1oJ6Bm71^W_3+?TMy$^B4yFG;RH>R4E1Pu$@EJ9&luh%?kRn&xf2Aw7pW4I&n4a?s^$CI>UkCtttzIrlYN$AIYf_bYNqMXrqTGP$XzaBF*>wS^6S_9vIKPJQ6+hMJ$$(&PN=OwAD3>yJ|RA=+u+j)>t+yoiH5!j=|mEc`bYjvwQAoBr+CiT@U~fpdO!!$8Gi-qcu7xn!{8D?5Bg>ao;5&BueiY?tICaUCCyowNFz(>3jLnAVWE_1W+8YxP<leYZ{zph4xwK)m&G7SQJsKckMHUSo`8LxFC6nWs5&nHmSPM&-BPNNPtSPbJi9_ln$e*0F7oyH4{W+E3Oc9mmMxJ!qVjzJa~CrK7TqTyl{co5V58`18w8=j(k#pQ$fh_Z^9Ru6Cr`F(lqapGN0`7>r@D-C*oz_EGsE1rCvMsd_Etah##$PA#?lXKQm*FUvA=_hkOkQ(O9b?5pxe5;Quin%};tfk(WTbTnRn{@lPlHpnsRZ!)yt75RML9D;Y-#+y!iy~kA7qkiW!7bB_TnXL(f8qugD03OJn`^b?lr*qf)B7KiBcGnbf?Rx#_ZnkcV^=4<!1Mi9Ud^Vo|w4!Q^r}V01Ea##y&1PkvjMLzFWsyhActXP>EVC1gBYl{V{YgBZKjT<W6@Q@O_Jprl#)lG(acn5(`>6WRh^^$f-QZUy=Om?3nLC%KiGD&8D(~cOY+C3BuZ+2>Tq~={kH~QnBKBQigjJF+#CcqV!^NFBEsx}80N)t#=h1H2wEu{>tHkGXA^ur;bB?j}3&M7ZbFwV7A#tq?)aDm9&!QNeg1Cm?BF@LZi9yK33bD@0aR|$P(huSmSntUBz;5FeG~2nDQ<9T*7H6ZuHQ!UdfEew6!uM62w8&|fw&4@<hYVG_@Kw|a;Ftu?gKVPK7103k)j7%fIp>RtdU%`%C1bMT=hb2gQKJKSN-8d3hun^yId~bGkL(X#I(Dq+k7HU0Z;Se_9D^PU8Xl5vFKC`)4J4l-S~f-AoL1K>y_ZUh(=m?BYl~x{Rc-*$UvN!uCZA19=9Y0@ftGWt;-OT%e;Er=F49X@=fx(?q2OAV+o}a0JK}Tk{c^m^)agMSXQ$vkhK!9JF~UvcCX7Bs{RgowSTodH5j8q+W@)`0u9wF-d3sI~)_Xa#2w$IMZZZ7xoENY1Sh2sL4~`cTvESdVNdO)aaBTrKr&ij3nunm`#yI|czi@=U<BOPX+7nSDA<gqs^$bs1OcZhtk!xi~GA~Bex!@ckQAe^O&I#5dR5hE-tB1G_n&bSEu9MPT(j05+B4~+g^+|r1+utU5g{TcB@v`LKjM={MsTqoHksou=>awZ)iWA8-%xSmex?ZAI!fOk;KZ6KycC@aj(-67HgJvBT{+R*kUX9CK+y_u{IVYTBLy*UEqB&h5^LsNDug7wS>nLjLhMFR39G}u(0~+M|CsMAYwQ-Wz9MG?7SJW3p-kHb)>}*v$i^@^pS|cqXTabrUFb2-iz_a<hGCf~i@ejHFDWBkXIBxbcjSW)!2D_VSE>%5CE&gs<5;cDA^&`$Q$KfP8F6c6on<nBKQBOt7Z$mv7&I5}0euw6t%vt6-ZO{Q)&?`)>#!g$rVu~CU&Z8UO)QOO}Hlp^zH9s~f`;yoqxz0&`0LK|6@#eq>X0~SGzH#(wzykhNKjYBZ@_BXheGvA>qd`YLPx7YC*qX4vTNBtHJTa5EoY1>}&Ey9ryf|NbN#s~AL)sg{6fB>cgTt~EY*l{3MAnGp7__}5v67zCe9OPE2e<hn;=T(Jv)M6Or{J8~#=ERNA!-~ogFw_ROY$v|bEnRUsLxT7bwh9Jig0W<^0NiKCv`;ahk3~kfbUiA)k4Ja?-8emx=@@CBlE%$`!8a1jh&W<ai#uFS^5_`=6o#kf0_-VjR1KZfvAJhF!Y=k`h4R$$TJw;)VgIp!9Lz1c_8=1QFTX{kC|K_gwJIMcUVSBervgUSVxoinW#O<e&IjBjfhPQF$R@Clix2@JCJLq2&~HIw_UG)^e@`}tJqA$WI6+Zw~2SmW(~$QnCoQU2yuQF`v%hnW7LhJ)l)XdbPt|f6vx;{9OEVN5v#gQe11}1vsBoprDLDbwU?3m;yYn$)MPQQBlGr8QG>Ix_Bf|`h<eNqye6Dy4jgv`K94l)q}4}~<1Z)YF0DP6){hc+jc7*Yoz3@lAnSsqxqd=M>Epd1Ze84?WbX=V%cOi6JnXV88EL-i-rj?cAeK?_`MEPdUKjHnVULkEOJV!c?=t<r|N3A5G9LbW6UN6y=)L~;>NR|QUmOqb|2w+;>;L?#eW?>Q3@*JAQQ*d+l}F|b5U=&oC(XCLX>a;Zqc>TJge1QGmdUgZtCi=C%-U_*h~#{NN3uUbv?Vge&BH<<u?i{}(JT%`O_#+*Lne;Wx@5%xj(#{t^RUBN`NA44IiJXwi(dCh<)*ZK;>P~00!=Fxl3$`>{$IPr3K?fR5rr;RAC=Y+k<N&7y8ucmXHKrNz_3)K_hM0D$R%m*i>!8JA4zG$m03~28~xDwwO7dgFl9Bk#>FkuE)rrv<!zQ+AxpK>>rj7gz4l6LqM$aafD2SstN!)q)a&mtQhwCmv#$F0u&N`9KJ!^Q$UMWDp(XnWX}T=+MK*q5*GGmuZ9f^SLGAG`svq>X!&P_lc<w*74OC{C7?tUC*LbpPk5;?pRR-Js!{FL}c%Ds-`PJU{XLc}{1Uq*-t;|dAZm=J1-F^KsXx7dC)9%urtf<X4{odHRv(C0(s+Z@J;nkgu)^kvOvu|`jgO_RpmGDHhfHZ5gtt>KHcCF53hVWKT>esfYdSNJwfU06Y7nuvnnu~SqkEfN!^g{E2HokdWwQG-u&eaQhHSf~7oId(bH2>|+7;Jat{&f}iwvVU&b$1>-dGz=0q4%`==uhfM!HS8d@&2kS-VOT~PdxwRot~fC*XO5IsaJcTzw77zwQoF6Xk9iZqql7v{VQp1w6A!dBv#npcyZ@C4dwHf!DLQ9kB0jD`RVc6f9jJeb~^XAJ8ExU@cu4&|9LVjJx{#rbB*V8rM`{9mHwWr;^*<hxle6(kx7=U0s8hzat%&{>-0)Lpb0gn((_aOp}&1B^`7b<)ZTTl$*jQ@YcQy(HJDR>H0QBc)91+)>sh|DeidH7Nneitu|(^A9X#zsTa%qhZ9NPwr%G>2Yl$d(ZSK!w%)Ne2#=ad=U&9C5!|eOpUFGZk+p7QaVA7|b$IGCm)?@xa^n9Ut#r^R^g~nRSu3!Bs+IZC3Xjf>xE6=Kpr^ibFN)q#FNMm?3pU0UooW&ll<oj)+yWt5mGuWsxcqQ6*&=tl&G_lK%LD1n??E%f<IwxB3BpnhRJhf>a?Gn);?cucaTnl_ugc#a`hGRaiUdGiWt#O&2r*S?~JJ^5mcmHxa(f@Qlxc~EDGNtcU27k`a*2|~{G2AsKBikB*x6CdNC!YVLUJ}o=E20g&Tffpc&?cRiIsHAyIO*)Q<9<!_HJCIozSd}3c_W@R5p7CZ<9+9|E7y+pz=SuhQ?(mb&9?hIANm~682nDM#`I22dw=YspX#JhZ4Yg$HnK-m(bwwIqqQ1bho!+~7k7#Fi3W&{A3tdA4|EoB#!fvt3*Fj-Nn^ea##qw>^I2q2rxos}gc@VWD^!@_ijcS=f$5m!my|`Hi|aw{DgVHO0;FJzD*p{H>=3$HlZHUMOIi;qVR3(iQd}vkQJtdOTBYqnYb6bg&<x9%-hKq@)|H-#kqz#lGK_7JOd3Rsi8=K`8_|D+LO5%iE26%PdEH`?1;0ATjNr;;R@s4OwKbb0U#{+W$MdGO+_|$k5PgVBec7=fGHQsu`Ol4oP_Gvfjw#s{@0z?LZiY93pdYLetskvpq|O{PHA2cCnk@dH|JOvDrLGtwwB9YM9Cd5H7|+;?y5kCI2J77d-sJM|kX!!`R8W95>Xr8Uwbj?>{fTOCpevT^waOk*HQm<wiZ*ilw0x~SekSh-MEfAD@9V3R?UOCz-evvZU3S0J{HSlNalGL5FYM!Y2Nn4?9;!jp|NK6!sZVH_`0A#L|9K9*+GB_+jH2oaJ&$Ob@%o`%t6S}-M_K7{#nv}|KH<;lPp6bx7CTo|K(;@+?1|%kxevlg<}w_jZ_*SVxbL^@T%qmJxH=W5#8oB_xb<fWt%WtpbpGC+G(B2tg^_wehcu4SCykphh`meJqyCVtQ`1~~we{6+wPUW{vZwR)RHr?wlf2v|v@-&RARL1Ir@cJUJPg*H&{t`C=#Nh;l8;f^NBakTtcbRD^6Xa|%zw<|y4URZ%461RwqxgVe(N><2+MLkcpljUKN;6FW}YXkHmD@L4!W}95LdC>R2xn*rayu|mN=?{&e0KLIxIHvS-rF1ii)VrRteqliui2cw`(!+MPIk1;N4J;F%;FN{A5hx)(%>)Rvb=1YxM`vSOYXLqIK#R9`?J1{U7r8ZG0~yi1GKIL{4fyA)?gK#%pQ!tKCTZ?==sC4)?*STlZqZxzCQ#v8NYUhvzh>M~mhiIckn#U7p`kS*rc`HK(-0_<k=Yht;gqmKk5|Sgy^lh4XkAZq6h_M=Yag?GT|!nA#v33Dn+2VqGd$;n^_GZ*$DOb=**2N@gXvvU44VYP@sNZ|%-_(_4&8ORKgtx{9^>^9%dnw}O+4wXONAop&y3%%>IMgO$s?{4vyZ!Oo?qzaRaCiy5Ek#@Iamb;d<~Ra>*t;n<&a{I`Vm&Yz;%sV#K^RN!2{bRE-5=;2a*Vtwv%s~@NvOTa@(zarhoujrKmiT}saoBgT0d8DCl+}Y_vqg{BhiFS|Avuo9VOL!<Mg`I<T1DSx+Um5yDg<R-?um*wua2wS>)J93tg4t`$nMOxqElk1J2LYWa>g%+6Ez28!TGQAU``uuSAm8IQ5qYHT2WXq#kGc9Y&HrU0``#XI_pRAMh3EIoxVeAkg`~%eD&_8DDl-xc1HN6KMuNW2G`ID0cWlUNe1dO_Iq!H3;`s;W@8eme#F0(4)Q&*3g{py{Zh05#GAh$w>j;bBFPa~sY7T@m<T(_TjYqhZF&$5%D=WxA=j}G@t2T{ezEPFe&Kq$Sr};76+#2OwyoBd3ku^O#VSO&kz4rlI1bh3&s}It1R*Z>L{tXY)o@oSpyxbu=t0Wbc2rE7e(s#sMBu`f|#Aa+R`gU87h-x|unP9}k@6zv>P99@#tnnj(!H0x_B(|@oID~)rcA_^I)#hPKVL4d|d!hZY;0oRbVcQkq*+<eh>t?bq;@y)|?tJ>VJ<6u}mpzsv4$Ws~W@%E4ZJ3+a?$<3pM>RaIbj)%RUY{lG5?q<uMa8tG-!N9)O>W$^L&3Orkk=pmWG}RzR`m@YmENAKmJ+?LPiRB6mz}4?-(rp*sLBfucDGf>IFj+w?|12;n;Qe|qt=cXOKxp<-WXO+oWbEi_MOn+v}CSdVUKC$=;^8b!Sr-_&~RQ_;pk<Y#ia%GSQdMY8{e5ny$PNq@kwJy@-m_ARK_q48bx!$K|<dC;R@*9-b94nFXGqB+x_vx{#>$jKQRp*|8O-}@1}j+N)gjIr`!hSJQzRl?>zp%NHJHd0sM-&qk14=;3y*8ML46n>~Ba{6KnQB`rQTX;WJ0Wc)}CQxFxfP9g}6*w8wIdZyI_N7>99jAZ{i1)eSz39SHlLAb<HB({~<ZFP-PS3>R3;eiMB&9{9j5L}<e${2}q)auJxoc(Iep%Ai12HpZ90lKaW+^bo-!qF0ur(~L=`BO>q6F-f0#0?uEBHsK9~Q{IfNtZp)}-;@`eF~!A~H{bAhqvy>dYzu$8TZNT`SAG&2m^&=z`m?l`k7jpsxa4ut?b_&-7AyHNT)l>+kAv3zk@RwjeL3p5+Ij=tEDwl(0VmiOfr;q(#(-%>jMoz~rEC=8&bt`LD>vR`<TCHMOKtZY(BOLMn#N7rz-n~9we{d<^Y}1iFJ;5pEX%O|_Z2;T`lSc0AFeccot1n)hr=z<sqZ}ES#hRr=H<)V1x9bEgepBDcz)U2w&_en)BKpyYJMK$Nudk)6|tV}UpSA-3nRwS;c=vu%|~yZwpR1)0sK;7YhI&a_}%*ZNtA<w>X+<Ew&a+AqtpFQFtc+r_e|!dQzkq%gC{1%;zV1rsx6;y((~4TyVttVS7*o`sACRm{u|z3KHFS9*ZK$algi8H0hlEgZHco(>&re2crCm2Mt@pgS4pR7*!6n!onFu>q4HXCP9j9G(ckPn)b{JzuSGX<Y_Ng7xgFi?Wq}Tp_J=CThzc1T(0-o(_b1a6@m}h0_tpM}>~EPh(lgrZ|1FRuChXDu?KDdDzkWvln_Y>wPacWCpDz6x{WOfISa(Wjf}=FW&0PKDjLk0v>w~t(50?bPHNAL#NpaZda$a)ZTlyKF4C>$D{%`5<rpl(=ucUG({!Xi!G9ODSKJq%Jl?Q*wxBS0cHMYjI&bmMBC-nO#%{l3JRvI4rw(&P@-&!scekNsiS^b^Gdj0WvinCHM-!!7YwzP->PxU{R`zdt5x@9H07i@YZ`{Eb|WINlaX4l6LXZ-k1xR|Sp&Mtlu72=fCZ6dx;pG$sAzn5LVH-inSu`HBrrU}~!_l4hm+xVIOo7!rWj>qTIAD>G+mqvVm4g$G5-<;Q7+k{Q!e%p=XLzbs|8GBo|W(vM;9z$n*oFLPSc+rvNMr#1sqhmL<K7)?Q>nCJpU=3i`fh^YSqjU~}3*iVvWF822{#V}Cm(pVraS<<T>xcH!!>TVM`DL`Mh8bDkGF_*C=<+Q^zRlk6kRyZ<=^NvQoX#c1f{5^2klg5!e(qh?9KG7xyH|f^9JDbU3G=UB2nV{PkM=i82kczC9HqAUa6`6R-WyBqeL7=i{sw2<)&pC}&&KvD*8n(Q;4?*UnRXEs7CLquF7~MW1Y3_juFN{JE~0My?bdctZ&HugmNJ_j`xCaEb;Y?RI%i*jS77sI+i9$wC26<U{T3?I-$qpLo48?RO}Mu@7WR0K;z;bV-N_+c6Lq#HX7WAJ+?_M;`_Gr^%Zmf-JXm%N8R3)YlGP2h^E*BNA~H6kpFFi=yB43*F^He#);M>|yyu%&`?z-O<EN8WVApM%mtJcaWqHmYwyDg=M{V5n{^V@rbT+hYI5fuPHTuZ&Ew%RJr(`Tl8?1+h>P9u#e)F`_sbs!S?6$FG*N&nM_8&kO&(QH-($|iDEw$tNwKMDKIJ5I`_rVzw;#sxE&%OFICV5qR8LyQM#~_~a?j*7;mi)$lhFx+5|C<5-nO~#xklMz#CXY?nZB|j%ccJze_D<g~oFC~Zxb?@on!h{7Dtz9psGperk7MG~$t_X9Xx*pj-^nJvba&JD{w8X5ufxB?&F=5`a;$ZCt9O$B@A$i0U*T-i@4DRg<*kXGw_KJ0$@~?y`G7VX-D~^r2<;j3sJn}gBjDi)K8s1dqwjXq-K^U<hh3ws%ejyv=lNF7VC$5!8Brv&52G=)JC1rfp6Zn3ErYhi{0&R5@Q$$=-JSP7*hJ45o0u<;<L|ge|8LeU8b>-NJd@Z8Ig;1(_7A`oTeQz@?&X@(zN!l5z#tB8fDSD9mo9$8g8$@A!x`aoC~$*MxWV5fv{p*!mv136iBAO?%-BH%eR1;{qKs)y{>Q95j0sm*{js3!WpG^g)U9g`OFOqmWV$TXt+P(a@?YreX6@6yj1KgEbqvl#NBmAGt68d;A`y+tH#~H}2ly6FkMSkpt+J8zWjgB<WL#JBPQedTTbBJ~D%m<E-u1iP=v%DEgRf`o1d`v`8D96B<hnIA<8XBGb$^aED{(b;RCm9zd-C&R-*+alUWq;FH~lQg=yr(@sD;SGsWmId!bVRxwNp;kJaP#ePWHI9;uIq4(1UMoTaP;>YeRFn5Kr7W85|lt!{0zWA;FKdKYN$scw}3Snaq!Apk!TMCXb3f%L`<tiQAm7wBLUOAK`K4ZJ37_2cO$Z)ef)2);I}&`kL@tu%orLsD0&U(0TcR_A0$uv|(wufYvn2<Aoiemi34A8pC(uD@FE9*!9uAI6F1p@0Q!|?$gP#pAL7hp6FvK^oN)1TyLHwK4J%&9rHKO^%^nn_FJ6*H$dk1a?ud`?CATsr*$eLBDQ1DTD^Ol<L)c{F6C2qY2fqT{<|$B%KAz;8kXckZ1wNj{>9$EOb~<E_?T&Y3z%t4YfJsL(>O%I%iz;a^w1Qq?H9ljL??uM_;xJF8T`%F+{3>0TBfrI|F+Y&X6DhqYY)xhk%P>P!&r0vpg5*JKnt`7G}dNjy@~()v9K?yn!h{C^4Kg*$M<OYGe@u6mnkarPKD3&N_-VOkmPT>F<9!lqf^pud*C&_X^VAJ#sa8(vtinPf0<xRcFa+%ymo^n=8^JcoITU;?th4RZRvleHWEy4TFBIZ&xdF>@Mpy9vuo={vohOc-n+IzdpD|hPtkA4@-E2)l1~vw?LI~5<FL5Yu?`~gn9ibiIbNjSYD@cLygJo@`2}Hpb;I`DlxJpQSg3eP?L=Sd*V2wDZwBE^LAN!q3UMn}kszGr80xl6>i0~~3meAlvJ!R>!dfH?*gl)}$(~!JKU%ppx!=#EfcLaKE7?EO_?wAM`9@z!buZGVg`MC_JAm+E_L;}L6s}{n?9Omw-sn0j#j)QoEdLs>_{I+Nh-zBC#`99&3Huxjl9d@f?;)o<A#>^K6!010CuIHY0hsCKsSzN$J%e3EAG8PlFn6Pb=37x20xs#YXTn+2)TgP|vc%PEKOvI^pZ0wr$ELs2XVm-lTlV%NdUodC>T@kW;A~3T=Ot`Y*_atrF8@Hhn8Yrc9BpsfftF#{Jjt8MMYVIjkq9?lWvY2tj1NV|4dyDVN#hpaCf^tjpAurDMBKOFyDv+TNq`$(BF>z2`boC1%z|4fJ91LNWY$1tXVq;+CgfHAc371am8=K$v?Olw)ozB0yh|pdOWqnPDlUo2BrCRurZ;xl>CLa{ZMsQZ0OIEVP25L%mKP5<=LYFnlUXT|FYhvY1u-(3Ud4Krru*5w7yFpT_%#!|r||#OZS-+kmPwA4cE1*z#6J`j_=lc}?~tske!}j8+cZ<(7xaH*E3Wsw<|<x{&ql8`kDfPGp@%e%$>*f^BFk+}&z8DbnfQU&xs2VTfcEp4uGbQ>k+J{Q<Tg^-SwYOdE<Zu<JJ-(3odQ3!@+%a@L-1Tzp-+5vQ9EyXb(WoRzqY&o>_tAS#yhFUYTr};2-_U*_$k0M5!(g1zS8BoT;rJgz`PLmCGi?~Yz{;5`-MJr-S>sPBT##Q|BK|tq1W`%Hpl0rPp|wK^4f3CVLG>l-z~tyeg+S(CDs+Zz6if^CSZDAl3VJqE?Rb6iUn!`=y~ln4@}Rq#O|E<6boWo#Chn|)`+tabT53rjq&B&D3pOIW*0dG7$-0p%U;-u8DkhEYnQHV{Q6q{H+GBQXgZo7zuTIVPIE#$!0-8N^p|bVi5y!U{PCH_Yuv;O=opOm&ZNDebLZkbK0QXyWkHKmLAOD#H7ustto``z_`Q~Gbm5n*aeJX`?|1U~IP-bI*}$#qh&eJjPG_>YI~Kwd@;2-G!`<-!yCRd{uc@2B9&kG`;x|8Fvyit@1^3=3IfSf6(r-JT%ks#7R{GGB`J3B)68h@f<Y+EKj(_?<byw)ju&Ys@cd?#~&k`BuqMu(sz=fq=b4r+5-pZ+H<t|M=X3x2d|4P<i^}U{!*_TZPx0s^Z(ZS!)zDk}6dL(&ds<Cw^N5VRzz}uuW>~HSUW=Q(Y61Sje@s#rY3=f*nnQtMUlFoM|;{Y?~ErV@MbE$AVJx}l4^S_V`r~XxZS5g1cH;VpiN&olT+j&oB#*VM}I?0|RFpKaFjZQqqrbSpa@TpDalbJXMng^<M6vY)uOn82oWiYGajY<3naJJj3W6a31UM_5t_>qpacRCH;rB}_L6LOY1s<MgyX}*R<eLw~g_HZxDa>SXBUg<2d+c|Tw@|k3p3VTx$11z&}kHB#x-?%ypXYO<Mq>E}8$nuO)MJLt83-<BJI3UZli+q*q^e^lG&Ca!pJfd;5^J*f7*F{#jkd^ohRaPDlL!CbVMIRHbk4Zrv<AOfM|ELe0=7=`GKHIMolYN-f=Bei(9viU(wBOXHM`uFC7%2OvCuFXolRNPX0$bdrJ6)!fBZ&ualg)YKrTqSvr|=N*`*~PT<jt%0`Rm<v$jFqk)<*{4$aX-_$HZ<aZ{TxEuvN<}cKBdPMmpoD^3A+bpPa<Dv`%UN4dcIF#)k0m)lP{2q%)po;d6$rr2nLfMw9tc_)2t-TU13Qh5=&SHj@5P<zwxJ%ySZb>kC@f`C|ATjTFgc(&bLQS?AQ<bIj|8b0|vudx+oFUU}uZzznEHU0V|^n;UN|?1b~MA9cqT|4#HC-RD!JqlJ%b8>997>*@ZuJN6Hq|9xZ2q;-x?;Gr)L^S~??m19@*Uo1;@@4^?B?DsFZRzzDPKNG(K`<KyqTQL3({O;Ji!*d^tc<z_`#A}1`OoR_i-sA&)<*YC_;#l=qFt*_%mx1VeLD*jU2$MB<4aNS=H|ZJ_%CqtAct=j1i{#V~u*yEsNfE2sJewYJ5sdT6LEcbka~|HL)zH5?r{C><G2J%j*oWvYX4LfwnQx-1zPPoukmEsoeh!T28#+qx%ZsDz-p7(NIo@LD8sXE@!(ZMnJTp#s-bn1zl=#%?$XE!~&BDgg4~%c@et52mIFa|4nfyJF=f#FT5L@#1l5_9uWNcE1TM+FqR&5Y%l-Ndv^Kw?0wmUf`ybQN{A>U3^ajLTIn=7C08?mSo<lUWvzqewx-%J!XKAd}@@ss`1_vmX3+?rzjvG$gZJ->b@iOs=!TFE$hO^r)89E8iwA;D;@v)LA(X{LX(jq?$Z+(^#Uw5IeWTECLAP3W<=thdkczKhr=b&kz?LPO4d`F~vyR_AJ)<2B3nWXzekj@>)skYs+-Ok78I{O9te?vcfPza;(61pV$HXOkEx=5yu2VKH-!oQ+1t^yPFH+*Uk`Eyg@Dc4pBEh!;W+IN#w-(l@EujJhi3N%G~?A1pD}*02QrkX4i>hBeRW8Dg%m`v_etv8}0_wrz`jVI9*@YhcnE<m^W6Sokr|C*-{p<U)!$J+i-di%K1YjjR5Q@ND9*tFj;1Azlq!;Fy09BN4lsod2&i2$s$H2kA6N+%N|_=gYX7lb2P}-_HA9;&&JMaX$Ne8n{uJ<Nx}&IbG1@+6%1Q4RqeG_7lgGYw?PMf>?&f6Jk?kmBu6<&VjBa_eHc-&DsADSF#r4<opcc>n-H{o)4&q=k3?P`CP%8?cfuY1AJO7V9$9nk{HgL*oRAg%`~5%@IRoss)&Oauj56lFRMjYrCt_X)qF@#KghgQ=<>L+T2!Jc1qLeT2|F=Y`NM5>+dL){dsvY^MUwRxJ915~#;Tv&Gu*7Vz+TnNHDRa2vPo;;aQ}jywMul#M@M5n;<+4+Z09mJNa_`+b&|A+D!I)6#oV$yyG83ldYQbb+iIhdd2My-ZBDD6BXq31txo2lVV+_in*r$v$fX*gD&E?k(OGS}YvM<Q=TB*DNG+i;#HPPtOw>0j6u#m1WmRcR(CS0-9Qz=+;#ma0dWoKi)3|cPW&hi`gety+&Q|3O`sutBBSu%+pjWWD?>jP&8PDX#BKHvS#BRJSHNY>3&gLQ3yi-CR5UM(g^N?T1#P>`*rCp1y_ESB}s{)cgsI(6`T_T>3^H$dPi{4Xv-gHUkpbEW3`z~%gB)OGYE96w^>s&CNZ`a!yD;in<@cC??y|SRyqQ3P#ko_Q!yx=?JXY=nl+cmF2v<xiGhsN;)!d4(+RH-e}Pk3#E52vK%7qPGWrjJjr1l?>}(3jd@xqqluR$KGAQ{z+fZ9ko8f8hsQMH#**{ZC!N=aHMAoEss(r%7C;^ufpNmdH1ef9K;^va-O;$pN#F7in>)Qa(Ea#rqC&9Gs)Ta!>L~RD)FUb9p`p{-rAKFI4qS;Rh-5Er>CPEF*N;!1E?vCUA}>3%-#*w>}NIW}<Q>*T!I5ZIKQjc^hIJ4^r+{^f9249nFizccimEw7!e6%h%N49AncG-`9kV4zaJ|?^7B}0=dX>VSM8P$5zwaf%VcjG1My%d2IrBnjDX_y5}=g?@c!6R<GWUM>uD-f6sTw`J-RNlZ_Jnwi?bc2f`G*jvH;f_wulimzq4&S^KE|7w$51OR;;J&y?09sN<{)%vDRz9B7$&X0t(h%xK+C^+}6qdvZ`W<}Tfh#J-JW9-s650rf!;;}y+IT;)Hh!=Z9%krU|rM|_w4*h7A%@>2?5Wa^`oF;~tw!KX<+6vvnp_}EllPZ8Y@#}%=TLhhBI`*CGBEnlpM3b2}QljPi~*QEV{ZLuI9i*%(;p>9*Jf5;m-;6s$vZ?$}h%bCvGiN5ocPH;sm1?v8Qj$o?<-5}5VZXb7jnaO<ljMKV)pfVo#37y?+PE#_DsT>E<1JRJw3ux}`s3-FFqkq^>GX7*u6Z>T!@x`j2vg{}JF7WA{xgJfCZH+PFeSc(C@K@ej#7wN0a;~&rsEBwwj;F^+?d`pH#M<8<lh_Aqv(S7$iC?>9T~*v&hTdw@-W=v>?N-JtisB!C=%3W-UBqhyZ<*MX;Fj(+8=|1croWkG@<lOr=!nVZX^s$mes_)NJaGOt<3|-EGRlsJ__3r3&32oi75?1QKDS#P(;e@=&7;Sy2lxE!yiedmPmdqPx%R^E?&)&qi<l$n|2}kW<KNyp_VG1EO^l=>urtu*$*0K6(tPda*Y>A{yiKTsJtjT)Mz5@W!Ncy!v4npR4k*RS-j3M2b8p6LggQfi-BM>MpCO!@qouE({TY3=1}Ci5E&bg0Ny~kIN6x#nX>XBBC3D|oz60}kl0gx*c`SM^lmD1LOFxfy{R80JqM|M5iPgXHg^wb4KZm@hc1^k7X<Q2YJm30wW@k|gp{dq6%H*~&uTe3tPmf>fn+d<iEeQ_zg^GLRyy{#|pvb)z>tf1roawx{`)|ga@N-dl+Kaj3@#d_?&3Sw``HD43CuNe;P0|~S<j8mNO)|E!M;QGze54;>tw+`qq<wy)<v%5Mf5?>%<XuhpQ#$47+{xP`?(k>EO8YF<!;KgH8g7>u(K<?>+V~q^Wo}IHJqnxQiS3WwZ(=7hG9x71M&nVHft`|N`W(+C`LwncKj8Zk4=^5FFT+8U@cdgWWU%Z>@=dFd7oUVFGI?;)$MpC0JNcZBA)QNk@HwabqW%3#Kku|Q^nYE)KJb4=sI|~jdQh2f?qD7`H*f5V-^9KMUvm~C+p>Bys;&owDT82MviaQ1zw-@f>#F;-Y1~A6XOV+%>;CYl(v|*hIwu>K?fpeQnrxk~yFR20zAeZHR(opBL*2eThg~AY&XFTOlRBsJ&3)|$-bgtH-&(m!vKh5d{XSt4*ilm7n*N=geD|GS>>-gOsqPg0Tu!EW6tKN4_mzNes&w3d*5m=0^J`v@`U69@VHDv=+)x6W@4U3ao<7`-V;r9lCs*ofb&f{UnDpWMGJje-k2D!NOnrL^{?hz?yZbnNFKs?Ge-B@SqkKjC^Cx)Z^ndd17qkJK#<jf08fG)^#wC8MM~K@rO~S<(b2RLl^}kbE*Z$a4eML#W#;rfhQU0**wjC?G&X+lk_v0Uc{UUK&4}2d2tJ@pKI3>ngPUbU{dGfXWH_1u39p6}uZ<^v7#yqlCB-7iB<*Ds=gL?E;+~MNs@H5PSIq%bI?@q!yP*XWs*T0JPCp6X`$EgQ=bI?yQL+)mbx74Rd`orG7E@mU*<)>KT>|`GeBm9E@Fh2T*e<WjA?wRL6r%Zf{bbhqGJe}_A*5AaUPY(ZCtlz{faD0oLrsJs3m|k|B%kiD~^WUGvM5KIB<0*Z#(Y^Rd420sZihd_G?|pHJ!!#~J`Dee5n}Q#R{WcueBHDW0pe+?gwaef>#E}exn>dm}T_&TmaXgHliHDJKFz*^~{yIKsuZ^{~B7VZLouVdRYpUu=p1QcvGV|SB`)>C)<<la^jGw9b@DB?dpXJxeb{TiMPU23h`(pQc^=b6uv!&uA>_5Ct?AK%8+c!8YjT=wLdi_BxZ)%U!>cOcTp23p#$#BMqX%KNd2`y=HIEv1?-^AbPwTJcGsWi`O1$*gV)mPD6aa+t+?+U%Ms3r!-qe(lts0YdR@gSD9ex**8$?J#y{21D)|CVqm;>dyzjwAghzms!lNxyQ(XX&eByiiSj?G?Vg6*UKP_FHY-vJa-wDrjQ~J}=(KIjP|GBOd3-;Ti^PD=8Y=^X8Fg3eTrJQP6GbHv<2L4_4Sv>U!)zTB{+)AKBk5eI3$267h{Z!UwY}^pm79z~I>?$*CXsARqsbu80_;((S&a`hu48_Nz@iPmL{&H?cMgaXVMZl|D%=?iqIasG#=Dt-n9hj;cG8Y5TvV&pHziz<GdNzdDW2%)VDpCk3_5(!GG6ndnID8|ou)Tt%|~_RdLY1a*rELrWUx`q|ozOI-h2`@6Vaw*7z`-9)?6Z)sbcBfKD;$0@lN<bWyvd$y){!e63ZHYd_pmPf=(3Ttl>KD1)kE>Vw%efqQM@tI>#8u1do^U@i)euyza%opJ=lHJaL>sWfGs1G6ar8n?2>6f`WC7XS5;ua^=+XF_hEmdzu^R=luuZS-Q{L6ZmsVk#uSCrykZUePRa@fEe0vqs+Jw(%7qXu?@Bp#A}FN`h5GieO)_SLq8zA1DqX&Zyx;WiJpcfXcZ^fpG_-?*^GBkpv;T_|F$qu+~bw7bQtMRUYG75=<)32tfy-n02X??+jmoc)D=z{%FVz^zY<Sx3~KYYt;itKT}knmdu-rmZ*EvUuQHG9-hoZiDlRi)+ZRUd!`o=yoL$f23-|Af9X&J%?#+d{t|NV^+q%1Hlgd0LERaMsh9X^TIw!&rS@>-KZP;IG5XcnQ3))8+Uw^6Z3ac3yk*aZG1}f`{(dz<!Tc}g?UXa_xj=_^=^b-Gv1-rz=`<H+I<pv0DjnydNYorD0vt99`)k)w8mTUJ>TttJ3%Jxzg}77$mVOveo_BSvr`BDOWMy7_cr0y*{mOabiX#5s-Y?Hric}!Id;cK)O#ZOdPw5t^m_3)Z~B;C9QZ}6Y3<DLh&m)6w{<La-;DR`wQR(Qt9Ekxf;ybVdowDq=Ni^4=>fDRAL+h67VT-Ve*<ma^@n4Pv|6Jk`!m!!C3GPCQ@B^+&&Tsq7H4}--%4XbMgE;jG~s4)rLul6hyBcHEmF2qPmCk?i=3AY=eaN~QTtH=?cCif_K(?F{{`}wUTf<!(a>jayL!m2PlWmnFZS`o?<PKsk<Ym<Ih()Yb-JBO#E(8|@uGuFyr_FB#^&P2-eEqLMcyKu@e8tTR>rCNxAgyw4`5<)d{S>rYdb!RSS8r?kz28?<D5o6YLn<BLnAfO9`@;8dv2pB-q~Y*m7`y-XD;iW=V*9p>Gwt8xqQ8E#LUWlmUwJkA=z#quN65;Y5wWR?-uOgeV#nGUdF8NrTdxFXEZD*#<As?ERq|z4N=`-$#+<Y`eriz)u-=ZJM&3*SP+kx&xT<Et>4&(?2E7uy*L~LouO&0cP_U(jcK4YpKl`>@12}k!~(z%PVMYY`8uj!v<u(6s@-!^Jp08tZl3qN4@n%kh;wKQ{xNyX*U(iwxHR9Icjdx!$=|%pzT#!ZZ%@2`<D*LJ<1@bzwA+YJy})>%mEFxv%}s|tOXX16_Wzxlncc#3k9%{ndGDDT9<}vlrue-$YwyB0d&8&Wp3~9KWTu9u^f6j;&hI3X&zahZ&D2INY@#E=jpwVtPv=B`?y+w9py{Fg)o@(h&JmwgLTwTAlj~+QO*6TDw8gelu33c}Oo<NG;`T_~?2EgJI*~7LZx*_dsL!F@nemBv&Sh<QVE1R-@XUF^d>@9o4>5M-8IryL=ooxE?7~6LuD$k3!DfluN@qT9hfc7Aq_rF_B;I5|9>phTay-8{j~{$5;&_$Qi$!fwoQc91f5ef2-z2rHRJ{f|v$I>Adq2i0{^&nV)t;_jW`hIG_uVOrm_**I@y%YvdR$*e)N`OQ@~x(tujmvN-DSbKS(-k16Gzj?%JJ`FiC;DkC)|_QG4vZv#o6Q=he@YNbk5WkzeTJacqE<i5b>T~llXZl*vcE1S+7SuEph8J=fNNK8)!)$UA-pT1zEmwow>BWN_uYy(epfnU9PhA1ikPrw2EJ|59AuBxkqDlqcH9S6?Evg{7(^2hdj*GuA*+=)#!RH>%`zj<kggY?0j3U@I#ODb!_Af(VT0xTajLT;M=UlJ)fv$Q9<7PytL*TN_@-m=4*cx-v!l7;wxjfaU0J`=b`~WWsk8V>R#9nPMPlw;5|n@zr3x-o0uoque{do(48EoOy`Ijog6=x&C%(_K^!UJnWsnOCQaq%XYqMG{X8rGNGJ9zX*W2$I@M2-|J+^=c7RsBpw5W7cCVao_HeiU0_j<EtohbJZU1wZb<exLB;-|xIec__nW6v3zg^YV#yHcwceD;XukL28?%z1(@A&|KKz>&rc%(sigmhHz>3F6-M;+W%*qp|8137x5b1o+%atRB)mfdVUt*`F-5$pKz0{=(T{_~pL4^@w4+~yrVI1Od}gS3`UL)`V%9oH>&4rGm5_;!Lf=lpv<&fQ`21r3S)N@IOzB^py;MD2+g$XuF@tjUV8TX$+0e!NUf?*DmTaA%OpccbrL5`9nIb<+9to($9@EyP*Vjr7CqN2hLS^kx3tEiLLf#>Hze+2rGMHQ%1LuFoOP$eho}0%v55S_m}u$AVbg&?Y%R>xG-5*^aSB{rRXzcudxBxm$+^cW(7$-E7o#<G8<45H2@d*8qMG<OtK4kaJ2j{zaV`&^Y``XjAt+A-2YM`k-&AXRbv3mfZ8;;~YnT*j&ts&WXVHtK)0!bjsmm)W!NWpR`F&SO@dc@lDwEh6lHHKKHcRV<PtboY<goPowU0zPS&_S#MpZYP1_dA09cK3+|IkZ<3$h*u3YH4#z4g8?4Zsz`Kz@a{8Iv6gouFUS;azCOFKt7>9MP(YjajjRng>)N`^vmMz%Va1*-zIm<Wtd>TvJ=_jv4fct!W)YVNe9PFVS^XVAc-8TVp$7YQ2r=sRKY-Xqpia7~8YBlLk$D4fS8E>9`1ADl%ztmP4XBX!MG3ab_ykzg{Bsz$Qw`zBRPY*<&zesKf{#83qdyRISzh{wX;Ei-8)OA~PJT9N#wf^kyJ9a`HPv5N#PCC!$^JYC3IUxhwUj&^|+;cYe1jcQ&t(Qq%<=l<Cr9;r)?2`L5WKC7VX!cRa|LFn#(n-mrbweyspx-IiN$Wo7^}4F4Be%}fup3u*jJNlE>%6+zJwRQ`SH6i}`J2=Gz@ASjHUf@L>=W>Bp)Rt6y!WJ*1Y@8K-r`y;9lonAr|W*)(<fnLyK5T`NvGVlKL)i()VgVWQGWw|!bWi&9D$iTCTxj)o1eY!mn^DL*?=z-n7nRwgJE*dBKVV5!;5PkAg5xuYfQzxjzQj5m*m3~*>dTe-m!1NzMr$ppuWM_i=Owx58`=*?P8fnoY4idvTa-;eI0gsPpkbXYl>{m?Xq00^x*4os{DIbeHXy*W|v9thzRTKy(crdW7Z8jpRYuRsZPPVh^6)(=Vb{y0i9b~$9TFqPkPN^)=o6To#=9mY|l=4fg@@MUy%<8`H<WN%Gh-k^}-0W8+V`DsDH`NsporKYr7F6XR^?@Ys8}7F!KU>hW|fhYdu{LcxUI1{p1{`IaO!Q4SbowABMBE-YLB~@z*_>T8+ze-UYsk0w4A5`V;1neyE4IV^$HrcGU8Tk0eu+4)Lk(q!qP~rt;pf)R#D)m^b-jz1Cx_%}?yxJ$=!E-D|+P1<Kw9oFn{ugqOn3TGq6reSJ9hCS1GpMEl|-e$EzRhmrHkcU>aybw|9E^xe^pYn`Y5bLerTYg?#U{DIo!((jmle)(qnjK^H?u?YTrr;Ix{>AaQu1$N2DLz1(Fm^^`*Pg<RToUQU0yiQESN2vN?`<ICUdw}BoOJQ>y-P&>QjcJ_EgPzB)Wh2t_<Z!Pv>I?fTeU8W{Z=`nDob3!Yz{PB&$uZpz=pT{)MQ0W`fc@^$j~n)%T*7B`7I5bV(VNJ(MjI8rFZ=mYHBon)F#HL1ds+72zWD9@*q_wthj?7(J^>k%7qXulz5-br&HIHKjIgVaOx0`vC)81mmZ;zDu#HLj%cT53%$Ul9f^Rg@`-dxGM?MEW+l0<>Z>DnQcB}OM=<06a3{JF8+XZ6EOPM-K>*89kc#bhX$I8e$P3E$BI*R);SjMLGIyMt}Z8wEohvP~zcMufZZ?dnzCPp$**m`pQUc^|VE;!*jt_4irD>@pyW&QinnrqANqX1`<_yTyKzW)ioa!O)+5?kImbDqG&u*DG0&fGE4wAaL2gbXT!j?y~B@M*b|1N=&vJkPs+gX}#`DTbi2XjmBZh}`ky&L-R;*4q}uqY>R_@7m(r60w%jE()H8ad!Bgf`O<Jux-<RCw!U5NNax}9mE_^e{T4wf1jy6M{Om%JAcO(ouz1A#(mDds7Ks{OgSUgoa=ch8(J@o;rtZ28dZfKGBQQOX=_Q38M`RQ#&CQI;m1i#XW-8&iRnVTjsw38W9?YRNyl7sxn!};wkK<^r?sX}9LJKLMN^%{m9kUetmNkXu`~&LI&0)G(%Bi14ng}C5*-I@(@;7J%LULl>Oqq%1Sa74x7;2kaUdj{aF0hqYa*`!ce9x+>qo=`J(^ob;991Yj-jtPY<cT|ZBXLg-F%(qSjIN3*{&3J=)DHpq*=G4xwE`1+ay2y6bI(-5YX%(q>n@|PiD=Yj#?voNb-GvTnw%!AY-0{UP|*P-iP&qu0iv8G}?7D8ghLqSqE`k4So2{Yejb~4K;s&3H!Jf!^Jk~E9{LgWB7S|@%Ok=rQc0q3#QL;H^pX67;LbmF`oFmZOu2rnxAvideiWre6~XTlW+p*Mu@G2j^4Q#N1|N=wQ+j0QAB({PS=NYbUPcbi@HpZFTH(ZNA$8z#zT0zH#Sjs6mc}EUv4(EM9$)gZ5-|dajqH$qp^tkHpv*pTy1U}GCs-G_AV7V8%H`5!G&-Jf8X27937(F1?TYF53o&>?)`o<cIKrc6K4;162oT>{TQ}~#rR~vR+F(ECHF_w`OZ^uxBUuOnfkJioeN=!C)^FY%hX&->)M}8!Ue1Dh5J%EDf%kmKGm=KO8jPsRg^V?guYF9`Qp8E?bGHigT1>K?_&}2Ig&XztPjI(_107OM<;8L+Vq5NyYnXArM+kz_nEw^rbX*~hOEXKAH<%~xpPJ*`gy~C$b0Sgy*>Egfa}9|Ysq+2eV)A*i^zA*dZtl;x%nAo6JcD#wJIc?a{V&JH-$gKKs_TmkEB;{9vt(4aWHt9(3qfCdsnVWy7vj=iMsE9_+ARPg}XbeN7STmw?>CK>gN(qXxF33#DE=7**k14U!l5NmIi|Eai4D!^&*J3hS2?Gy(UpNfa@IRYHF!FE8=dtKd^@s#l2r)Q=>7G{*<qY#IiA9`fXa<UMOmDcXM&$$vwrSd(%4X98Isw^&iW9<ulw(?q$ig=Wq=R!W4XFb7P=2pmT`)jxF>NS|6-yB|j#}JzCEr`^rlF55|C6O$TNFn1-;e1V`+TJ8N8#-y+u>`@;SwnePC9knqXio`D+cUBnkhuq~pN#})Y}a!)^UwahNUHj&BzaStl3C&zq?yK&MSfjq9y>B;6#?gjRf`4A6H><zS5ZxXL1Yd8-{*AcO$9N+MRyLU*JCaloJy;+apw1wJMxQ9XPk<>q~G#}Fw{@jecqbKnu^uC^~tDVTwMrSg;_!ep*xrBL%mtS8U-apv6F8LZjUM9EVpXoy~&-fM#^1Ju2pYPwR8%CHgv7_Cd*VC$F(0VZLU_C?VUo~?_YgEEoNW0z|x=LP$S9i^1+k~uzZRRl_-}6bBNZcoJ$<<KE+@aoxCEs7(*k=&KC2ANYb${jEQyO0y_yzIOX}gHEFIgAF4|ip~F)z8NlVeEavxDXHcHno%kAGzSrsVVf^-y-k#qX%^UTUH~lNhgkon5_Oj=0xzN*MB@YQXXu7u}0;gVpr)6FCF8Lzmj?Ea3wUad+HM<J;4fus7-PJ^huP&>P1xpq`SbcU8k3n#g0o9a_N&F%&M}Cp=Yc#;hAb?*%R39MBm^Y-z+ZKs%gQL^2>7yD*eB3azccU!!X-$AHfI8hHgPE#@j8zp2T|=!&~a_)eBq|3G{Bpz<hO#AO>ohIt}B<4AlrB3)&>fGjSt{h8@0*FN%UQJ-d~<#h14a&m0fYmI_eS$Bf-YBGCsPTINgS0h%1c?02!uqx_P;hv{WF{Ue`e@!ln+Bk%ZdV5}v{Cr?5I-wp7&MuuN*cJ}JN`BKkbuw{6@?M*!b>e%{5Q~PpY*^RgSS>jx+W)H&lFqVS%ywaqbbMd<bga&Wu@3Q9=v$+>uzrjBZd@sQqK091eQOEcrM-r&0kRr-9;l_-Ak1?XbGUa#{vY5sKFjG@dlBy@7%R!8q4UBr0~kv4A)#&3OE@p)%^~dYGJXsl(>emTIp&`*IR{D?qPhL+fBnm-{C9i^K40JecXavJ|M^$@Qm0W5F1-?Iyc>&7(40`5kZ}FeVbk8UPXk+JBD6oe*6x?|a>p)b2MMcC5;-)+>8{X;KooV%(IC*2>HlbcslH6>^A7?h9e!V)SfE6b5J{92th#f)sS?qTop<G7gS1i-bUr3zy2q_XohvM8j9#1$BD)QxRW3{OF3=~T;>}`4T2<M;Ds;jcEf6og&r*6*owDag&q^3qIZDF?r8h<7jqo-#O!}X1PN{{cN++^Lgw?n4Ap8G71Z=x0Epq#SBgU4ju{R7U0Yy~;M!e82BKrH!QCWJqB4}Ae-PC}>XI2SbCwY_76&Vdn_Ew2qS2r}#ys!>eSI%>e$Q|in>8*HAy9;rG4Zd}$EHuU1KH$?yRL2^E_BThNYJY!vrzqmn6Vf`CgRAx(&CS%?lE@1PHSWT*vK%KB-u6Iki}Yr%q)p-Zj>Xvjf8O4#IgzC48vHNs?K3t;f~ac7Y%T;6JCxXx<z`Hf5+K$tkXU~G_;HVjjK~F1{q*}?v~@{>Tw?L?<@h<e3QniajJ-mfzT#cYPPD0{lf~&KGabT98uOulon?VYTK!PofKkG*yL^Am9ZzRLQSUlZDc@PwYS20srBa&PX+?V+CuNPzy%Z~+_S~M066n~lZp+DLqn&1~>?7HEMgVWyCyWs+2s&}2-aouaI(6+6=ETuUiud-4s7-t1y@g@!gDMbCJVA3~T__b8#k81GVchnI>#IVWnR!5TN*>8!^0b@RFOR=#{OtL^QI%;p@4wnR?<4oZ$s*6?ANgHIv2HP$o6>xzQK00h)sew5?-Q8|OR1onpIOX}3ayGv%E2&|n(y<o&!;2*N^`PA);zq|NqND~*kfO03l^~M>VAymaG9kPGo-MRMwxfjbFY-;_8;gpKG8j2Fu#o6%LqEbS*sQOeOgD)7!%sd@v58pOzJ!7&b@8p+i_mgN$&&6xHAl#RrWd<F-Z402E$B2Rc`MY`>Qa6rjIwPLu_fEqx0mV$A=Me`hGDM%@kC--jDwgrqevx9RJuX$v#6ys?HThu)5c2o*oK#md2&X6<Q#9$i8{go?f#df<?WLu?xs3!OqVv(e=n{<`Z62P+b*N)^@Mw)OuEAj;-v1%mY2^0U5bl>l0{8^4u41z1cp#7I1z<uRTAo0{v3&eO19w2r9#H`WQp-B#axM*9&G#58u-okECbf&SlQ-=zCFwL|#o%6m|{6s&hX(Q?&|4$fCD70+DVrbi>fOyKR{@&8(~8Go`JO<&+|HJ>DtfEawL*&~mLi_RVqqhD=a6kH06Q^;N$UdG(Dyw9|Uu(fWMc0<}I<&ji0mSIENs5_Y&MhU!cM&opZ3`9NhGtQO1^X3s^!8bT$H*+l5G6txuBj6^P-;$6_;*!^JC4MoZ9d#U&TMeBy%^NO|c(&N1bFa1JMH2DI!=EA!E<FRJ$z1q_{h<Eamp9SxKws|h_xr6bfy=$WL@Y#>{m^AL#(+bf9_9pU)9wTQy*mwQ>?2>f$tGOpTJQ<#is=1oKeQYf_Q7(N~5R@`rj_r?}dHxZf37mc69k%#C`-RH|{hh~+exLb%%~mICK?H{^yzGyZurKplJiC4#>)e)ezvO<W(fL#RrqJoEO0D;zwh4UiLxNgl>V6;}f_#n@;sU<rB!}^_Y`gkh!<@fTO=y<1BCV52)@QY2L$E$5cDaZ>4WDIr3Geetksp3Ha%^+*db6??k^6<;k%%(CqGvnVXUzl=J*z#IujA}`uc|k~&P)EKQhzKofC@my?z-Cw6FzrbyiYgf&zFJt6Et_)&;FQF^h@uLd0pBzOLYqy27z(*{6**54*LV_#x(DT5v`@^lTm|W)_v!9%h0b5GnfOj&p2z5<WrCjVIwK^=Z&32Hp|#i>wG7_O-0-aJ<!>@dyknUbQkpztY<1)iEBnX-{&FY4gcLis-fbNh>&|s%WkJ5=jd;d&M^L+VW*R4NnwY(oYFGhhA9ls$|}{H@)8J#fYD5H-<0lq{4G^s)U1=zH}e*WrG!}oOy}J_%?<V<SGi(-8hzieOO(vMI!;nE<}Uj*UsItNqnR*fop4mZQ~d_lo*7&3t@LxVFM&!Us~?2V(_FHBNO`ws<2#wN+|I<SF`EuMm;*rzURHX|nu@GcNhmHJX84_^i2btzQDVrfKV`pl=2m9#Q!1opJdF?TzT2b8p2yy6E17Vt$Ck0HVf+w%cByuYnnbwQ^7{Ak{W3GOB|M8dQ%k`>U1Q+fx60iLbBnDtijY>!=nw4wAiFz7#av%szRyf2>iW+2o2v&@coc(??CCC7^}x_Z`ytmd?<?I&826bPGpD2Cvm5%zC1H9pv4lQb<(@S59f~)b!bV|rKIKbhyq^F1?tNZp&bO$*BwR=T?Vvhx^mCPkSvdMWPW+g>FP>SkVL#*j9J^mR<=i&cg}sCAQ2t<n=ami(^<1CaL0GB7?r@d=wZEGuC>c8lW+>~Jj&1jxFW+suhF$J@n<5vgb0`wmNS8PJE{_+k+^5)loW0TOzLm7i5P#@RRr~Gtv|}}Sj#X-|COY1ZZ*tMTNj#R5&OkwfNOcM5^CG&LP*ujdyo9lx%H;s1!fFQoifm2tI93PqT0cXdqxIt<=h{Zq@E~1_K%=*T6#P=Lttep(&tKDA@oLt%jzwv`@w!w9Zi#XD-utvJcm7U@qClQhp&@*>ZQZJm+}nq!s`@zBF1l0KMsf1E_f@V-#T;rb+%a+1uT(Y3AKO#xZNG~(zip`8S<Gc)=Xx|o$QP48QNOxM*9$LUFLFHHRn-Uft)Cw#9>|cL#Q4|gc^Gv{=Uq2P*Zi&b<7=gi4vfFLqf_DiIsaF){~YdhRy)RCJpLM9i^01=H}QCVP6WZhe;XOZ`C^a!wfW3-*NC$hM%Q|K8eUV7|LELGRyNp$73wOhP5($!kb}B2Bd|(~zZ+>?VBvjDmHBnKO0F2m{e*Q-Y``zJ^UnItud%04C$Vxj$Z33<PH@h}=s7WGLb)g78Fn*P1{(dOSSS1-&d_$6%bqJ91<}j?&Q90}$-Y0c{ojdNCw{K&Besw8u&=7VLbesLCgStRnH2gu{bl@Y<NYCi_1?{mo)>|W3y-Vs^*?qAY~1)>e*K1u9?gk$R$9-S2Ww9J%#Qk9Zmf(P)NlGu0JfwQ`ypzs{0!Efs_@@Wg5=XVHJnq64bW67j^!MSJts6~DZcqP&mHj>(ZR$O;4M0?7rQammvm6sa~SSl6&t{IB8Ne1FTqzizmM71D3%h=?baw;i^NWbA>C15GJc3+w4Qlj2Z*neez~wzXOrZEDm9b0i27L)CnK+?&|=YiOX%xRTuSlKh@OENxV;lpjud+?t@*#=YlM7Qx-J+Kzeduf0QLi=Tx7qmAOicY9s3B;2kQB}<JZVVp5@UwuNboI{K*H$j6iv^Z|45~br{B~Q5%Hs=y*mt?AiafkWsam-%ma~?H?#%{pCDwP4e|hZIb8X>(088_y!UGMZYJ<Cs0Y^PD6}=RI%0b>JF3YjXlvfbBTNpt&OSFncVy@GaxWy#e-p4s95tD+EvR|D)u*Y+euu1j>dhc-_V+Pu>D{iw}yFu2YD`uWAE}K^>q{TU_fxw{&_38=XY8TA^AC+JoXNCxLWo6>z$E0LDZ*GZ0@JIbbiGAW8`}-ucI&zc+WfHTFH4nFvQBc`K8k>WS;4YOts+((W`8R`@R%I@?PZi;rgt0$7D+G4@}ev@0*YVEE$z+``k;<3HsKvgN-Yar%lL7^>}@HbB^i#OXRsYKMXWh`(4;FOpI*jrtD`sK)EczZ>0GCbVK!brc{4XS9?4~e37Qu8et*vFR0Uad&J_F-}5PckM1Zkdonu}g|D>tNMKmXE4Cx}Fc0QBLGO>RquKB5>qP5l*=ZSy17K~Xd$9U|tAHSWpXqQhSPVPP6;)x>%*}h_Y&r^(Q?s=gWl0(nN7<MWc>P>ap?6Qr=tyV&Auy_WMeeBob%9?$;SL(9sX~o|J1nplq+@OQpkm`-$+k_aoToA1rLRp(^@-0Pn^91H_9K5cY<G9B<CGk!ZSPL=?q!w8E|}ueZJ{V(vm}c844+RYg}gVPv6Lsadi|%`<BV3sbWy@#=biTB77O5@R0p3LBV{Kyg-<%Swi+v??r+u=P|A4s$tCT)QOaAstD?jToZ;Ub)<M{o!Ny;x?z-D+SmQk^R(<349**R)^THT*vF5E>_ZTygQh$qfk~g>hDe`?w>HU15b7p1UnXb+McGt#U-r4O&v+R|0b#AP@WTl%Crh4h5u-@;4XP#!e?~|%VXiKgz&Cb5Ds?(#J*QrXrEQu|^o(GA4+L<Y8?v=t-bxNBvBxEYEbK@3^SNeXoI#C}JnZBAgSaBn<q&iQbV&N@jrdDWmLH67|+*z&?mDJN}__`L7#_k6dB*u3<343KqzU(CXLXXdyI}|Xc=wf9yG4dnOm7!F3<}dK~O(*9;?ejqYJvA@a8?sH`gDFTqyJZ)+7MaMDp>s|YAF2IjEBa_fbRDbf+_$6pGg8Vv!Uiw#T^d949Wfr)h-R=4I6tiGfI$Z1epmfOIx{bVj|}t0$<NiE+IhF}GMdNKHKOu`_DnwF<L)O?7nqLXtVi@NE!BnQf567guJIg%bY|#Slb#zsnHp2~Uf;d*qsHODZj|jgvJ{|J(y2rD8`ZDzy>DY|oSfLo?vR+3;?HG#*XX-s%ZC}ANviJQtQ~a1;BSgyfcNZp$uY*4%*kWIvl!fhj%hK@T*G8#sl@x#*8y@HVH~=Y+{a(yGndlNJI=phj_rJ$SvSnmC1*P4V<>jK+W8rs8)4P7^jNgaHPK#iojhl1jyQ)~zA&~=*=X|dP?Kh#(cQ<7@v~vO+F>193S5FB*SJyoo9celdnY|M%-Hqe)%>-(CSQ@x;!$xI$@wl6Hd*7Wg+<DlZ*7~=Rju}YRDCLbt{h}dO03Pwo{q9C+x&ycVbHj#Go62DD<P@hyFQ~~eZJ{?D7Ja`tl>2fW8;&v5aaDAxm{-QymHLnn9pB6!g*3P9PPt@h77hVwsD<N`wBdVVm&D~KRV$$5S*jq1KMMu=OFY;VtY-!GuLWuRS#=C^1x&r6>Ee(S8`*pRG{{g;^)}i^Q_pg4HmD$eCql;Cf8KB-uCNa3ILy0o(k7|x#dGyv8crHRr5T0&)@iLnD?Xcu;Z<SGd$?H%mKi`w68o@-^aK%cAb3kwo#c^DiUVg5lgmAhgjlg!~AA0wyw@e_KWPm0!&v9-UD_?G1McTRPO-BD(>_}&a@_&r2WJ&<#vI8zDVxxQDJ;UIaJ>F#0nR!evNTI!n88jhwF6DOt48g=v(VS<+*umcyIIhd9u64=RWX<PtW_tch^YhE=#&jq*vf8aB|M_9!f24)j-`r^2+i3u~DD3azT?)6d(5ZO^#XqdowW>?{(zzrc;k=9)GJGK!n}m(aMvlT$4IWr?-8U2itEp>yR;TdVd8|#%ey5gIa0l?Dt`|aN`_RzObrYMAsxR-mlydXfx)56$UX9>Jjj5PzS=9Th7?{K0U6@i<`r?-b-WK6ozfW3~g`bY}NTsnX~5Bs0!>|yMguK+6%0igmXCgJ%u?+{MIV=bTKmplhnq+R*;<*Cfx+zK9$`M_L5^r^Zm6GlipF!2yr(Sa|-4({knO_H=i1e!HmX5`-a7y_zb}7EyCy5IrHZX-V-t7(#8!LyO7DKdPbNlmE2AJy&vYyrmeEDN9Z{fd;*`v<p^^*a(UTNkJfN?asX?3v&8v5FZ|skU^a?V8h-D4cJxV^b4I^wDQf66rpMXV*No_<+jfu(eK*?In*i)jBd7n&u!v*Npng2b=D(y5Pxq`K9`Ya1KSb+HGpwwpS?(D8EX@r=<CE$}lzLgkM@KhmJ&1cbzNDC8!;BAhS3I*qEY{N=*rCJqN}oM|37gh<W_mLBVCF@#%dEI0*a|v-cz=iIu<rlkK0NF9hz+Et4&B;d!$F>Nk!h-T7}I*R>s!DDX^aB-Fd5pb?1#MN99)pgnD|sXpl(2G_Z+Q@W8DK=hj(VI71<5<o`vby_h64TW3hX-(0LUk#AC_I(`sLeYTrWDtM$I)d%Tp2Ztqux6^qSy4RhUq-#7c$53)_z6V5w0_sO~4zpQ9gZG&+#^<C+2j_;xNcn$Y#VZB!^b*ySD>9b9Imd{(~vvS`C#S1>pm#Uf%tzaO2wZ5+DYoK)lcE`QK|FLRBi?Lda)xbGj6Aa9XeFW?G1A_;zKAZ0juU%oU$#N`d;V}N%H@SBe?22>K(Tp6uGp4kkH8TO{_2nHIOJJ*mG<tc}AwAgD6^<KN1l+rI(ah*#zj`Lu+1?s;$V&A2W~t9d<9LncKusSTE9utrK}9eEEyVZFbDoFR#~_R6X_p@V#=55KWN_w_&DoMKaOL$GV(Jwmfv=f3=8TD>&-C#9(t_7>`$PPZ-UYv#U!vD*^~Zd!Ph>5H=OQ!dl_j@XMK8qahmHd^){lO72!E&5w4X!ezeN0xs7_8ss}NHJtZ-B@fn%!h9pRHmPf~%gaqrRR^b5;3u&S{C7@4b(AtP<hEOt`F6<upgg(Y*$s_SarXxxITD6*@2{!W???5EaKEn_g$;!|8XKC{^FppK3EGA`L;Tkz9SUdx3n#Ww3o^tm`^9FC*p+ROSGXFt#@I~khiJGkm@7S4Q~@ZI?P!5<d;P)@p6Y%C-9t9!t52KINJI@kw1W>}}K{^O<X)~+1}nQnz_HJ@z`tH#k{&CqP8%=9@GR+(i0Ea9jVGPG5}WXZL>Bh*Bg^|1nGzRp&!GxR?*?(2dcj7JBHCfEV)sS`{f;(z&j$>5ilu5B{8u-w8Z52;*6$-?3=8!ewNm!Jk^!ydC|95DaQ<a|_+9rOCCA7q_8?%KWmC-3#;ey#q$6+5$EHhTM}<em04{GaUF@9}c=cjI{ug#ykErrd|?-eXZ!WHx8?4<bK>d(u5Vp?W>(9WIRxu6eBBUd`d)Z@-k`-{D^LIeLcOuE#9&$FzH)Pkkjdns(y-CiGpte)9KKPp+S+@`!P5Jazt_Tn^dB=0QEvzKQ3@xQKeUGcNoYvo?V9k22mGCSl&s!a`APX(ov^*NSpc2EV++=E;ok6@N=MjP|%;CF1=lYq<Na8UH5CH1b$Tv|-CfYd_IB@br9YeRTf#Sv1?yC|h1lrB5C8Ypdq%uhjci;0I2$UkF>-v-0|3o=f|_<Ws>m-GO;$8y4c;Rqjc8TlqeMdEtGM)hw>-cllc!i%sK)TI|7z;h*O!hDV;MYvEe-&wM5p9G(G_FXrcS@|eOX6Ytf)cMSflXFo46n%pmQO2vnj9{+;hAbEqi#UKU68957jA(u$K8`fOG_d#Rpi((FZ-R0w{S$g<vF3&X^i!AqSCHIJ!+KjNfshp>oPt;!I_g3FX46oke8lTTLEqr&(^-S=Vn$2<$!>4n-)WP`ax`(Ny#&CU=zmh)xHQp*kgK{Cv`9<nJlf=4|$<e$|vy%<*o3VP>vbf_~$<yP_-1bbEXU=LpoA*P^DgFNnvv6T1n_rwal+UiX?_YZL54RMx>mDm2Meu4ePf#I{wUlQzSRFHhIgZY?lrf@MD_cgM<#XZ{G<#rV%zgCaC*jJ?e$e-F{Fh$Qna9{(h~`i#oyhu2nw#iaOz2_I>k2WJ9$(b0%L+pt#TZ^(Or}z7cuDU?<nyRLMb4|TUNN3>>0PE->|bjSm@zS|jLe{G=j`2amVH0WE;t^AZBh0K4AtNOQg+Mf@%f<fKG2-%^NDM>oZDFzYqotuPqwjf+QwLH=TWtjSHYm360nTSH9%wNO&mM(NH!fl8Shc#t>{cLScCnf#5p(h`-Hhgeir-EJ8Z+;N7v3(Y+bCdy0+wcW$bdrAfobe()|N3;d-1Jo97`1M!t^h^OM@=8gFam4v*n?vxO!6Q?Q@gd4#&>1&ooebW&`kyqmI(3Pa`a1uzEL;slVnEiwBfIB*u&^Jafo`P|nCZwzV%SVN6)PSWbAZX8#sbIsyaoj*>$kF~bPTUP4cX?&I4Pany(gx8av68?<+EMx9{3H>e1AzhQ^;n~hV?PTo;{(zo$6;Y^nS>_NQ!+-X*O%orSm5HFxPPU+F)@ZmEnmw}?b~o07eDCHuNUOiMcfypa)Y`q{POpQ+XC|LdVw1ma)UJ8W81{P_pW`dpUy7X&H)-3!xvVi%UyOaWYaa7`g5SpZEXgg!)-Gy43X_GiRC<%dw{r2A?8{wT|6sg1e=(<(uqV#pivsIC&d$S}HDl<QrTPkfF4Vx(ydRVr!vTC|6XXw{$p5$OCt`HjGi-BqR(@db<TgVEDJKugIXs0e!{>+IQDfrXqslR1EkCjTklF`6N~zKHRNZ^BDetFM{{og+^x=U$6n$-V7r(hvEPTv#8L7q5yjZr8#>KG#e3nG!HCE@J3#Q^J0q0X$PhUCj`3SYWIDW>;U(>j-zvI|u?5qB*>lRP1dap&!5n6wL+x0bt12MJXkzp7P0?uXnd>&f$;I{rwieD52qqwgUewNQ1yZ_}6uUDxbrrGvy)h{vCdoTfWm3bRIMzJ9rw=>RTaF9MVJGNX(|5_tyY&V5mVo#8I9@;CoAMzlKJ-~A{Srsh5g*{;0!j)^s-{$AjIS@2HjdRL7-B+f17x?~ZJqXU;0~W5_`Q3`}j@Wj0nw!~sl6yK-Ejq)sXdYKPPsvQIR-O`Pu4N}ni=7%H@>QT3l~Sird@0iN!?qEas~@*~dy6xM>(#1nC%E+;%U07f71tp*496H;PnCW<E5}=!pA`OqY;x**TUbHk=L53?oYOf8$7i3v7Dti9%`|Sc(sNiRuXZ?YoL!E8bgn9Y-r8da)e{E%a;6}?Q(DQ@_>jP<t~5SO^<3@m99P3z^o_4ZcBp*-13W7+Y1@ss+t}_JpTBnfw*j8GDwH>zzPEkUf8aX9zu=d|Fcei6*MYs@mk#Gd+mXXH*IC7h<=_Is81lGk_RIRLTt(Ff)PCjo0(0NU(mGg1>T`-MSF0Znvlt_((dn}Rww&xr_H{(-I?ltk1Qu4|%%?#qa~}0Vtfx_rBHs&p+0>FNP}cDrH4em5ikoo5HKb|;-@vs*#a&v?B;)ICOh~8#@u1_d$UOz~7W#8GpKSQf*7$(+Tjjx7txW0?16DuQK1}E{=v-k`T}WbCjeU?j<iX9`Ypi`v`Al@a1r$3X_ey>lt3ihOdhSDDwFFTOv++=<6DXxHXYPW<cq@uj<nv^v+4EX_SFRN(P9$~R@P4fJqPZR;*ZV<h;A<3p*Q~`u>mm1vJYrt1!@M4TAyV(LczmHiT1Jn?8klxq#Mz&8a1X%%W5PKxuZBE-j}<0-jF-V{XGS?2qo5V<JNUfxqO1$;$osTMP>rOx07^LqTZ^89jei)A7H&Thk4uKJmLdMbt;N_}K3atywJ1^L+i46+yuT-c`wM#}*6K5L<gPjIL+^ug1qzK;-vD?SRDLQ~gktN3m8sqLb^Doe;1S^K9a$-o)%>I%hvtvjrZx9Y_!-4yKgvYbKl#19Pki)_NMC5VAbt+i(PQghdMfF<KY<g4nvi0wf6&-?_!`2%u6o2QrAo%q`WdH(1-@9CA4T_AyfH^0V|D(!dyFzk{VS`P@F1;by|5NryMX(74Ib(>W0xsjRbwLewG^g8{$|~0r@5DHOpWf%@EIFNe?J-}_(~b;Gy_I-C~@E#jE`n~0<CW3TQ=>r>i2*R1iL(|Z8YI`)Bj-;p;`?5Kb^6#6`vaCKvxKTkO-%+&hfc@buFp$Sbgxoa>Z1Dy@<~d=_OCdmnlDxV+QSuG~#?WqTt3cLAH*(#7XZ-Q8^WVu=ezz{4m{jSGIfe<X(uM(60k7?ZiGd>6<{09{Cb(?u6`U!aJCLH;XeWrmXElWj?Fl(UWI=baTnTp0L6mdV_}feB-;EpZH#1(H<0?1B&Bithv%-Dt=>_V@dFD##nPo&DQYCn7o-e3qln$)Xj!;MsI{4O>uKy6YKxk{MU4gzJbEK*|TI{<^AW(`P2Ho=U(Sqz5-dldLDFNHRhk~)X1$zbB}h!w(jZqcfhQ@ZP>Pk_-?PDR2-xxpt<Ogs}1)!Y*TqN(cD1pwZCT7?w-}Cb84UZ1=KtlPY*jj-L_f9SbPt*HMh=jilYlB_8Uq;Un#Vq-%r%U6c>6kjNy*@IgJA2RTS_7Iwxq20iSn7UIM-|t)t^BttnPS-+;TR&2>t#fl|L2XU~gQ#?l3aDCgwcCFQ)w8S(r88(YQSyPN~#zjIGnA7dz3=raGE<1xR<{~jEYaP_*D`NOUesyrF4tJF2QuBG!@_`UHJo5E}8>6*FzcM={KImIcTyQW_o*NXRI)7fe`VU;Qq&GCYD4SI8%%lQhGQ#b$CMbDm#snuNiP#~q4W9)Keu~Lz$kLbTcaRiE*SM;nm>@~5j`-4om+Vu<l?%-T$^zxU$M_<L_GRw6hIoh^I@2Py_HY;l?#iR@Vt#Lc-8%RuhQp)B~2hY#I!31?M_@>eyP3Lp@63{-XU&O9L=U_ZM7>ta;7;829(xNW!-!0F!^)Jk2XVgV)ehD>s#l3&1J=6Qhza#kj;=;UFd~6*BlKKVem4%Nc_G4uXJS_QV%!#R$W{@*3SXevOAYj`-u}Q)iA@++oOW5wfcUY0Hkd~i8Jj-W@Rv4SHs_A@J_a?`|y50Y^Oy`y`u@)2<;p+i6p7pP@^!d{FQu+bwY0J;-4X)xbHWx1g#W7ED;*j$I1Nk}51=YSr?SfwKA?LNIq%|rY_U-{VOvMSDP2qGM(BFR1f7PbqJ`6UhN7?Ie{@DDSd5HWxi~L+Oxn0;9vM;PDp#8{hkMrc=&x3>ce3)~W9JBKrS+PS>yPN3qNZFwvFt|?P!rFrSHo528;XC4I|CVdP`i!kOZ#W}VU)N*<E~AX?x2V7IJKvS3*Z1j%*Qd{Wdr`J#EQyH^-g^n>IQepQ!CIV!qh!qe;REr(yYjag|L#rriGC>m{Krgw_HJ<1-pawYX6W-)`?{VvpGJsZw&v$Eu#3S+cy9Yu@+E=ELT~fP)JU{qwbK{OeYbpmlfBA{Zb$-dT$C6u(nqLy)|d~Yq<Aib&k5W{6qn4mzVKiC^XF!+wbe}=1^&am!tq}nG&c)=9|*s%a0lo1YVP(jcRAs9?JOfbmQns(j<@`4f}LbOCW;~6H75c3LUjDbJe`sU`~luRiQRSw-Rqpd!NdK$6vJum1#nY`7{cCypGkPt8P~Xc=|6sgb2=E-ls3gl=bsC$(!(iY-(aV`@iN4%B)pTyn9Ap%*IDN4{ndp2TMvd2)x|EI*W~B#RZjUbW3KEL>R|A_GQp6sS<s^huK|@>_`4ge+hI5;KBNBrv{GYVx;cnEM`A6+<aiBFx7H+S&=_ev2>SEnXW+FW*Zrn<tE)9m6nBB>dq9D#O>x>F91qS1!*4;XT;}*%_pGSg><?A%7yh?Wd`=s^c>F{2%j41Y>ZRst{i{p=_5AMSHb0g0P`-}ZS_frE*D*b!<84cRemcdj`weEMqORxk<FG<7;?Z8QO7{0_yjeNAO|pj7oa<Utgj=*>dZ?if!0S4iLpO?XT+hwY=lsKIB;4>ZJ2n(Gu|R$9Jn}v6aS%RRU>L}E_}B+7*5SNBKM&&!47XS?ReC=MqxVx`jt}5ApeQU@_F*UFS3J3W+cU;0E1!Xtk@365Vf^78aGqih(|<UBxd!wiYyYXA$q#yiyx;fyzUHBP8Ok%d&rLBGoqfVbVZV1qbcaSYm$PsLEcSXG@`*pQ|4lYsYghrpU{vN|GwDp&vw~~5Zt0v{MSWBLyv5nNf%;&8u`>5WE~;bqg$QpN&pYboT4y4HLkT(g`F*rsGGjhI)FsA@D>P?1*Tf&??5DXzFCz15;QWTKV~^P-7@B-e8Q2nNSwQJ}5WD6;@Cfejdhy={mxSMiz6aFVf8g2Qw$HJ9yd_-kZJYEi`*X<sj#?I<FCWr_bKH|JGmY|hy*oXT%q2|cB=GPP;M^`8bCy=2Y9pPg^!q4p^q#p`c<uYsDf!0ekuo`#l5j*zjdGRxJ&K7C(^?$AbHh8`>_40N*V->8x0ZYS9DpO>*?(Z$;k=XNO;t=C<<t3)y$yf3jXIRGFEnP)#-2o!DW!)m{G5Z2OsM@YUs*4L$9}DN0aycqe2)Yy>IC_l1#)W*@fYV@U#!%yFFdjrckuuv)Z#2(Li<Ks2VX*k8e^SseZ!A5@`ck>`xiDJP#Qmyd?#LGzKu(KjL$c4WQqfVIqq#v4aHH^Am4^-jFoyytz9ejvcmln`mKSv3#5Ly1g=%(DDC$*{6vT+3_np%#@N{7Uck7~Q3{XJ@ZzsVz1h6p!&-=sM;eAk)jGm6;~98)#yyyKm3letqY$Uc^TcOYKZCh}ayxo1R_YySU3-Fo9Ci-%VK<<&ZLQbBYsCM!fBdk9%IbLn=Xvzstns38U94HzbjUp*%qN9$YL@g^J??;YB|l={NWe4IQt(W&{{yV$ZGw+oZKRE}yYEz7!(+0w_6N@E6fQkE!;^CU6Vn@c-<Z<1r+9btIL$7odkc5ZtgP{?z=GmzY8_jQe__9=z&u{4?~<=NDHl|(-+y;w?*niT^!LoRRvIYV5=8whyZ1DP8%ppyRc^B5<ReUtp6dxx|4+dLZC|;kD{dpZmsDJkiS=XnD<|Jj;5pFzqdZqBeCXp5=bjh3uF*nYe5g46Pu5LF`qHd*kv*$ADX)va?RzTwo5I7mUj)FTNL-P&o*WxbJ`v*TonA|<8-%!Vn9P^h*p#yvQ~AELp3jl>>^yfGzx+6dJe#VSRof@AS+nGIps{(ZStK>8#ueCSl>_HqTyqAfo;N)<E7*T%-?Gj5FRyL&xU~|mk6fd9x0F~(opB4{;1P@t^Cf-kZegyRnkm=T!ZAF$W7xsozjZC<sSys95FbYG(ROU8sujBR!`QVD$8BCmbKpd`w#F>Zx*2my&LZ#3{U%Z~8?Noo-MSCf-kSMw5p(hR6g#8XR@~+mNVco=%&2u;lz;pmE0-AI>kNQB7S2vt??=IA%#E!@oKH6Ap>YY!Inc-^#AWxL=aG3og*nv-4=8gJ(_U21_50RyY5S4>Tw>?P$gL{gLmC_A6+^E;<GGfaw>P~B;+ry#@*bPSerFip7jE%NYP{pi@NTZkv}Z`j<qGE~Vk-In^ETBth`mQbF0SWQ2dmmA#p)IMukM#q{iu7^`10l&PhLYg6YoQNCiKfP?3a~7{<<W-Rg9lt?Dlzeoo{omj=!$_&2T;oDt6$W&xNWLLs#uL&albwl!o2>s6FQuzgDr|&$L`FIIf$c-;L}K`6tLbBHtkVk!6Y3g_kbmefi$^>ULBwbECRHsrUc;ZA*R_t@Bau_+zGYC>z`T*^D!4D87s{jhpewZ|Bcq&!K%{6L*ZV$SoE<is?Qmo?cK)pLy$jH*UIa#~P}dS2ODWe#@20vE%K1kZ4=Ov0~nE;i5!MXLvrn0#_2QtKX{U9vr=E#+>y2ye5*g-t2eMv4s9F5>p6Xw{lLzek+_6{QZ5x82(BfAGT}Q*Sv@K%~BF3*5Jg!jR0S6Cv_ytmJGG+*EM_Jwf~k6`FhtrWxrC-eF85$pLaH{C@?v=zL&LlFJoAO(QWL!U?ur{(z*?%|AFf<Nf<cB%P<yh9Sn2q=j{J%PnrM7&cg>z!r0I~tIv$JdG)pJTivcxt9Jrctr_yroA=RmF78h=?|UL!v{L;YVeN}QQ}XolFmG5RwFlxco=bM)j#mA0)MNd-?)|lG<k}Q_J%nei%G(In!fo8VysOflWIO!$n|wNhxn}>DIZ%NSv-mbWsl#J!r^I<{oNJBroMX~{`|&z@+yP5ddmilX+<Pkbc<=su-2TI}-0^J&z0kKo%onR)rSBEvpL1Wle^mXT>p;gkkr<ZWFD;G*ml)&G%Z1A;_ryK!T0PIi%Z=Xt8|)wE#}69I-6gFj=VqPBy+32&`+_IQAU^?2S*={J4K79Qd6;a-p5>tVr|WEG<S=%?QBVw~Yi6Q3nDWl*Y~=XFw*9u<pA1*G{M2NBpsdfeeMg^P1MLf}%l4UP-ffht?*u<9XOz+w3ICow?<pqA(4JMkV9L7STH<;YV7$Q3ux4LF?G@V7<;+q2PVb}42s|&#Me6(xme%~PjenE+`C-Zaynf%bb$q+m@Y}rC#wXjV^x8Q#wZ@R~eR-@Y>-<9Px6J(j-;QM(|AD=RhN$74$RF#jLVwVng9oxN);?O<xi?@CyW-<+um-}j`(KC;fot1OMC1K0sTKX%Gu#^sPB|7_CB%XccgBJ@_n2_B2-hR@phBNFN9WlV_$1Q<xfgt5`6Boqwh=Ku;?{g>AA@2%aL}LVew}n*;4$h89KN~sS+0#bVf#$i?f!dy#+i9Y=q%gLN_pTLK3;RoSrr+tHs^`Ceq7Et`UR|E=N-14bz!gkL~!Zc<!7U|hTbROpwSl=!EWKqyV|)thhvX*>Bui&4My=L8=Obg^Y-}ruDH^z%|`qig(<>&iTyo(^Lf|~PvRT4;otNPF0Q)9XpaM9i<f)UvvaEN%=j6)#;R+V@>%H_wd<X)-`qRV2C4Ocp3+y=j*$J{K(CeLGq(!A%Kb!dN_P%9Iq5HC9$WL-M(?m4G3F0v5yj@B4W5>Z_*A(FgP~Wp8+gDME2p}%Yj(hb!H4P(*1viKuRdH2qTlysoZ}kol6claY@*^=xR|=R?R$u=T#=pf*?#c3VK^u*E(hC4>jUB(2JXBfIM81X&Ps8FasB{Wz1)+hc;ky76r+%B6@6UAdyvGHrQh)v`LXJJt6xQ{L32hNj0ON}Fv89wzb{;62jQlH9#0;9f@{VRf9&S^JF0)+-+or(_o(%z_-KGLu=D{~XOiCuJ$DL&$$BraP0~jsxaJ?Vs;w&^y-%7iVp1ufFNpbX6>r2G{XcYVr6((674|&>FIN0|)tZ>X<A-==7cBFw&hqg;bUw#?_Xfvli)?f4my+;KhHF*!s~!*Vx(#9LEDl#|?YYn5j8#@)+(Pb0aCl3+Sk>z=f`emhQ&-27dR{}#f~N!7lmhaX+RvU#zg)-Gu3A8^<E_FycB!~D#XTN!bSU0D^w|XLpN4x*aUMpv42$-f;W6SKhP3sJ-cn`P`dj}PuCcrGK8`lVch?^b)Ze$vEA}ntp#5`{OE8QR$&X`fC$Igi<QtJUW$uh^AAcLQ=D`SgH^EqQZ;Gu?Tn({l=w&gz6o?tkcbSiZY;|YeTen~O%Ocse`T~ESX2)~pr&byU!;q)$;A-d~A8-1ZH75WtnY*A@L_LP)wy1imJNxEx)`;M%EL^nYTA^D$JM9{!4dYVRl20gOjq6(64m?fFfueE@R?kR=d{yS=o>gm%GgE6|fxRnyOOECPdh{=hH6tGw`bf~dY;0w}Q9NR<<J0`$Z_SOup1W8lUAva+ZQJOn-Z93~;Q4*dbHT?QIT|SHJ0{O#@cgDXU^3$R!~$zeul<Jgj)-}?JSOwKbsfaAPTzf$>uR=S+e7CD`N^!=yqE8mkKwogKlt$soy||BTO6c~Pm8aSR~o>X1TEA%#|qr6oAu_+!UbA=5bFI@PA}F6@wlul>t(ZUSc50Tq*FY%U_Q4J))wmy=`+TY{!czTezL|m{T&>DZ*=aNKE7@1vqpE&KE`-N=faS2bwBGS&xxLO!A#c?gQE|2Y5gvufy2MAYW#eg&e1b)6>@EI=!MVW;iR=>!0W@cZs7pb_(blh(pp=MN<i=7BNoY$9XP07{e!-K)6|C|+Pu)m0T2BUz9sshf#)H6Us)e%4MC>@oGh6Xey}(;x=QCy_N@B+wf;&xm!o>GC5Hoyxz5p8a~JLd=J+*SD@pYV<UPTmJj}{Cj6y8~HD~4NBuDc#Dh81;a=Fjc7>KV(_tly$rN0zE*fY<me*P$?I{f}a(s(A|^5XN~wC7y^9XShm?}pv0jB`YCn>xN%dw3h;Ju_S-HRWFn5$i1z_wQbM1jx^Ru7O|nco#;Twd^`OYhN5>4(6xk$KyeA%<!i?jl)%cUkGkoa>=l1`sYh?buO_kh<q15!7tRc8nln-*|sqZmwe7ApDm8ZPsaJn{wW2fcS!h+<~!`c5HsxYc=&_bUjLo3|AtfNG}k}N{T1FA-=X*5bDZL%U*s!BIJzi?DtL@FX8t9Y$7#%3k&f?Z{Qic{|GW0(;I4(T^ZCe{kUD*~@M-i|a;+pTPdd+JU#XsU^K7X&%ZiG16VEdH`4De_%l*MV%hK|eod1NsIm<Ffu));h9hz(8eoyM(+(!(%hiiXo-;n2_lhAXM*w>!^F1Fv;h>Z6DybAEQmRvLCy_S}nLrwrVK=QG!litb7H_LOA&)MshTO6}Ym-%kTbKi^p&if$&?`zp%*uwI1c3B)K&OhRw;DDk%uI?*w{Y$7NZ?Avz9hD2<`^!3*{T24EVs1QqcAvz9%Nl#gJE^s9+g4{kaZUnufuEQ2{Ecv2biDL6-t3rX$l4c9&L9=vojQkw<*Vgm%9@XG!P2#W6PlIsU0}Jy2V3beOY~jUcieRiU#=p(@kalzC%p^xEOU^EUbxd6G2h1WWtOH`^s~md_6jyWEiq1y_cz%!I_7;IX}`>^-*L|u$Jt?xh0mgea7qs5W5x(Cz>fgi6y-}W{@y(tLpXm&Sy~t1DQCahTH{-ZAC-TGXU4zZ%^7Te7QR{1x$E)@$QfKNfN$-c{%v#csPmb7HuZIMe~V~_C36%#MD7u;nPK<cUaK5?I(e^0hkri$S&Pdy!o6e7m&Rp=`VSl0k4NCQXH_5E3lsz9Id)Zjf6n-WuWAGz3jNb`zMDF~SFqlL$7e9x`ca++S|?q6kH!-E>mK-ZF1YtN$6BhiKVlq9PCYR6<(?g055~1IXVmz>91x}-DC`>w?IH461=PCslB*NjZMbT=HX}Z-!EmrGu=XtX>2Xdh-tTDhdu7iQm&fv#7EjzN{dpt%jCor`FOh3B6X8DBar1RNoUCbYWKi!?ISZZ7HSsd}0Qn@{PvO3mJO{_n;1pO27A=mEcWt8b*-&%e3x0fZn9_4Jdg;Eu_Vbea3?&9upE34wob^xS5ATpW*ZHTA?*Q*z-;cL`=1+R?d5v3R7%(4M8yXZQ{xsLoTmq%IHh_cw%b1+8^d38TDefDN<U`Hxehsbf3<mjE=kpo)IW5Ou&v^UkN^%;~15Nwo+4-6NPHQUmnb`04Q}(0y-fh}%@ISWcIGLbL^IB4zV){GI&-C|hpY{N~^Lnz8-u6D(^1;BlcUsPlKD&mWqw*H!9yBJ==Pp0>pCj*Ac7FHWJ>*@@^U2TYaa4OTfnJX67v+nn+H!9dkEi&1;hD+nFF7XR{GIN%lvvc-4`Dt{@se~5$BO3Z81Z*ugP?_Ea!jh<9yP%Ew*OoxcAx!c8LL9ae_ppcgA>0$^4#4)x!)VqTV3H8Kpgen_v-KdAYbar-1_}h{e^yh?hZPMYowlO`~GvG(v^9u`_F!_<9F-*O#Z!3_v`r`8Sho$x$75NsOk7}?E(F}Jj$Hw{lR)5ya?@=e%Ytr7k*j4ZzS>W_t)L>0Q@fHZdpC+FQ2YASgoJbwfxR1_RgKbs!$!Q{JvWM{vhM`MwvpXw+^2zVGok!DfD`t^Zf1Zz%%dIh-*44o+{4o#`*Ot<*Qm(s5=;2uKKLu?*hAgX>g2d)|{?Wty0#N%9rxBB5Ub!JMg+izwGx%md2`DKjHe?_<WWz#<y~2?o#qAfLo#1x43vkUE>a$iTY|7TXUZ9MCaONc8zfhFbBQTmFIntbZ*dh;e)$8ET!O?&entQ)(&*uTlvEseui&3>J5jCU~~RxFPgEEy1^K6pw1VBV?<*{@l#oTug)}_BVQJ$L1U09{1ROoxsK(7kbld#&6R!^eZDf4#<Df<f(L!rMIX7H=Rc}5pL}$G^*ZVx2l~Z2m!^)npx6%B&7!Rrn{Uo{$hmgLqatg|w3%B9+-ayOddd!>e{`LBWllwCZI?atcKm|v17{y|fQ4MDT;tC9^qmek|CtkZc6lK8uDzhoDh^`r2;D{G)S(AYK2HX`!*uRLBLI9vjQe^WPV%C0+1=6DS<hB9&jx;h&dRTlJuB0*ttQA#oc8NkWlb?^`Sc1s1^Akk^@6!TFAwvMz8^T}vuD<6p3y#?vF7YKpKw37{)-qGz0}Y{JME!Wy9nrgD8>lCQ!XrK;)io>r@1WlCW`Y)v^>>%tgzOZeJ?xCL*5oz0_)NiSm^RzX`_8=9dx?pev+#%X3!S0{ZrOEpz(%g;0SXFpZ=Vu=Me5k_(fG8??ZknYpN+eIR9GO^81@}Q0qyF1`V!x!dwCKl~GzB>(^0{HBjg}3*>mm;MS^&78I}@<1GBm!l$gc8u@DLBgN<!Rgd188Un>K5&zQUhr+!U`n$mWj49qWdu3_tjj0>Imh$_VuDKen=T)TdySzs~k}vUy;^kWCUJP(M*t+KW8SOY+Y_fVb>wQ%HR^Ruecv`LA85$9>X&(Fksy<+JQ}J%EwC5>ClWQS%5pI!#sdqf*7yV@+H-j&7@qm-#7+%HmH1Bj59Y2H|<eGaykBJp08GoN_%tNxTpK9~$xJ+}RcpiB6gfq0hmghCvO&_)Az=KxzYmc=z7s-4v6npodPpwjfE2eL1-_T~}bw+<je1^CU_05ge#TEV-9)FiJ9kFLABiDDZiLp2%ybiyMVC~g;u6@ezS^wx-=`j}f2$mMAA5-j}nMd@q3<u}d)1&^Jto`ravvkiMApg>;DH~1~vX^9=F3>e@j)dn1<IK-(VFzyP3$7y~M#g-px~Q`!1{Lrz0;A5gTjq`6el9vQbpDTfaVruRXwGHHy{Fo5#as5kc1YH-op(o$b+MSK7+lw^p}i11pDFg@=d?7p72bw(lBPD>qWhNdevOjiLAQI9RPQ5yey(*;{7eGJwA46hZAnfgw2k_{x(06i63In4V{7{x;J|Y8N>-h-eAsc0yP|)mF)lT$jy%8JYjNWlb)DYEf<)&ITEFS|x5Rq1&e49(vg;q<qHIKZUSf6I^3n8Qy<2<Go+Fp@tKc#Bp!Ijf|2mC7tKf~SwSe(E+ZY7o!DXCp)Zt4>_|oEgnA>%*5{Sn!M+aAf6P%`2-xKg%sr^hVM<YNz{}tTp$jyzS`x#^MXmT#-L(2%SUTFJAS(ST<=3q*+^VZ<z?to*I^$qp+>AD;EU&6;)K(6dF7#85i=z0Ef_mZmFSm&G0fl<t`Vr+8BIoA{>Q2sxV8kF=pyZM2%SVZ|x#-}#9P3UQ0?OXn^u@h|LEeukZ?i=Qg*l)5iQ~kczy302E$l)RHDB4L5{zumtrlkU|H;?ME>SwbsOxI`*(Pw=1-1e&$)9p%Xy6edRTvV+2Q3@y?kJPfQ9;DgjzO%-M{@A6sBVQGGbmk5dK4kVujV2x0%WJJnegJb-K4$g2hBaBtb@}rR{vO!|WxIHuUkwK6WYyiBo+2C17Ol0Wt&5kG^G0cdAYWaERtTTXYHe?2ZO`^GzG3$qh~n$wcBgvSO739xBU)n@dn-K#^j%&5Fm-wGb|BB6%u}!X{`mX}eOalYA2gS<;gO8m6@C`B*Va3<BR#NI9s1jML!CLVYvJboR4p0b2M*{{?d!xG4{D&Ojf}#WK)$nD^qsS*T9<yd%7XnZ;jfz|o_}@5R3WBo^S;M8vkgV<4)`OJSL8FHNB7%_Ho&@&(hFyF0Gyn@u^IDyq%YPzpXmLDr&xaFXI=7%;W(+fbK)2d+I>~ePFfeJ>B@T=%n;8_x8q6u-aU79Uy|?ztN3M`vgREBMdr#G-<>@s$nXBs@wBj@yO`f#*W7x%{v$rCg%^0XKRXY#v#KF)Hob$v63Y2)-p6nmgmyBt1&%h2z4jE|Pd^WH-Wq=~s%>_d53{bXrFt>B{)Rpbt!E{e1n$B4cpVyTtLVKfjumI`|EA}Pd>=Y)>ixXqUUc2e&wt1I6vOBE`_5;HaI$19{HElqT)(7z6&`r-Ty=J{EOdj~JF?5xJe=kY*6Z`t+3MD6Uk2an_`2_;I1Btjn42m)HT^<Dt@h@B&Us#T>eK~_2aoOL{nxVJ&C&7cXHf6XMSVAwE6u!CIF13%n6)SA-}FAdXt~gOXO3HNv~S{mVFW7xoZSw6Q537oy`F(np*?~;5##S-m<7fvvo=9Vo&|jYcy`IFqSlMt_L^hHadz=F#eSpb3@U$V+@{e}m;O`HNHclTEi}iAc3s@@v7DS6=hg<sN5*H}`e&Hy#d`@B=FHE-*zJwzDAiy~*3f@Ko<RMM;$Ip+vZcixJ@a8aZ2#u#X-p1{LCC`$=KEA$Lg)BAvhielyI<=54+*(WhX;w*SQgq;{^vNyV@UTqe1@1^6+>4X%>8>%DID1MR6Ir2S?lzMxSCOjv+e63R~lX?^z9rhguU(&lf5V6U);}$p1Ad%$@hT|dF#DSTBF6fmLLDj(|vJ8_<ZmcC0{nCXJc&d#^0)(uNzZ9H#R&w*uRzEwZXM{eXSHS@jj>feDNOZ19&I8UM8|eoZPk<FY_F%#bfye@_VIYVfK#IW3Ttg*7Vw_+!oGjeMT9sdW8{Iy(b3m3Exp+-5AfoeKc-<L-4DdU-eUXSlqKDc1@!(rF-%vW@<e;yxayutGHP6F+6t#+PH%Gio_S_Z-P!I#@Y1o&Ro7=7Zd2@%xyfLJKoNDAzB!!XLuIpl(sR`PY)I@Tly&9d=L8L2^dqsNRR!a^oUfY);4r-Tbu*`P(8fCclW+=&L!O6nir)n9mQFzHFt3IGOPPN_?oBSnWb|A`5rqiR@w&<A5G&*CC@56%4(na2NQF-dgj8Dr|OUT`pnrS{CSziA7Qa|{<)N~_Dq=LX6|j|mUT@*`aSu(_xdjSy3Jlu#e%{WumA1fAbN%`?z2@&>5;bb0%V&Q%TPBQn5s`!?Hi>fU}Ca*EUuU(@$(yBKlJUoQ+>@*LQNh1NKkop&yTW&hvOJAm`3Bgkn`5Ravw8dAn-~f#`Nyy$a3~6;uxFTAxVdo^Of{D@H9${rgh3@h59v>!!!v?OtHxseK<+HvzTXjZ_#sFYkk%F^^}SkclWQ+W9NPgHO>jzzt9XzeW(B2|4!E4VE&xccT4BgO{;5p6d&_G6@OIq*vhjSu6p5Ph>Y1jfluN4GeWH;$$bRiY}WoySYLB}tM?EWJ=oc6-;HI1kiTivx`R6@;G8t`Z!>-o`!bAWq1Bt>KiYL5lcRibeF<J;QX6MpTE{Pg{c`Mzb=F0CnG)kP&TClrPV?PEpRc=zrXV;ql|LCi8#p$tvDX@eT>CF2X{jR4^hIM+YXy&5io3+topA0cIM^G$t6SS>e?X%V_o!!l)Iami`mk(mSc~PDAUU6oHFrJC>!(zl;0<gA_ZA;eubt@k6TLkAynIvfm5FmI0j;0<s=1s+@-Cw1#&c=r>-_GV$G}y8@8{liUDKD$m}vI-4$#hW_mB1?X&*-M)cPG={D<X7w%?^E2%2u^^>pd_8IihDRKw4WmmJ)DL~r*-tP<7kv*Q)4L0VrPdMTVZD1u#&#A-22Klz8=H0)`&ZJCAX2WLabD;Ie#gW(_P@m}A$PB<s2*Kv6X(y!(C6tU~EraW>;HdbEx=tVOzI&Ri}kLDDuJczT$qu6`PMn>|ywyk45q_(@Bqdf%<uWe-BBJ&Gvt}q|M`F4|kxwVD@uKQ!}JZ|aVSL9)$_Ll4+YC2yAuf{sC(Y<f-WQ^m+y9KPv%-AHhrGB;UMc;$DBD{k1CO{Xx!hOi@xrP0yG%J}CDtfJI#)|vD&DTYJ>qtLt+4L$|=d;3X`R^faYY{uIrb#&;r;osm*97+m8};2Y`>s7zb0$5u>bp*#faFfuM^Ae0@7A8w$PHGlX`lO#x9{Vu%k28f>k^vWuzT6bWt#Qgoqb?EgRCpzrr`OF)vo1!$Pw2rMdne#JE{KUFS4zCHfkJ=&S_#jLvKBh8YSvE9(sq#5B>l?(|!gkr_4Qoch$#xtj)Zf3@L_*VEgD9GVn9uQ%CO=t=|R|V}iFZsg6tj*hj7O@YzHTowap}I@e&I>+82_m-So8PX09d^>l^@;4d0=j)L*zb6(fA3>K8)OS=98#umPv{(GO!m?!2fK|btauU#IaZ!wgOM?AZ=$CAg}?VEiT98cYwZ=1HCS}r&>-e&aLY7dUG;U0ACbzkFS^XOL`j=86?HFxyKv)|^t)!tL<G4}m$ZIJrD>eVsW2Aw}%nQ=C~2$zW6R(Uu3Ibxrw6li>b$A#V8uQ^Adu1j;=oDBU_4Qq*WN#TCiJq)zgirn|lezK*@pz_zR8{Lmp*VtQHo5(o>%WLKZxTy!S37+bkr1Mg185NNmT?3P>^4!dA&ppNTKDB4lAMiCEwpsTR`p-1pSffvdw_o|AY)^zs0X$pBS8%Egq2I&&MVDYyl-O4A#+v6Ibpjg;62=W!TW%lNe{8#mo*Lv{X`JeUhg})WIq;vz@1wsxaN;b_Ig5-ADXpP^{87}%to?kYc>Lq_qPc%qqY*f{%`4e9ifg#Wqq$}19#_<39RJbah86B*j(6%pYkMiZtUlgfc&487FFySJ5$n{#UM|2{^jh)p3|}GEcpzA4+;`}~_LA>VzD!W}@QUagDfW5nI9>s64|@sRABi}1wZ2Zk6C)=@>vAPnc$rtR3!?ojw*Eomm(crzTG9u_0IE*_SXw@_`Fc&h?i%}SW%9KYxADBN<`4Ey;o965g{P*nzDV4@_=0Az^yZT9p5wpoX2_3(yixefaXbWX>-vJ64A#)taQFBR=w~DQ^ZUg|U!}o0)4KF<1}^Axu%Ub()Ozced}ca&+-mL-TN9Y(im}%;CVBW9!nrRRb->%d^a9#r<KwT=41FqB!9R2(dg{f$XXwx0&>1*-#QWrdB?iBR)(&p624)+%SQ_8<$LnxaQ2rKr|DjdG`YW?*W>>#R?+&zpo4Oam!@hbbbZKwQvJs9BeGhti&efHI*>pKe{>)}V_NKjSID7;==9^iL&X3DNYZwDBO@3?stKrTK_A+X2>jut6>}y_!?9*Z%ts1|sH{0iiTW_W_?*SZJIDfR}t~n=iVg1?Oe=mLRi#54U?xD^J*S+*ptJq#~&OooK`SGZ=UAYfde?EXcfuF3fytHn(wxMerq4q7tqN`$8THjg&MAhf9js!bZ_Q+n7&jddtqJ?T<^({Y`zw5;7$Vsi|he&=w;i=tuwPOk=msBpOoK|~^H8DjF-trL?1}uVCaB^<UMPP9zShYlGQ9)Y+Ik`dvlR&;^Y3Dpw!-?OJ7gjZ}Kj$gm+J0a{ZrF_l6o=WZ9Bgx>dY9syD|RmRKb%YDzWG^lok#w5aMu@ek2|#<Jr{U(@*NVnE|B|8e)b1veJAvcF+YG>%i*(F`yuJN;NMSPgOkN<W%bpS68FOI7vTE9D;RlJd(R4Q8FLFJ<wWK$%c7mv`wj!hz0WE)5Zjy3)M;{We|j$GMm|VC-(tL_v$*PKCNbWFVtNiT%WDDs@(ab8VAmEcPA&c%ayEvSImYK;t*eB4+{!J5Yd~>Eu)hWy%zTDxXZ|rByvN;f*y~vE2KR#}Ic0FX-jM@h&I-;eMstyh=d&Pwk;-knU4k&Dx?LydJR|nDaVKV|o(;c8?{+Ic8OiIe3n`o$96MUP9Y4Qa3(tRqn^IgM6bFoupG%%ceV*YR?zOMqtS9|`3h#O^j_SU3$MuX+=8il*aN2eB>3s-SWaJ!B*d98w$=40ECXTg!R=Qv3XDwY<i}^rYE)B8)xjKA7#k0Y<W$~}2_sryCrq$J_>D{)ljx=xk>2e-&JksY8L$W;{)wlBV;Il*j2JV{nT?ag&6YxaRJ;!vGay}vZP#AdyiYwahBZD&m=OsPElKJ7^$L1Ox@*^`xi`Qb?w75qmPoChMJMJ@y-g1G~dH_E2Pw?(Edmi#Y;7|Q;t^t0Ob#tis{7)fY&#+^BVOk@nN#9ewc=x@d^aL_Lvg)CL4`2S^z4(#YGVdp1cfN<gm*e?F!&X1{R_;SS>SdB^?Htb61nwTP7rBw?Ee-cGa^x5z+Up!E>z>gOaDhV~`2*B3R`z$I_7JfGeU|Jc&Y%hSZFu~U`(sTx$uFzgZea4mh{4!~O6_JE#YHQ<NahS4<pLT5^w<P!PlsL<^NZY@=h^$Up5eHdY&&`?wGZp<;P1U{kO!F1=TFC1&RG;BKCK8xJ!9y&t_RMW`tM)Tmxx|=#Hv{L_&mQ0YJ<YH!q_10dkghgxn}^nN!JKh!q&dN^r!<X1AnZ&8~1Bo8|P|imT!Nw9@^L1!>{2WGrszp*3e(K`|H)@V~`(bC#&|R`!U%(U)q&tul2OLwEFW?>!U{hE|dMKf3&jCxpBWkK1dh2mCdBm%0!=q=AC?(Hs&m}XP%FJeT4Qi*{v*WS?lBR(q3lHtsecyc?pW6M_t{|ci`9v+|;_SJUdo>)9v-t@b|>VUF8CzzC-A%k8|sHl^5k&MHl&^E%%^rIOi)h{jZ6_wo<G{|1Vs)k9v4kd_TqA8^wU3Er!P4Li;dLzhzDL!+CoESCZ67=$y>Z?+3~*V2tRTA)9?<ZC2r(=ufkgOn>Mf`~3TkuC2&*=>6-t*cqbt4Y;fhGu`VJ-2++H#5$6FHG9CVy>T9q|JIJyo+{va;=jL}9I4vlbnTP7S5;i;`VQa~mO1bXDxXaDqJr^h=VdHt-6B5-jOx(zyyy6w;v6&0%dky8BKV-dsZDDIwI=HwRSr0|SD-5qs~0c_mg5`U@PpY0%treM4Og>Z68Ea#@`Jv=pOhRssqB{2%DR5N*Y|3i`*3S<5~HPXc$xQ!`iE~hp36(XT+dP4spEY3RqN9zOSbSEpUhfQ%=IQ5ckHJ_n@!?%#*6Cf7|t)X7el^V&CyQ&5c-CXS|{D^g%+$I%_HMPtQ-b71cs_EgBl0ziAgVywY1TE<nSFN=Hj#LlRu;PotiK7<e+B6c|Oz$MN^4<hKF7IX~1y``zIGQeoBi6@jX4u)$qSC-?6nmy}}h3f^l{p<!iP3I8+RNCi_!fG46mdW4xw6v9~6)cezGF|3>d{v#0vlxA1RaN9$SBr(ZQ^8P3-=<Da0fQ8N8{tcyu!7vc=b4Ql`ElGpytym5KlHaDS7Xm0k%|87fj`(2?i(B5<2i1XpziEP;p`F5MjTl+3=Lps9*>+=(uoXq8ob0NFtILE3-MD~hk1*q#{&8}Hj{iYA@`W~8_BC_^1SK*z0N^n!B(eYQTnl&(8tiyNR*=zY$yn}lF5!hDbUU^-PeCXE$PvTt9&fz4l(Tsi1{q5&>&j8J5pL$N*#xichdKq{c&(1Z?80)`%bFENkz^<QZ%>iS3xUQ)*PCQljWnGVGk9%yqHMdp{y%UVxai2Ho@1E!Mm0@hASr3>J#TV3l4{~+JrG@*0d{fR3bDmh`$DJJXfjMNPMy%JT>O+Mt$JyR%&<cXqq3R|6cD^*9>Cblue~dmn^q%t`r@evCw{~=9otOvc<1vd~yRqgw+CWdiXFUVqr{sNkSN#6R`~I%jJuo&+@*(h>+ZoN5YR0QH6P^M18GK#|XJk+^{H$N;{fFsmCh4B$Z<m!h-xKdCant&n^=Y5I8LWeV;!2LaWjz^8VZw9J++yCO1|c?Ia)$T5XJ|jVmVf8iQNg3p8l6-#TsNZ6UuX^&vuu0++V^xXF}QiWS$3}C+?B@RXUN}n^2ti87cmoZTYPp~F+BS-tOd&bDBNdOr~{9&%skLok}YhRT2DfLm^pZH?!9iAds%9Dx~A0&aiF7|@Scs(Czd@FZgHeZJ+OXNdLPnr`Q%Yt&o$Ziaj0LhkKj~O*T3)?ttr0g?6gLL%_9u{2xmVzxNw_e)#diQebzERoZ2g7Q#hyaY>mJF4(=g~`)I)!XZFcw`@8i7l6<m~<`zx*+v9&~PpLf$vD}K?FJ<XOB0qLzPSG6q@tx5BmxQ4*wx8btG575}gu+Xt`kAKoC0GyC*bDa04c4}LKB%+Id6r3*d?(Js1t+DG<#6du6_40N@u$wJvIi!)N2g{1PGHo&nOA94L_Se-Zbh%D&z@~Cs?)uZv-B_0w=U~)iWpn;=G13apW$cbF1|g%$7jCRVLscC^C|Dvu{9<?pQZKtrRt=g(5M?A&p6EN>Y4M`#Or=>|2z2;6Xd&|9&dl2_R0+UG0w9IMn*qVUvdF-9w3)+emA)U#vdX#U%s-YP^Qpf?n}Je2d+QagKJB2ea=3l>rEEeZ=ykU<o*`2n<3Yu#_6oNPxENBK+|+H(=_Tc<?V!glu4G)8`#Mb*`#jAD}o;(>r+fEoS^I<^(N5H%yG{ZomFn1yvB;jczf68x(mCpn20{?<>qHs(2Dan;HewPn5)>$siA4S6!N@_>8SPTW8bJ8h!vMOKJ9n+1y?T3#TuG+raql=zka2#r7>ad2*mVUD|h-bTJyg4r!teTan6UG?=zNlFgc8eGqG3C^~G$p0FHG_Yi`Y4Bsvyc7U6@EuL`VrhhwKPId0^?eWut-&A}FX-Y&4s*|pN+S`Vh#)1Lcb6i0TNZS)yaW9RcH`!~s#t;rwQ)Bfh#8~T7lJa_RJkS`IwhvYdTXN<NJjNO3E1mBv%dH$?>X3ZeCaZ#Eu*bk_K_31ph1gaj`{)0Yux-Md~mYfUltCG$OtaE!k;6BAdl8r|kL34(jF=98?Fa;)PS}r8MSG@Mk_2D1TBIR68$kiRLO~uihuA>^^nwDp%OtWoI@kQI~j`KsEP5IKR6lk5W2I?1bNG|V+nIB$D@MmVsOWVa6X4xg>YlLglzDCSHb985o&C1uOn~6W&)K|S>elul!$a5pESE<fb8J9Kk8cI(-@_l)xmV1sUzHruRsH(F`^(Qk2;QFnSq;sP2ljNhUQU9v1xQ4hX0Q0;ExGu{*ph};Bd$w?`M4y2Ef1Kv(`B9c^?WS-sKA&h$SvXFU>%ESF%d)g9qnf2nn<E~!kGW4f7U#S24;&xDXl5nOImJC+s2K~NYF+!Fbk4RdExMxl+$>A;SUImFxF~%+7voYcIK1lWTFG4NF|K*>DOJ3#^%V{iODC*;Nmz5Y^~B8Yw61PbJ$u9#N!E4NYb2+2s@m^iO)d0$5EmoINb`SG*o(@T<7)Jw)?rTtw*dYpu2*tTo5lZ+ejQ+*5BmI?>wM2FQunCmG7&$*(blv1=q$Wg*#9K@Ipq_$IcRKcT$DOn^cfSu!6jp&F~1q`E?XL)37VI2EOw-yD(yOso>AJh99_rT*X!EcNG|ttn`~trF^_|prRzjAU>4~*H13{@;3JstAV_-$Ter3$_=<EKdP#cEZj5K*XA;IK;*)EesB$|wv1Jt39d2l~s65VbFM27=BPJSimBRH^a}d)wOtJ;(@o~8M9L%$Y>r3KZ59~3Keyg0tALkVotj$U1AMYK`yLHhMx1Jcik)#?%fSRM!RlrG;D^gri*rfJL8Xt-L!>Z}KSkYb;3~jYjcq>0#((x3t9i1_`$&lWqs<c7C$x7cFU-l29kJ`LZ4c5$sMgB*l_b}HrNPRE(jY_|0KC9Nhcnrx8PwUC7=el2rb#J`KXRWNXMY*rYnHSg23-9i4XhNs?mx9^$Q1>{BmT%abQiDHKDGNsv;}H`1wC#QPnZ*5Hr#%x?iyoajC-T)PeqZtW8>pV2Bu-e?fXjNP;C4^)4J=IXJ+F4D$h~dI)k8ySJbG08y0qpmMP1vQOZ_s$$wYfx-{UbU+lSknZCw8i*H+o~>DXtq)*b3`!p)b=SLeizKbW^<Q$`*ey4b}@Hn<3;XdrsT**bbL&*NN?ac<IAsQpLix#REUrvY=(P7tf8?_oUGSMqtecG~<X7UIuy^Bq5@wD-g3;ogr7@1JsEN#hI*oZ^KD_Z6N`;l>j=0LQ}sxgPEt5iDTxJAy~+*Z<yo=srpI?}Mz*e1j1`BZ(hxVb2d^Vi*U4Got)4V~!Ny8?0P}ci{M8FlcvhP6lg={dBF3>;U<2Qp0@$XEp1Z9&Yk5+H38*b(m_K<MZIIDSM5|v;Ir(7<<1_;#uj$hU^>Y*ol3)QLEwPpO|lsYg|k4b2TdMrSa#h!ES=wYy#&5bKYbZYxMkq8$dKV!|OCxUU}fPi``6uAA2iibK|h<411pA6!To4<7~Z(+C;)V`(3Zl_sjKqe>K}TxvzYEYLsr~s1!fB#6sj#(>fh|DlVE`ns%bBt?t(=_$QU7O^_{L1oy$~$*PG-pUCU*d}vB-bgywY;3}2;cKx98VZae>V`p4xc0X@lcn#*e6n@b11-(mJM~?Td)${D&Jq=$CpXEjeA&Ju^qL(5(yOqLk^7VwbQgQkyK3pCz;V#l+XSBNX*ehOnd?tbw_}G1$e=&2w*arWTF^(l@0JbT<4c0g3(~Tvanx?sK4taF+ZGvkLv9DgEDPt4n1IoZ%D}1QrzDJ9XG(MVePd{@`+1MD=3z;vlz8GhZ@8ZYizrbZU_6i!;a<KCQhJ&SKX*WCd?bGfRxdztxW!%<*`>wR!;}W%dRik|J7>|==6Kp+atEQi%1$3k4B01DXPq;W*rN_T&6`gNA6;kqOx7Nkh@DVB;mZ}SF(8H_ndEkXYj)OT~X}!^2^uoGR&-4&)6FG5A4a<H`o9`;IR&-R{7mUaFrq&t01KVouhw`Qs?(_cOo<Z?fFW{nNKJU$JZr6osmAW@U?k~cdmXaqMAfK%;e26*Ybs~9p#_Xw_!*BE|;XKr9sjl!T3M1&^Y1LRYb)8y#g6(YUe`*_g%ie`pkdDEKDgJEz`#2Ae`5Sl#!taj~c%X0KK#;p&AHE@Tk)S!7j61S=qd!E?61DYuCdsZ!9Z1*UQn6OC@5OW$o!;}}T6!l6pQ&e}_ySW?_vf4$*VsAlhIvZh!TLuwj_p_}@69;ZHrT0kP^f2_4^J?q72%qE8Flls3UmB_G<x}W(U|k!M;F$)0an=PhRJ7EH+ixWIQTdQrI;+uUjg^%iMdE`WBHDvImFyeDPxRv%J~UZ@9SO#PcYwx`lQS&srZQKxylE#Pew{J*`AY|=Sa1VTn^hl<UbSjI!i%M<1g<x=M7f#rXFeO`*CD^SOxhUV3pAeXP$Nct-qt!YPhcwF{F|sGS^L8_r?}82V?k5xA#d_f3EA`@VHhnJcHi>z4U4RE!!9yzj6!Pr?tk@&Q(i8z_Ed8d@r&6sBIOkHS_Eg18RN~=UMI=qyNL}T<meEp@IB{r#X3A1;LQ%vrhMetPVya?CP2R4AlqE{gS3mrZ7{D-s%s0@kjQxw2gRS9@9mfU!;_#AyYiDJ{0%Thgi8rDde4zaVx+d-6r~a%!gD)ex2_tW00tUYxB6e`QmsU@1yqIK8PNUg+pf_MDxO-4@=db#5eg01Q%~>)^XmnY3EIo?iJ}Pvp8)&5I?BCqR-m1%_Aqdcg|~R%`vVOb3eytsvopvoOLGYjMQrZfA3p4wnlQk{!n9$%zV2y$U`&qwcAU-W=#7f5^qO(@YBvIy|&bN4|c<>)d!Bf`%N$WC^eSR<Kv$uj2E2m|NI%kd1kyP>-gYr8IBj-cWeh~@!CCOrg@s|cjJ7em$?y>%y+itjc^d1937mnX5;?e(q$0LLnR3d{EeT_*iVZ6D?Y{2%u#cIuNUPdvv9+=;wz5rSTjZGILULZw0_dT(mGiyTrT@!X<SX;*}i&)Z3{i$c}@G$n}HXj+J!w>rE@$o7yKpZUE=r|JHN&`8?4Exn;Q;-J7Sy|?#SfGa3)7`cB6RQ7stM!U${)qQ1w4le=+<mC)bzonWSqc)%-$zwq#qwwQ7plKBX==PvCDQJ6aBF^Wa0}S`yC>I0t;xjMtiT=55HfTKF&3Jj7!ieAi3eS4lcurr*xtcMWyB(&Gh37tG~7zA+{dt+6ZWeKXMsxF*KKDlbU$##*7G0mGP!)O)ZNS`S)itUa3aep*-U0$sI~d)m2#^@Q<+<cAE(*M`#d34Nu=SU^wlj-Ky&rtpcnQ-q)2t%oA_$7g06c_rOTZEJRI)9f;zQ_*KzKAvvJC$ff`;1>n&VQId5WzA841B_JUdiykdlGesDT<H;=K9zUmd!??i@chZ!x?<yDcZE5od0D>nrJsd;#C~S0HOo|egyQqI!=*F4_^VNGHm~=J`?PUGZ~Q2#btC@1GnPh^4VW;i_A)XY=Fgw4$Mkzd-^rX=!vFjpy<fxDz)~7G#%@bK&hq{4$Hzr@>(a+D*FH19mVcmFB(trR1~kuUXT81Oz<2VvYxN#ZmWJNcskepwCXrnG3h!-m65QomgzI<l)A4iAS7og$&BY<TCHM0`By+Ea96`UFxzd`9e?BM4d_hXbEcW|<aQ#S+)J%F09L-1R*|2N;ne@EnwjI&3S~%xtQ+O}I+rJ`TeNXoJ!rBP`l5hUM;XB^)u^LH!rFS@uxQ~>vI>6E$Ikrvy>=||LB)re?T1RZJc&f!#e(&?KZo6naYpi-j`@6-3=%?oyfB4EhjH161<5ChVHTbah9AD5mi#RbMPSyQuI#228{7BuK6#LKX=Z@bkcM~uZR$obat_Zc{c&^*@Vva|_yXl`2Okr}KAbw7z#q!}hGZ%dR@aA*vJ*ri|y$>hI@g3?{%gLyw`pQL@W-^reu=H~XhJ)<Uxsk3bVD+<e9xb_l_=Z1V_lokF@$~pz-B<UuggvIJzn|vn_bcb$J2F?LpcnSWb}XKDUGD&<2i!pX_wCL6*B1J&hcsJna%$2a?9?B^u`UUYS$Z?&oYq<hv08`9%i#U$mpl28Y<#rlFUmx5G08E}KR9R1c@xJd*!PKGP&}`2=e;Z+rfcyu^I4{CwuQ^M`yE_f0tW|^d=}i7&kL;j8u>~pUW)V@+BLX)uWNGRX?@vo-mm+71F=cx2u|4Hc8GF!C49~=q~&?O?f<oE<zb&|T5Tq+ZYJCvCXd-mjoF}GihhW-*bBuco$4=I^}tBI%c?`Bd^hX?a(m%vEl`a3TAJ^hmxW+n1$VP=vhAgJSRT%|?B!I~UC~?cw7b(TaZU4}G^$h|K5X+MRzpzNPniRkkEH>OtKrB-Jx<qc!7WNQuk!pO<gPB90=_oI@iwNYXW<9Z>yCUz-G7!k@#bp6wF2%D{3L&_GRhQsBhUZUS#@rnHSXDj*l10DPs$nBGx!K_T$rA2TK~8Aua~)5%Zi_o4-x&n$D29OFgF(OnNvD%-(p@&zIJ4DaXj9tDXvj#R<(b(zn%P9vW?tJW%tmK{|V08t<r=3nb_k8TUX8eQGEqDoiX>{c?;k<SbNsOzfCPXAAQ#8)l0YCLE-!QqwdF0J}B_rL(ywtE{-rB1n!&S<5lCHT9J**p;*c6sZqjx6hE6;JOBE=bn|a3$+@~UELC5-d(DLPgN5TuzYN(1+^WZYaQ%v&8}S7DT&yoMVcyi2p{ebCO`j$H;JtJk|HpZgJL=Z<evk9Gk)3$Wt})*$eTMWme<_@RSy$Iu6}>x)z39-QcFyP2*DSkONRHg#biVULtvaWiT`#@B(!K-+%&mXQ{GANP{maO#C+YhW8@&G$Kk?4m=0Ww}C-OqP43r*wYHmzoHf!COcQU*uf??jtJ96A>>(mIxa^KUO(RTkzf%&H@-hNgt02{9~jnmF4j;(%AMv~KRxIG~9?!xKJ@tna^!XL}AT|{3R^6oZQ+_vfP(WK}%^k(;SkbZY9x7W%8KcK=v|1;f`%iVmVu8x!9IZo1eX&P>i?u9vb<@qfB)4vq17Mi^L_x)XX%1YtXs2tbeLccxN^7%A8f!R-Y?t%N}4*WXIo3CxQ&W9%DD+;r0c>^93r$?X0WU%!GZ%DrKz5AK=;sNt18cp<WN-xCHyNvED6GJK6JGFZb((A}39~-yTH~k)?|HnO{R^MBZ-@g=$vDZ>-m$$ILT1%+sYSWq=oz}bf2U<r7`EIp0?Vd;<b*yW$_R;|P=;R!x)&FDFhmX96QgjW|a@pYD5l#cvW^(xkS+_n=+!0PMV5kdM3Ux*Qi(JEv@k-UT2{oAFc4U7W^AzUgH3yN*!9UPM2(@-^t>F+)rTM0N4(CQPK2Q4h_kZRW+cjAJzCN?s<I!TM?WfL3`<wNbaBm0?z5Ki`+_jc-A=kA&*Lf`=h72`}9ju^m-8`N+CulSmPMRyC@!zf+={d0Ul0$to!{y%G>N%V5zuO-+*QV$`9k%iJU%A?3*1i689opJr7B{)!$4a{ob13A}afi3w$8dE?UfanH8O=6*eegdiKJOdPdDmXhc7x-|)3?63-YY)^8wgFX#Q}MBIoDTv=nW{267uzGpTm;IyvVtab3xVwbQ1kjbHn(gYooNjBkq&@I-UXjlr!>SW+leZh<<nl{ndHKS7BYf-|iv0y!ChY#Dxk|VA*Nm`Fjul#u^3ebJBh9+dnpE1NOnyi_OWsw%qmyUxuMBmvvS+zF(;O%j@mnaJ%#~%;j=>PyQFZHL{M#Poeu|{dY^#?Ps{Yt$x&RbSltu*<POhq0O@RXsdsSb5H19aPdA|E2Hak{|n<S$D^5WcT_t^#mO&gD#DRpEA!`10mVtLLmE@m5pMQRfeZY6on9PGF;~yhj5+$1fiqEgDzPJ_37r?yA^O5m7f!%vmXb6i>mJ!o(Q@&$EsNSovmV3W-{B7-*4Jyqdfr6djp!b|>)CBv8v0&IHa4<W-Ot?2acYi5^ZAtV(Ac8nv*_M&i{~dQ-)agL)c!j}&Lt;~hE0i`S$~W_D1NJF`ZCn9z`uX(B%j~hFEJ+nm!9F9`2F@Xc%i?O@_q2FhT7`?pw@URKQuCb(`#^lPyP7&I+(rZZu%*@&PDUq<{A!bRd3K|Jz<Vbi>oNXXS(a!->#jAHtoN1&7}3{-X}4p`seq)Pk-0Wwf@uV+<L|kKax$z6ZRsuI2+NmM@@+HhiC3zxoHopTAT6U^4>?rSo>P{<qbleu(bRS@)aG`>wVjYa&)7Wc2E(06|5u7`LR3vQ@eM_%5T`?rmn4Okdb%!-siUKoC()0C)us!d$I1F!e)dV3%AeEh(_)o-QO7-XYa}Lr0l_Oc{N|Ne!eMn35jJ&^PS>&&xi(nQhW~#^n7dU%f(}U`HYoUMV<+o)0{JC^ltMuL^TwX*Qh-A9sT&|H&pxb&)20rZx}D>1(av|!+tB_C(MSrI_Z6qt$D}R%3b^Iu3xWrEUq2Xm&g1HXVHw_teG#5`O264-pJvhcAsJXsI<8FQe3#)NyRVB9rSN!(kI3JPjA(Z#WU=wT3db1+(*)v1>3IA!xZ0JcpjWum~a(qzw|na`>tHKtCgM$3Um3(A9&@#YW?(mzMku=Mn7j{_iao5LogLLuLG^*^6wk(BhSZsXkjn}-9fqE8`N9f-bwgP*1!`K{Qe5q!qvZtVf&@m3Vlv<4elj3$Xt-THzz~Q&)221C-?*}v}iUPPO)1yV+o$q*V7H$iK^Szo=!@$PoB4NbDz0qHF&kO*3OK%V6|Ta&d|`#HM367pjty6qphxW2<xYRA&;C^ZxH+>bFgCWO?|FZ)c8rw-y+Wgj>2zp`{>c1W!G2sW3`USWxiF~L4pJD;fvDTF%NYTA4B-O$vM*$j7$UrW7hBgF>L3z^_y=we^M|=h9hm1S=R>_u5DY-9%89E9|#Sk0Y10714ASG^mVwtj`Z1yx!!gKb1+hv;PMgro}c<G?F$z!pTm+vK`v3_ErNCMZ1CK>Mo)U?@%`Rl-PhL`-Ooj{e+AaS=1aWeS+!=Z%2(od!pWn?3Vll!?mYIK=5OoFAC9BgEA9UbbGGk0P<;xuPvGNa98n)Xe+60p!o3ok!q-&gZSfraXW{xs|IuW`7|!K1Tj09FY?-h3{I=g&-jTPxJ=Q#zVP4pp%QD?393T6+=K4F$6|FbVFa7D9PI>Qmi>c24$h+&>Cf=>hc%)(Z@V}f3b)JiSpo`RS)47KK2tyO{8}DZ+SQ(eEM(1D*_m0Iu`wwyb7RQ6q^;pYTb>?00=!}XP#Rqxi@w`Sgu@E!Ha5vuUnz1y|ijvFy@G@_s;<|zBTvneWg|QiVf3bEI@ZadOfE`eu`34_QbaLksFAfw|#qN6puIE?)uQ2%-?~`o#^fFLbU&Dc6aXDPQP#YzgQ+XY(r#!Sd7qre8Kc-?>*dS;v((ezS%+ES3XIPKt;^GMJ)Bw7{jqPyTS?4RbxijZc?_MsMFeVSzx%2MW=V}jrA9LK~+%bNjtwAb#J%x`V-b1U_X6;$+an?&sJJaENw;H!NZT>ypkpv#^5%+Q_z79)^L-Ud6XzrK?*<BmSW0)F?F+O9KU0_~aJ&mNXx{G(+T>stpa24jTh}gnEtk2js8*8>wIEr?)*sD=4xY$}V)104y|I!TYO~M`$PVR5HU2fGD&H2{d&vM||9VGa9$@VdAt#iKi6y;Hm=&F3n7j(-<EJid;@)Rqyp^uZ;m-mnN4dYb(3-l!T9jqLl)A!ZSp!cmeSQUEpi|)UDgq}3)hrKqK$A-=TKELP;Fg!N1-1^$w_zx8G?6m$g&BOouKmXVN%ocC6)&KYY_Ig-Om+R&6@_+9y|MUO+Pi<LS_PFB{T@_vK(zTI4VU-FU_x@>GDI-gS%=IB))purw`v`bvF^cJ7X4Gk=>V|uiHb!{|3e2J$1>`L&Qo-XcXI>xoqS!;D7gQD$&DCgydct;G#_#5h37v-1UeQ)+v#QjgGLWfeL)HDXYba(?WLp*#8SdUF;-=@$&~wuX9Z`ZSov$<==#0uh1^uNrr;~UFHr#EacV6SvhqCl|)c$xKu0nM$8b3t;jNrX2G$X%8nVHkosg#)0G@)9pcUxFZH;6T6Ow}ldSX3vGC@W|oE2&gerl>S)HvNmvPztM0uv~1KmHFYdch0D1a?y`KI`qBiYw5fniRZeZ6}t_3Gu`#fe`{8|PUcg47W!F-*-0?WhVy_dTEovoPfPK3)O(Ys%qJ$JjTkL{)=J@XQ4#^eC(!!yPujr-ZKv+N|FspCHfF1!>vhEf?^rEmqtS7;Vu7vx9znX9-K^$S{cUjdc)q2o(_O!zV@5KsKl{sbwfS5t47|g(PbXNj3})XModD-PeZGXx_)q5h1N=P6)(U3++)j4M5W@@YAD81%$9!%q3Z|Dg!&p+>j<@W=ZGUY-mKHi0cr5WeU9YeQ3n5O8>4>8ej$Dwvqjw|=mH9c|)PbJ=IsVx1HQP_KQonL!!|zgme?>>2LA~gE)r5s-+t!M>tC!JX>(j~Rmrh$cDZTo2uiqP82w(6TkkJSXTPQjmgWQ-^qW3?8(&7ATtI=4UgF?zUY%_X1z#LCwBI-emqG8n)z7}^$dYS#ZQ<V)wX%*cY+vC@-t-8i?_T!stUg<>m1ac25F2igA&%B}g9OylO=-7>EtXbtA<5X!Qa#_j!l^V|F{9(p3*Cr1*kB<K@l_5sg+^6b*3z0zXv$w6WYy$yP&%vhC9;mKp{^7yGGZ7Y!y64fqJ@R_6Z`wQle70+i@!X8@+pRIKz=JNVSRrs@Dwok`Te8~o_PEEG1~i_c{)TMq<ZD{(E+$!n-d4}1B6#}utDiaO`vn{FEGy-$sg#H+sEOuB{*mlcEc)4!{XdSGQIy{AX=k3_{GRXGJ@Nh4-ZUs70yyjOT%qFv)i2y@QhmmK{-*yj&3-x1dnS-^x^P!gZ+>o;JHK1KbwSVZ>+-ypY=Ez_f!uxYt1)sql&t+;xZrsw^dC?uU^<=P|K1VI@-+6|9$l66JFJ=0$QrYW%>Qu=CWlS1#2THI3t*;QqdGOr#;fY}Tp23R;phE=VzXACF9l~XEYdS=$7^^m<#%h`<(W2JdWMH^z2(4WRE*56d`5kz5$%c%Mvu3@pYu=V9kZ>oweFeaL+wdc${t(KHon%9_W`3VyFe=K#}|3mch?S9qwATgaHD!2^Fwyg%n#d2@3_SM0>7ZfpXQRhJutnZn-m$gnJ`)7+4N`m*;C$S4@EC}UiNzN%;R+?zQ*Z&$+ya*a}DZWI1jj+kZkHCw=(yV^KreHhM(ax@Rb#Z*Pm<yp#a#!Skx2N37yeH^5p4#hnK~PzE9_BaW{r-s}_NvLZ<_wU}Zxdg)Knuxsa9S1IW(Tq5r|zMm(SI71SBC<h}A-ce=mp=(O7mU`sfQ3niBZ*ax?`uCM`5unsMo&FV39reIuozC9jy=ld8Jj9L13=1Jd)tzBX9H*?5qkZj|E$Ahlx^ZE+?pGj{Wt~FLeE5auzqw8HGJ&n&sXK+2o@4o!C9q;h(=F{V0ymZgo&KCQE6$!6cpYIyg#}SmHd=kk<?2Qiuq@|7aAN4)^XC2v)pVWOf>*<MogvEH<+6Bw`Hn_|Vt<rf(&$w?6We=FomJ7V5p%h3Fnp&H&_h{&B<jhp;Y~PH0oBm_NM$wwen?7H%3v_^UHX$J24d<`x*Uk@0CG)`D;M{eSSKTLkMjxgdsqU-K!EgIi-4kX%zebU4)mh=q{JleShIoP*Zp?LlZH3vlsr?RGfBIe&BZ$&HXH(iZ$1kXsvyJ6!RAg>-giZE+EXwJ$R>6d~{$z#i%c0O(?zw}!vy5e@b_tPl&gziEJFaI^$vLq<$?LCus$b5#W@V<w@YphQDAj>(j?QjoGp;ksK_Gr)wn09fe7BbH-EbWTee-!weSROc4~dzE8{@#$$md9=M|>TZSx&7BpZuYus%79E!nq(D5tK8SbFxDZ*rVHD%LShMI-}T;Vxw)d+M)P}$L*}g4NR@-eYWyGK?>Ui&YX_g`>e)H@zHoUS;`m&#^)aEt_&JqvS~evTXXvp|9krkv_));ld>bU^62cJ;eKoN9vyk+0q%9c{vP!Bz1DcIhHJxC+V-WhcLdpK_MCx=0@m?spXYce_gGo)Bb|}`)aSH(Sh<c?M$0xT<AcPc9X-Yyg>2dOt3^74&#W|A&z#A30z*F(%un>Uvi-Mn_%}0G;>SJb3-5op_Vga?URJ-`C9@xY>)%hx>g*vq)#x3(#)cV~ez`HIQS6%<I}g8=)?c79W;mnJ!SRBuUr(4L-t?GO=RBqck)P1Dg8af{v^ePwzHt_aB;<RbxZYa449gz@*e9R%<nOK#{|`AH9!OT4#vVwa@H=2d%Yn%k>K3Rbw4v7U@mebW)Xz%iV3y9KpXv8)7Ys^9*mw(0p69YyHO<(x4mPS@zZd*hRLIDNZGLUwCoQI}Qa)&S$L#Q0)NHm{VfU*$V-ucF<HKy*Qnmv3jdy40`yj5RHIRW{1+_TEu$E=Tt{nM~UZ%jT<<YaWl-Ic)ipkH0^%HD?`dv)^s%mxGT=(4R|Mqk$*zd32>p@i`7jKpIaon@-u_B)VN{tj>p)#Jcm2qc3>}y&3d5dRfR9E)A&<vzJu6+H|Rx=R_d)Ms8TXy_I*ud&nV>6cL%S`-iVQ;p&XPRKMGTqhfcQxPKO`+F~{XBLq(y+k^D(+)Ual=@APRY^9cnxM-e@*kIa)jutf7pe&x5olAiIHzG%MLy}^l!v&bRKp%hY6Pc{_(`hFy#Vro1SEo=TK<3R6l0>U%5wSNgQR7o%h+7Z<J=o<`BvS-s+X&fg9KQqIo$5bOtn$K_2;gbogr(@n6~J!mN~+ysFRNy_zg`h1G}Aq5mZ+5Q`3!QW}-#Pgah|cK5U8>XTL1$*wn+`M()y!}bn7qy0IRnJypAHNZqbzSieBOFnV9Hb3B}k<U8Szq8M$$!2|svQAH)Jic#pL(ehnUde`hvYK+akO2~?!4;GOe825WFYtoO_yN!OD_2u?;INyN&bFUgV0(%R)iCtIBl$G9yPo60P!TnP0^UaytmPdqAuG`v$7*KIe@vDb8~@lW?f#x^_4kW3mmTFFN*Ba0RMtw1OQeHB5Fx^-%=t00g|u%thErqCexUiAwm$>BPie7eZj_2(Y4u4S!CtzJ{D+{lP-ESt2`bW9)8|U@+_qMbdsQlfFa6rSnLH2CYKLOVr0YgH0VQAjcrI=J|KhHtIdNoJ|ChVH8w737u(YuOAxvZA=CwHi$Of5*WD6TX#QE<xzs#yqNl3JN;+{B*i5}Y^)g#~eWhVW-Sr@d)u>Oj8awe-`;<mjj;^WQyS7Bx&nnf=kmFs`KynoL2LAZ;{GaE{JoM=^BRllU8#pw)3&SH?X+^T-!$mO(vW1GaP-v(}vEL+-TwG(yeJ?^sNnM{R5qI-?)l>W}S&RFn<(!)9ZoS8ScMm^2lV`#p^QnRKtPny-RvN19DO`&!9Tt{waMA$=)^|~MKrmyS)LGwOVJb90msc>Z0sAp>TQVm*?mFOuhpq+PqTD`jBmjQZN0C##z9QIVBeSV-fCC~L~CGf=XH+nB|KQLE;)Ch6bLiHWtzFo?b>tava&DXT?1E;LsYt==bDxte2tt8SX=r%g5iKAvBwR=kPKhgef@Hg}hB1^9ce6@;}2-my8Auwk&RC8ACD8;~y?+WoU9me3&cj(M9ziy*A-;G^xUMqc`NDH2GinU-SYcSEcO!XPuConv!hvvy|xY3=FsAOr7_ayyo$@3fJ=crrfQmgbDOYJ@LT`LLk7!u9xXQKpJJoFu5?AwAoU1(D4Zqxj5Np=M}=NWn}jSkVzWl<0OW`r!%P^?TfvwXF6*O{yf^3u^1mL#yBWDO!C^g2lQZO#7JybMw+VN{h_;xEI>^<BXntrDv=cxoey$-PpD*7kB{?M<C6%45m<+1l*Q_1TSwd(gSx=b2;6ko)P`=Qv0zWD$YBSSvEm3GH$({Fg0BUb+`#Qx_(4)cNIZOr$$Nc7%S`-%GP%E$)|aO)?;|GJla|Zpo`decU+un!g<qp1VuD@iJJcjM}8|JO10@kg<IA+Kw3u@j7=Vg;_OsjR+#@q8`x){6yB3#!Z;L%RFFU)$3~haGE`EgSFl>XKEJ5L}z8{=4`6X$ZvG~u8Q)w+aX)ji(|*X%UB!Sry%C6jk4Ii#!`Ksyk`8{#ysg|U`1JiZkxQ`-E{8mFe}*&#>Tr%)cNT5+1Z$Njt^3vljo3ZBCCgM>O}@|UtLw>!O>opLw1I#y}ot>>E+PH9QEVs<c}($+Rvx<;Lzv3`+QFtG4uYku0us&_4iD+FURj%gHPbK;!HAY*@!%?aUWl+-|}P7CBAwQd_w)_j(MXF?LFW68#hQIjvm32YOD_3JMMR$bl+~$^~#)~lulcZg>*V4ujWDRYbx0mMI+y&&5gf;7Y5XV>ZP?uFIUW!AuBgC)7#+J*;Y_`sQnOFYeuA;<UjZCsGBIQL-aXF>5y^FnE#UfeB?emC(IqyG@WK|JAVFNie>2%_DvPNYQ;;yIl<DqUC((|4xgRqoIvI-=y&k!l9bOf*#&i{b;z_VFS#t6d^KC8Xx&x@IDa20P5nmCx<Gi;9<L|WCL-;c2N(l23D&Sg!8atA4&lt+f0MHt2bKx#;hyBFBbg97&%rvU*X-{J?|CAJojK%-%EplVeLs7Lxqpeg^v7v5#@)*AEV-T9I&Y5g;z=%|#{}DbhMpt>aOw~DIT=QK7Fz$5`Masi$;lgz<kG%%)EROM5q^b@D$>#QFOq-O48nCz?@CYT0{vR_E`!qGC^qn9#HXaMNRCRR8~Sb5j03Jo;_pawkL+@?Tb>YopX2X367Oytzi8c;^^X&w{)v%E`Z=rzIcm!FwZ!)!aDa%wxUC-1QL;|?A=5{c|Axr@sEU2)D1OH$8vy%<{dW{yv@&`K>+X-%w(jN#oH}pf{YsM86@~Unqti6e#D+CbzQuDWIkIH&G5_2j3mqYvWy>JBlir-yKyHV1C#(MRy++bxKV$Y&Il~A3sV%_IY)H-8)UvPOK~KkS9X+U!;qeq-bp>&x`%f-scahM)vk%FO4^(s>G-P;<Gp1xCzotC3AsG_($9q1TpKm<(T7Uj)QYCMfeFyjwXZ)#AM*8zaFHgvF70FBEo5<`C=2v*+<dfxW>N`j8BN{*Ng?{dw3@!bv%DMMPHceH|Z1b7LbBL5os>|=&!i`RUvAYc?;8(eOI)@domE`l)cZ`c}SbUP>56ho{PUiZ;{<9-AX%J|b>9-+UUG^}3EXh{gIe&R-&ZSpN?Lx2m7*9>qRraZDHqom>10U8}K42pl8+ch>Ya-87ee78tA$oEqPt!Fv?&}#jHLQHXwmO%?mv#0t-Nm9RbL$rT{3rO=n|Y0qe4pKsvG0{!L>=4XQtQCkATOg~x8H=4sY^EGdx*{vossIF4UjQqy2IQl(a>tH_UQxL4*nTcH@>%H+llUyvG9AHwM);QKBMh$XTM<{W%N{P3+dhroDDe{nny+<7@wa#+ebRX<_+%aY)7@luGI9>P5q&dhcg@exAv3O<CN~B#j^}pcNiK%eQM(-@M>JQ66I|P^btqhGkQ2``I*;YnSBlw&ojbE_{Pog4QJzXykau2CkK7WtK=&=i^JKOnP(N919-;W%Di9cFMcCg)K-z)xXIbCEQ>PVCE2^`bC2hh_F+w2g=7l;Ui#eM=?!a6r{RM%le}1FqPRiMUq9pXg+>a3<}%rAlB<{fp~iW{*Siq+nFgJ|X5-5BOVuYI=!Sfw6rt?3Z|rP1ou|K<6Mq141bv;SE#n(CGHa%jmA#bOMvOD(d&%#&M*ICE-{T+hl9oZ~yN|av;v>lVs%QPs$Ojh$0o#i<g5Y?;&uComWkrr4!xrLMzK$8P?+Sl)AG|(CbhZhyD~hgGHAK5L&C^*T3m*tl2{UrmQL$}&Lq4En*k^ZT=b6el>=8brk#RX+@#pe#|B({?-kERH{sP9%%|81Z_wdWygFpC>o_)ry%H4z0&8+(g2)M#{M;3*-QnEHNu_y0zU#ufkjhEIpquP^S;`glPyLBkKNOak#y0`95Vp5Fu#mrHS{yZie+u(Tq#rs@_A{P)t7W5vygYLrRI2CvmaiWxG<@eKV^5q}#9ghD8-rx|rJB_a8*f>zQ^80Oyn&4;cI35s{^L{Cf^=915^=gNhA?d+4R5<YS*ymytiTHRn!d}Pv3w<u>q1Yc8+Niufhe5$z(6b)vFID$?bmExOq5Ebs_<@ZAbAievx$#;+>l4#IMP=AWsSU$%NA`ob?$24!xt{B6uA#5=?;J&I`xMEp=je&gRODZt#ai<8JUu2mWy_W5*vmGZsz=&&+s&Qo(Y}#q{0JBsTh9Md>v-p^Opis*S3TDI1EMzzrA)lKE0-he$Em)SV#7|4>oPi9`KUo>AL}uc+=H&UEd7oZXH{rn&ifeNLB1?te{v89qLb6ynTNA!HLF1Dds}~vm<Dn%h*eC+c=zFbT781=k63?DEc4IogA2K)1bLSa_bp0tvC)L?TK3<Fc2n4p$V~)@Eo9cmC~Wsk{^j*Qax2pae#LL}hsuGh>k<<{Uz*M53_6eKjnN}P3C%xinpbpwY2UxmVQ2X%b6>dAf;$_h`^(TX>*Yi5TlM=bKF{N{Rj=_mk2I}m1aGIuIT^lxk|BsCRtrCK`7R7EecQeS+C!=$IOcBUN>chkA3Lsl?~XEhB4$L9<O>eOYcYC_dc^<U1=^+WSI7><d9a=s51si#v+~g&-|qhCJ41Y@S^6ExYsPgx)9pio80(_7_)tF|)zA2^S2Bx^XrZ&t$#<^bhF$qRdANvQ2FdlJLH`L2lPxcHF!^h+EqWJbLW%E1wsb#BgE`xfc_#h5uIZ$;(`OCh-YtI@V%;BIRHJQw#fXP@+X{J4KA_3>*El`{9UuC~B(uJ5du{TG(>AZIGS>V4E|2`aA5PvbiznMB_7#a<cP~-}LHCjbEYn(>4NxoKnNpv#I=t$S#12q?ce$PV4LehK5WXts7M9>C7kX^0VxY?JhWwMWRD5U644u^0sSerNRT9K+bOy8Icl6VDpU-z5sJs7;zByqnK+`JOo6bMo_H3E)HbLb<6}_Nbrm5f9|L@)Q<b2knro-bO`2ZL5KI}Im_x>D7MaXmX*KAiI|6}qSnbj$fS<&H-zQZyrN=j|80pxwg24i&d_hJXP#JBg_uYfHHn;5*f89(p8x~<3hbfoyDosWZk-yRdxu#0$U**e~MUQLVfF!e>NiOQ`*Z&T;J7+>btG01Gl!nsq4&Dt%0g4Vw#p2pr{UjGiZD6Nlp{Dt!&L)NWq=R=389$Y48zphxZ`?IxzUh7lzU>@ImNMDn0@j*HM$Fe7UoYfKZ&+}S-&$rv=o1XDSa#iTJ-T7KH+?XqvkM6apOdL3CvULx{bNugr*DerWu-js!Ggsy;8rmMXkG%4|1HVOg&-}FSk8l1$&p*FOch0&kt}kxN_Qjw3qR%DcL8ZQUjup>6`J+?Q_fAeJpG^YN5m`PH9{r9^FYq%a!T<Z+>Z;S6JzC5=(1qTXWli<6jhK)h_+ZHh%Rj$tk68P#aBxPC@N@TM-!iI_Xe7leH5^oXhVxeaL~{JX+So_^=#LcN?o3rN-AlxH6!na<HOk$NSCK|}s|wlUAH-XO$tY32h|syngyxSKW?_o0%QQQ|dEs47WiNKf6MDOmztZs$(-~FqogUfoIGf)5A&7uhKaB?t$>rW@baLNit)Sn+_@3k$ojrFuz?``>|7YtyH5>lULBGhiSrhpeIj;p`*&LTfZ~Uhf*>z&iwk5}6SJIc}xyWYmTlfF#7x~4l6zvYI2lh>Tr)J+4t@Y`P?l!hQ^Uij90gv1H4iz&qxlbQGhqk{k1Fa|@3R@X7S%E;8+-Q);iHJR>D)3IoJK1^BGfc^;qEN=`y0-09HwyIUUcHQabCZ)9I+^@@_F0mDKy}5#&3R05+DHy1_fv+AIP{+@hjLkk-eFIuD%upqwO&Z4+js6&3+{}2us)gIUEpcefBA=hcV%Ji#I{AhC9iE`+9Gvd!+AEZNjiVGs*wKnOKp*2TXAD-MU_v@)3LuvbAtW1n<Cy)y?IH$G{TVA+>%P|QFR^r&C10}J)XCU{paGnq~|_J2mSDyx+iy*XQn%@q}hPp`Z7mklfmGmohGuFfpRR)KfwMaTX$<!sgV8ax5@rhetZVs_fIf-jgB=B!>$4*n=!?ehlSXv>eK<Me>xN##TfWjU?Cc*e3aZ`=D8|gudA2CUQzXg_kAohuwfhSBE;Q=%J*Pn@$3o?*rDVnRe)Kx&r)@CVO;T@R26)Lhkt#|HlHt6Il(V(*$M~{x$fNRYx4%PW3jy=G5(;-1xTzZ_guBf)UAwvqS*R)i?J_N9`D{VVVjL<Ys_JDGNIZSbra{CC!uIAY%F!Ll9gI)CE<d{x31C_yXn^0^qaR<C$~|N&pd{@VUcPIv5IGHK>j-++&T>@nzD%a!3AxeKsT2q&#^<9ip}uZdaVl>38}(@by?=fE!?8L5@%+FP<OP7rqyMX?iryIwE5NVC|WDT0JDw$3`T*_&&#Ac)=h=hXsyM~k94Y;NxsF;{z2=xy1d?-{R^E%cdVbi`r++hMw#=-mt=(grp^tn&=d*<c4%9!3YB67RbnzlyEgg{YtV3nI1PgzmLy7c<7&k;XcBXkTagpn{Ecza^iC-y@s2k~FIXMDZBwzz&4=4wzBANA-W}!7&ub6iKES+E-wEFz0(>uBqZfp<MmkRuGF`t*sP}4zzj+1YPE@myklhb)L&<bA;Zzb~{_C7fE_2sKB`kv#=qVfKqPyyHBP%k!hjp~O13e{O4Q&NoqW$mq25lR4SW14jLK$c0kV)My;?(r%z4}Mz%G-+hHm*GujKws3#XQ^HuC9oOD}Vqj1`K0`+Xgl8%3+v-^Rl6?{t?jD%-W0IIoD^rXe1}%y~A`6U3t~|cDe%`Ko<b_h}TG6xAgB>wW&rNWEvOIu(+BI%r|N4Nc7x#jFm|wG)iaTqp6#L&K#Cra1iL<ozt4IX=ct@+I!cY*8TC*+N+u8e2|<`?VuSlC}C56wr*VTupDw5dRA==P4v-@blY2rYG_v6<|9T<88wKu?Q9MMp4(cj7~;MC+dxZ{DGRl<odVK|Lf2)k(3TtStjxMeCCBMrAqSL6#!xjtF4^R$WFTolCM9TOkP62n4-SX!bOB>HA(@U)*))|6mdtpPG8`1=LM~JR;X|o}DQ<+kGIGM~qp?!7xdcsZr$&vEiKTh;=u~E0(z5!Z^NH;>T;lD_S~+~#gDH5_qpnzw7+F-%rq;+FdtJ#}cWmz!jaaVUI8Ce4O9J%{!-s)m<eE1~0+?9jE`>&JS#sYx^ACi;pwCH;zm2Or-hl3t^kM4>?JOZTIIJ{R?}H4-__p~-MvPC1AJ5J?qn|N$9EF$I3xA%>5)M0jDzoK%a@?=cezMC=v4;C;@mdeWyUx6&<<hNsF7X+3^9GQlNi1n}zcOp^i0%#kCM6H}mvkAq&6fUfriSj|dcf=+Rwjc;$*$p#MPs=qnM`tL{Vva0zuR}MT>z92s?WvQzr%fEemtEOuxI3~-cQ1zf1HzN_7aBND6(-C&#Q}2?KSE`7LHH|?Z4`GmfZ7+-nV0DDZK~dD<(1y)hfK_GgRg++b_Fu4MnjSs|OxWzUZu!F4=rerIhRou54a^7+EYMfa!T;epfM~p6tjf-~oGezVyuF>N9N;aQI5sK&}hcQ0=W2Lf>dG$S`(tO$+RedyHlyo^2k<-FuaWnTgmND0v-|z7pFY#wZW6cVII}D6|cJ;}B9zYdlGtQ~7zqBjwR3DjkcBFwVU7tFE6T?;^PY+QDce-Hf8v;qaEWf4m*rDV}zPyX{`oA4!QJOnndO<tm`8(HnjKv^XYmPP-oDFW{dDbHA(S8lB+X-8<gk@9^Py5h4A}`V-J|jG_*1+2vXsNiUN-?2oQafES^N9_5YGDn?NaQMQ1_9)NyuiJA|1qA3BscSv^-4gdN)w-q4ko}5WdQs&sBIuCAr?2mL&c=R?uIz)#(ZYQgLcbXN*)Gpvlna}M>e>IO&h7bQuHddtVym#--{m9+f`=t8!K6kJ0i)w+)Em%9<&)IkBd1vn^d|smx=05jf(a+aIKr#gMeS}@P&z}XI&pv-<bUx?&+-qV4M(==@<75|-F6*r5u3yRaNxJP@gg4^_hrW{pa<<!ULLUMS{YAECtU_op`7vK(jBO>~XYSNV2K%4g)|JD*!@tt7u1Jq+$Rk76FyhclKOZkfc(;=Pl3n;Ye&_vOU>-&HV#`Hdo3m&*N78|>0$E57XsjiB=ClL(0g>3jgOYm&98elquwLZ7>-F+kIfugan)lN?$9%R$vWNDh(<@v)QPZ-9;b{);JdyNFQ~5$I3B8Ma>V+sLnqmw%`5rT4li$3#_pDzyRYg23&*0IM8?h<CZ=<U<`Pc#j1WbI_qyO)qY30dP@8J<r4%<ZxtLM;cgPS*emij>r=fr%+&A1Y@rjH*Q7i^a{H{GE%Ei(;w)ES5j9303W-|R6OUF5_*|BmQ)ew2jtmhUerOsN`m%DK~d+V3EK{#Y;%4%ej5Vzk`%*sm+_x1PCW`;PtL_Cu)mZ2gW?#|wrVY|y;V@P;WFZ%ET2>pLh9;or%3*Y*C0n;V&DWSeZ2LJl9%9F_d8D?ps5Rfe%Hb&7*%V?BcnFm{78JEO6(A*G7O5(&v$>nu9+QPocOsMrLW@3HS@#(i+?0>2Y`CyEx0)oD8N_fjsLApL&wh6T;6gl6O{NUp09Wzqly<BUiLtLHN<y=*rJk98b;*Ti~<#326X-~R^>f`9P'


def read_json(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            if key in result:
                raise ValueError('Duplicate JSON key: ' + key)
            result[key] = value
        return result
    return json.loads(Path(path).read_text(encoding='utf-8'), object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError('Nonfinite JSON: '+value)))


def write_json(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, ensure_ascii=True, allow_nan=False,
                               separators=(',', ':'))+'\n', encoding='utf-8')


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def unpack(root):
    root = Path(root).resolve()
    payload = json.loads(zlib.decompress(base64.b85decode(_BUNDLE)))
    if set(payload) != set(SOURCE_SHA256):
        raise ValueError('Embedded source manifest mismatch')
    for name, encoded in payload.items():
        rel = PurePosixPath(name)
        if rel.is_absolute() or '..' in rel.parts or ':' in name or '\\' in name:
            raise ValueError('Unsafe embedded path')
        path = root.joinpath(*rel.parts)
        if not path.resolve().is_relative_to(root):
            raise ValueError('Embedded path escapes source directory')
        data = base64.b64decode(encoded, validate=True)
        if hashlib.sha256(data).hexdigest() != SOURCE_SHA256[name]:
            raise ValueError('Embedded source hash mismatch: '+name)
        path.parent.mkdir(parents=True, exist_ok=True)
        if path.exists():
            raise ValueError('Refusing to overwrite source: '+str(path))
        path.write_bytes(data)
    return root


def load_module(root, filename):
    name = '_standalone_paper_%s_%s' % (PAPER, Path(filename).stem)
    spec = importlib.util.spec_from_file_location(name, root/filename)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def clean_input(data):
    """Remove certificates/answers only; retain every model input verbatim."""
    result = copy.deepcopy(data)
    result.pop('feasible_witness', None)
    result.get('metadata', {}).pop('generation_validation', None)
    return result


def audit(root, data, solution=None):
    """Check original rows independently of the solver representation."""
    if PAPER == 6:
        checker = load_module(root, 'check_feasibility.py')
        objective = solution['objective_value'] if solution is not None else data['metadata']['generation_validation']['witness_objective']
        result = checker.check(data, values=solution['variables'] if solution is not None else None,
                               objective=objective, tolerance=1e-6)
    elif PAPER == 13:
        checker = load_module(root, 'constraint_validation.py')
        values = solution['variables'] if solution is not None else data['metadata']['generation_validation']['witness']
        result = checker.check_nested(data, values)
        if solution is not None:
            delta = abs(result['objective_original'] - solution['objective_value'])
            result['objective_difference'] = delta
            result['passed'] = result['passed'] and delta <= 1e-6
    elif PAPER == 14:
        contract = load_module(root, 'alignment_contract.py')
        resolution = contract.load_resolution()
        contract.require_instance_contract(data, resolution)
        checker = load_module(root, 'independent_original_validator.py')
        values = checker.states_from_solver_result(data, solution) if solution is not None else data['metadata']['generation_validation']['reference_decision']
        result = checker.validate(data, values, resolution['semantics'], tolerance=1e-6 if solution is not None else 1e-7)
        if solution is not None:
            delta = abs(result['objective'] - solution['objective_value'])
            result['objective_difference'] = delta
            result['passed'] = result['passed'] and delta <= 1e-6*max(1., abs(result['objective']))
    else:
        checker = load_module(root, 'check_feasibility.py')
        witness = checker.witness_from_native_result(data, solution) if solution is not None else None
        result = checker.check(data, witness, tolerance=1e-6 if solution is not None else 1e-7,
                               enforce_generation_provenance=solution is None)
        if solution is None:
            result['passed'] = result['passed'] and result['quality_passed']
        else:
            delta = abs(result['original_objective'] - solution['objective_value'])
            result['objective_difference'] = delta
            result['passed'] = result['passed'] and delta <= 1e-7
    result['verification_kind'] = 'supplied_solution_original_rows' if solution is not None else 'constructed_witness_original_rows'
    if solution is not None:
        result['reported_solver_status'] = solution.get('status')
        result['passed'] = bool(result['passed'] and solution.get('status') not in ('ERROR', 'INFEASIBLE', 'UNBOUNDED', 'INF_OR_UNBD'))
    if not result['passed']:
        raise ValueError('Original-row verification failed: '+json.dumps(result, ensure_ascii=True)[:4000])
    return result


def generate_jobs(root, output, seed, scale, ordinal=None):
    gen = load_module(root, '04_instance_generator.py')
    if PAPER == 14:
        builder = load_module(root, 'staged_instance_builder.py')
        contract = load_module(root, 'alignment_contract.py')
        resolution = contract.load_resolution()
        for job in builder.batch_plan(seed):
            size, index = job['size'], job['ordinal']
            if (scale != 'all' and scale != size) or (ordinal is not None and index!=ordinal):
                continue
            ident = '%s_%02d' % (size, index)
            base = builder.freeze_base(size, index, job['seed'], resolution)
            # Persist immutable primitives before searching for a witness or fitting bounds.
            write_json(output/'generation_evidence'/ident/'frozen_base.json', base)
            yield size, index, builder.make_instance(base, resolution)
        return
    offset = 0
    source = read_json(root/'historical_source_manifest.json')['instances'] if PAPER == 13 else None
    for size, count, dimension in [('small', 3, 0), ('medium', 4, 1), ('large', 3, 2)]:
        for index in range(1, count+1):
            instance_seed = seed + offset
            offset += 1
            if (scale != 'all' and scale != size) or (ordinal is not None and index!=ordinal):
                continue
            if PAPER == 6:
                gen.BUDGET = (64 if size=="large" else 4) * 1024 * 1024
                data = gen.build_instance(size, index, (4,5,6)[dimension], (1,2,1)[dimension], instance_seed)
            elif PAPER == 13:
                data = gen.construct(size, index, instance_seed, (4,8,12)[dimension], (2,3,4)[dimension],
                                     (2,3,4)[dimension], source['%s_%02d.json' % (size,index)])
            else:
                data = gen.generate((3,6,12)[dimension], size, index, instance_seed, SOURCE_SHA256['04_instance_generator.py'])
            yield size, index, data


def evidence_for(instance, explicit=None):
    if explicit is not None:
        return Path(explicit).resolve()
    # OUTPUT/<scale>/Ixxx/instance.json -> OUTPUT/generation_evidence/<logical id>
    data = read_json(instance)
    return Path(instance).resolve().parents[2]/'generation_evidence'/data['metadata']['instance_id']


def get_full(instance, evidence=None):
    supplied = read_json(instance)
    if 'generation_validation' in supplied.get('metadata', {}):
        return supplied, Path(instance).resolve()
    path = evidence_for(instance, evidence)/'full_instance.json'
    full = read_json(path)
    if clean_input(full) != supplied:
        raise ValueError('Business input differs from the paired generation evidence')
    return full, path


"""Restore balance and converter-cone feasibility near a native conic dispatch."""
import json
import math


def polish_dispatch(data, solution):
    values=solution['variables']
    sets=data['index_sets'];batteries=sets['B'];buses=sets['N'];gens=sets['G'];horizon=data['T']
    # Every descendant uses the same first-stage investment. Preserve dispatch
    # whenever the physical inverter limit has room for the native roundoff.
    investment={b:0. for b in batteries}
    for key,power in values['zp'].items():
        _,battery,_=json.loads(key)
        investment[battery]=max(investment[battery],math.hypot(power,values['zq'][key]))
    compact=lambda value:json.dumps(value,separators=(',',':'),ensure_ascii=True)
    for battery in batteries:
        root=values['u'][compact([0,battery])]
        investment[battery]=min(data['battery']['apparent_power'][battery],max(0.,root,investment[battery]))
    for key in values['u']:
        _,battery=json.loads(key);values['u'][key]=investment[battery]
    # Locations and incidence are the original common network across histories.
    edges=[(compact(edge),edge[0],edge[1]) for edge in sets['E']]
    waiting=data['probabilities']['waiting'];probability=data['probabilities']['scenario']
    reach={0:1.};cost=data['costs'];objective=sum(cost['investment'][b]*investment[b] for b in batteries)
    for history in data['history_tree']:
        node=history['id'];s=history['start'];event=history['observed_scenario'];recovery=0 if event is None else data['recovery_duration'][event]
        if node:
            reach[node]=reach[history['parent_id']]*waiting[history['waiting_offset']-1]*probability[event]
        for t in range(s,horizon+1):
            key={k:compact([node,k,t]) for k in set(buses+gens+batteries)}
            net={bus:[0.,0.] for bus in buses};operating=0.
            for bus in buses:
                for g in sets['G_i'][bus]:
                    p=values['sp'][key[g]];q=values['sq'][key[g]];net[bus][0]+=p;net[bus][1]+=q
                    operating+=cost['linear'][g]*p+cost['quadratic'][g]*p*p
                for b in sets['B_i'][bus]:
                    ident=key[b];p=values['zp'][ident];q=values['zq'][ident];cap=investment[b]
                    # Select the nearest feasible active component. The source's
                    # charging-efficiency pieces all bound active injection above.
                    lim=min(piece['alpha']*values['y'][ident]+piece['beta'] for piece in data['efficiency_pieces'][b])
                    p=max(-cap,min(cap,lim,p));q_lim=math.sqrt(max(0.,cap*cap-p*p));q=max(-q_lim,min(q_lim,q))
                    values['zp'][ident]=p;values['zq'][ident]=q;net[bus][0]+=p;net[bus][1]+=q
            for edge,origin,destination in edges:
                code=compact([node,edge,t]);p=values['P'][code];q=values['Q'][code]
                net[origin][0]-=p;net[origin][1]-=q;net[destination][0]+=p;net[destination][1]+=q
            for j,bus in enumerate(buses):
                for k,suffix in [(0,'p'),(1,'q')]:
                    diff=data['demand']['d'+suffix][j][t-1]-net[bus][k];pos=max(diff,0.);neg=max(-diff,0.)
                    values['L'+suffix+'_plus'][key[bus]]=pos;values['L'+suffix+'_minus'][key[bus]]=neg
                    operating+=cost['mismatch']*(pos+neg)
            objective+=reach[node]*sum(prob for delta,prob in enumerate(waiting,1) if s+recovery+delta>t)*operating
    return objective


def solve(root, instance, full_path, time_limit):
    destination = Path(instance).parent/'solution.json'
    if destination.exists():
        raise ValueError('Refusing to overwrite existing solution: '+str(destination))
    command = [sys.executable, '-B', str(root/'05_solver.py'), '--instance', str(full_path),
               '--output', str(destination), '--time-limit', str(time_limit)]
    # One remaining budget bounds all native modes and process construction.
    try:
        completed = subprocess.run(command, cwd=root, timeout=time_limit)
    except subprocess.TimeoutExpired as exc:
        write_json(destination.parent/'solve_failure.json', {'status':'EXTERNAL_TIMEOUT',
            'native_time_limit_seconds':time_limit, 'process_timeout_seconds':time_limit,
            'accepted':False, 'note':'No automatic retry or fabricated solver result.'})
        raise RuntimeError('Native solver process exceeded time limit plus output grace') from exc
    if completed.returncode != 0:
        raise RuntimeError('Native solver failed; inspect solution.json (if written), exit '+str(completed.returncode))
    solution = read_json(destination)
    if not solution.get('variables') or not isinstance(solution.get('objective_value'), (int,float)) or not math.isfinite(solution['objective_value']):
        raise ValueError('Native solver returned no finite incumbent; it is not accepted')
    data = read_json(instance)
    try:
        report = audit(root, data, solution)
    except ValueError as invalid:
        if PAPER != 6 or not str(invalid).startswith('Original-row verification failed: '):
            raise
        native_status, native_objective = solution['status'], solution['objective_value']
        if native_status not in ('OPTIMAL', 'SUBOPTIMAL', 'TIME_LIMIT', 'NUMERIC'):
            raise
        objective = polish_dispatch(data, solution)
        solution['status'] = 'FEASIBLE_POLISHED'
        solution['objective_value'] = objective
        solution['mip_gap'] = None
        solution['solver_metadata']['primal_polishing'] = {
            'native_status': native_status, 'native_objective': native_objective,
            'recomputed_objective': objective, 'native_original_rows': json.loads(str(invalid).split(': ',1)[1]),
            'operations': ['share physical inverter sizes across histories','project native converter injections',
                           'recompute nodal mismatches and full expected cost']}
        report = audit(root, data, solution)
        temporary = destination.with_name(destination.name + '.checked')
        write_json(temporary, solution)
        temporary.replace(destination)
    write_json(destination.parent/'solution_validation.json', report)
    return report


STORAGE_ASSETS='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'

def _storage_job(args,root):
    import types,base64,zlib,time
    module=types.ModuleType('storage_assets')
    exec(compile(zlib.decompress(base64.b64decode(STORAGE_ASSETS)), 'storage_assets.py','exec'),module.__dict__)
    checker=load_module(root,'check_feasibility.py').check
    deadline=time.monotonic()+args.time_limit
    if args.instance is not None:
        data=read_json(args.instance)
        if data.get('storage_grid_encoding')!='metered_storage_sites_v1':return None
        if args.check:
            if args.solution is None:raise ValueError('Provide the submitted site and physical device decisions')
            report=module.check(data,read_json(args.solution),checker);print(json.dumps(report));return 0 if report['passed'] else 1
        source=data['grid']['metadata'];tier=source['size'];index=int(source['instance_id'].rsplit('_',1)[-1])
        offset={'small':0,'medium':3,'large':7}[tier]+index-1
        seed=source['seed']-offset
    else:
        if args.size is None:return None
        if args.ordinal is None or args.scale=='all' or args.out is None:raise ValueError('Choose a tier, ordinal, and exact output directory')
        seed,tier,index=args.seed,args.scale,args.ordinal
    raw=next(generate_jobs(root,root,seed,tier,index))[2];grid=clean_input(raw)
    if args.instance is not None:
        if grid!=data['grid']:raise ValueError('The calibrated source and published grid differ')
    else:
        data=module.catalogue(grid,args.size)
        args.out.mkdir(parents=True,exist_ok=False)
        (args.out/'instance.json').write_text(module.compact(data),'utf8')
    if not args.solve:return 0
    with tempfile.TemporaryDirectory(prefix='storage_aggregate_') as hold:
        host=Path(hold);path=host/'instance.json';full=host/'full.json'
        write_json(full,raw);write_json(path,grid);del raw
        remaining=deadline-time.monotonic()
        if remaining<=0:raise TimeoutError('Scenario generation exceeded its own budget')
        solve(root,path,full,remaining)
        sol=module.solution(data,read_json(host/'solution.json'))
    sol['validation']=module.check(data,sol,checker)
    if not sol['validation']['passed']:raise ValueError(sol['validation'])
    target=(args.out or args.instance.with_name('native_solution.json')) if args.instance is not None else args.out/'solution.json'
    target.write_text(module.compact(sol),'utf8')
    print(json.dumps({'status':sol['status'],'objective':sol['objective_value'],'source':module.dimensions(data),'native':sol['solver_metadata']['actual_counts']}),flush=True)
    return 0


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--output-dir', type=Path, default=Path('generated'))
    parser.add_argument('--seed', type=int, default=20261114)
    parser.add_argument('--scale', choices=('small','medium','large','all'), default='all')
    parser.add_argument('--solve', action='store_true', help='Explicitly invoke local Gurobi after generation (requires gurobipy and a suitable license).')
    parser.add_argument('--time-limit', type=float, default=3600., help='Native seconds per instance, used only with --solve (default: 3600).')
    parser.add_argument('--check', action='store_true', help='Check --instance against --solution, or its paired constructed-witness evidence; no native solver.')
    parser.add_argument('--instance', type=Path, help='Existing instance for --check or explicit --solve.')
    parser.add_argument('--solution', type=Path, help='Native-format solution to check; never treated as a generated instance.')
    parser.add_argument('--evidence-dir', type=Path, help='Directory with full_instance.json when checking a clean instance without --solution.')
    parser.add_argument('--extract-source', type=Path, help='Extract the exact reviewed Python/model sources and exit; refuses overwrites.')
    parser.add_argument('--ordinal', type=int, choices=(1,2,3,4), help='Generate a single ordinal within the selected tier.')
    parser.add_argument('--size',type=int,help='Physically metered inverters at each original storage site')
    parser.add_argument('--out',type=Path,help='Exact case directory, or result path when solving an existing input')
    args = parser.parse_args()
    if args.ordinal is not None and (args.scale=='all' or args.ordinal>(4 if args.scale=='medium' else 3)):
        parser.error('--ordinal requires one valid ordinal in the selected scale')
    if args.check and args.solve:
        parser.error('--check and --solve are separate operations')
    if args.check and args.instance is None:
        parser.error('--check requires --instance')
    if args.solution is not None and not args.check:
        parser.error('--solution requires --check')
    if args.instance is not None and not (args.check or args.solve):
        parser.error('--instance requires --check or --solve')
    if not math.isfinite(args.time_limit) or not 0 < args.time_limit <= 3600:
        parser.error('--time-limit must be finite and positive')
    if args.extract_source is not None:
        unpack(args.extract_source)
        import zlib
        (args.extract_source/'storage_assets.py').write_bytes(zlib.decompress(base64.b64decode(STORAGE_ASSETS)))
        print(json.dumps({'source_directory':str(args.extract_source.resolve()),'source_sha256':SOURCE_SHA256}))
        return 0
    with tempfile.TemporaryDirectory(prefix='benchmark_paper_%s_' % PAPER) as work:
        root = unpack(work)
        sys.path.insert(0, str(root))
        if args.size is not None or args.instance is not None:
            ret=_storage_job(args,root)
            if ret is not None:return ret
        if args.check:
            if args.solution is not None:
                report = audit(root, read_json(args.instance), read_json(args.solution))
            else:
                full, _ = get_full(args.instance, args.evidence_dir)
                report = audit(root, full)
            print(json.dumps(report, ensure_ascii=True, allow_nan=False))
            return 0
        if args.instance is not None:
            import time
            deadline = time.monotonic() + args.time_limit
            _, full_path = get_full(args.instance, args.evidence_dir)
            report = solve(root, args.instance.resolve(), full_path, max(0.001,deadline-time.monotonic()))
            print(json.dumps(report, ensure_ascii=True, allow_nan=False))
            return 0
        output = args.output_dir.resolve()
        tiers = ('small','medium','large') if args.scale == 'all' else (args.scale,)
        counts = {'small':3,'medium':4,'large':3}
        for size in tiers:
            for index in range(1, counts[size]+1):
                if args.ordinal is not None and index!=args.ordinal:continue
                ident = '%s_%02d' % (size,index)
                case = output/size/('I%03d' % index)
                if case.exists() or (output/'generation_evidence'/ident).exists():
                    raise ValueError('Refusing to overwrite an existing generated case: '+ident)
        manifest = {'paper_number':PAPER,'seed':args.seed,'scale':args.scale,
                    'source_sha256':SOURCE_SHA256,'generator_sha256':sha(__file__),
                    'native_requested':args.solve,'status':'running','instances':[]}
        manifest_path = output/('generation_manifest_'+args.scale+'.json')
        write_json(manifest_path,manifest)
        import time
        try:
            jobs = iter(generate_jobs(root, output, args.seed, args.scale, args.ordinal))
            while True:
                deadline = time.monotonic() + args.time_limit
                try:
                    size, index, data = next(jobs)
                except StopIteration:
                    break
                ident = data['metadata']['instance_id']
                case = output/size/('I%03d' % index)
                evidence = output/'generation_evidence'/ident
                full_path = evidence/'full_instance.json'
                write_json(full_path,data)
                report = audit(root,data)
                clean = clean_input(data)
                instance = case/'instance.json'
                write_json(instance,clean)
                if clean_input(read_json(full_path)) != read_json(instance):
                    raise ValueError('Input projection changed numerical model data')
                record = {'instance_id':ident,'seed':data['metadata']['seed'],
                    'instance':str(instance.relative_to(output)).replace('\\','/'),
                    'evidence':str(evidence.relative_to(output)).replace('\\','/'),
                    'business_input_sha256':sha(instance),'full_instance_sha256':sha(full_path),
                    'original_rows_passed':True,'mathematical_input_unchanged_by_answer_removal':True,
                    'native_optimization_performed':False}
                write_json(evidence/'validation.json', {'instance_id':ident,'original_rows':report,
                           'input_projection_check':True,'source_sha256':SOURCE_SHA256,
                           'business_input_sha256':sha(instance),'full_instance_sha256':sha(full_path)})
                if args.solve:
                    remaining = deadline - time.monotonic()
                    if remaining <= 0:
                        raise TimeoutError('Per-instance deadline reached during generation')
                    native_report = solve(root,instance,full_path,remaining)
                    record.update(native_optimization_performed=True,native_original_rows_passed=native_report['passed'])
                manifest['instances'].append(record)
                write_json(manifest_path,manifest)
                print(json.dumps(record,ensure_ascii=True),flush=True)
            manifest['status'] = 'complete'
        except Exception as exc:
            manifest['status'] = 'failed'
            manifest['error'] = type(exc).__name__+': '+str(exc)
            raise
        finally:
            write_json(manifest_path,manifest)
        return 0


def solve_frozen_storage(instance,output,limit,prior_path=None):
    """Continue the exact full-history site projection until proof or the shared wall deadline."""
    import os
    import time
    import types
    import zlib

    started=time.monotonic()
    deadline=min(started+limit,float(os.environ.get('BENCHMARK_INSTANCE_DEADLINE_MONOTONIC','inf')))
    document=read_json(instance)
    if document.get('storage_grid_encoding')!='metered_storage_sites_v1':
        raise ValueError('Expected the frozen metered storage instance')
    data=document['grid']
    assets=types.ModuleType('storage_assets')
    exec(compile(zlib.decompress(base64.b64decode(STORAGE_ASSETS)),'storage_assets.py','exec'),assets.__dict__)

    # An optional previously certified dispatch is only an incumbent. The old
    # solve's reported status and bound do not control this optimization.
    if prior_path is None:
        sibling=Path(instance).with_name('solution.json')
        prior_path=sibling if sibling.is_file() and sibling.resolve()!=Path(output).resolve() else None
    prior=None if prior_path is None else read_json(prior_path)
    with tempfile.TemporaryDirectory(prefix='p0436-frozen-source-') as workspace:
        root=unpack(workspace)
        sys.path.insert(0,str(root))
        try:
            core=load_module(root,'05_solver.py')
            source_check=load_module(root,'check_feasibility.py').check
            answer=optimize_storage_projection(document,assets,core,source_check,deadline,started,prior)
        finally:
            sys.path.remove(str(root))
    answer['solver_metadata']['total_solve_limit_seconds']=limit
    answer['solver_metadata']['solve_wall_seconds']=time.monotonic()-started
    target=Path(output)
    temporary=target.with_name(target.name+'.tmp')
    write_json(temporary,answer)
    temporary.replace(target)
    print(answer['status'],answer['objective_value'],answer['solver_metadata']['solve_wall_seconds'],flush=True)


def optimize_storage_projection(document,assets,core,source_check,deadline,started,prior):
    import itertools
    import os
    import time
    import gurobipy as gp

    grid=document['grid']
    GRB=gp.GRB
    core.gp,core.GRB=gp,GRB
    data_meta={}
    parsed=core.validate(grid,data_meta)
    prior_validation=None
    if prior is not None:
        if prior.get('instance_id')!=document['metadata']['instance_id']:
            raise ValueError('Archived incumbent names a different instance')
        prior_validation=assets.check(document,prior,source_check)
        if not prior_validation['passed']:
            raise ValueError(('Archived incumbent is not feasible on this input',prior_validation))
    best_obj=float(prior['objective_value']) if prior is not None else float('inf')
    best_values=None
    best_mode=None
    best_is_polished=False
    best_bound=None
    proof=False
    attempts=[]
    # Vary only equivalent cone encodings, scaling and barrier parameters.
    first=[(False,0,1000.,1,0,2,1.e-8), (False,0,1000.,0,0,-1,1.e-9),
           (False,0,1000.,1,0,2,1.e-9), (False,0,1.,0,0,-1,1.e-9),
           (True,1,1.,0,0,-1,1.e-9), (False,0,100.,1,0,1,1.e-10),
           (True,0,100.,2,1,2,1.e-9), (False,1,1.,2,0,2,1.e-10)]
    alternatives=itertools.product((False,True),(0,1),(100.,1.,1000.,.1),
                                   (0,1,2,3),(0,1),(-1,2,1,0),(1.e-9,1.e-10,1.e-8))
    tested=set()
    with gp.Env(empty=True) as env:
        env.setParam('LogToConsole',0)
        env.setParam('Threads',1)
        if os.environ.get('BENCHMARK_SOLVER_LOG'):
            env.setParam('LogFile',os.environ['BENCHMARK_SOLVER_LOG'])
        env.start()
        with gp.Model('full_frozen_storage_history',env=env) as model:
            model.Params.NonConvex=0
            model.Params.Method=2
            model.Params.FeasibilityTol=1.e-6
            families,witness=core.build(model,grid,parsed,data_meta)
            shapes=data_meta['actual_counts']
            base=gp.QuadExpr(model.getObjective())
            linear=gp.LinExpr(base.getLinExpr())
            terms=[]
            for i in range(base.size()):
                left,right=base.getVar1(i),base.getVar2(i)
                coeff=base.getCoeff(i)
                if not left.sameAs(right) or coeff<0:
                    raise ValueError('Expected the original nonnegative diagonal source cost')
                if coeff>0:terms.append((left,coeff))
            names={family:[(core.compact(list(key)),variable) for key,variable in group.items()]
                   for family,group in families.items()}
            ordered=[(family,index,variable) for family,group in names.items() for index,variable in group]
            variables=[x[2] for x in ordered]

            def format_values(point):
                formatted={family:{} for family in names}
                for (family,key,_),value in zip(ordered,point):
                    formatted[family][key]=float(value)
                return formatted

            def consider(point,native_obj):
                values=format_values(point)
                validation=source_check(grid,values=values,objective=native_obj,tolerance=1.e-6)
                corrected=False
                if not validation['passed']:
                    native_obj=polish_dispatch(grid,dict(variables=values))
                    validation=source_check(grid,values=values,objective=native_obj,tolerance=1.e-6)
                    corrected=True
                return values,native_obj,validation,corrected

            if prior is None:
                witness_values=format_values([witness[v.index] for v in variables])
                witness_cost=polish_dispatch(grid,dict(variables=witness_values))
                witness_audit=source_check(grid,values=witness_values,objective=witness_cost,tolerance=1.e-6)
                if not witness_audit['passed']:
                    raise ValueError(('No valid source dispatch to retain during continuation',witness_audit))
                best_values,best_obj=witness_values,witness_cost
            del witness, families

            extras=[]
            extra_rows=[]
            previous_weighted=None
            for profile in itertools.chain(first,alternatives):
                if time.monotonic()>=deadline:
                    break
                if profile in tested:
                    continue
                tested.add(profile)
                weighted,aggregate,divisor,focus,homogeneous,scale,tolerance=profile
                model.reset()
                if weighted!=previous_weighted:
                    model.setObjective(base,GRB.MINIMIZE)
                    if extra_rows:
                        model.remove(extra_rows)
                        model.remove(extras)
                        model.update()
                    extras=[];extra_rows=[]
                    for i,(variable,coeff) in enumerate(terms):
                        aux=model.addVar(lb=0.,name=f'cost_epigraph_{i}')
                        extra_rows.append(model.addQConstr((coeff if weighted else 1.)*variable*variable<=aux))
                        extras.append(aux)
                    previous_weighted=weighted
                objective=gp.LinExpr(linear)
                if extras:
                    objective.addTerms([1. if weighted else coefficient for _,coefficient in terms],extras)
                model.setObjective(objective/divisor,GRB.MINIMIZE)
                model.Params.Aggregate=aggregate
                model.Params.NumericFocus=focus
                model.Params.BarHomogeneous=homogeneous
                model.Params.ScaleFlag=scale
                model.Params.BarQCPConvTol=tolerance
                model.update()
                native_started=time.monotonic()
                if native_started>=deadline:
                    break
                native_limit=deadline-native_started
                model.Params.TimeLimit=native_limit
                try:
                    model.optimize()
                except gp.GurobiError as exc:
                    attempts.append(dict(raw_status=None,native_started_monotonic=native_started,
                                         native_returned_monotonic=time.monotonic(),native_time_limit_seconds=native_limit,
                                         native_runtime_seconds=None,native_error=str(exc),barrier_parameters=profile))
                    continue
                native_returned=time.monotonic()
                status=int(model.Status)
                raw_bound=core.safe_attr(model,'ObjBound')
                bound=float(raw_bound)*divisor if raw_bound is not None and abs(float(raw_bound))<GRB.INFINITY else None
                trial=dict(raw_status=status,native_started_monotonic=native_started,native_returned_monotonic=native_returned,
                           native_time_limit_seconds=native_limit,native_runtime_seconds=float(model.Runtime),
                           barrier_iterations=int(model.BarIterCount),barrier_parameters=profile,source_units_native_bound=bound)
                attempts.append(trial)
                if not model.SolCount:
                    continue
                native_obj=float(model.ObjVal)*divisor
                trial['native_objective']=native_obj
                if native_obj>best_obj+max(.05,abs(best_obj)*1.e-4):
                    continue
                point=model.getAttr('X',variables)
                # Original objective is evaluated with the actual selected x,
                # independent of the intermediary epigraph variables.
                full=model.getAttr('X')
                true_obj=math.fsum(linear.getCoeff(i)*full[linear.getVar(i).index] for i in range(linear.size()))
                true_obj+=math.fsum(c*full[v.index]**2 for v,c in terms)
                del full
                values,score,checked,polished=consider(point,true_obj)
                trial.update(source_rows_validated=checked['passed'],source_objective=score,primal_polished=polished)
                if checked['passed'] and score<best_obj:
                    best_obj,best_values,best_mode,best_is_polished=score,values,profile,polished
                if not checked['passed'] or bound is None or status!=GRB.OPTIMAL:
                    continue
                if bound<=best_obj:
                    best_bound=bound if best_bound is None else max(best_bound,bound)
                # Gurobi's floating-point QCP objective bound is a solver
                # diagnostic, even when it rounds to the same float as the
                # primal. This routine has no independently exact conic dual
                # certificate, so no raw bound or barrier status ends it early.

    optimizer_returned=time.monotonic()
    last=attempts[-1] if attempts else {}
    if proof:
        stop_reason='global_optimality_proof'
    elif optimizer_returned>=deadline:
        stop_reason=('instance_time_limit' if last.get('native_returned_monotonic',started)>=deadline-1.
                     else 'instance_budget_expired_during_model_preparation_or_source_validation')
    else:
        stop_reason='numerical_profiles_exhausted'
    if best_values is None and prior is not None:
        result=prior
        result['status']='OPTIMAL' if proof else 'FEASIBLE_RETAINED'
        result['best_bound']=best_bound
    else:
        base_md=dict(actual_counts=shapes,incumbent_verification={'counts_checked':
                        {'auxiliary_variables':len(terms),'auxiliary_quadratic_rows':len(terms)}},
                     objective_bound_original_units=best_bound,raw_status=last.get('raw_status'),selected_mode=best_mode)
        state='OPTIMAL' if proof else 'FEASIBLE_POLISHED' if best_is_polished else 'FEASIBLE_NOT_PROVEN_OPTIMAL'
        result=assets.solution(document,dict(instance_id=document['metadata']['instance_id'],status=state,
                               variables=best_values,objective_value=best_obj,solver_metadata=base_md))
    result['native_status']=last.get('raw_status')
    result['native_seconds']=sum(row['native_runtime_seconds'] or 0. for row in attempts)
    result['certified_relative_gap']=None if best_bound is None else max(0.,best_obj-best_bound)/max(1.e-10,abs(best_obj))
    result['solver_metadata'].update(raw_status=last.get('raw_status'),full_model_optimality_proven=proof,
              native_termination_reason=stop_reason,optimizer_returned_monotonic=optimizer_returned,
              native_started_monotonic=attempts[0]['native_started_monotonic'] if attempts else None,
              native_returned_monotonic=last.get('native_returned_monotonic'),
              native_time_limit_seconds=last.get('native_time_limit_seconds'),
              runtime_seconds=result['native_seconds'],native_attempts=attempts,
              incumbent_origin='retained_verified_archive' if best_values is None else 'source_checked_native_or_initial_dispatch',
              source_to_native='Exact proportional projection of every original storage site and scenario history',
              exact_full_objective_certificate_available=False)
    result['validation']=assets.check(document,result,source_check)
    if not result['validation']['passed']:
        raise ValueError(('Final source storage replay failed',result['validation']))
    return result


def frozen_storage_main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--published-instance',required=True,type=Path)
    parser.add_argument('--output',required=True,type=Path)
    parser.add_argument('--time-limit',type=float,default=3600.)
    parser.add_argument('--prior-solution',type=Path)
    args=parser.parse_args()
    if not math.isfinite(args.time_limit) or not 0<args.time_limit<=3600:
        parser.error('--time-limit must be positive and at most 3600 seconds')
    solve_frozen_storage(args.published_instance,args.output,args.time_limit,args.prior_solution)
    return 0


if __name__ == '__main__':
    try:
        sys.exit(frozen_storage_main() if '--published-instance' in sys.argv[1:] else main())
    except Exception as exc:
        print(type(exc).__name__+': '+str(exc), file=sys.stderr)
        sys.exit(1)
