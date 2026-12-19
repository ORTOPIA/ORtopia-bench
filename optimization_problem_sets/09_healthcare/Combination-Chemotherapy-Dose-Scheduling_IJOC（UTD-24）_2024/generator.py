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

PAPER = 13
SOURCE_SHA256 = {'04_instance_generator.py': 'da929a909053808e4b977f21524a86f399158d0cdf0474564e51bfb44c25756b', '05_solver.py': 'a59c38dfc6c3cf329481961fec05a62d1977ee637d172b704baad124f973a629', 'constraint_validation.py': '5c5717e000bd4bff3ebb234b90e8d2badaf6243fc34f2048840492a40d70b65f', '02_mathematical_model.tex': '6f88c5b95268a1338f84b063fd06f3f25a25b80370952a1a8251e050dfb5ed08', 'historical_source_manifest.json': 'a014417d12935978461dfcf7e1d1b03513f82ea8718ddf3769ba02305947de1f', 'stochastic_state_blocks.py': '5ceb058e26fe5a282d18f5055750e99933eb439f7de777bc31c77f7126634980'}
_BUNDLE = 'c-qXp*>>W})+YKc`}RMhh6E-vRb$izU__5iCxmYP0g`EqXfgqVI4^(ZHzPs{31K_;UZ<)q)^Zx7P{fScxBu_IjKY6!XQ$O0{cr8h!vEgxgSYU1oZhbg`k()D>w}MJ(K&gOk})k@SAMbgbLzH?*`#;$T%+waoSWxXR@1_1<rSQt(}{VTPi$jWy{_hN@Aft^*NgtapKhJqY*PB^)vfnnVuthGz^X0}zF%<OgL?QeUmt#si}bF-irz6eOry%#n^-HaelUZreGaOX_gURJ&5MJ*=eAaUW3wEM!|u3R-gig-VbR~WM|H<&RtG-6zusHTtCd=-T3LI;3jID_(z}di-P$(mc40aRkJCx(NPpY-J7?!dmu1Voo~G_#KP}kDrd``K8}zPWh0fPs&I{8eeSV%6oTypvh4cDl88pI+=XQ^@-r1{`H*Vcr1@+bYbaGjaZ>IltD<9qZbwhi;b?lzM81|R+_mI{-%qQa|!DB;k4E^Y7IoMjXu6KB=JM`Y3;kjknZ}`I-mN&C%|0wse^S2@XPVWhC-ZrFX%bTFOytGHgrB$UfH2V8-w6UCLb41Ubo3=Ou?fXpkc9=)vJTte;@AuqQ=n;(G@E-Gen1|P&-Qm@r)4d0c?r~^dtycAE>0sY=^TVq<bl&h*4X<l&5*+5c(`sH1ck><LLfypk*I;6AnpMyD32)ru>FU<Qa|$-D*~jMu6U*Hl_uXM=HSMc0odiF-qhPggu0E|#FjyIH#V*}_$#NUEIi2*|txa$7R_Gu7=y+X>%x79>(`odq&Sd4k)x!myCH|~!I^w%U<3oSHv%a)jYtQ!x=F`cQ&NJ`{7Ad^x*q5cR;89KBF^-I@+c1vWe%HL;wI|;DT(Mq9<zurt-MV$}!{6FRT5pqu!GP|{Z46dk@p$bO2o5&wDXc8siZyXIr}VR3KOX3e0#*$Ht63CU?ZS%o<7|WK${*G3({wvn5uSzKuD_?B=XR~c>)@T<ZcvKX8g5Qw+xqDbuebO!=Nio>!9J*N+8yV5BibaG-NS>v7Y21(z|%E-x|>V8YWn_m^&#MGTeP2Bdl=dZ{%)gn@CqxVJ<PznVQ1GLd<Ac}TKU5;Y#a%1u1De{h96x!nY-A?yAUv=yHGHDb*{(xdi9e1{JVR5L>rxI#V5Gz-fp#`M{se=`|ZH7etK2F_`37l+Oi9}{64;EJgBRkt+JA5OW<1%LVuXxJKf*fa|svlyX0m5*8J&ByzRm@zJZfhpLk1lZzJuDm+9{Aj3fta@ONV>J`>M2TBo-{?_<90SqtZ|cr(UF{{HYEfyMhhEUte83&N#VjL#AV(cC?~&kLn@`aAI?b4JhFojUW6Lx;}X3a{IFv9$v4_w3C6YJK47?T*()37vQA14-u^JREJEZFAXQ|0D1TQ*>Y_yhFkXpC|WJ?3w;HuolB(8~h{TB_8de_j442XIw5Z&v4D3Zlh<;>Arm@yARvS`9AT9a5ro857qTa?unk;dd6D<>-+sAeCt?Ur*QXPrVw2=>nDa4;b|gwYbPH#m+;y^-htwEN2}|aZ*RtlU}KsJP7^wVh8MTMZS5BLUbOnt2LCHK*XDEW<kp=F$?4;~@Wk|`@uI!FgU`?Q<^6x>Orbc_dL{9sMf(^lyk2|j%Cn+@>2|strO$TuT!-%dnmh~nVJ0*)Z-ghJiG$$3!GUyuJ^k&c4*yZnIA_lP8+sq<jhi>Z3z9Ks=xA=EvZ6aAJ;uJw8mEz_m#pU7{?f18bZ(Pq6MEJlBpv5Gb4gz+lx`i;F&v>knez$sr4@f~UI@bZ);R>E6GE@?w{$04(o0Ea^(Ou0bhlYfNza?Py?6TDAbp75QQFK4#xmGK|Fj~~H|F%;WtO>*aro<xyF2|#>o3Ij?d#Qdot0N69kw2dJ2LS+-RpDhu+ZcLo%sN~8iM{H%NjQ8Nc6r_kjQy|+-Qk4=-;$vjB8kn-}Q+Mq_u+TE;t1BrPMKd2Au)A9qG(Hqcgc4W(DW?HZ*lz5O6vXTtaz%u^;T8WtZ*GT}SRC**D#B%m*LJMbhov{$VWiZi{ff7pnUtotbp)N(#qFSB$)(smtjc{<PUBU0dogfcuv8@U(nSc*_C0>yU5+dh{rlri~5sS*c%dXF?x-C!O|8x;dTkTEe~=&nC2Y!l!w$5)%Hd=X^Hk=mK}iehB?W?=Y`hXR<pEekAM;I`b2r^Bb*?DLpr%y8y1jrkHOnvPsO)1CDQfWgifY1Yw}`ZsN5*z27hNqM2JE8>de^3a}W2cpmT+&v~nP!=azf*#rGFdhbL7v{v{*cF~{K^HHrIc?8?}#DQH^04}gC#P>2j_M@v!`={q{KC;KQ4&Y9-W8LUX3I337F6|3C*CCve-4@U@fYWSZ9^Qxs>0JaXvI~fBH|y6Ak8qCQXU^+%w-f73>k%$B={;mqZEey;e=WPj+XP(fbF=O|(b<Vc#rMg6D|oK{ee2d)?gd{^_7myG9_YGik~}vruvgVt=Y^{Y+siM|dTwt!o6sK9Hsj>=y}aqHD~!7VzXNy8-*c3H!M0Ydr|gRj=|}<xYO&3c+z;W02is^H-hfBI1)|-XN9UXtEZCIipwU_hJD5Hr-V~pq9v0|%)=R+82=5pU^uEY*dlzrgqjPxSys=StL9!^oozr<t*wHC?E51OybEWW;U_*N++>T<px@q<Y(e=|_$aL*<qD2KGooB-ybsMXL3%#m#UCk%0&6Mag*2Tz9Ao`4EbxYb3fRi18CuhzhaJ4>&f{DNMh-QFSQ<eo!OTYo}8x*V)Xd`Is1+HfHLvSLVO|WyDCxSC{hb=uTd=8A0rvvMAq!;4d>K^G?S{E`n`5W(xaGKz@q2E_;!wPVV&PX!FZ7TTFXT%@Yl^bwY&{W2DBHf{z*yf7okS$#?2}d*ZA^28GpBnZBj#LL3ey8-47^XU}2maBTw)9sJeHX)%-yoh{58tIv<HSCVVRjEsZOBHP)g!*|*H=Hs1WUj~<A?lRg4ap-SxEQa^$dTf{5vJ9x(P`~SdzZ7KXlliV}1CAvE)g#AG)tru}icO-lj$9=i?>8l4O+iMEpe32mC!<JRd=JfEUp7tNB{sGU-eN^A_U?c+qImdnQ?RB3}L{-qY45SPyR4OLq;r35c%}O$c}vVILCzW4;vVe5C;#P4Uj+tR4~`n#3Qh50Chb$2wc@BOqGsRK?u|5$qnKdG_&y2JlDeA~W|O<V_LlUDUl+6F#Hw!@fX<yw$^#q65ef2|v<<2IjOVd{seVMY_QFG~Hf5=7qk(efb`N<M8E7-4O3*9~i@j<TSx1lIv%28vZ}xpUzF{3)05&E$RCqobU{{aq_)gYc(YquI$1)eUohn+#mA=&1NixfoqbizqFP85!-5aI;m;VXLRp(?>N3qOe?WF22zI-KBO*mC$h`?=3m&bN(U<+)c1<gmJ&FV*q|{Eb;_&*@%;&1p6;)HJ&>Kmx<f0+wreRll4FM_emIgVb({2(5OV$r@{8bOw)lQq%tuLHY{1{=lE*_ICVqAXy@`9@&^rc;AR<0gYlXl~<qM5vPoujOe%mMIe>CUY65W3*WSyYVBAHJ-e@i@u)+O8oT>+nnP6=lwLD+m=LMLy#_OY#Kp?$Nh*D-ulKIG(|S#{+HZskUL(Z@Wrie$T=1A=ctI~(Y?SE&PQzM7u2jdVXN*&pus)OD^3{zRjR{ue~VM~A}yDQHUA7vS?Gi_Q5i@tG1WL#M%cE<%S^aL@8K()BKhkDK;(@Cx8}@{I834X0Lep3^?Iu^Y;MEYV$%tlc?_z=&b<ZJ%6FG^=0x-FnJS0gN=5bp^Z<KhJF{d|9WM25WS7(n}ZaF%tArTPEi*V}GQgjkbAjUz4p+BbXXwi_HYhbdR%Q;u~Q4ajq<%-_&=BPjq)i*8UfM7UDC&d(9Rabw+l|HtrUhr_Q8zZ}T_Ao+k1Po%+do9o4cvvcGtb^zCd~O8>Kzk7RZ;*q=Kr8hgddg6Q-|!L;po(x-j>vl#xJZyN6phM)PTd&(Cy5%?isPWN^F+y`cAcXS8;Pko0E@#}kj)SD-Lj7}){Gwvqs-|L?E-0uJ8eHHWe73A&fOaG#dcb!q~@BE7o@$q{;ux?=`=|RIg;j6y<@7+h3_(Pdb@;<Wuu)pJBpWWp;xyu>HtH@4nB=IZhTPg}&*@3U)2-)Cqtn6voekQ)SHcr!MLwac|lroX@)9@S!{ctsNn<-iMzk@f%{-m`T>mu|H*2UU(tfT$8=SODDgPL~g4rELylzbvb1`MC*oC;>7dlq{vOUaJ?@EXoL-O*0MNB6s}eE#n0!2C?u^Jl=#BmJQlRc^5LXA|!r?55A~Lh94if%1u6GCr}*3*Te!7?9k?ULf=7@24r*kxlRn(r1C=tvcO<7IPX#u?~>jEo=p{TblKN><UNui(p&Pc>?Ih@G0)RPvfW;*2|}bCENYpmUKbF-DV^9+pS>#!O!B2j?mc*-fQE*UK+i3*k00}I};r!oCKfQ5?;RtRoHG~ucUXA?PHORT{=vq&kA}p*>fM$VrXD3vJqEzb`rsNTDY1X`&Q!pe8654c0vhqiQ~$ki@VtH`XF>6U4P#?<^ukNp~v=cu8xoIXnx0sYm7`kU|(?F^9fC4d0TG0(PZDQfA=of8(-~L_{ksdSFQ1Azrv>Z`~5D{e)cx;GUfA3>z7jR&9@DKcbfoy4)!l0pP^(D-%$Qh)8Cdp2=^oLx7b!Hru6AXu!k+(nY8Gg)`oO1&Xo}MV2mq&W~|#NKV5A1esYh1Yo5J$EzQXeRQ}48y)O8c@-u#TYqE!m1H50_?G<UaSJ-Yx9!A=a*dutB4lMT?*o$+U)vcoky9oTB_WRJjCECyVo3KlVF@H(hTf%O7u(yio7l`lN+vvxHKH<Zw5ba$*0{G$bbr7=kJnTXFfi`nqm+rP2`?UbukAP$V{I_$r!ul2LJ;EjUwP5d^Ie&+JZ2|42vVSuM2l%Kx_Ae5jaivd_{cQGz{lac9_F-oEOdQ|IJWDvFeUJSXTilDZz1Y92VnmWR(RUqs9(hKHDLL>HGw%xOzm}~U`({^fkTJEvVh&hH9^BGm#e<sdjaiRR#anuiEuF-Nas$o5r%HEp@+OQc2lz;u^;RkNEdy5#)9#P2BmMq?&qNDsGt<2gu7$wQ3du?0#e>5e{kw^~D0Y`V@n`;fonsEL?cd>-q0dN8knO!4!(R9xdM4dq70#=%FB!c3gYIqvpDEd}z>yGfl<x2nb)LKM<<{9xQLy2IC0HO%Q3_v{S-bWLaXr#^kDQaz3e&!m?l8}Hl8I^N<rskHhRy=|BH2z`sqaYLh2fvXis1VtnkPP##~)KMap;$EtQvn`S88s-v>dTl=I1F}i1pP(Uk{jGvoTpS*+1XwpfYiKR`v`zc|fE$m*8(bYwzd{#&(zRjQ5)CYf83-eI(g@fBri0^M=W`YYN^)(s$}44<I`}feqFejh)KKR(n2V&wT-ZR`M>ntJWHNVmtceK2v!9l-99X4`98Ecuo)Se)1-lANl%1kM`8e!-YtP1;<Z{-^T@p?>g_^oBH{|Tf>~3nVkHNE7^nxmFvcTZ-S?|ro(&9qmgxrMoh>rvMo-0pZed5#BYlO<O-bHe}#j}zPJcK2gy=tGp**0%KmN->OI42uQM_IB>yE1YskNV@Xp<xPVK_gYD*Y)|7vfCJ6L-p6Odam&*ECGnT7w!P18=T?}VS>8QrY~-`&Bhk3Ye)ZXTZ9{$o6g^6;$t{|BDka`7y>$FuDI=T4e0NST*8!_>OVVI!JHY%`zkd9TU7-c6sLxy<g*FZc}mn$qwVJkG$qd<L64{>d~H<?}>3cglvGguniL<37)XH;~1;{LAJwe867in013=m<MmC;+M`7bWp_j5gQ}ke<Im^fNY<#-X-lR7whnuLSY-TT!d|TQ*l=0P6IdJkb?_dtk^#RADWE&l@GcLgLQSO50bnuu+1GMwqqQ#1ue_<Wn7{}`}j~f&m6l%&H{hWBpS8pl3JXj;5AyNcO&~0cl3=l7`9cFXC2$4`S#=FdLzAt;Enr6ZZz4oh0>Ym7W!a;^t=-1aBH#nP7;Sd#(9auYhp*$9@(DPmwQ{nQ1SfmtxoT6^p#z%;>e^wS-TE&;s)X<G9FEKMIdqn?(%iXHlh8)o?smt`RJ)Lc|&D)Br#R+8(K3`_Lzv*mpA=Toe#D)*&&msoEWK=(-G&U-23|2X3~8wc<+RC&Fxr=`^E8X#CHfc!y9m2o_8btC>&!7IG?;lHV)e%r+ESXBF-~^pEsNh+oO6O_WRQ%$w^7#zXO-xfcMcmrrYqych30k962U68Ej?>Zy4ufP6O%MA_x4s@1%11r~lQh#xe8#>vQu%<|rh28}_w3otSH{UOUd7pDuA6uD<-$U0ZRUwTi(Zj+WXV+hqe`lkB8@h<NeDJP5muaF*yo_{qqAnp{hWy8{kPW0R|a8U&H|;yfWAMCtvA=aPO<Y!7qd@JY<=o$NTWBSX4Nj`70p2L7zY-`S@r@QLH_{R8$0zM*nKv^<<sQXiml5R!bW1h?6zg?J$FbKe~WySDOGHIz>v$wTT)IA#eS)CT!1F})-?TeuVYn+G2(@)$&ZPLhKX@1Z^9*yRW8HZArDUVftUi2Nn#LnGY&nfS(1a5{*b0^aw5`Are@x1#$GupaEJRn8eiPM7Pf=)K72QZ(~E6ZY{*(J<am??Jv9aurv|YruVa(dN_{;vO~!EeB1HJHn4g^wuh<e1<Gvcu_e#Ma2BVGviYx&n&Z#_>9Capc{pr-~-5^Sb24c!@}PG2t@7&%Rjw#=U@NNzl^8<Uhj^l+0K9a@8#R>?a%DA|MNc%(ZBxZznW3)BXE0Br$D!|w&;l|?Ft!5*13Dxubb;uojBGHkGL1#+$7}e8p5E{>$<WHSc@!uz{^3Ob96Q!D_3OS@OKoH7%I>NNP_O?h3m$TELg?2&hjvNBMd`!z-+>iY`T>dafQ|&$+b+fPWSA!rJEEKcI51mwgG8|EV}TiS*sD2l|JB=fb>SjM#r%G!=befCW9TM7H6Bf{d1L0)?6MA>@nG~H*^ON32_U~3h^78BXjb?>NuN_c3VH(ga-#)aS4bM)(t-9{lk{va{^bSv*Ek)wpvEh#%Ig6w`+aOg{SuhZUHKGiyk!Fjgm_7Gxgq{B+DPS;E}}Y^InkEG=rwX)PE6~j1FnbguNm=hopjOouQo*eA?A5VdT1^G=Z>PxBhhM=8drUM|E9ZHVL!n?~GaV!tn>rg3QvUEwT~^>?v>V=WcJ;?(f_1;*jP<SPKnf_0%5i+s!JiL!3TnI1ypveu_J-hwILc?rGFCd+XJ2(z?!_?SQn|%B|g49_jZeu&qCy8{S?WP{x=(bC^pav)8{F`&M+>b*lc4R<t=ndnJu!K^T619b<33ustjhh7(Nc<9&O$InO}dWFg?}?dnFIUBO}>Bxfc(?^|z0L+oAP)wWX)=&a5~Xm>s`48pnF-N$F-|B$g`8Ltz|462~=0l3}@lAv9m9%;>kc!&5;W)Csv>8MOktS{fy*@m<?^G5sqp+6_~Rl?aU!l{p-yifm4W*7la1vg~vG<>s<KRP2jc)^{LB!8Xo8fRp8;qIm+rBU${G@5(y?B;II$-A97I8a;ee}X9WFbrN@aSjPfcn(RUej;w>7}e#0;4y{gIP{3-+#=v5vP=oL_tRl~2hh|w%HutoKU)Q4{@I{`74Ds+250)>-_kOodmIx!1j5o|FI6}By$HNX{oR}o{bQ?uOjgp?CjH%_FJP!7_p5vQ^FlmM+|ltEtQn3g?M{dmr^{K)d7qXfS%p?K8Cc2r>0OP%Tz{84GJno)hl0edKb^*upPxF%9kP7EH@#{Q+`p@4wam(bGpnP(%EDOfUBQ_o#*OHo;npUapm!h1>g;rE`<&2blW@pBBZ}4uC9fK;ZqRPqBhutXX4Kg^XVNA~dzUm(qjiSY-Yf053pn1Ipv7CuG>(%fxVEAb<Irq)ypjZFT$~LVelnuA8qC*W(6PH8om*ehS<QNjf>G;s7|}g-=x2w1*63%Aeh%p8fPVJqXODjFTetnW`#wIl%>M2r?0)pBmmOzJ-S$`dJMm3__p*M9dc%uGpTUHlH%Ts>>GP;PBwSKjAU>}?UAyZG);-V~N#?is+vTN7e;Z8?3RlE^*(J9C8VJdf=;ChY#NWXG<XM+Sdutqf)x)WM>mL+6=4p8J+K%y)G$Y{2>dmoYYqDjUbI@#OE9F;pHEL_`=S*K)|Gr^OZvEf$;prgp>m+zqi?yG2%}}2o_;b=4JI~EyHwpuZPepIS8Fsf<m*g93V5@mB#P@3F?s_9=!v4iL%eYe*qY@(MfX{D{)jqZySd_z!yjz^hG<k2u<%g&yE^T4ywi`jnk?BTP?dwVGSAE`7`&tohU1q}|cy&(L&xQ7*o>}lSwjHE?kI#HOxEjnx??gk1R?PJ1j}AWtKRX^?cH@2bRzCJ_WwrjF)Oydg<1ixJb`1fGMvY-Hc8%n`MhV*Qm+$F4m+2h-rCZ%7UXy}rcX;izZ>T<zJYC?;K*zxmGQHOX7x#4KHAh%;nXH+&zvAkE`ydPQ2f^~(TVG;Y^@Pl*Er|ZHzT~l?x1I7Cyk|iV-RJJH^IpEZ4AtHR9~?Ba_Z0Y9WofJD0SByc>r|hL?d;jI`_Rsc>QuGww_=U=-X;8{eLVfmI?8(`JRS_Y4Pe)K$67HiZX}IJKG)sRol81Zo_zM&@VUSTU*2s?!&jBb%JRt_UiHt&sy6T(;9w9xI`>AzcN)Bhh~N^vR2BWSiXDMd#V+ra@M3+5I`4h{{>$*mBwDz1h;NbgfOp8u6Z-COh2LL-TbbT(u1U}N7+$2l5LLSKqQCTDX;cvr43QbikzZBef=VmWM`7`;Ji-GRNhE7|^)aXWCftB^7G^Ri;VsZ3c4rMHQU+g3bL?*dT$E8@`B{70D#~+k)+p{<-1Cy|rWUm&Ug{a9_zv?!WLrj9BY~IpZkef<+_!)u!QJeBg2QRq-6}%noNoM%!jj-B@h(d7^bzRR9mYCJk>m)$|FRncK5L)xSMtK+yx{M3TAmc`;0~W-`W+z4o@romE1%urem{<m_w+0AU7X8E@s-gqtyAh}Z&&>*bgORUA6}LZbjwIs*+Q<>q<m{0UJwZ)3v^N#&>4E-eq&mJ=k~I5ozq6~V{x94>;@z3z8hBec`qtypj!YAkY$d%|J#`Ezi+k^UCkgpko4u+k)KgE2xlZA0|^x+t5rw9D>)0<bbZb0CR#T|_Xo0XWc47bh+ZPi<HA)Yu-{-on>T0@gy-~rVV4D4WNHl9KIyQ{DBi{T7TJNERafgXj*bcc1U(-WPuN3uVw{E!BmX@h+@(FdzfQ8Y-D;&^5Zs8Lz8`+ZylyS-rDd|d`;2=WfOnaPh4@*<=QEcp@O=FHg(UWoXk`H}s?@KUH__j!_}y8H=YvT6?2=6hFF*b^34cY32lBeNp5&?iA&q~MuAWo&(nGo-JSq}g9OysrjuPFa@Jh$sz&!5y1k*{Of9%?XL)E9R-!a;!o<l}Ay#w!jj^8;n_e|p~E9o=a_?>#jH2w%&C46>H^nD9=IidUe-Wl&{>*>`E2rs%!BOTIxI!r$z(gYlk`}j%v5q)o*d=J0#9mjjKh_^hopUcNLvg6=OAlv%Cy0J`Q`F0idCcVR~5pPS~4QKSYg;t4h1>H-mNr8PDXKx4lX%+KR)kQ_@&7Av=@mun>@U2na^BIb*{hZ-85WH>I{XMI07@pdm)3_4rFWnUH8ppb-&b#vUrW_bwUMJ!l@cOrz4xcV`#@HK(bNG%qS9+Q|+z5CR?GU_44=x{P1Yf`W8E;JCT08wc#rL>U&6**b%eK~}_oJHdlErU*@9i7m<eFixyxTkQ|6Dmjc5+fJCS(e&ZTRceAF?+N9k+bwOn48_8-V+LKKl?A9ktXM=R2Qy*J$To2)`x%m0WzkTfGvWFBPSn{RRw>wYALBDSS=0*LM?Hz&ZYo1ENn6-5ssFBA#ll-l}8+AOonn;>bW}>mfreYFAfh;?aN+q8G^S++d%Ij#xhsv>NM4?dZvD4>yN)KmSf=>(qHV8jqU6)&%``>IZ@Y@8|dH$o!3Hg1_F}-Th;JsGpbV^LMV@A$gaxR=n%_JIlK|q)!EoA^Zj;S7$p!RGO%|ym>>i5ANtf<E86_hqSZ$Pht;1=lUbp{mt^K?vR`VK5o){GQyoYfspg^9^cEK>_y;5%1%sdiDHTuuOIRb9k&P{j@GQY-{<I!r?lQ!DiZ8Ih-ap79P*(<vW4hC=byLK{n*_<-Hcv^J(4^X`af{Q7J916ie#B<inEMDUwuctdw~p6@&0SRuDsLtc)gR0B%g1Z-o@`HJ;t1G`}<hWV%|V9q>!hpiN7O~;;Hirdp;x^YLRrj3Iaqs5k>2kHMuW&_XA(WkEWDcu}-1R>LOdQv}v>M=FD5S+D?<PD(fYFhW|cH$+lAm8G%A~CL6>#i44T?KG$zEyu@^+>ooMv6JW;jQ$%}L^WA2j(ov!3zNgQN_1p1&2=7VHQaYD_VeQAaWmwE-#PhVLKgpiJ2Uj}p9(C#`(i?h&E4@9Umh$sIZrYvz90zm<hu3FQ@=sLr3wtqs7xBcbpE0;7JzI7)uq{L(&!i6@S>J9XcEj{$rlWI>F8sVdn|3$Wh2{DMWD2|zyr=GRk9!zb0oxjUmb7>Co%VH`aTT=qd}gNoFTCC`i0!6XN(L>jiOx+t)KRvSx$=wML>39$DRh+oN!U_1#9R<3c-w}THv8(ktfSA_uHU5f46)`P(&fY&<*cnE{@$I8Pu)@fzg|Z*=0Tp~ON3J|YYpB@W$)Mr(3eBDMlf+~f7hbDE_Xvj;|u0xUgwI88}T=e5w)T?&Y@yTs3zWv4i{Gu6ChauUvI}omBe*0Utj60PDJ#%AXwjKaqOX@>?rGVzw#0O{g1b;bAFw~u^_UYoRB_SAd)F;EJU!$j$z%(xA3`Nw|9v8x0OAo=!c{3h_NlLIEGU%A;S&6$)Z@}Kr+f&@N>e)M0!anAYF-d?UX-<@qlO>z8rq;*WLSRuhHDJ*yf0Jf~fL3-*QHb%<e%a3snDx2D%%t-&bUrr?Q);%x_V3!4>@5nL7{}ArsG#)$U<zgT^t@C(ZvL^cK+}LHaJXO!u)()E@pizdVog?f7-<ySiHwogkGzjqQbcO2<#xTq&8yyjA)AVm`|{*VGMDa^c_J8#45w)Oj=Z*<;%(@14q~R(7fEYGTeu=868kk7e+%1YTr%i0=Wn>Vt4v0KJTL9rzSKpZFt)4~BHd@KyDH5s&1qGoFxH!Us3HoO{oRTLjg<=sE%044Go4k1PdbI26g^MpeU3W(Xk5h5c{iUF`cH+k|MEXrXBloGx!eWM4QJ@o#Z&pvB~StvURYh);BfPuJe?@Ratq17Ar`Av<mo`LN|;zuCMo0NsYKZpN>oJrl<y=+59rq4zH6dl%N%x8W(62zZemcO-d%E=5vrG0uVDXNYrYvPQ+Edmo}QqG!11g7W-y^@fJosRnVr0rR6_s_KE{o<}gPp+o3Vb^6fH*qJad)ArksVe6rarr5ON`yC4W=)9LBf?IrNohsQ3+syuy-U%P6>m2;;crVxcuWWoT_JzWJ7@ku0Naxlh9Ep9dTU3rfrwLs6tL(zO5F(T2G~I@~U}Bj>13&1FKbm#qXZVMEe`_fW?)<Idv$nLG<TIp1UaxO#hqVZA=<a1k%pAJY@Jjsl`si=GhqkD6leDn9zOBt`klfo?ujD{JgUF_|*FL)DR8xCT+iywilX!w{kj+N-vETdd{)Dyw(r29LE+eJa5TCBDK3%VUN5d=PUjcN${U`D21KD|7iHAqh5QshwAu3qNUOLS<!-p$;R8Gn+=RK?GuDh4C5%WH27kuQ{3P&v_BVq`Gzog>|!_Db)eB1mI`Ul~e5kxbQ)yWx0dHdxqu?_zy<t3_rBpr_>zCV=Vh?k&}$#|Wla#jQ`rEz5ykj@a;N95St2p={$FY(Gl!1BKPqgnO;a5uPh^4(xdx<uUB2J%MH;5TGDz5i`nBObaU9)DU8t*%I4A>PK%-t(izsX%btPQlk2o7nd+^8<eHeP#Bu7?FI9{A;hU+%1Ne-30F^n^>oVxy#wRTXZo-1?^m9c@<!@kS*|ki0}9BV5hyG>1{ePRbJ5+XU2EXu_p)5e+D7p<JKl#dM&kL-CgEBFkkYBuC6PYaS8p*dUcik>@0`}77;@P49Cen;I|KHf85bp$x#ow7pm`|uh}eXZ=`R9L1UA`p}hM_@F(HniR{YN5q?P?e*#VQXn#%}*}J_sTTjXu()Fwl#I~oCV|=HicSWE(|7OnJ{=Mz2>_I&~Fpe_uo4Tsvb6`U;Pr*HaA3AK`caQGS*nc5|ev7!7s0xQ|7~4`g{;yOFM}w7!>o0$?tV!1T=&p~D0oShdsl5r?ieoGyKHMdKY9N23GUqOHC7Def=LQ0AIo~Fjln(U15H^nH=RqzYD%);azC>28N<Cz7U>%Dy(qp|tbqFW{??f&G>=ge;cYWC@yT&chU6Or-?quEfaiMiPBr>3=cvUa{JAGet<8egybCG3y4e4|Carlw{1NxP)w~~C7Rv|nQUobf9+p*Bu4wb6AmtCBf@tIw9Oz<P%Za1#Bx9Mc?J7BnH)(&IY!j&vqj@5f0VnX>jR;){iIFgX5sr;(**p@k4rlIdkvr9SqdqFa20~*IZl-y;Vrf~fr8bNmThn7?EA!FAWdCOI>v_I|&xb--jTj)4^o}Ad<oOmG1g-FD=y`d>8c^k3p*>zI>{($Vb{*r7AbZ0b>nfsPh!LEGHYG=JYoY&*7e~JfvFpP-jrsL^@8}=u%w7FW8WrMflYHk^yM`eW>A#N}21mZCczn7nNd(6wUcd31#<0f$~vQxLtF3vtqbys7boPIw=f+=z&Z-nD|u4D?&r>;XZ+~2)yg`C&mv`b|w+sGmDWR9<+*8QpTF<N&$C3<*cAD_kp9E)Irt`p%!;JE*zWrSyRm7B6HF1p2NRfr;v>~@#k(KsYo6^Y8+Csn-?apl;=Is2+pttRW_dU_{Kz&GQo&+KvN|A6fd9{|gWD#58BU_$3yO-U{gjvwEM-XQ0_3E4<W9^UqMa;}5*>(_;xkU;joRrF2kG8J$e6MlxBObn`3bj~x<RR~@@S%7q5iGNn)lHKMO9Ox7!7uCbC(L~3%1$-%f)&C*#wrHQq_Hp352#GH`3$itc_nGkd!N&L@_^AAS*FD_rrBM2ycOJRZDts4?<@Ptd1*QOytiAzf>F<#zr%?a~15`NC9rfj%jKW~vwGDI@SfR^?;``8#Jg(jfx$~Oj1F~BmSNq@O9Zn=asCLLM^dM)rbH>VO)=I9Z=tlRA+M%<qw20;;FCw|SbGU;la#uy?(&Q{`PYS&vd_zV3u9xcGC%UpR{^j9KOjiWY!#uPQga47(o0py9ThNukw_MoDBxi&jc-dv>c7bQ*ci2|dWq)TUa&rA>c|gu1$&90VF7`K(KCJ9oS|hP>3rQZ$B9%*7-X%QjyYwn)w8&LpY%3C7lFa7rF-PupTMtvbO8SvR-gor0yT`Hgo#=c@@beT6{`iUp(d8R_RO*zWm-20soOb)f`-HDivwcY>+dqh2xnjlNRbqXT?l10GA#zq7D<elx+pvNUQNl674Ri;XoP^(x=n#9Dxrdd4Cwz9D_oey3x0%*Oh<->%-{8z||HfLGc<fHYn~OKG{|J3R?_yC}aBfUJ{2^->2u7#P%lhf5m(EjS{fz7ms{?(YPI^1Rp=A!Z<6X1CT@D1j3Ay@H`gp{5MP(Ynskaxo^kHE(AsXiHfA&RHPwEv)?5ibtkB*1XzozKyxehEHzgxxL2k9&C9&#7y-E;=<T=)#Qx(fc={+hc89t7_<iC1_b$!1}5phLk>$(&N?J@1#qhYOHPQqS0l`j|@fbyQ~A?MzC-Cl4R8jhy|d)axPV`b$|KqQ&&h<oh)|JLPr81sfHqohByvOr-A<mAzb_a1FVVDoWSNjOzB-bC&0f{J$mjHjwi@RH0v#eFh!PL7fiSJX}FaXCnA==UCMp+uIV|AYZS*-6-SO1on`sOyaJ<f$W^LLJbCJzo0t4_vty@-^^Vu`vliuf^%f~L9l-va?bY>b`p30W8btTyLd=k65V6Cnk-#IgnA>62QnN7u=z>GOn0pV>Ap+HXgy0=0^RIF-#rIaQ&gUFWt;G$aHU|KJJ^F3Ku_q5%Q4SRRoE|n!8*de5LJ)^dQNq<xjWMfx`M>r%eiWm_oOOAvA(7oLLQ-eZz$|xtS>uw$?r?LLFF*X22EF+7fBZtUA{?I;7;jeWB5M?bU&zfY89L($!m{@kCNRS2BsCSNAyug49`pX^0nFx#2F&+NNMjm)&c8#>)<EHq+E135cMQ4@8!sAu)T3ZeHN|FKk+*%K*5X05#*%9dlWy(Mk_$C6m>%2=Y)3~`mT=CF^)2SPS;lvk3t-7bwQ^s;=?2x9J2MGW29uIZnyCJmEQD?XV0j(qx-=<f)@+_NrB;)r_&|87Iq?J4#~1N_yXe3=^j%$MWS=EkE{wfCADA*mLy+}(+T@ANmihfE~*Q|h4NQSk>|RLKiB0JbO@|P`W9CYvi%92p6^x2G0|Z-<nylCrhBgu{s#%JA{XHAaN*Ijw^_Xw^+r>+jV0gaTC*%Hk*ns3`zHIF{cOa?M2%UiKzCT@csA;G!XSnF@!yE<(dCVvTL;hR7RUbiVyj61MrWQUnKQcM?)U{+5nQ(~1Ors`t8Pon>CV{@z8a!}A9BirF2S9J$&L}#=OpXobg^@*Xx`QQOyjyc6ShrKkJcz#TCL)_Pyd#co_+e9XtcRUrz5hT4t|4i-*Vv-E%X*{gm`NCjH+y1KW|t4QwOze4Rkd(i5HWN(ioKd`q&!Rc|u(5C-t69#^u-#SS^9yFQ)N6`lM$WCrQ6Y?ovK75idQ)wP?>q)O~Iix}(~)``MmcdFMm(MEG#<xWhrbW}jmKv46_h$eKd-Uy`1Adv(ia0Vjv|2R&KU0>=3EY|1*t>j&-O)<!J1*gdO`5wMHMPTE5E?CeN)B)u{~)pvCz>ktW-Z^n*vqHSli+_i@x@y76+_@Fq~m-o}zN*LP~V0@lWPWZ_+d7S@y6R_<_Tq8XGqn(MnH@rHhAeE0NV*ckO&d<8nyiNQRy7!#m)r~F&*8;6KNBW%LJ2<e<=ed7;sa|fKXLM;_?&jD>VN9QQkBA@isu!c}7&-YYn`}PI`9V(R8QuL~C)3><=~E<sEVp<%NV-4Ih^9$L{fQbe-FMS&;Jf4FY<LxL+i@<!AL6&?wy3l}Xn749?>O=M;(Q_PKXlNWz8ib-&e8_@4)U!#LWev9CkgInwtXCn_<Qd#8<|4x(LP9KevnM0^`9)sI}YtA@DY>iu&x1lw4{3~?**=rF6$010pvwJj5_FmK=;_$i4OM2zXcy?*U^2inNy3&_y~H-;HUV$@OxCy9XyV4Bt8oHY!&>*M%`jYUL$8R)?<WDALqG;oToC;>=pQn#rssOglMjQT|ri*<2gOZKhgC}bR@ZmF5I5%oaW!3vr)5T4jJ)$yuZe|X^FfKk<VA)jxN&n;{896Yc9u~tRlgGB|5W_y_ln$<h?WD;m%@)oXFuNKZg^#i;_#*xJLY}{KD#vI@=ZL@G4hkdC15)Z4J~V1Uz|V!g%7O<$jU7`Rn?~qkX~VUQ8#g8>XiO&`-1&2<ZnBXTYP()thatrl5z013Q%LD@%1r!P$5EM3sBpB1BvVdDZOmmbwb_sNC;zo(1Vmp(Va!-r1h9EQdZ0J(TxNwv=0l^E9Bh&|0Z(gp2#B9|C`;+b-Yhmwu72_QLu^xJdk~&LYNprP~os1ROhWmA>=+g&vC{oi;!{bWwIzx$Q|VUNSn3m{dW}A3cJpz;XCMl3oV{Th=`h-+kGLdU@Jcs#_?@GsrB&1rog;wM<fH;rvMYssBx*3*0T=pUSmS@)Eu@pYVw8>fo<SsOg6;@R8*+%oE5?>}<K80?Er#5fg9-|9FaMTl85tlU;N28{K{UeT`4Ihu3`B3)<)IBK<6%2i~L41M<Mz$enhXmy@h8e_5}?U;#N#=Oi7;{}Jn4{r&$!_l(kiANS$M+xI(WJZo8dz2W%U=N>K*I!X}7LN6tFF<b}FM5O&I3-oSg2>Mu~pIq8Xerk`lzew|3m3*Ovo?=T-&6S9I!=~oS(C4ui6w&A?>0i?meJNpq3}r8?CC<`pC!Hy9(}bZUjjP*`XYSDZSUPFHb7qG2J1kH7z87JJn-7XcW*xK?*?EIC%yQC+gET<;F0|JT_f7JOWz|80ZW{ek!V71m$?p%$R<*iRnX5^(lKVE-Lj{KuI4R~_#F{i`Y)X$)p(OhhJ*Bjr{LIW%vKC>J%)}Itw(5!{EWPgnI3!xT>;my@AcNSLrlP@ssqp47e5$1zvJXjO>^kdArJi;^(hw7=He89Q^$^h!^paN5p=525jWs@!l<3j3H_`Vy(Vk(Yc$4eqWnJDit4Fz)R1{Xeqim`3Oc);q!CfY?cvo9>EI^j_l(;}!KBwSAKabp#``vs&H7f9x@R6*rzS6ReP4q=3nt2_U5c!MYp=BT#Z)B0GwcA5cDL3P}KAd5-Lc~UNXjv}X5uH!V%9{==%935mOz`!*U=bI!&+Va~les1`DaA}O^tK)E<#`Y4T!3FIQdwOs?o*7JPF}JevhI(vA9>v8XM~K6Oy`kA>ry!Mw3Lw~t^!eBCY7Zx_p*F_H`MnsXXklhggeqJ56xC)&XL7%;GSfB&#Aqd(5C)=uNO<*Uj{bZvyJ%CP0d-FGY5X!-Bp3gwPG6Q-oOqrMD{UGi}M}TS^frB1T6ZG@dK69?5)II{Ui5h#V}991nbD2(3JyvawU-?|L_%!!DB(zKpsp;S_a1KS<sl?z2_@lB064dK81~ZZ+vgSNmy!Laj+L&dZsCU_aj~=EIV~4Ws=AhqQBBkbXrQ@{lXn@kR^e6M*a9bFOl$$3a_2yUtHxU&tBbp3BOsvDUqg-@KJYlkv;y@9`f*s<U?ZZYy1t-EzI?ie6;+hS@l&m*qVF&t<@~X-0VSgsfzgu$qfq`2k<&1=iFprqx}u^h1q$SiFpdSe|AKBV6Sm=FFTp&YaKLM_CDtfzZLqxBjR#QW;;5YJK0v3bEekX_a(d}%oTs#r(nuiA|@>4<j!=NlgiR!xrm<SN6v)9*&5CYeY4Z|L|Uh98FTd0<t)hZkuy+D{j=s>M7yce;cYMaAQnou8AlwEeHLfDD7^Wp!vuHR78W_-T=F?G&J=zn7WR10IzZADNs}$%P4gtm@5M45Fl!}rs>_$!av1hrN1x#o?frFF-nF9Ogy@x6yE1AL{y6C4Co^c9wc~P7tqhv>boo}_ELA6+W<AyMV~LI(&04y`R-WetegE{&WfY6<cSAHVUM3YW6_wSy)T{TJVxGZLX0R=hncw93NfmSeQr$DOYJ!T)R&ut4zgp%}Me9mY(Ytmm<Lui;cxtNIDs{agqmp!$Qd#h+?jjXct;T(kn>E($^y;(aU1eP4?>f64A_?5BOsh;{YeZHZ#yVNL`bg+!?K*ob&~=YJO1d|2zO_ZqT67BF%Kh>#&d@?HaFe5t{CQmMnaw!dhGcp7W8BlTy_koj-+Ln3wVJ%AyQt7ta)zEw;kJ&K8g3&)!&-9|T#`k8e_o9b(;aO1yzF%x^Lc%ae5rp6@3bB@qV;x}YUYeiU)DWFd9e8FJ*A>rnR|FBW9sH6@e)B_CVuvKZ+ZGI>)7+HpC@-t9<sFAtBlG|(Iv-+7rcJi$@h@0<ec~{1@_P)TT}8TrBfz&K={t*P4ok$OR0B>dvO`pQqRGgflS3^H>tRcb-y{hnnm^u=RF(hS?=QqIGQ}mIHo#wfJP$1h3A^O#}4c?ZJ)g6Bnmq46gAPsOy3jH{VVPpnVYDXQM6zfVqXR#T;*%r*`sco57tM8ym$sZdxzLlIVV#ce=Gl@caE@kUQgby>Pb6g{H}~%RKMRM@pfc0aRtNpq~=OW55Ce%Aa{6HrI<e<`^<9x;PDc^ikW-((5g`OI7e*T#XMjs?_-H`UkFE25u>~Bn^W<9bNapSCz;2%3z-4TusSwv5iPmXJLG-K3NJjzRa@VCUn#C80lc*?g-i5WPj^I%bs=@9Nw+!i-sE@rJTfPc_1_&nkOxG6aW^~WANrgi=3%0n64RqrWupI%YV!<#$)1z>mScQFuIN=p{QgvhN`{AK?m$IoE^<vBhB}?!!O;+z>`WWt+%avG-=%Jl%yCbm^~X1rol+O`bF~>~q?cV+Z^Nf0{At0YbO|P{BmI3Zq8D7<$$iv0V^G<OTQ7wD;l-VUupd>`sq|BY+k!U{|M}g7EmIA~ab|l1`dDS|i@!bSh(dh)ImyUZHlD)gOvb+<aV*y5Iy>k9q~noZo58PahXcroYv%5h9iZ+YU1cSz=x;b*V2hu+u7HY)*bYM%K<L({5%c5$>kW29XDubPCV9D$YZI~O8{K1GN5)dvjBFFtNY9q@a}e>&%1hV<=#HYk)6aI4U_PShUALyFB7m)Fh)NpHMmtUkC+CfB-rjzqQvvt`DqoxEnpq^dK>QKj^meV!GFqR-oy~kw{2jg!(SN@zIyl~r=|1Xle}2rF8ZSBPQSxe;jU^&13eW5s@N7jmyLwCRav*VKkl<s+9=B@;_?o)1zd9ldS^LC?eT(~*z3cr<XEUCKV%C&=flVdm<e_8q79RdV>6`EsQ4he<MisE~5j^e3L%zR3vwmF>Kg0YjO?OQ0F*#>qm$(IC8#5isu0W4EL&7d%8gYz=e46Yfq1VaE8%@vVd7?T`=B`iL@51I_eyVq~&2%78XC&IOMVD5>wTRcbq1%P%?5yu8Q}wY-RftC$*{!8g(`AG7g$P_pbWL?X85wck{YK8My5(gA<jMnd+KOcYd?mqL=&*g(U)@xu*WG^?>C0z*S5%>At69q5g@f>sr8=CY)=hWDVtI@XSlN4Gyt<QlgQ_~?=B|^N>h6~VGwzt3mebrRhxDD;4rDk@BKAXUvb^@Lla-{;mj~T~@^yo_3)m;`G{wC&YTvmx{;ylra29^9I~Z3&L^9FY9X{QMdP%n17w#sfTWdzf<-j%t*LxgST~~9uf925)x^t!CaHi;h-jUfc0&Y@P3fvFU)o(eSWa9H!3x4PAQMaj#9;NMRQaA;l?Lpq_AB9VKx^n8gQNVs5mMef?RsOEdlA?(_-KC#-Hql{1;j@Tk0(aR&4C-X1GNJNt`d*Kedz5%A_bAVL{p_r=V+rsH&q8MC-F5QTPvOqAa7AZ=FU~LbmAoeh7G9Rd6ir-&odUf|?}T@6$0S`HKHpQ)EeNwJ_}|(6sH#A<hjk#{k8W-XCaF#Z&FZhEdSA8zKJg=Ic8h5&JH%g<9gwMp&)N&<#Jc1R5w~KBt}UuNT*{vQT({La%60fmY28-yok_au3Lj-oRRYhGks0Lp%&#NEwf~d!2UNHnlDRbA2WOcTyQ(5U=yaqnqI#99nWBx%Zi>6er1fXfjhlUGY@5}NDSkPlbEx<rce9!RZk(MFX4W`7prbfGg6~PX5nbVFZ;I!$Ew19WquSwtUrWLM1iYBsDgnpF;us3_<(O}i{i5r2<_G&b>fs*`6+SVKQTA85+l~I7Hrts`myW1(I?;DcEzX<OlesfFf0uQ;N++!w9Odkl`)*_k$MKw-=^m%-INYUJJCrmnyEw*j;IdS@c#03nE`psnCV&5atew}P@;(;-`2DH-U8n9hCoX;siROO>4P^bv_bYo~3!lE|F2p!itf2F%CH44@gfA*zFEVeW06S@3Y~6I<rB*ewdmw`{9poTSVm<jLX(RoeC}kI?I)n2wU-(UOyC5@t=$~Kj^w}JLRZ17R>qJg#icSuxGjQx7Im5k=Gmcqs_B7vV?i!O@D-b>@wU(H>n`1lPb%J7>C)0V4aI>d%-dVB#5%DFmi6^F!?&wzqf8XTtB-%rU7bQIJP52yAlNEHFoewt|8ClM?D@9ko@_+H2R0A6oJY-YHdy=!Ucy^gr)#n&L=`mf*io*<MRQ%=WjY$W=934OLAH%+?2J+pg7#Duj99>@X33u7oFlL=scJ1OWa9W;)-Q8t)2(ls(-=s5@M71k-k0e;+#G_TGJpC?}9ga9@JL^jlc6kO@BoF7jq=A|X&GQ_mlL6+K9k{AIo{FTNgFg0j?yRpPHK&oQ{R&)_lEk7&PO@!$FBk8+TFO{PCO((rBjb6H8CzDPGd~is2juiUyf3|rMwIyOM|gkr^SjFRfyh0<?-l#P;?LB6uJ>?%<P)i4mY?#O_St6@SJKHm#hE)06~H4k2e4NnoP{s=Fx4sq#cb-;hpYycT^A~GrJkH&2cI|7Lfj=bs@QK0!X<Q9VR}F{3T92l9rjj%i@AI)%)I7o-_E*%DmvXK3%%}r7MYxPn8C9TKY3Sbzkb0!A?J>Lz3h8+;&*!WftoER=eMb9I@uKhUFi!gx*J1HLqNCY3;5hyw7L>+`-2XodMD>N9+90`;+(GVsS156yqgs8rEe;((BldvX(t`oPe=OMj|X<a{X~<0Y99^Jsgz-np1k$=*|g5`&S&Ay{Kg4>eQo}p$Z-+y=I%7eN8paO$P^a2tipHcdW3htBksI}oWNoy<5%O#^kQGyb;~_q)U{81e{R;Vnc}0gzvAG7V0q+t7+29iCP3cn@J{KZdIvMc7j!-)8=34QeT~edm$+-|_xus4NI*wEzJHT#)|_`)WQSP>@h^ElKEC(!+g<)2`jY;(YdZ2~tTWq81jo)q>5AzN^UdmB#2flw`L2@ngnr_@L#A?U2y%MY&+(6`u1n&(iH*<qgnTLZt<OPq^QFIq^jE2$IIN>f-9dg{N!F@|t9f2!jDX<|U9jnn5yJ@L{9*1Y%l=JKWwuVkNACZtJ*L(cervV~<h)q5wwM@@okXb1jy_i)9hYLJxM%t-7a#{LbTT~4Il1T(gRZKmR=hzLardMlcV1o&WZrjX;tcWaIJTD9^w1%1HQg^TVV(AwJ{wl{0tS-Ds@N&}7naNRI)27fu~->f%!gObnyRa~n{>xKq56TRQ{Lp>GS473AZ&xQzxUx9h16bSe+2G1WvkTU{A)d*?hj%bvugQwoO>=iAZzyGPVXS{&3$Oo2|it$_)Nf^3z9CN;lq7ScdWDj*5Q?OozL%7CSsb8*OdM$wgtGmw4-=A?A*kUm*%ezI!q%cB>g_o9Z>V7XmHE77d3lZhw*%ZN~BAMKKeO%(8nDrmzxdFofQ7U+g|!ZIk!vs;^;d(!#17gMc*Yj=lJ6TmI?Sf%e*S*^+^2z)iCPcoVz4CkK?^8TezNJhu=Mt?{O~j&N(254EbYI_%Os7V>=FUkTJ)_FUukQHyX0e9>;%G$M25l7CI8NtGaxPzmJA-hjG*qAa{msRW)@-OhZFnK>R&1=iDXxs)5c`$nWHs>J9uP8*`^M6Pcy%BJsPYp6L#84)L6Pm*~<|xMFhNk*BuSt()v*w&1Qtwk0}?G}y+@;PvL1s~g2WaO;LDVv)aaVLh7d9`y|8Ljb<nb&S+HZ2yS&vwsXada8SVlC!nNc~NWA*@Q0x`funAJb6}!^&WA@T*>VajQnU->*z4AU)QfA_6x3G-Qym)e?IG^_noi>k3&o^)m3^aCQ_Dpf|aUw;Ju~zVLzQqA?Lj>RD5w{?3~1AeEz5QuDV*^^XISk(@*^8_Wuq086@zT4VX4jHRv2WTYKZ#9@$jgJ!n`x3qPc+%5RJ}&2yjdqwlml6<>NC1~b=4asbEG{58kJ)S5}mtSHYsL}#3-ip^P=+@sc<gp9{xmc8goFhNIzwifRP9R@qm*+AfOt2Nr#!-;nGNu1xM^7~5egF8vz$3#x9Az75^$Sdw?l62hC;DQce3f3>9bv|4)m>j3?Cfg_A(^|)1If-zSz$Tvj6`!N~m*=>f>etrbq^5}}`1jYJ;7NvG&Ff8zXS1(08c6aAC!f%O=y-`chVP)Nb!t+b@id-`_jId|s-=~0MyDaNlh*$x9i`5g(petwv1n+xoWwYrQKgUi!p_JS-3tYu6H|!YuIMy%Q`N4l^X$8$-fyyfRhKIERl?7bbh4@_d87OkGbeh0Z&~@0mRIQL#&uM$<6zidm#V{YsWJ{V+!IsfVjj|cz(b_`$*$KLg#&wFI75N&25`|NywA|SKCw>aI_;wexC1}r_xRMUC4J@E{-ZDHGPN$jV>}oK_IMrR;4+vrG1+CCepfP8Px&w<|AOD^Rn&5DN6)=iET7>+oEA>-h3v<|HvvE5)y>Jf68z01{ucIz&cSYfZO`kx^I3F4YVP~yX#;<z%f4QYi_86^^L1|_Y9K@SQJ+7}KS|{sruDBJ-@zw)p*5f*AqGD(P$M1NT4_6L1H0u}*tldn(=(1Eo~N^XG_~Ag!GlcFr)$M&Xg#~d)c)pgg@M&+oNf!}volGW%gM#i@lj2vY}cGQ^BnkP-i@U?8}03+^B-+GV2t~umtVW})?(mTdY9S9`}_o^g9IkOq#l^cof5DlThBh&3YHzMvrBhWd3OzTO%}P0^J43t*oSs+#{INnv8O)|`845z#EV(7?j{4j0pO=5>~PniN%6E<46i@^q8Vgj0b-(}{mFDE%{KThJ_{OVn))N?i**NKkMVRT_S>cQ-Q(^gG0pX9&sXeurti6$AA3TrKRTMqPJcfh_?$l3tE4^UPbB(NpU1W}`&i2RjPFH!W*&F2G2>hpxenb^pM8>?TX-Tp12hm^Iy-dg>-`aN`X1f2FD7GFD_4mtzndBzW%7CtX*>-!F4@Q_7=)*vzH1!ciap@#pTEJ^g#Yrnf62Ska%KRF?6fX%UgDAOnVcVnPZ#I54<qDewKIIlGp)G8Nba5M@~I|$XzSI^ua*!$dY={J>7F9rqHrX*Lv}E2^E=bNd0lVbFpuiSyh+s{JZb#X;4Z6Tnnr7-@>;la2|9pGg7AyIzBuMl%9)Bb-CDETxEo7&249x(txMqQ6JG9f=usb&$@$B@Pjn>q*@m|R&O;=<pQj@czOx@qbezxl3>7@MUQzhO<a4R}!&D%Xr{k#3%yZzJmb<0<%2PUSW&+s*xSdimk<TLVjO8LvAW7AY1TkM#zD#^iJxBDIhc{^-Bz?ahD&Cs*X|}VxwqP$rSD#dO>I@82o*aDQ4(oB?7ur-xoF}`l-%9Q${zArQcfvN~AxKZ$OuEjx1>|H67NUFW^_G_FkKrutoIB!%{yLVK@gxG|w{_Pk+P#rZA-i^qoG7B-99<&soy(JUm+#y))opUDKXc}f=5sRx^Iq&{;ywl7b$2o%pBA#Z=7ed3cvq-+>|W$Dr0oJxr~X{a>|>zzfq2JaR=14&^QUa99NE-e;=D7&F1QmdYTHX6=x+d9s^juxmnC;H6?(A9pVRv6OkLE!VS<ObO2rnw)YV#vu155gg^!R;NzNeij5X?d(o;8ptB#}@`tP^<T{|(#(v!33huEj+D}p$5uI_S|KfI4^)d#-FztRcPXZccpjA=40mwQ{+^z!vb$hckpc|M`jiO?M-{i6p-ttaj;DxbJk%*p7|g<#=?qDF%|G0NC}0#niv3Wqyh^_TGZuSBoyg2#&Kxr8g4ek<xkguc%@flhmn*BQOwHnXh>;R*K>dA#40d{O?Mbetj=?@KQ%13}mI`w3&3%+TN&VA=tu4_#(t+v=Utzt8tpFC(rgi*<oa-ftpjbzDNeuwP$&OpDx6Y)kj}9_xAcIz9KYfd4?irMy>u=E*z!|K&YuYC3HHXD5Mv&+g;?JW{61_lP<v@tMe1dYHSP3l}H0i`1Ru<{u(9$9adhER6at;fVB`@YIK5FINuBm^^&!f5#INJ1*@nNZyUkm^YHW=&s5+OP|PtQ#_T@&EZYo(|Hq^rSiIX0(L5Q5Og<(d?y{Seb3L#xr|NZoJn=yN7sMiU*;X{NtwicsBh?W_h*PiomXt<XcL(4rXD+|6ZAXM2M^5u?k0npVtN?xq`JJ~yOa0Ue2(ey`q@U(7iNEUJ}F<4+;;ZE^R$Z3@=t55XP&;n3o@|K_RBVwbDY~sFX4$gdYoA6=q}=O;$F+w>^Y@>^~Sm(=iCm^Es|hr6$w92I({l%8Mqu558GPLnxH}Y$GY;fWscF4$3eWRkC<$Y^Ez$BN(WpQc~}gF^tpYoIoBPrU7Pby<B8Dp{A?WE`>%Pz<_)};>oHzrEjGQQ^df82nNQO5FC)ZrjVAtG#orvnbnU5pk9dcZ_YU2^O79|`D4t3Dqd(wp#hUswa;(?Aiv<rBqBeDf-gxhwn0LfIaNye?NPD`2+~KCuajS70co4^R&2AhA9!BxsdvVVZ?i<B@5+v>~<L}E!YbrlY`pGX@--sTQ9o@xb?XIG2Jw~NHqvs4LnUl6RK95~!v0N4VMQrSGyg3^eVLqeBsBvz<H@nVgm|92Aq0P;kRsGM<&xg*d{M~i>ujSav4?oV2#nnVDwt~6t8-I&dEH{uVsp&(aUQ_Brkf*}Nglx{#TPHP~V!}qs7nG;}^eoL6?<8@u?mxBnlrHy|`*}|GGycC}KXwvhIeafh{f!ur9%mjuim_;Z)o;abB=1zbnt0@+xNr(~JS7|X{~22j^a7Zs`iCSjR#%I!zWn>~RXMRY9be^`ZhVf-<uA{1S4Vfy<IW<c8^gc)7cp1F<W8AbRyDzo=_mNA`+qja&-^iQ?6184w0>B}ci36~CeEkM_+6h-DyJllUzgvTHl}HhPrZo!4U#AIj=^N0PsqY_!?Wlghe>7ogPIVl;)>}hNlG?6DLQ<Vmyo@$ySVr_av+LYO!fNUJyKR=*9%{qn$s9K&2*khCf-jv!&T`FaSq3OGaq+^{{JnW(hV~;QTG1!C0+iz@n`ds8nTQJE8o5reu=Iv{7T(w%9sAG`?~wGKHID2)rhBX8UBlNJQ3;J@yOUmlK8--ZNUC-w*OZLNlWa@(qfi>nsyS0>4=Hllh$4Aszv9pQu}-CxBA*=@rlh~CwB5v;{Or8ZH@1uU*Nq>*Bw>Xh-n6xg5_d*)OGWff9=Z{@3ZlVpGS{Vru;jXscG5zw8wv9AK!>I!{7Yam#1vTO}uU<)>hd7ew^ouy3mPp4(!uUuOVV>nr-|o|1-xakl*B-{z$u)VKz2Taczdo+12&&1K+)f1K;=JQgnQ)6=yv0+*-#y&~ZOS4}RvI_r+f2Bul2>TpdBgex#pP<X0m1H@DU-mA|?9j(-k5RkjbLuS~@#QgK+lw`MD$0ns;%W3%cx-On8GR8LGWR<b1Pr+JwF^nW1U2E53_n>Y_o;jZS(|2$sYTe&iBr_0lPUsW6rvYI)ufb70<VgroNxP!lp3w#gG;?Dmve$-O20nz*WFXBg?adMYQJWu+ev@>_2a+HDjd!l2ZcX=z<H<?Qd*?fUVF~E!+E^1iQ{vg`NCf*0>=5As20si$!Mm_G`L%JY(%htoSsLOZItLr?EDr%}E>w-<5uxcc=#$>BwS|Zs$yPUZY=WoiuYT8$vflqan$x{W-*aHt!@ys^IZoGM%ADM{(eiBQ{(o^UfE$IHTZ@%!$-^+yZU7v%m^zes$jPmd#bC$2<azc~oxQiEBlYF`SkHm_8<;99J@Z2G8#(7Vmv4)zKl)$vpIQ`DgY55EIXt`<NvG5~(nR}(v9_001KEMj`wm2^RXuo-R>fgzS7=^j9Bbg)pAa=BM%z!6_uMTtjli1N`ymoV)s~B;rzm4o;lgL>Omtcpx71A+#m<YD;c9>)(^A2-zMEGuyGb-WIR=q07PJ{oT&Au?iu)2qAKjZJ|)8RIe>Eb<NmWcRF=Is6lF`-IMpN^Q`M4T)OBf};fF-5MdZJjW&HdhXdJ#fFUzvBr`D!!lCVadCB!V&u7I%4W9?eU>Jco^&Xi=2xDW~qD2?Y}W87&4b@bH~px=`Yn^Pdk%`39mds&Awz~9D>IianFjh9r@ie9EE@OpNhSS*pZeiw~r<TGo5Q?)FKtX`Rsf$zIpa!PXgg12+!@j-Ya|#jx+SQW_tMdIW)<B*|s9NaaAx0(f>lvS<_=_vX=(mYd3pNvL&X4t4VkX-H`nrZV`2tgO7mlbMEHk2kx8;YAi9WFgp|DEeagOdK~V-+C?nq89sK7Q`N>I{$p@lYo=mYam}H980GltcB7DEOfQb;$0ur15WCtu$=DV9ArZUka;yyTsag|%oA6%N;yr<Qhnx2f-Iv7iC%L!S7sT<ari@?3IroTPVUn4ed%-+0aC-~US8(-?d)4M#pm!eolG@dvJ2LFrVBBAh%*uE;HY=lQr8U}kcHil>`kSlWtc5Rw(0Uz*mNVM4YE9dD>2L7wfjy{Jo*ifKI@nB?LuX)*H#V(dy|~7;H5!NGX4TKh2?$<B#=wrhV-M)3vl!Ko-``)34XaCQwnhYF^%>V8IIW@MRK~p5(CN|dt$tJ)IpfyrnAfno58l@rg_YsR2!;cvH=_NI=-I`{Xtk3)1h3=GDSjXArx*XNc75#|c6Vfl3k^mDw_asbyLzsHIzrl*5mraFF($#OxmOQ*JPKKz;X~*hiHX4INkjH9{C9DWP1*04^A-)xF^7Lr%6!?ohVM9sN5?e5Yh`P3tHH>r*<;7)EwsK_0$&n*iYG$51-!p?nC{SbdL{V<X21>5msrI>4S$!m`QuqmiBA;vY=zG%&Xm$I5g&Ur%cqT=HJG=6NuqB5pnCQuvsKiLD)r3fUdAW!ZSfr?E8Nw)=T;1|*%7O6$T@9tUK-}t4bbCvjr#0?+luI3Gjq)_;j){Jp>r?RWVRc}Ik<Ptw20cFbWJhGq{(K<={3T*5%*HxIVa)&6|r-=BgwN{H`z1PoR3R0?eA5R5A26d{!XwI@u}V8_(ag7=V)#C7<sMU)Lo^1r@y1dC;Oe$XOH@)whZ$y-?T6lQp}Yw%+*^h_4{ESwwmK8UUxV|U!k;4n9Ovmi@sZ=Q!J+1eYKU`s0uiy<tKDS)dS#@Sx+%dksNOf=DdE${YX-Hl+?OI?mEYy9Me((KE3Irb;P7neg?fni*#O><D5w!MmYr+eU79ajU0Bag#(U|z0I|7+{?IXsoqO#((leB7wP<ny95W=-+|jlFO4Jm{jd*%>lwmbFhOsbr=)K-_FBE~N$L^rAbqyPefre?-LA@=<-K=6a})E{u4d<dSRd&%^*l~7K|Qsu;F0=!5IYFx1gE^7D_U<YORXnruG2lfWlt;QQ<(7O65kO0c&jT3yGxGUULu@fz7@?2mhr%@7qvH{7YoBA-jjL!(HYsnLmhsLY0HeWc+VOAs^aP5)fMYs!uKrtzd%1Eo{%$rSewfz_~Jg9dOJQ(a{9dJvr<HFnDFLpIZmU^m192fG2bel%JDz$yMnVSzRq_kW=CoF$h_u-Wz@ZGbA}us+ZFOg>v?C8?jLf07&X@{kM0ycx;(?N^)WB@vpiRRx3A5Wt6YQ*%~PgB&$hJ5#Nf#-BbiBr3Bb;UW6{YxnuOP{o9i*>z$16NwnSaXY=XH)eNoHGJ;KDAG8X!i?ijvK!uj4_<km=9#e6)bvG57^m`oym;<=^bT%h9;(I@A0h}ke((g!f@T$}z(bo6sE+@SB5(bi@H@x<Jsm}#RXBWJ#wOvz4qFmCnt&fIR^T)<@35qg9Qm=GKW3-~$w9r|E!@2=f6o?QXGSWWdUW2*5Avsa<p0@u)Y2X;g};W*OgUIbRA{~_~P#jALZMLj)LIXw|PnYWsqHm>@n2AC?(b^Vy1(ffm(2A^lk#WPW3SmpG#6VKb}iQ>?+wAmfo0R4qx{NSnLdHr_dY1$o^d$XpehbO&ad7?6Crd!r+UV<@l9f#a2H=cm4e8&R6;lFfF=$n(17p(XqKQDZjI(|NQHtt8h5%YwET!Ma^nP(C6e!9cT5qhr3dn(7gI)`s)vs)Ez_7Z;ZpijKcL&f<|;oGDBT^cWyJ%8j(1@7A<`(~;BIpy5mh@9J#=%2#BmC;)<56r7p{)YELmPKOz1lfb=AImcU?s+@zs}oB6O3Q>}km&`V!lCLBamKqj8U#O+^I_o+bTKz;ke-@uTJN*E^FB-Py`IK#f?ct-!NmAL%=bY5x)slCnuIs#?$g3j%S%-}4YB$j;x<Q2`c{0pC3?X9Y!z(DZ~Cy8<plF`X5#yPDfge!L0g4{zTASG%f|f$&@0F`F>`qm1s_T6y0bvfM)VMxPA=I#TRY?{k$to#UUr1ON&J@h>{are)S919x6e#*Zxw_tOfddXQ|H}+lp*5WYQp(4b0^!GyGrxhl#U;q)l_%n4D&n-!U0;Fbjt9QTH8(XV8v`*ZH6d%lon*2o7>un-^b@Z{Tp^8@!&pe4)hpJ`u>P#M1Guwo`ojI)-fv@y-{Mj&p+yO1Yez0pW%yKmwliF`^YPb`sa4lKXoRS88py)^FLSvvT`y$&3Q6C&mf9>)q2mS#J7sbxtVy!IoZeGJY&quy`jmyE@11Z`jXdSa6>Ex)8z4vgxB+wdf<M%Z~2}D!#-Lj`LFQ|LLq-i9u@`tkp9bg+&qT@w904lct$A6ZQw8IDK2b|3D?8(TycIzydS;(PP8{+PYB+A&&P7Vo1Rbd$mZm}_vkMvX#Qi~@Iu0U?uCk270*O(z^_-nbly4FJob6f9SdGmWWV2B^stU?Le!cU307y!4d*l2r{M8ENDgjIGp0?}QCJR;T{7Ta%5%`7i+dyeXdHIO+{462%n)_M(7%q{tG3XK_!&E>_R*6T{Z@;s1N$w|e^vCwKZ@B;alhFLV%E@)NrqOM^%mh+?+<MH2ln(1vVZO(FOhA=1!n1?mIAQ&Y=#NvcSP8G_n`GARlRC&Iq}=0w39IdSoJWy%o?z}2+ma#xhR_eGrb$4M`E(CC(Moete?$p41a6^{j0I3VAmcR_<3k+^U-{54i#_$^cHMIPu(W^=IvS^9?>Lv{m!?)mKy(t{>OTV>U)oxCeb7JY4>@qW>A5CiaOvVmr?c@-a;m~O3emraN>!LO#b93x7Q8fPgl*q()!$(GPaIfAdB>gFZb2Ie^&4ok(W7^_sX%(1NvSgE;A?nnrJc<K87dS2hY7OpqC%_=ZPviz?05ceI1p*ytjci3zY6)1zG{Eshl8HJ4XDSWD;_TfGZW7^ab?j1RbwQmpcT=AH^JG(huNk;QqT3-()Xi%zu~uL@_I@vkrnqKgW+21&K^?tb>q=G5?digZar0e&&%W`m@aot>3^eQA;EAGWPky4$8_~?pJuS^6w~!pkLkdFUbd4e+VybAz1mDy^)RpU1_1)c`s|7zjJTai0~_l_ZIh07CtY)fIm-qW1fAMb398KJhUz4hOm_jHsX^z;s4z1y`6KG_>rBb0sQ*F_ody%JUeBh2|Exni_hQLRfs2Yyx$bLM$42w8Z=s^&-~chUiO(fJJ#jM*8Y*F->SW_j@w|lent(uhkDtf$n9y9eCjAY`+l}|%GOO__?gTM*q5QfJI@cpcuIO<E{?GMtix8qhJDHCZCk&tNpJYmu4CR#u=mhMe{>gHD9&(J5i1Zi2e{*UYc(w#&!e$38XI<FkYf`OT%LqIY@DZsRs-|gMSgVh?#{*>4NPm~*vP>q*~j*GcxmVOokTtq=SP!VS{ax-gqq*H?;;LBG+Syn0+PdOCYyL(<WwY|!-t{dx|oZm$$T**8F94}!?iAQcA?`k?Qx&#F~<;S-%t8XVB%YQ=|ew4$I|>ZVg|G8tT0P~^$x@=*tde2EU-^|d&0GkX2Uk8nB$uli%9N>;URgPsH@fRP0mC)fY#h1@rf<^od=i&^5ZkPp0cGL>Onz3dMbK4kWISceIWiL?7%^k$%BOdW8bWkOhRoW>zyS{X9r&d|AgMs`+%M5-3;O-gKcL-Hr|l=Htd(pyq;5&D|~RkkKgbM0Y3<K`x)$I_-(WE2;j4}kGsUz3wuWTowBpWQ?t2CS($M7*4*k(->K$EX686=)AO^xnq!^mZw)-Wb#{WcNLvK8VmbE7gLz+>p4Xx-FZKt@nMvvSMt#)O=`+!}R*`G$j_3z3YkyQf<&n(C&CGyK<rfU*YtbinxJJF+Mb5M4c{}<%&x5wEm{pzr&V7GZ&dW;AtJY^@>*pHOpO$LoX56E>n#>ZDurF|Y{JD=@p4xnkbN5B90M`iEXZi2nqNlB>k!;rnXIU$W=enFj7S}z}bG1Fb+e`OV1}`k{d&m`*&-beQd<Fj&eSDjEj^HQXw=VDdvfh#3`;6Rawa>2FGrr4v9&ybupC$e7w4dcb`rg8?UrC=Aa*OmPJq`oC;~cD+H$s10DSrg_T;4UmoROH(iJ%h`PF`8JQhJoja*248pi4DNMEEiIUY?fSQTg&^Kg_Is!~L8{N2t>ow^s3s_eA17<G+88%!_vmE#$#5Y{sx3tCEg2UVvNy=$<6|@YzDltN#zqRRC|d$?iNLzOmvtY-0Z8f@9mHKS;k$ANIPk(X}`k%Wn7zd2cpyVh<t10{HY?yL8`yN9AkxxoIr2F;vh6*D5S!&Vta_1^-I;ja%TDNDlA!=qv_!=m+dGj*+8Z82luTwdR>9h(%1y3+DKceZjr~g0--VFZcf6|2!s;l})0aSn+n^Pozg$moMWjskxu`{$@YAYQDzt5&8strd<0h^vlJRb?wtl$+PS%f=<0<5<P8D=YpQ*njdtb`qy{T`3FZSzlGijx}JnaUhg<fZkj&7AG6WK9&^6`&bbJ*ruS?{WJA$@;4>EUMd<!70n4m|%=IPPc!JuT!7Z+7ucmE?pwYF`x=dQ8N#B+_*UtTH&Qw*@%=zX~%cCG2NWkXCJ=^qr3X(~$BV#|`O^?LqNIpsbcD=NcJ!v;H_I36|A9nWl*obZA`se9$#^2Y;gBVkc6OW(G`ld-1ZauO=Jl4U2;Fa#(k5Kmo+$PxTK5oaN`v{@GkZw%pp6LGXPv3b#&Z;N$tL-b#`_5gT;6a#4um+!N$$G6W=_<YDXY;>E-@)9xO#G~6JdTa2+HrhF|7qvoy&ZX03h18b8TNf!#GI3T>wfwjYQv5{&~M~Z8h}0?`;x8;k;8M%@D;iPSDxn!Thfy=LtNBq?Su{Cj!ZF+4D}A%z(ifwY*>OX;0FFeGUJdNgW?<xjYgSvoZIU#i1XxH5!)LHU8Z6oX`iQ})hYXA5I=V!`hAOd4DMCN>~?w%+*h^Ef|sW7Ma0TRW{L;uahz8-=977LvZdMB-_k>3f6KGEnxcoZ=IiOuy>Xup!ov}L-rrj0d<&f4e2BVqJM4^VQK!x{rtkUC&Zi%d5A<Bl$+s<wnwE|5)wJ0kg?O5c8IkYc4fBG%ne8xthxpvBM!HMlPZqUZzpmXVzqW{Uk7znEZ=G-ee!cQ|PC_~Q^t&76qd2Uajbr}}{6yotd|||QR&%#|cHrwD3mFo}gEF$^8@`^qb%&GE)|r&nUXA#`_80bY&8Z!VWis)p)_m(Z^KEN`XXnxn(@p10KM^ipf@&ov*N<&f(g}0xbRWORB)z6M2xWXy<WG~{mFW$nKQDc3;R606(*Hh`?mfqhP?3kI{BY;wJIli-YhD;`BrCxy;#jE}-#`4E-0x<zmA&`s&Pc?TN%ws&pL?8l%=Tti#BCnMe*R8ZMgE>QF_Sf`0nwGf3+0O$7p!eiBUvi(h+{5A=PYd8!CelB%0FX#lk-}XU-V8tO8WKac#K#K_k>b0Y_}Na7N|Uyc+EK9Eu|A}+MoCd^*t;^{SVK7eOLa$^k=KQJ!<o5Wgg?EWX>JV-4wGEcc|%~?uJ|&+2R<7mIHQDF?=oF4u7?xHRwB>8@d>lSHPF~&a*N#A^Ce4t2tL{AI-ac@O<Ej%rU5&#JkY9vbQHY<fr02(8E+6i(fRBO<L=%P>L3JHIur{+FAwDJ_uapD@C4#f?;VS|8|#OEO}EBhjlEDm3)@(*^1+*;@(=OR~gm9THiq~y#Md{c8T7)<^9*a>V&U%p>%~d?DR=%Gv%3#0*1*<N91h8{@p{qem>wF7u1Zz_Zh15J@CaAM82ZlFUd8mp=+Whp#QLzN~Z^{=Xd(v@?zBRTh+5Mng{g_uJItB2QehXyGVA(nX31EtbBSDzsUG#NoO)wI0I&EzOKucN4cG;T9ptsuzezYt6>KEc<XRnl>1slj02zW(XZt!;Th>?A^UPa_XP_)5&6UY{iAwH1vl1#s`74xZV)0)66c?Y`}o;11}4$b(3{Xtk*myp51zr5l_UCn6pg>|83obQ4HinDO~>JK^BS~V)xpA(I-H)<@)^w2d5z+osH2iT0?5@favEWiv}0IpK3nsB%DpO;F26d;8FW9A`p?)dCLXKBc7~s?`?s{5;%#gL^phTdjTBF{1kKBNMzAAXxi0BCoZBmC6h7NLcw4b<S+I_Ml}EPDn**)-FVfvS%FX-U-7NgV>43Zm(iH@sMqX)(4^*VSw~6Q7saegWLu`-}+q!&iv!!`e9Ov73{qM_<c<%+SDc%cM=k-EK`Ds6hcZ!&$JYVMCKjt+dYjgNM=jtfgNOteDSchkZKjPoX{tG!a+feGODn4aeTwgJpv`pBa^8P`Os0W!Kcka>MYx0t4ptA4^_C@NiU)CVC46`+^as2%7<vCJu`#|NJ-}%bgah~j>zRkj4IhA?~cyM4_sXSfMM^5YmAUb9J(nNfob5<Vp%hh%H#7|>e;;fnVC491L$NH)U)08jY9d7=i_nTk)eufpcvA-Xu)cp|xue1JC)Uu}XGqh)9Eb2?VecVsr@AsnltCp>I;~zNB;NW2%_|}16e&@=5uinroe4?L_4%q)s_x}&alb5gsHlE9QY+N^@<zby*8?fK1F6ND)KQH0$Pw4UJ@jK;wYc=<s;|XizrA-UH&~I?O=I|H$T}d3s=#Y{hC$y62reEktDi$2;C5-Q6Tbr%czzARZ<LhEHwrT_V>1^!oa6G6uweWQmTJ`=o><-5LPjxnJPoeNl#4=6!o>MhB%GddIJ%OeBt(IxurT>WE@mv+p<vc~yZN|MD6c6OQXOS<V{O1$QVi!Ff0+BmGJOrO{oiytS1N}QPMiYLB`aiBw#F~fp=X$|^Rs&eg>mTvmn!wL=loP@0QBBhwY|}NK6Z^@D;UMko5OcD^4eSW<xyTP6n|E*@iDx&T(z8~Z``tR<&+g#hY4el)NbsZkx}mRVwU()cBmA2Df31C4bK=Uf^?&K-8#h3hKFy6d4`wuj<YpA;Wd|UeNq}sy0Y%*Z{^iQ7(uCx8f9J*yM|)!-m8!C`a$IY$Q#@wSHCLDOoCB_#Mo*kAWBziUr7tEfw``NtSSF=L=o#;->{OP|A!>McVo&jW7jY(@_-`Y7a-K{rPkk4?sfce)SdZq;`~RJs!Y2>8n^8l$uN0L3^KBiT*Tb4xQ|)6^+6{#*8N&$3+YfQSG%p^^{5@aP$3=TF;m3bruja<TV}2<24Mz97eCfl-?IC|oXGS7+&`jhmxmPq6Blv2s-1W(4KR+G!(Y|8HBi|WLO#jdKxqpw8-72^Q${w~6=e(7*F5x~-rK89uUMdV7nPd1%VeIa<^3{6b`!qI7-^2a?8DrcopUGLF=XvqH*g^GQaeE(e1L=>V&vxv0acv)CIB}m&=W}6PxPP{{^E%_gwZ`>ait~v3iT0JxMQu&?G-6=hXfkg5ul?h<;uuo5NY55byf_|$V8qsTdS8dn=iDZLhv#$B_X>ZZOJVnTKKbismPuRe<KL)bB%eHr<>FbuhDEOL@})e5I0+4vLy<a){G7=**4Ys}1r-bA94+pZ=gWPGjg<F{|I4_*-^@X#U5WRsxy`ZH`8`h9TXDZd)pdVApTu=c%O~mmkUm7^-%3v+&uP!Ah}}D>yr$#gYES?9Jh`h2&7J#X+)myFm_Wx+N2|YOVPMJo^jDk*->KNySmuS!$7&R7n5f)c?zzjg3%XaBecIMF%}W;_cT~edI$qb|E8U;g`O&qH$GdYY^brn|kF4*9z10fKBvGHA8DoyeGCHWE|BJfwDtK$aH;8d3>cAKqjATA3U%HR3jJzUzjE{wVCR?n1L`<0LNrSK#j@HXV-Pq?`eU_}(MP6;S($7J>6LpxK((*s37xn}66FE<l^Rl+qeg7w2FWe(N!LjS<063JDF4<~i#~q$GOTS0{DdRp(D(j_T`SVdx^-^A?c8+7550wGgSW6?TZx%g717IDLmfWMeI!s#+hdXQ$-G}jKY!Q7P(EM8H1<K%LdA#1qRcvo5yH@KJj=PO_-V-p!N6m@_>?QiwCcm^ZXlT49r#c*8k;C#;{t3P0-P#^CeUYvZEN%A{d`q-{UZ=OE#{7W|fxf=c3&)>|O_Bq|B-h~2LHzp1fBje<52y3{d~-Pe^EoF=cYfX+5C84oe*Di5AS$Gz1kQn3aCCPPY3*XH+h<8LT4C!_cj}`X652{v1=0x%YbC78V<cKtIoMnI+A1mP&L?*Y6cKcccM!?gaR#IWO~VnGf1x7|JJs2Hf>J``<OoL#yPDa`i?aiwH-jRh-lL0Z+9?D1WoCGRiU!iPzgCXj+|Fw;<b1Z4E+IQQTg=i4xOS&&pgFI}T3qRO)?HM6m4TQ~SF1jdTxcF?)pW#>yE1Fu;5S!tbJfa9p%6vg-3#M{if&}P(XAGC`0#0f6QEUjPof-k)+C)?yD8qWLP7!ydVs1oM6fjy88R8u5>RR$j<c})A!5g&p9ZSJ$2M1G>q>HAeJGqlwwuwAQR}#BJFM6SiX6>7Bi$7nQAD%RIJFy>6RNH0o}+G%s8}EMY-WI4hfEdv9vLh#-8)2|(_MFYx88pnv>x8A+U~7CJP#HdzuMiM-iNo-5ucmG-P@>kJktMPyTfz0Tgb|Kx#*JfNba~gnKN0nRiV2Zd~}1p-`zFd$G6k1TWo&Nz2CZx2JZXbt())sjGIsM==Zuq-=yo`Mj2Ja9Rpnk&D#qipvkK429LRLdXJ6M%0j4fRCgbF;L^otpzA5s1=l#f_t7yfGO$M_nTt7&sv5N%e5zCEU$6aa<O+#mD?}hcOUgk5;!`b!43k0}V!3xov!9NFyaNPMRA%q8(L+-RLi#)CI&f>bR)#`xzpPxb@EPeQ4;|_5=T>ddsd-T75L>QJpSG3trqG_A%+RxDOPMpN=#WJ8&%1GFiGd2w0oI#NrH8M)P=z3cXv8Vn^G~FATDpo`uZLnRDvs&22D8rvh>9o0fJ6U2;`16l2aAY4NhCXU`qHCtjpk{7TN^#L(#RsYt<|_L{$C@bl67GlYRr@3g4ehyStP7Qq5@5xtB_qDk71@YLK1?EYFXYgn%Uml&e6&LWX5&cK<TuRX8altLq@M&g7Hhe&!DE*sS5q@v)N6u?O+!-YpSD^JJb~0IO&_05+iH`b68))=o&|LpeFayDS^l-j9aw7lY8g1Fx)^8=QtaUwg12~SuYkIF4I!PqAg6{MTLrT@`2VWUTuS)HBMyKtI{=x=shEoHXpiVS#br1&a$N{S>0BpfT|&M>4e{{oixH9SmlrE_q{Nx%XrB%x^$mrXX)kxvzs2*Om`0IiXTQ@qqX+$5XtmAWOz23_1y&fA6VX7XH}_3_br~U85QS1Cdb@@aRunLSH-ekxu0W1i@+YMS)zXN_4LDD-~8se-R%1-Imj8)keOn+>OP6SoPqQ%(VZ(tpPP-JIcR4|hKHu<=j}txm&2&OK>u!N1ou_QW?)#{1+!GlC3dOlcK5NhtQFaNoVR`n@-OCN=m*`sX2RRuBh}c~la>dvQ4~V^_~>qwEU1jGpa3OgFd-{a<@cD7(M(iWcx?*tqTK@8gJ&o-f>_mG#Oxm05iJvlD%%CJZa4B`ff`lU2(7GZUKMK&S=npY!28sm<<EM1ouR%z?-(6nQ#Q!%)MyaA$L&Oig}M)U&MqU1JYKTy5l8*Yxn?uBH9}#!qDhaHZQTQ^QWaWN{C&aHR_Hzfi5``Vkqr<c_qDD^W@!R5HnWgT!Ysh=u|^bQ-=H!fyFQKlslLa0g)8fst)Lj(b(Ctm_#RR8GzUAloXuoMT(Yit=qjY^7ujQ|f;=<xHD?#fS|(SHRJ7}iTdMnXt=OJodM<Ok7OIN4`o|PBdsL*$I3t~@^d$eSpvUJX$Cp?ylFRK}*c)lii@0ApLgkaky%xKH@2kEe(Mwc{&J>D+LVO`#WOX!a4`hQso|ndzD-+YvC)mCjUU5Q3yFsdw`-$!R)P5)jq+?Lsyhh}$8<VG(o9oHGZmJ4Au6pL~U?4Lk(3rT2?IDZ3O(8y&(Jg^&`cEJMWPVrB9X{v`^&Rs1Ihw?Ch4UI{OV)e#{pmZY`>T25DoD9UB|xPoSHT%gUE!drgXFz3e2owCak-=8WgkPf2^#M}rRwrN+r7tRCY&$mw()K~YHL{>?hdcX>gS*K-TX3pOoS{JU3Wj<5=~=SdGSs%#|b1Ywy9$Bx68ce0%$W)CuB?qJ{<J<`%+tf^LnYGnWMVVzI-lmZncupAQ@}c8msCkAhJLC@G*UKyUlI)Bfg&ejEp@I-Zw`M)Vt6=mUlr^CiO1iIC{0T%-qf0T6dGFYH{xP*3nv)4JEG%*?v4KT;8(gL-ukwXRF_v#I+gGWY+s1aao`}ycYDM{*m_VerD5qKJ6g;`gc|334}ppZmvH0J{mpH|5g`LYR{$jZ|ogT$$f(^ffT~qQ<RzSl|(ONZ^V&R5Igwtj8i_cF!mJ{It;V+>EGXRtuU)zRw^U*s{P*IW9c$Y#%uK4#!w*d_hY=e|K5I5$br4I%@ad}Omz!zHj(YU)EK2xPrdtHr1ZM^MwC>Y2LrGg9HoMX_JScuBAr{pX4uf2EtDPSYWpB7qRUw~yZw#Khnmk8e2leJ!QR|gAbgUqevnGo5IGa`c4{}z#hC|$7COTM9cA97QCfIy+qDLwto2R?<Ds&(#8wLB2k$Pn70||XRYZnNEtXQ18?GlKB}8YnvYVu1L)%mteup}1C7#4c(~u|WypVU0NO3K*`&Hf{j30qLP3xFBP#tQ_WOW##^COOS6LvRd+QV`7hY%%^<HFMM9=9Q|mt!`q6`=yN&wamN@)6>~nA&b3QSt2O#^$P*7e_M&pPY$2WRC}N6vsvtn3;?IM!xfj?~BSyuue28%toR1p0DD4DO-t=tP)+Y(R?L7&wcK9Y$5jj<qTZEG%H`|QdcvI{1jhP-aqWTI_Nm!%J0UIDI<HD{6NHw;Vaw_;{&2a=nHJxn@%SYyBD31vd1sT2XL1MGnqX_D5P!GWiOd}-eV-w*5?v(0?cMDvr}de7T+#ngJ{GV;WOglM<7bhrsMC#!}0fH_;(f4){O2ED{K_INiecE&G!TwJdj-)r}v2Iy;DLwE@Dv+{adaWRm?mkdH!8ILoupEF?9I!8m*5z%$Nb@2z^ip{cmB{5(c?aA$fLg)?jM(p;y5Wt-C+KoUDIm{ZTI*`ly6!NoCwr#{x%khNkp}_d+%X=a-u2{d5TS8`4A5Bq|xLCF_GOpW7Z#i%YiQxVGUvFe6c`&FsMXeC}x^{$@qnDoI^NzH97W@UKpxO`RH_8|wS)>ybGH3KcVcj>4>K+_xrMFFto`d`J6zKkwdC&b7SjyWfl>sW_2h_0BlU+|BAR0m5rdvAokfqGKq=`gCK2W5ue)eq~L?paY<tFLBl%(D|%m%~}rb?4qH|_nO|8?^#_sB6~BPJ*`V+<@k_War!hnf(5$UVrDyEAur`H&F(Va-S#R?JSTY%FgP-M(0#nTL2C~7BJp=i^sGA1jWB)z{cV9UPh$+cZt*0~iLT2)WE&rup?8y9i~g;c$1uDYOfpyqfX-E0Ud<LGqaB5PZzp4Jo^$5L|Cu#EdQ4JT8I1{SO?Cn2ckbA7o^w2!!{X0wYTVAWf#;NFH~pNQnnzR3<KqSMXb064LezI-p|m%LE3ja1l53q>zuW0L%|ZULZ>ww1UcF&oytH;&rrxl&{V=}DEP%M@B(~O{_|AmpCY<AVj92GPGuZVqScv}+56<7`dcR11=<&E5Dptl@27(3jVhs%2<M7(~O|1!iUt;LI*WP(u46xK*Kb_z)imzwN=HJDxms}wle<pW)zvp!WXgN~y8eZR3dvL6C22VJ1>79ySbv}}vPU|<X`H*E(bqUhh@8{$bE-Nh`BW8ACRHC;fm<Ye9Y_)I2V|S1FTWXzg6}{m@j^a8a$uQi^-}{!a{9@hM&Uw$3^AgWlW=^9QBIVOs-<VPPne$<siz@it4egOBp5=#jhi#lrU=!(P<-@`}OC`x{$Z{I8!C@`mStlSqSZ4&m$fpV4d3BK7A)Q~t;ypvR=)N;-GaA#`oD|-aUJl%8=YV&Z-$E9>ceS4)o2{tlTXYGKhgELCM>m~*Htq?QI<n0!y=M5_XP5UzA;CuW6?-PmCftYD@pkcL?h(7CbM?T;*3o^387#sZbc>SKk(@Q2v*<EIUfFZ`ymy(wRCRl3<~**#eX$D%($N_{w>odh?%|pZMqzn8#o1dsH!u`-7>#{8%+W1eqcbQkTjTdmF~*K6XJ4T8zvGcy(VF0_i!-1mpTYa&c>-A@pE75TZ^HJn9;NKM5BH{YOrbnwIi~03<SQ171MFGZ<0%$&oP|fpiD@=*|HDn@co16%+Vu;w-sYWAELWu}s^NtFe3+b*Xq=}j%U4!DB0~QnzptF^CQ!QFG#YW)iq9eGMxJwJYn~TcuO->fdERT^)lUhQXO#!P&w(fGvJ#)wu(4amFYPkT3O+5#TyTEP=#-|z^J2d7lMK`c(NC_Dmpex9J3lPRGNNpvU>29vRvA8;Vnj!ED$C5fZ6p}VKTR(=C*i$rv3u2uAMlsyTzF99dJsE7vBG;5S(jqrkM~#SVW7@KHCC0|1<Jy3jWwLBHO*p+*ZZc|4H|xzZLnsR4aS{r?M6RSXLJhfxGkD%Z<xy72yIrD_jcTt&autb8~1j8<NX)Shc9bA3%{TLek+`d{Ek_6aF*<5*Kj0immV0sRBTO_;k-_yF4#$7iy=;!(x-7Y?7R*n#1U!yKYQ$>lg>bV1l8t6u{*VYtj@cV=nrP(PTAQsN3_S?Nls^j_AQLrLHniZ*^3<3^S2kTkoVpvhi!7}5WYKNq&3)+V7YIW9XtP>_1>97w#6S0-@R+(%-?4Hvo~t^Iu@O>$75{5_ce%F_KB$(r*F}ji1S&;KZYr`?LVFOw)ZR0%(Ibh7CT$z8#<BQ!(%?*>#PD|M_Kp2X$E54dojG^=+uZA+}UWmVR@CVyZAdpSFPapr<rj5>3_%+&d7dX25-h0o%1@P<=pHK5mPuF?&t5$AJaBj7Hc@!gy%i$!e-I^+nP7lw}r-`YxH5)e9%5%l;pU4@SYqd{KbWtc~%w}O<C&w=(&RIAaPZk#k4<?=*zHsvuY@@XWc5<OgrR9gvELnlL2khJIpMd9$#{AU_85Y96{K$X@8~m(^(Ltg?Wq4M((l{r0Xok?gDK46tjVh-SjHE8RuB|96RTnW4y+lfO9`-rgMzrJ{Otw9>NO#MtkWj`ZC%#Bo}A0xl(5Y>f@|$Gk*8%3>zTEGVb!4D%*!-K-t+*{YcKZy2kO8b9VFivd-^#yv+@c*?CBkcel3YIIChgPQ_}u8#iPqTmmt;HBKU&)o5>S?(4*KJU7gTB471{TG;YEI*8Q!AP&oUrNp&qBy3?nYwG$3#XgrtUOQwk2jc#T8Y-|n(OL8XIpNO_-fN=voa|ny&z%^l+N#+2T=H{C_T@~G{E=5lA%P&)sd7)KaV-hr!hC9Be{Sa?!a|INgXT|nwV^{LWH%036P*)Kq>+b-m>k1e+1MJhFLo3kt67BYB>7+D5~at%tZ}VD3{^h-|B;$+&X;gkk>Tyg=j3i2)SL?|2<ozmU@`Jv_LYxRUx&)wjI-7x>^HdAc{^dlQ@NOUO<2zLEEkJuwLp56brj8SAblR8u0@AcVXo><GR702cLnG!(x=i!eSA5x9q#m+s%cbAy>zYGN2>l!o!ue2KkEK@oDJws<YmCHBgh*-g)Qh@7{~gYTJCs5=AFBoTndq~+hUt2WYmQIO!bV!WG@rVC4ppoUo#i6M22yw@O>}WP*=<RhYSSw&*YrtdUil>(FACLc{N3cyt*dQc}r!>haI7kA8L85YZAH5)O@DUmn*79B93a5L^4+0gmF}*KQIs8p)_YPSts{-h+Mty)xsW)IGeeucfHpO&i)E?128*;-=lZ__mBVjvEH1{$M?;0?)`H*e!MSV{@KqDo7b1q`M<ZP<Kf5u{CK%_BKnT0xd9AadoPqN(|`=iJ+}qY=Z~A&sJf<?x><F1?Toy&Wt$~uyEM#T;+gfw^30eOpGW4^3|1F&JASYLlWNZbbKfq^f~IGYK|k9z3Jz`5=X$#|+gfX@)~1cpkplI}uZy`UGhIo0OE13f2Ue>|&vfX!v%qONTMIwIs%!@C*4ekO*4EouBX48U|C!rIdiLyLwr}I-I@>mPvyroTZuQH~mj2t14QIRBkm0mZ#qF<V-TatC7&mP?<T{?UU6!r-xIDwy>-4)}dGxM(x-X4jS2VX~$r{nS*yD>i8b6pu|KYh#-=pU_bsBF#&)l~I)1J`x+68kzyR<hKdY7U{O02lRI}YRT2r7X_iLSj`!IIXYvo}Yx!gGDHdv2MAwe6R!pkFjcYnuOA!K&{9i^j$CyR|kJ*2HL(p6fFjH?7HNb$PD$<sEHMj84w9j<@(aKG$8(sXqqh2<teznsgu2HXodNqv&iqTc_UKn8BFlo&>UG7R+tqW(9+t)0*9^ebY1PUvodc%|_#!W7B%r<FX^`2pT8fwTr2FZ5y=SWot|8Vh?s^9dl}y&H5^M9zkZvfNM29n&AhM55w9wE|$@La7ODjt#v?axVN^uGCj{QZEHUZterEe?$YyW)nfCy9UE4?eIuzLS!`dP?Fq>ZJ#$p`te~@du2(lRl5candoV|j^xQtlX@}&ixhEOEIorXWWc%Tn*6^9;9wRX8ZJt-at^!KJtT*ECc$?9fv0~O}Lh`bswIaE&`v$!OJ!i0C`Q5i~)~K_6w&|z7qd9ymn4=}hszpyg(yw2l=U-^uZ%*CY@H-x?GeaJx){)lcV%f8jQ*S?5_4UTAd;8gbe08?tB8>&biR)R=zF4gp?HByr+Re6P;<ZRNx2v1k8f>3iGkTu0HAlM(?U3E<#_I?J>$GT+tlr{t>e74BJk^&4Gw6_E*YW5*i#)g69m(*T=C$cPkCycAw5D6rpgmGxJy35KX&evFwEiSxq!(y?_q6}(v(4)e?^rD^4|Jd#V}7?G!}wMd?NoI%Y&6a!^G2KL9vvhd*yv!oKc*$DFeNeCp<%4NfS!Jj=20$&@Z4KfTF-~YjcX6c!0Us8w=l;urh{^C)2WccBz3u5&rj#g@}JXret!99;T@N|Q`B7BXX=Pk2vw)yN0s5ifjv1yi{dB`xjA(!28uuv(ZLV8C#JAgg@I=ohY#ojYdF64r2xhcDK+>oevJN~+u!@gZb;$LQZ4<{Dj71(08r?)y};^e$dl#ME~5MZ{7n4*<ecK~Ordyq>^g_e=VFM&rFUVYN?o@sRmp(1yvR^(k^$H(FIDqb7)*O=gcR$_7|?|jG-uKz6{ihShQcxa`Mee{!jS^2c)}@u?N|zP<8()1;Rfx4vMTI9w_7XF_vq`Qq+sY!N#h@y+?F*s3mq~l*9+T-7v^Y+r2B@hdDPG)bVU;w;_-x(G8PlXM4ooieYqxb@DwH0H^-CN{NzW?PeOGRHkzfH+TwFd<5t&*^S_LeGBAGph0W``C+8z@Yh_Ms;qzrs2q8&h4QSzax;K6gX+AqVN`n&ZSCT1)FhW9#WOU86Id&nsXV|19dq?QFWvzO{DmjRQ_2N+*OB|ren6nV>`nXU5McWAHey0K?ET5qxE(Yy23XGs}k&I?;*eG9mdy)Tc^SlUYD6*Qe{`xsfj2}im9QDOBodfvc!W>!~l3~0XIr5Lk9tV{sfgK!A?K=H%!R^EaWfkU_;f_V-XkJhN^7uykK(A+{vznEk^!ummtI3v}m$&XgzJq(|`R;<=miLnEt?tHG`;+Om1kOpVg=<WF$5;zhT5Wyg``qaHwKds27Ol(iEo+RB1qA4OBP5FpaH#y=0fpfloH%l``4gO;$Fq6gY^vn)vI=S5l-!VxIP@~!8P1bqlLPcL2twV4v&QgMprmqH7+jdEnq2RiSWoQ~Z4l3oJ>Z6Ph9C=zC;vFUyD<su*G%hHrfYEoKL0(WmDhA^vQB=ARxU>Eb_(^~yoBITteCNNR)GsWrzpan-R-5c14_^6>q3HgN_T`hdKfF9Q4l6h>G5ME@HNMdB>x0rvlPy~IK{&lO>O=7C4I(7!J-Vvk8$ps=rUly*JQ^wchYdz`1;;suRk!F7u9(86-2o;oK&A?(`t2g;ATHSjy`-%7eae|YWcIh$HnK9R)r~N;YdFBzkF7Q)}Tf25afR+*5H_w)4!#8pletj7P^o)UgY97lS$<G8L#wTA$1OlPD&=Mw(Z8*bEc0HC}}xGP({aKT{RWiOdvUn?vv#^t+8C+D0W6oeD@da8Rv73MpA}E<p#PNl1z%;`7oPuL9OrB9<tUQ&2PVB@SaDOR~r9-&aLHUMY`AZ=C*sJ{r{mFy&mRMvtpvr^)UDp`jHj(BIXVMGUPwW(erRz?AW_;DiK~0T07a#iNHS7NEc5(rI;>BDWL+Yx(GN)GumRH6)tGagg}Zz@eh%NYwi|+50a*5ruZdU1tkleE8aGbVm1j=c&U5^g{@$2#!UA``&EOVbc&G<i0NMjmZ5bb9VwJ@Btr<QX<Pn~MKkpu!To1J$>+Sc_#XGL;rVcmO&>+J6KSSVa9gXxX#b0WYh2i*EZ5j4OdlWfD@1-@bg(I-G34dmHZgkMD%qHAJNv9e`OH{<O2YK+9tSkNET61&aTwdV(_wj*uyb2y?47IxT<l$N?)bFczsQDrJVv%c^|Af5^4XqIwoFFB0YjH@k{rbvw$Rb{hUs$|<E@6{g<Zim#D0uxFF3Q}&ta<3dV}vnJ{bpqbKu_<jIh|g(#ZFCBOPDPUH2B6RFXyeFUIaCt;vV23r2?_;EB*Q-rygSZ+2VxugX@GMlBR)i!T~A+E;@JAjPZX!?#QFL5&A?fj>h7SWLhEwqyF08=w`v3|%vkf&qbg^eR%IUoQ%D8~MR5Xi`HsMDj^@(m?QKBVmdzA%}tic8`W3gH6VI@3+mgw)}gS!DuSM((nX=K9r5C00ITYE7o{!<U;$C&K|s`Z7Km1$}239HDFt+o?A?^3-{DP(Tgh?X8B{liHDWBr*nJgA)%ZP;VLw~zJum;`i`~je+h;&x5a+MzqTQJ+F?I_;7ifo>MXF4odvGZ#jw`a#2z%PX3_l;q(^)gjOXid7?ZLT)UX}R$;|ofk1)u9$qwT?-1t}e1~jHz_knmL*|grvm((9gdko*vFsxnHPnE@7ijAQcKqY39d^TU`eCj^w^WTEq`+>$WP6}~?8wK?{Bm=%j@0F&PM!|Da7q=GRJ4-<?`Sc0^<z4J^hiz`q8H-=0Y`weUSor@<H;V>^&oTC?c;0+YexeCZQ)J}Hbq<JG3|2jHUP0G5HG#8U8uZ!J+H-t~b<Gu!^$C5hK)n3OCreS)-u}WLi#6FYbU!DEE-Biu%gTA;A_v$UQ38hP%aEYKne~ND6!ZBsHHrEj=|t#VnFr+ul20g9N{JX+G8TpATeev^smBG~G)5Zdlz;g9iprp>d{o%-nqJaE(hzzKG|_L;I5v1yy8kQNpKL2ntv~yvF}n~D<})2XxTbti9TUP>FS>9Q$*m=?$toTfO!}n&qtSk;Y6uMdP93A-*oF2{u~wY;t{{ehGs6tpi8uil(5H0$(vIokeNz`%T*G;n2Ke|m8(};#%WpLpLi)rsk|h<}Z2}x%?U5{z?TyAN#AM|>OF^ZkeYx=*iFKv3&9D8w-vU88Xf0aJ!#8|V_7UfH$LA)u3CV5<Xt?YCfjW}>>B)Lo%>53_NkkvWXDE{GU+hms)tQ7z-8%;rlenkoOZtdSO<61Z2eE#-{>Ft5wKc<|<GE}r&{$rE@%ZsCzqhG2K?V83I?5`NJ;zil_py8h)jegvxB`3z(o-J^pc&R769qOCog*WRoBTv2|7<Jwl6%G%kb=T_Q0&xtJMVcwKf}qu>1M6{VRB)by<xJk5|FP8rX;Q2Q4uBqaiCA{WM4Jfm$_&Fd!3sOMn&vB=!w8g&=qLgRA>TeTo1hiXzvrWrrd0bIhdCCOaUzu`8#yan{Mbw6L<9{O_(T-w!Exj+~r2wO`tcKtjTs@TQ3B%4DXv&m>kA|w@B76>@q_rlihq2TZqmpqq&<IO~CCI76P6Z%?EVYaQ8v-Wniy|pg&@x>w5;%_%-)7r6JT#j~{xhOnC(Wkmea<+t9kKotCxc0<zYxqq_-#2R@W8gI-&cyq?k^TY4`4Fb2dDZgbJ80c>dUK|f|C>joHF&{Vw8A?tE;2&gAbw$IeFE8Uiyw><z-&^u($wf32tJEx&(zuOG%MCUFFd^Pw+K=w_5b3|glmX0ez783d!#lFdXK=)R5Kh51IomrsZgKZ>h#tl2CYY&CdDzAXz*xxDoOBZ$v7r#^lctNcX`A!%2X?Kj`&?k;VC(e;%?1kQ~$>%E5@k}k)?$J5;cvonj9skOZdq-q<!Fm)iw6Lgi;G$3s`!1DJVB0eTK#yc=pa4<Vi-qCr5hudCb)Wi@r{Z%}))=2hz#pMLCR?+Q_`crz?|SdE9oiafzXpn_F3jP>DL4NHyS3i<;CnUCk|*F;SM?3?dM!J71(F>1mUG+hPX0iLm_LTM$kw`-nfv^Y8|GyY_w3h_F><l72JvR%f*!wW_}+1RFsl*p33L)1`}*WU#^RaR%bc)m-N_uDPkVspEy@QfYEu-}@#hg$NLv2w(g4Mw=kWcSJojqO6Y|b6lTe?Ly+51oNS9{#E|3ptUP$IQ_4v><J1OMGd0sYmF(|e%q~V3m>peHUysLTn&^BXMZZq7wsixNW`D7b$S&#BwI?fX67_vKGJf&yQq=)xpee+HKE%e)Fr*>`mD+TzY3hb>#Xfq?HSFgGpOWAOa;^V&9Tv2c&KxV}z`w}!)t&3^|5z3_S9#QNmFQz3FAh5$a5>r(&FHq;?b57T8mYo#;PFfaIV8f@oy>R&pyXY>*qUjC4lNU<Hi@8~{_HZ%Lq!IV?u%B@4uuS(Tf6{x9ESkskIUyjd>{o0Z6nxt7w?LW9fT$%jp3M}!YC?w#_ypIAER7Y4{#P#f7Rxk1RTMKR&B+dqQw;Yb8e`63jSCf17u$kTa4{@zXFC^#;<?vP3zgb%v*UcbdKX{f{1fs8mbtXW3@{}z{oM75Q!WcAmUYa7|BuJm(Tr(k*^D_c_CDxHT2~J~F~%dgBt<Kr^T&JS7s{VW>bw+vc03mqv-x#=GzsiUHlLzDVR|TCG_ENWr)(SFQb1N8h(Ul-jwwr|>E^?JOaPK`5iQ~g$iHfedh!J~G!}puv;75-ZT-8h0eNOX@yeQkxA-}e1^j6h=gO{G3H|Q8*m5#1sDLr`8Lesr<oU0|DBi8co6%$vJ12(8XFAjMdL}-)$Zvc-ct3J|XF<i~i_Wl6O6YyrXMC3GeJOyOa^E=EroLB{4=u;&&UTsLS+O;T4HXqyhrs9S1f9!oJDYBu!3K@1jz?E=DQYtsD^oF@*F>Bvkoq*(i*#NE`kt`)A;Wz|JFMpEBstjYtH}BFHKbq}X)=lOP*bzt+kuICi!crax&4h?(*YEn9{cIAk+_zpS@~r89oze<KzAcrmY^ul*%v<%7pBkr8R)WV@p#+)d_;7aSI{co7So9a^nF$ON5Fq3l~6yEpI=cj;n!CG{`Zgn{eOyKYk>'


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
    result = dict(data)
    result['metadata'] = dict(data['metadata'])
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


def generate_jobs(root, output, seed, scale, ordinal=None, categories=None):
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
                data = gen.build_instance(size, index, (4,5,6)[dimension], (1,2,3)[dimension], instance_seed)
            elif PAPER == 13:
                data = gen.construct(size, index, instance_seed, (4,8,12)[dimension], (2,3,4)[dimension],
                                     (categories if categories is not None else (2,3,19230+index)[dimension]), source['%s_%02d.json' % (size,index)])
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


def solve(root, instance, full_path, time_limit):
    destination = Path(instance).parent/'solution.json'
    if destination.exists():
        raise ValueError('Refusing to overwrite existing solution: '+str(destination))
    command = [sys.executable, '-B', str(root/'05_solver.py'), '--instance', str(full_path),
               '--output', str(destination), '--time-limit', str(time_limit)]
    # A native call happens only on this explicit --solve path. The extra minute is
    # process construction/output grace, not an extension to the native time limit.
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
    report = audit(root, read_json(instance), solution)
    write_json(destination.parent/'solution_validation.json', report)
    return report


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
    parser.add_argument('--categories', type=int, help='Number of distinct stochastic response categories sharing the same schedule and scenario probabilities.')
    parser.add_argument('--ordinal', type=int,choices=(1,2,3,4),help='Generate one case in the selected tier.')
    args = parser.parse_args()
    if args.ordinal is not None and (args.scale=='all' or args.ordinal>(4 if args.scale=='medium' else 3)):
        parser.error('Choose a valid ordinal within a single tier')
    if args.categories is not None and (args.categories<1 or args.scale=='all'):
        parser.error('--categories requires a positive count and a single tier')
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
        print(json.dumps({'source_directory':str(args.extract_source.resolve()),'source_sha256':SOURCE_SHA256}))
        return 0
    with tempfile.TemporaryDirectory(prefix='benchmark_paper_%s_' % PAPER) as work:
        root = unpack(work)
        sys.path.insert(0, str(root))
        if args.check:
            if args.solution is not None:
                report = audit(root, read_json(args.instance), read_json(args.solution))
            else:
                full, _ = get_full(args.instance, args.evidence_dir)
                report = audit(root, full)
            print(json.dumps(report, ensure_ascii=True, allow_nan=False))
            return 0
        if args.instance is not None:
            _, full_path = get_full(args.instance, args.evidence_dir)
            report = solve(root, args.instance.resolve(), full_path, args.time_limit)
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
        try:
            import time
            jobs=iter(generate_jobs(root,output,args.seed,args.scale,args.ordinal,args.categories))
            while True:
                deadline=time.monotonic()+args.time_limit
                try:size,index,data=next(jobs)
                except StopIteration:break
                ident = data['metadata']['instance_id']
                case = output/size/('I%03d' % index)
                evidence = output/'generation_evidence'/ident
                full_path = evidence/'full_instance.json'
                write_json(full_path,data)
                report = audit(root,data)
                clean = clean_input(data)
                instance = case/'instance.json'
                write_json(instance,clean)
                if len(data['Q'])>=8:
                    data['metadata'].pop('generation_validation',None)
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
                    remaining=deadline-time.monotonic()
                    if remaining<=0:raise TimeoutError('Per-instance construction deadline exhausted')
                    native_report = solve(root,instance,instance if len(data['Q'])>=8 else full_path,remaining)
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


if __name__ == '__main__':
    try:
        sys.exit(main())
    except Exception as exc:
        print(type(exc).__name__+': '+str(exc), file=sys.stderr)
        sys.exit(1)
