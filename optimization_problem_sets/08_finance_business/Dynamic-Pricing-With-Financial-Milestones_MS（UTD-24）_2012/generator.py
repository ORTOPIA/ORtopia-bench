"""Generate model inputs, solve an input, or check a submitted solution."""
import argparse
import base64
import hashlib
import io
import json
from pathlib import Path
import os
import shutil
import subprocess
import sys
import tempfile
import zipfile

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '20261118'], 'seed': 20261118, 'remove': ['derived', 'metadata.witness_definition', 'metadata.construction', 'metadata.target_design', 'metadata.no_objective_or_reference_solution_used']}
ARCHIVE = (
    'P)h>@6aWAK2mk;8AzWOVhZ=MX001f*000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*ybS?_NfHxm8szk&w{u#~J^%W2T78y9Gk8qGDmGh%<s'
    '#s;-ZNj&e88*<mSBIy41do$$zvYh})v|5qF;mn&ik4&1|tSObLvqE~mldjfTq4o!9<5eZITe(&{S^84en*^VJTP{aGek!F~Yjd{H=JRf?Y^iFu'
    '#fYWC+g)pXe{hg`mDSps7rVcVy*Kk*mD1$G*EZWok5xs!HL}EK<#eXaTHNb;BUai-lWAFqQWpxNjS`hIvZ%H4Fng&A*cDP3i-9nsD_PU*)=Fgy'
    'oo&S=-Br_ic3P*}d^%39KBxPMsI4gFgD&+~)q1SHG?LuJ7HH4Q<?fGtTBue1=>Rk9o8#*%L59*Kzr@GEJoQa^v(smb{q?TwhAvetZ+44B@2Ba5'
    'zR~l`X<EzXM$cx~yO;ZemvO`ikN8T@dj4@dCUttfsXxb$<N!aecdzhXnS9`<Z<hb15Y+bR9xkU>Gq@z)reE+bPiys1?_^P0Ukl$jRc!Z1!S0Vw'
    '?4DaE)SYsOT^F=TGLEw~qEym&QEy}|CKQ;7&|b)*u=gsb0Otzn%7rz>7XOF}xfU_^cIlP7V>6h77nCz4oRWq98eSiXtBu0=OnX{P(@N@5ZhsM8'
    '0vc?=!DG|V7pHirQ@$w}5Cf!D&SuJc70p+&QVxp%YnVCt*Y%5ukYOd?R8EymDeOv2U(JL?KxlX0hZ~>?pK9$_TY5MBadtE;fOld0^cUsP6c~A@'
    'dZ&PD^2)2Cz+%2eP5Mv_leZJm7>%!RM~aOt?OGXS8!y(@a=2+$^b)^2{S{H0TuqL|g{@JDR7hEaP?XA1kQ}Wnv&_1jJcWU=*$b<^r?ds<f*abv'
    'DT6;e#K~HrygtZsnM*A6hs-wJ8Uhi=q@sXzLk6%yB>}0siC6((RL-=c1V#f=;3SZeJ9%%!%Gr|BFbGqweeLwJVeqXQ!!Z?;^J$vp7VtX~?+xYv'
    'DW0hTC`2>}JxT8+$G)G#Xt^a?BLC_E;^w8iRqjaq*6)aeM!^E&Yh7aR^+Z&SBXA+_?T&<AVVCJziBJ^`c$jwg+AC2gd8a}+ZBw_?VKpGKN9{P)'
    'yf#wEG1vYX(kgg^Q(AL&dKUNFQrX3R+IciP=zd*FC(gr^$TEv3Y;X_HL6SsmJUT?~^lUM2pFt#_zeO68%a$1^xTYzW2qZ8Z!0c_2W20h%;WZ8C'
    '?0g(fiFHj-4NyQ@n~Jj)Q-B-+`TVV`B+e_-r^qb8ZyE|BW0-ha6rlbZB=9j>M_Xe@`c{+KvXV}FVkqLZtZoqgz&FvSM5u?XXt;j5&UA`Bz*5#Y'
    '2b1A7P;D{I*cwywCR3xG@!C`ptEO&T{~qPPR&a7iAb)rM<+7H6ItM-RcLh7_`%)V&Ypm1nY3+3GlR$60k+=j$%U3}DO2e1smePIvroLI=@5vj^'
    'vd7~sb(AY0g?q{Y^|u9H(dP+$^0@ed$G%Mn8sz10!|kfwI)}8-;b5i1o89f<{?TgOD|tPB8n4K&XcB|*Pe2wmPyM$8Qi+HVpFhT6@Fu2!!UDel'
    'E6j{=j7_>TG@zvMjyQCfdWgYCfyzUJsR{{LiX~V;)Z0oii?>m*CRnv)iAPEi7aQq;<Fn&8{ICcgU4ZyodDaC-&{i=ziQS$(#&-_Je<CXmR!HKK'
    'z^JdR2_1m_5lo+?Da2RhtU&b}6`D$b41(0|8kGe`mJml=A?WFNA~g`i%!C-NY5TUy6fXl8EWn6XiLwC0)rw@I2k-g}>>f%3?F;ONdW%kZ(2+8T'
    'VZucu^ITIskTx8e>mBOCN}HIk(1wtl5P&%afcR8yNd>eO(7KJNhOS_%u*5H613@YDW&EYl7^E~2JCj8L0B{o~TDKIi%6iQ(sg)~vJ7c^=jI8v-'
    'fGI#a5>lF)bQBVSdplYAYnSC-Na9_K1nAKuEeIt^$?3o9s(m1nMnq>qG>O+%ifIek*CBo#fssbyVHBK%`cy@vbO$AwkcXYjMVsNm>pc26{3X=V'
    'cfCcEWDOTH!veE}asW2&wB-))1O^-FP{0a}bg7HSP{3B8;O28uW7K4|8@Mk##8SN?W!Et&t^Z7i{hqXcc`y>%Cf~QT^?kYj@>`*xW_<Fb8D9-j'
    'f|^6WtKfZzK@>2uv<>PIOmx4|5M=bOuk8}5PUWMX^4?THEY5&US@nv%<~W74qio>;+GuPuJ+mRc&QeDUWxlc`|5+jp&3P!xB9P3+*=Ehkr>iQ?'
    '$u@LsMG`Ly(_#h3BSUF(Rj_BFUNn16T`(b0L{$i+m?0><q^g`lr*Fo1Z;?S^pn6+7S#5T|buNp=Q3&-wzs_qrC;d87p`>wfP@o*NGKN)BMOvm4'
    'P9Sl9`3AaZRd2hVI2kD_?k~MqAt|g^s7KcBOSC0BUI5O2P{dl5*PRK7XsCUTn>M6=6}6hj3-Kv|Y%O3$yyN4~s6%(^I<#mvjp~wwWq1m!hUXum'
    'oSgOTC=OyB7=QiD_5F>2pCI5<Jrk3DDUL^gL&5c&K{#`ho;+)w0y5RG@pM1)c-C)^Yl?A1&41hiqq-xB9X4KFzc@=RFe+>740!p)4waN9u(!Y2'
    'RndWvkbTw4=_hd@E3G`ge$ne?Z%M(XUaw2}>oFjc$x3o3;|h!fIBWy0y?K~KjJk3%+r8cIuJ*lD`qnU}t^F>rPd^?`eS1patS6J6Qum|O+Dx-p'
    '?>mQYn~HjXA~N9?0q}f;gR22}p8)dNqtBgm)kaSnf+renx{JFx?a_4Br2BZpdHwW=L+66b=C+h=6}RD_0(oDHwZ4lKH^2yvyIS#q5E}{y&eq>>'
    'G;SvGnt?D!JlF*#tk`B7=U=D??yXTO<4laBX5MrXDE1^k61t9xFZ~DKI8FQf$3obLYol48-5Y)FpP4fP!}lh;=O)LPM|k`Y8yd_#Z|Espf=0)7'
    'Cd11e75e?XZHhd`MfHJF50cq{)Y{b~ssIv~K|4}c(0tQ@qjJO4$0-}${|xVshL=DrMWfmn0+K03qmhs<Pz9SISD04YqMn62jgV)~64ei&IK}>w'
    '>Sl56+s#)u<+bNmZurX0qWsa}xM{i~u{cswpI0udI_QaQRkVQ^v`=!``p|M=k1pjL4j>I*$c-*Kx*MKwiTBN(`08jsBrRA{t{|fQD=;8Fx_9ZV'
    'tSY87X05?kI@6sWB4TuC<7p$|gmw0xKu0a9b~tp09sYWz3P@zW+CwZw$Q@AZAGyLkmm6}+w;k#NRN4!G5f=?r(xq)2(CIT|g3FYz5W-z$lth3)'
    'I2p!59x|U?+Pk1@`D*KT<(E;B|1H-A;*FzCs!D|XUAzpx7+!{-cbDPa4S+ut=St;EncdEjmr`8B3&?!}n?|nrU?nc`3MVJ=`k&LEXNfpDUYsQ2'
    'GVDs=v8s;#xA<xC(|nG9e-_hfv-LW|LKpAOQ5tJ_`D#9YJ!=oN4#J6!E8%jzJHQP^c7IHw|12OXM9GHhg)JY8V1n<$WKMEaFG-|v?UQXs*IeA@'
    '10F@_2l0oY0-_93l~6$z(U)+He@3@OnU;)H6`vK7j&-9<2pR08?*w>+8~?Ug48pP9dMG9;SL0EeSef8;BtGa{MY~HzDvZMOdPc(?2ot!BJ%B_='
    '8`G`>wU>jWWl2jL(U^V^EShi!N~cT^1@O8R1v*bbNB5X0IuXsI?$1>?fokT!0ZbEKe{^ng8e{pVHY#-DLfJQ~6~T)xY3Bvmowo;(?gYvBro1!x'
    's7N&|<9Y_BN&0I@RO?4bvNg;ReDh|=9P%0y+WWC;F(1<a_OdH4?qx(A(p=CbRygcZI6b0=B=FtVFBsG=>_aK)n%!ms;0zuFdC>n4*8c%eO9KQH'
    '000080000XT#-$I6=w<n08JMF02lxO05CLPX>N0LVQyn(UuR`*WpZJ3Z*nehd5u`>ZreB({_m&YWHF%R&=)yvCL>1!3^L7NcY|rrrVA{*hCo|%'
    '!bZ2Dq{NvZ@4nw5B}YzDbON*%$#dhmA08YW{3dJ3M!&GCmbFUQM#)OAQpNskidwOIUFWK*2q0I|jJkDIY-*P2R8@6>jqzacN5P7+)|viG*1E_i'
    '>Q1JO`!s5!jLO%F$-KH(rW&&^x!x2eV;cz~57<wb+RAm!j75>@AW=r&L7=r<->7QN61CQuOe-dhVigW$s{g_{B)Tb@nw7Gubbih18&fpbH*BSI'
    'X&%@nEo40&e9Xbcs5`ChEzLBA7%Y<y>{{gtOcf9z-@0yO%4(I*@n2O}tf_FK^9NQv<bbI4nkCTKcyMrVFxZ$P1LOK8)hnj6vM@Ef#L^vX49MX!'
    'Rd;mWZZKJ~^Fg~Q&2=eFrNq~&$c2F>ifl0W?ZfA@Pyf8U`uOQ{^vKWSl{7r$!RXv8eJ*$^vsEIob74P*o;#tVveMYs`5i8(Jm9f&KU_>jupIq@'
    'pOQ!|xfn3~aU$wy4T0ym&xs>S#O|aiZ-`!|^GA2ebk0D>!7M}5BKcAC#GeKizy9~*m#b*u@e0ODxd_BNU+h*halE%Wp;e|5-DF%G?JwVnVA@~5'
    '7s2es+LBJ8LB++f2#$Np6A_&Bmcdlarv7pOx7u{B6xYSA%02Q^<%d=w_B%Rn_vT4tKgNm53ur*rg_+m)MYMruMpKJ%e}f=k$&a%rnua(#jDmSG'
    'nMAX_)Aw{rSl#h^d#oYL4^a>rso`e-AzmMhDU8Q|cV0=(LQa|&h>W5^lt_H%wK7&5^7k%aSZNS^HF!*H$Z+4XNc6R?t0<FO57G&e!Jp?%wo<0O'
    '92Uf?Fz}-3aOe;wlUFzQcOpBIxRFtHV{)Vp<2jNJrqb7W#7CTf-Tvv6sT5b_d|pKaE>~5D;*ZVOrm8(h_An59+REON_lVwMwFpNJWO>NP9P4%&'
    'E<ph_b?Fi2?t2U>*4#F+#1vk8wuW#T83TC_naQ09gi6cwEg$L7><Y;2$~3A&;58Qf705YK)-%k8R<D8nKn~r(<PBn@1F0X%RyLmibzb+CzAx4b'
    'SO9deboX)6WM$RfQ{`1-R4l8t){zzQTU1hA?O5^!KSWX(e=T(G^|ZS68In2MQfhFRhkW_1D<pdTOz^QsuqWj0TLK;;4ITDv>A2pCyB*)Lu2oif'
    'K4705|JRZA1(Zw5yr={J`uy<^hdD=BQJPNmTGz~m1Twu1IRshfNoyo?n0Z}$o!`Vd5f$o?$i$hbluATlfFaY?$xMD7xtu=!WPiL3FJ-CB?07_V'
    'WVF%n*U?=NJ`(m*_}Jn<wJ~soYy=|X^-ZDSri);9B4+Q8#rt5k^!@q8i{ly6<_R5KzBqVC8S$7-&Tw+JGdBqzMF%!b9ypol?;q?8cduDNb<?&6'
    'D7*>si_JMQXH8xeX@VbJ3tNNPZe6jpL5?N`%eqJL+USI`)LL2Rgdc$RN~OiUt-W<ovSMRDp=a=Eil!ohwozz}Hr~-&rN#QTiVzXr#qeq}LH6IB'
    'xwPvbhThrXQ7}Bi?<nvmlbL@S#M9}N{ypE9{?3q`2Ts(ho9EUCKD*IdYK?5QN0z0&f{X{@AsZwo<soO53Wlq-ay?37<bCesZArz{XGCX{t9iF!'
    'o2=-P>USSza^dcRmPVmPn4b0zPcJ4jRC_9{wr{$e%ue^{onBhxU0z4VweD{Hp^|WN<-sSfl{XW!pM8-*FaEriO|&@oP;!Tht6@Gln%VHmDY%|V'
    'EydNcbDb<g>8d1pzzCg{${Tzv+GCYEfY~bm@L2@Q4hp$(X9EXm0rb)`*Tme38i>rdDf`ExAEN1UhqO=lJ9vS^lP_Z9CxlFQAy=npOZ>d_(UHto'
    'uc6zc!A@#tSvl<6X?~{-b(3)`qJvrO!3=s=h^w?H$r;|lBM*6Nzw?x>cE(#CE}jJ%);9l=GVG?i8-ZCZ*#m2iu(iius+K!Cdt&uSbsGOJwYGzg'
    '9*4tTJ1cm`!%T31@(}-_V~vqu(22s4yUw=VxuBggp7L<d!Ntz{gv-N)4WO-t`6r%pgW-kmzu^jpfxq0tHXZgilxuJ89P8E9FTcUy$=x0a0<HTQ'
    '56=X@;^CEOn{`}^E@eCVOTo{1_{iNDgaX&5JO0#@(izkxnHUq6!j<iw;GMMlhn<*$Z_&GNwcun}9@76kx+^T>016=QrXoeTG@w4&UMzmTSO%>*'
    '@Y&x5?}@LkGcb1<OYnckNchUQjbJ*pTS)Hh7M8cNEahvc)}46Re)L#m5RLRrs_a!}9`?&Lr&0&aQMKk3MnGl#kjgH0RiB_G+75;V%}8y@j)_TZ'
    'OLp81%5hnsX?Te50{())u3JEVPBi+J!_t^z5G^Gdj)#$*K+B@C4gCJ>J$J*lGcmRM@IRWxpU<D`j;%Q`M53^V-W?V8rBq!cp`Xzx)=oCZuvP3B'
    '5r?{4>y)Nv^h{@dTi2<?3#!mLvkp9GsjO;yNP}{P>ZsO=Iwp68IePE5rRp?j_hVN$WAb8zI?6OA_%}4zx^<#x0)Ut<i&4>Q!?laZRxMO^f0~>K'
    '76=BH{CRRh9Yt5jZBl0K?3A`Caf5!6${gqzNV|p~R4kYy6`BIgS(;K8v#OxVuFTU|B6SY0c`2<{CeD=1sbdUzVKAN$qYMTqo7(n!%sQTJtAw5E'
    'ocD}w&}J8K4%L=g8vG#E?~N%|8a;D{hM1lbUh>R~xLAEvYjT^oF!AoGC5EjUA``<faBvz`o}T($1x9dhdKzs{qqFDseXISKFfOmUBzPLVXg(;V'
    '^p7ux7n64#z?<o@9ZOYe17WcXYgaRDN3R|T$$QIH#eP(Y7cL_HwnF^pzT;VzT^?C3AjGnrAnv37utVpVFaDQf)CAokQ66vV%?bDCt<q8qjKK0w'
    'qu}`H<XwATnjR2T7+an>@1~<}xFehQhtl3a8uYRDU}&P+fmKcBIYxU^+1O4wG#Y)A3{869Bjfk_E(<s9dy7M`3OYsUbFVz%(UIuhY{KKIXkTQ)'
    'VEX=PLCJX8pY@?PH)>@FF|Sos8Fi0j<6q4+0wk|5X=OZrUXEpw#IoJ?_-KSwVxvtPE{yuK(HKS|a{sr0ZT1&r1ezoSILjujquF$J90UQnKN*!{'
    '%bL)jKPPNa)Db=Od2;O7#bD>pX@8vE;@blbSX7p=P+RCWE^eI|UH>fe2hU<)R5FC)`)|AieNr3y23fF7Z^=K5DpP6SQW>g1ilno9!%W)u)OL2X'
    '_Nb!Ar(I~Z!=>=Lnbjw=c1cHh?)k3gp^k*JQ{)z7#GAvP`iH?>>m=InN7{IbAN%m(bk<JcT^#l1=l<L*$9t3We1kHhOhmew5Kz0(YW59f(x06{'
    'JqI}<`iFc>0n2@Vj0QIM_;$s8dU}NjN@k(^8Q&YI-^Od-52u3xEELDN%v2ml5szc?$T;S$i9SD6waPwhb?rG<^#}h4P)h>@6aWAK2mk;8AzZuD'
    'HA2?|004jq000aC001yGUvqD4c4cxdaCwbZO>f&c5WNS;e-M136v$d6ixvwPEU@UJ=N@_s41zL8HWP}}l2l?h$ba7<DJin!xT_06&If1Sycue-'
    'SbQ^W*L%pg78&e2V|~W62Dp>8f~>Q0BlR}xjFOu}RN`4}dR)yD*o-TcX`{LJsMm2n=}K_bVzIcsl5O&7w;i_*rh^A(^z~I^O`D<JPRTkOBtLLF'
    'NE*vGUK;I2+4tdKkngygTe=;;`}BE`d9bb2T(RB5q|jN@83$#CvCHN#-fyJCXc*{?GOo8U`7`PX#!yr*1xu+Pdt-<S8y!xUw_PLE<mo4bmD|HV'
    '(!$0Y8&w4~S<9u)i`Dg2hF^rp(h;ocZ@cYV(Edj}&x^TM#f4yeP{_%0DYf%lZ-A8k&;boFmKOf)@kT*^+8!>Oo8BW4erJppjt(B;5`4J4_#$Yi'
    'Xr&AnE)Qqb7*Az^BXS21s5f&{r5l4A454Ztg|vCvxOim=d+9tgkMjVYrQe-_GcPjkvS(u-2PnhW7$p$SkW3y##hXYrS*}3m;-1vtIlCq6g3{Z_'
    'a6J2kXJmc9yj_3A-8Ztn!KGt0w`4u)d?#y4Ur57SsSadCdMz7cTk=}WLP*Ja*&uIeisuiKh{IJCAS1`h1F4Q7EJqjRr`x;ob8&340qbcZ;0I<W'
    '2FjE>NrTxvF`bt!cF7Z0JuqdS0aGl`$@;DfvNu<t9Q-!bI5;ZZ{UT?Ajt%xvs(;><x2LJbE~M`pFaKZUD-&ZI)bn&4CB?Zbs=gE4Lq57;cq^8?'
    'MOxr_paz+V5HP8c$}9~anwCplQ0-tZ<QAOIPwy8!R}*|;bB-nP{Mkwm%){QN^hMuxE|2kJJOcZO-W4TIH6w5?Q_}n9FLIh~m{yw|Y#v!E6+;d`'
    'b2|;WC_Ax98Z?SNs$Pij0_{ekId5|u)A?A9Jc$Rc73Fju)4C6>^8|Y2VsQ$dGBkSR`!|ou%-y8e?+0Rzgn#EK((~o!CafjFSt)}#_Ck6GLUv@8'
    'pe6z94kF+qdLx(-B2-MLud~q<AD+HOEgn24&FN*~bIhTwK?t0~;W!@=K4vz-S8j=y9<*sCSIfwmFy$t7*EfyaQ%Vw_V)tgG0T4C1U4{;wVPL`a'
    '3K2M>`RZZ|5Zw6Q;Uo;8$wq=;TV-klO=^6Naf*=g80GL0Q$OGgmrp=eF9R=DNR@#DtDSts0@OGv@Hd5Rc{db)6$(AobtjAEyyC^Vn^IB8Y6P?#'
    'BgGov?P2r!{(U;%W(lB+eTM%!O~#n!Eii__GZr3u#>gr?`qx+g0Z>Z=1QY-O00;m803lq)V`1)Q2><{v761Sj0001EXk}w-UvO`1X=8a`W^ZzL'
    'VRB?HaCwDTTW{Mq7Je^~|G;Lj(8cmCJ6jCmut2ff00kz40uA=XFa%1XW7fKjL^XB>^WXP7BxOs9XEtaP@!WWL?&S6L^_Mb}wZyMd=SL>XG_P98'
    '1Z#EG$c)uhuF|8|vPSBzDOqx4byL;iNoZ9*F};&al}am-vrM(RQAwv&RkCf>Jc}lqU0+{cy;DV9HJXX$sTNHuPk^0hcezSV>+fw<o)(4ByQ_EG'
    'rYhLB5h+P+nZw;X023{{cSJSlA*?6)YS>TG%C4x7L|)beefae48{=%r?(W#nAFkeg`}*sb#~!f!<?7vkKL3WL0f*rYv0S~&<d)^tvuxsLsh)Pa'
    '^$RJ=;P&br!_QCbx2h>bu3liir0TRWPEloYWxlFHX$^~ZW!ckZ>`7LIgw;}}h02*~ds*oY)&ha9tQgg{WN+9$5sAu`KC%WUlnv0LWKGq<g@#<f'
    'XR6ffhsZlQv+_s_90y>lvV|Io7V!1GzYI1kWIhp2mJSaevOSovQ~4wfE?Pv>Wq;zcjP-uH+(1yjB3XMjXSA86-2+Pk?CN=^a>*W>P7Xxv*#r)F'
    'EqW$u3QymO#y%lQo$rG)rLo;<_Y;Y~$5H0~a@wzMf&r7-8om&ohKJc5_P$LTDfX7+1p?cyaQg-mqO};832U<E4`QFsUjk#SA7m`cusMg!Hm|BC'
    'hUc;_h5bd_M$f$oMU-%Y%;zT5BKrP^`Ly^n%6O)Jz;ga`WZ>=uX;ZZ=7hyI@!gQpU2-AtdI++vSH%luv2rV!PvtT}l@@GBMolN(>sw128Q7Rj)'
    'wkj1`_Ubm`nX7sRD`jzV)Ux%RI+@UdQ~J*GN@T4M!pP)$jMEFv?|ZsV<U_i_9wVuaJW*wau;;E&%-Wr}`PT=M9?W*~kf|rx>Rtyp)X~4^w9nd8'
    'W!>r6GI<*Y50Rd0@7~+2y{#xze)Kl)x!08n?kl`OFg8M=4E~pV`MGJT#`hkPhE)1c9+AWd%7!JBbx2y{d{I^=A1Ot1S$MspxZU&L-ey%J(PirZ'
    'b)1L>z(==!#5Yn}y5+B;NHXDVT*4^5L+LVB^PPW0j$#zoD&6Oj-;2DJ0TsBH!6_a%1?kJ$%jFN5x85dLWjZ!$@OvNSns8<rw_4WTW~Q_(VE$op'
    'sRBB$E%_m^k$#{^2XCuIqhmwjZ8j57JqDXI@9$j&cXANgFK;u-KUj?U4|g2yf%!7_@Nr@O_Bw_SoLie2aLW7Rq@ornY9J1D7TEs~>EnrXS2gOT'
    'DnV%wM%DFV!};R8=DbCZkeS~~?Hfq&7jo?}C=P4Mxu46@(NC9AI>G<&0X1hxn(1RLXL|%DN1%C^#geX$z7Pl4|BgQltL){7{8FOUsEo;jOgk+Q'
    'b<9|cneRRTH8m35_DB3<5rsCwT9L~(w&>o4J+48#l%0Hyef;yBYvep*FDoA^pRM<|iS)@06~^`~$*XkF+FGEy3-meYq^t6zJq;Bcf&U^=!%)di'
    'Hja#82?gVQ_!)r>%Jm|GYpJ<g?z+t5yyEm{rx5XrJ}Cu?9slFcbDuM6L?WfQ#>opwspxz%JPx%IZcn*3Jd@>SI#_OkkT^$SPCR#rH*7<nAOCrC'
    'd&!w;RbYlu<VIJJ)Qd1v4o)Z=_}UBJ$Te<&&gMk7=J%T58-8I@IdeNOA26&6bvRi%&edM}WYS=T9H**;?=wG{EJgLx(ev11PVnpCg|>$L_HF!c'
    'E2?8u<;R<wZG+Vby-qjW!0>TNO2gXotdhP~;B;`6=^bw=gjS5Yt&`bCw+6LYvF}`@=k-jq6lne_&@Rh8t9jy_n9d%4pU)pI^JLP-wy-)Iu3+;0'
    'GBMF**-U7EuoZ$YA}MBW2>plYcQo~f3o2S4o;cq)=lK@ipYZXhVwf<iysg=bJ5yf4Gou-a>J_aiMos|A!pk-6Q-f}Xu~(%o_P-9MT9KMSp<#E6'
    'kxOR7pf}Y3yPhE!4f!}5N7_nLT>BchUfynA2PStocsG*=9}K~Y3D<-ZsYSfRw4g9lu2?bz-#GAC-a$n#z&gT%A|m+6tO#M&V-`2t8-q<>nei2+'
    'IK&u+MXrw+{SFFK9LXFL?aS)99Mro0$7D#<n8vMYKQz0PRY@s_oi60dc`Is4i|C+?dT5T=*n((#18jn@@7fo_&*(Hc#RzhwL7{Z=$K<wFPq|^4'
    'pG)}=pI1}vTba&y;lMP(fD3($lO<p6Y&HIWCOIEz*i9xJLg(Wivr`l913d9BIWY*+@ZPtBOfb~$C-zNZN=BA3(Pc`rYHMzLnMA!WaIbEWBh2;U'
    '`R|=TULZwixSg@jbkQJIaP;DA`v+kLp<opnGb$!WM76mT+Br($FXc8`i)fDax)?F^8HsLyp8izGQoEa@;5oFwt)=$wBRf^wxuNKCt?FFKhQ`WZ'
    'mAobFhlp3CRxl;Wy>AKoac)3)n(UCoK4|Yu`=ohG1n;?-yWHF{UG|v7VZ^HlG{gDPr^<!Gb-3e4JHtlD-t%ITMB|K~j59q5{(h$EM=?5&^+Ma%'
    'tuEmZ5~foMhC}#v?`TjfP@sa~uPBpo9Wk_nn|kEyMWiu(jv6vCI#Wf1GB`eubJSL(x@!1xLJB17J;+w<clgC22rLYEIx0K$g8QccpPm`!W5L1v'
    '=FF2K5*5y4?-q+7ItkcJ{B^z9kmnb7HU8Nf0PZi6t%n1Dmmur(a;g`BDMxhP5ZC>Be$KYgAL|g-le2!d0@QYX>eV^NU6;H+g(!L=#Kh*_M|TP0'
    'Gv(l;&Hn+QOWuUa+m2@^V7igoh^dhJ3L{|IB8!lIee}3XeWuWlRf()EaaU8B>n{)~=!@>N11u)>;nkPBYjJd;#2Y<&x>wh1iyYs}hu7{4@@Ni$'
    '4bY|Ows?QB97bj`2;4J6Z01x$ZtZtTtRpqnKauWK5IyCX9P$C8OM*xwZIyRg#!sRip{8z!z&?7w#c^DULdG%fW^r5yRmO4u3Lt9UKUmH_HBTKC'
    '#jmt#{6W@jmCVhE;oH{+FY?@zY2=Y>@u%uEA%a_BMz~lwVZPyw%r%ByE1guJTMknDd_pV#6btl}$?ZE0A!cUF$b9yX0`yHA2ZM(L1GH+)Ds)NT'
    'J9v>qw3){huhZLKJo9$2y)|z$Sy$A)-7VTi$~+G98%X>gP)h>@6aWAK2mk;8AzU|Jq8J(l003zV000gE003reb!lW@VsCYBWG--dl~&7++cp&4'
    '4>13r%!Z_gR^{mfjU6tUqAm&qMSup~7=l1cw9Sk}sU+pd3G(l~Bt=`E%%G^eFdvuqdF~<a?(WuoUC+C=mgOm_dR`}e*9o0$+g?>PISMUzQdEgl'
    'iRM<e3M9Ce_Rt6`%k=K<?)FADU8`;K(X{IJW~bXG*=b%nVUvt|>v19BCRvX{9k+*CZllP1nBLyFUnO>lIP$vZR^W<TPLrmut?X(kv?0sen*=^9'
    '8)2A%qoTrJGCFgT8)SGbOkug+3tM;@l*c_Sjzaa~>2BEkfby?ol_*vVh5Z(pFM=syIh%N}$@10p!eY6&SNUpty?C#dc~BsC2@Y1)DBqwRZ)AN!'
    '`74HcC3mfEP||8==1t}X&I3+fF%>7<aT2t}PqjATb&az(Y<R;?2`EYidUCb;EIZ7{z_y^bSfHGc|Epm;)$rgn#N@kAb7@5KH`Gb|rgf_^`a?n0'
    'WR;XcTYyao^>YzaqT#Aanzj-(B0+&GuVA2eEX}VdpPRnH!|cU41_`-aEWwMHB%{BdL2r}|=KirK2GwWT3Py#gdHKjT`3jcKlOX6c%7AvY7g$XL'
    'z7&_?#l7=kyOGYu7(-WVxkmZrfT`O~OfcckaDQeFE?xv<zp#c6IHQeJctQQ?@9@LyqJYGBJSvB-HN6%rpmihf7x{b~=Fz8jyxCTK>Xgs?J&UJj'
    '*xQ*!7v>jh=e61FVPY3DI5{3=Cb$sC$^KPpE*kM-9>>?JLp@RsETk$73-d|!U5MmTwI~G(^Q+2xxu8}H+iMk~rke}cKr@}4?a|p;X?`K0PPY(+'
    'C;+{MXTp>3;)n^)Vy2YcDQ!DQy!<R8nL!2pJO~C(dD4wxE12Ll`|`NNwKNttyu-V?<(3|yV}UuOk;+)EN`a5miI7Cp(0N`6AHS8sQdzntqu7yL'
    '_k6(kBRx8lJD*Z%MPsnn^XL{aB!~i2(TE;8){jQ-X`}?|>Ow=>>2usmpC?@kbW6Sl$NW`e*am?AXR8FEGdB#;4G@KI^62a(f%n(kl#dV}GPVh4'
    'uaM`oW@$cyc2Xpd&@e0(3fDf=WLTbWo>&^6bLR;iGWwC1?1Kg<!Ton=D~8_9->!fEYyK9|F^=#@pC%nX2NJjw*%t(D4oTN&`F)mU6zyzVqvb-('
    '7e7$6kCWG5$I9*GAS$+5V`DWA3~|m5A!!W(*rF1ug<!Y^B3@*(+3QK-AkcJ}5*#gg=Qf})jnMI$eKEImL6*S_U>27$94B;*K^2*jIxX1s<?Us!'
    'yRnj`bq9GVp#vwp>LLufGbmZW)8tNN=MDkEpcq(Qxo#)VWIRIeKQzF3$Kn(U4)TS60C`V*JcL%#bTvP*vElq82`m9EQxu9fq9_<cMbU7niUN%U'
    'F_HlQzvJ2ndf>*rc&O`vAi+Bpchg_=9;%`2dpFaVM2VDFRl&zijHK#%i>N)p)#BbvWc7_m+uJ8Hqb|KS45Yn1Cl6h}0@~1)IhRt1dsmczU+e6z'
    'H2>thGpRS3YQd{wd$Phr-&}c_d-kP}naW@|K!a|dDz*k4>?IN%0g?7y<)Gqi6z0Gme*B4ziAuxN=_Tnw43*pqs2-t_><U@2099y5?ndr;HQ5F1'
    'K7qxdHDE@Rt?SiiqMrMFjNW~Mhpx|B8d3^84@8azM1?BbN~%4);Oy>aMBKx6xAeKF`liExE$|YW(lU2<{tHk`0|XQR000O8001Feh>s&p4GaJP'
    '<{tn66aWAKaBpdIb8l{6Wo~0^Z*z5WWiD`em04|X<2Dlh9w7gL-Qr-$mYq0l_j=i=xc1Nh1$yn`+TIt#5NL_EnaGk>q7plY`|tP6kb1M7Y|kGO'
    'lN=6*&%D#`-o3l8({x(osg4gqWpSEUb*Y5R5~21gu8mx!N)&lzR5C3}9n*k`*Lf-GOyl29JnJ;o*(Os}B}^^~d6->ZTweUXRbo{iR4L-T&WzBN'
    '&{?7ig+CbPYa!EA5Lav#iHdcl^Q@YQpE99jycI_8z#+}!$IA-?W_3}3SqZsHqQti+B~zTa1#5f8sx~6ajWEsG)kr+aw3f!PHkTJAC=+ZbRibe('
    'W|P&#{#lj@Uw&mth)X32fihpol}@!ei2MmcU`u(pyomG6=&a7`N?3GsW>kp-XM%2@=FgyYh}D&<M4qMKu&O|WlZkf~Gy+^+(9v`zE?5#o9RLK1'
    'Q5(8GiAI1CalX@ruJAF}RRu(L5-N}-SS1=b(NbO;x)xmqTQ^&bXW}=d_#hd_`L2-Jff(YF`5Kyg_wL>0h29l;X~1h!$g)!H#8y_@RIl3c1CDJ6'
    'J88C;7wa<LiFGMs#$33ydp99uCGH!dI*U!7r!7%h)=>=AD@Ra(Ax>+SKQjOJxUAk42jZ6%H2d*izy1*Y@yk!Yi%`tP-JSUA{pH1PAAjy9=HC+C'
    '<;CCIbG)70SNcVTzvP+n0h?MwUkql%+KUKMRe3ulGynGTLf`{{8f{n&J9EjM-S(^{fOD9wkfPL^9QapIKT|_9M(T9NU=!14r8iqsLDa>)H}{uz'
    'mfY+SRwYWAZIm|;#Mjq<d*2As+c%R1IhN;!i|KqR#)704SK`s{==B;5zq2b7G4FAr56J`(&T{b{Cv%_v&!;qVh4GE=5BGyRvlxSl5dY@d7k8qn'
    'ca32F(Sh_?l}bL^X_Z#0M^Q>$De-SOu==qq^U@prR<9EMq!VkuorA!ZO3aiaCy>dFOd}gH!hry|HHm1+tab@>c&_(6Zf)r5s>i`+Jv@^h92cja'
    '=dDI`pnzi;5nw&>?c}V;3(tvFDpQx4Td>ARCRfFX1d+Bz<x#*=4N#vT+`XH!Gr;)M3?UTGpGgD3z6b|;w4i-o!ti#==-460C{hq6an&B)2wN;w'
    'QK|~Dh6BAcHkPtDqoK&3W^gxE(t(}a)}<q)hr)`8Xco&t#%%g2;#!Is#xT4`s8)ev7uld_CwqSNYepHyKp-ts8^HsiG-(!2v?+CyhSo|}nq-c*'
    'IgJ4Wj1<9*Gej!)9PvB%!U}-2GS1?>I5Zk*!c>STGFu}Zx{J)Jtt?b`iNqWV6@sRQn&$6)Qp4abY`cQuNawm$o+h35HpmRzS0{)MAyba+S(ACU'
    'yprJA$h{z<;Fh;6do-#tR{R%L=9S0mJ%J(b`>%U`S{Ydy4vDye^$-^Qx+5XkA3DK#N6<)j?7}j6k}#mnk)V@#@NoMuvC>ZIBExO1IboY;c~2iE'
    '<c8Mg{Bg_pB*qMYKNnGyG3@x=A>T1hr=(8*18f&|{}K!yj)X2|$QXKuctY%g?tp+yETqXE)R-DD78Bf+^)+ele4+*)LH5eo-M|IGEpXy?F1Xfv'
    'l|<(p(UG2dWTU`Wed7Nx-S8E|eF)D1JChYzrFX_EH&SQe(0o88?eV<ZpFAw5Z+gNp+>_8Fw&T{keE;g|Jg^<0oKCC_2Atjl%635uq6-M6qOvMN'
    '3~s;5eFKk;@8Ro}geCh@`~ihaD5yp$C_dGQe8PreE`KP+?Q{Y*C<fC!f1Jv#l8G%YEnP;HXv57G*IbC0qvE@&QFMN)5m-6u%M?Wq>z4z5uh48Q'
    'K*dm2$f9>v5p^a(p2~Fqih$ce=-{0}6!wj>oj$_RArUo({iiks!zA*1+2+O_07oqwwt0L?sox^+NVYnXVH4|F%`Vh?Zu8X@7mfb7(`#@xn1a*l'
    'O-_ILlZ?{5ClVw6Igwy>uW?$v$>~_6*BEi(8F0y?T#Qo<jy-KtHF*?&t>+B2Z|9D+XzPNW_L>h19-c-v>yAxaJ8wyiisAduEo^+!V0}gFe>uNQ'
    '>KJVAIY9$*e|vA)UWv|kn<t(}qlVPZ@%f#J&JmT`QKLsffCTCI&}hhq1UcR7f?7X<on#F}$tUFXye?zZIM$D%HHz6LM}%M91YGz>sYa6-&fBJ='
    'l+U5vI71vsqSe75syXzNkQ%~Sn#-i}KpAlN7_Bj3!h1&)hsk2}kJ0kOHZS!{p3(4k4DCtx9)?A<lI3XWe;~WFQ$NeyDv_9Lt6-0FN$fX8Ek#L~'
    'ZG1PUf7o(AS}sOwxzp)kwEQ9*xd)38E%RY_;kC%iq4Cj)c3wF7+=z~t--R70cL1qbxVZ~0aChO&H-iT4w1@d4tDqcoupEJlnx#e=o~Jdbscm5p'
    'lq*0@bl!iigE4NzF9s3Hv5hhj6O5L;;NB39m)s5h+kr;HN(v4t1FDZpKMd(BZ}7W*(;K}gBS*n#uSfpd*ZC*RrZT8|MFQw5x{Q@VBw(8HqmD>&'
    '*Cv^GJL;s7*`br<i=HGXi+Zx49+S}=((sp?&q?%AWimAf@uXrZ{iwmG%rH2d0!qkg98?4`gf*x-t8hUS!5H26-XGfsuYGVJd0uou2I+)a24rf0'
    'X}Or+F8yV2Qe%FO#|?PkI|KeXCM1;QLtJ_stQj;iEe8ni@2<N&?G63gQ{;Z!7xvjG%d<>v&_q3{Mw<nrs$o|Rgw!U6^yo87<DECZyPLlc#vaKz'
    '=ugia-S(DEVho2Za6D$!jCuBm7<D3N_2CX2EB*0)a__DD@r&<v^4T)j2dm%(5}cO*^f}gNPo2T*I&xAWIdb6yPvuGjV8lwN9)*#y_cX2jt1e<#'
    'dFtS)F#$IAfdBTHekr~e?F$~i_)YWm8g*iZ%usQozRS@?kkfHRj9?Kz3hE)a=)2nKJ(7T$HSB&M9{k?QN#4Fw?o^`5V*?E1wB}dEIxFc7i)%|d'
    'AEjQMO0*`KDWUpVQ{QefZR$jYod&0!ekLs_V|uQd%&)Iodu+GT8xdCjYI7Mq%iMI&FXB5iN-(JRH*b5oebfM^%?qfE<9Y{)`KeLuW2NY+SCvMu'
    'HHTZeeN#DfPaGUP!>-|o+m`0IJQ@$pj{I?8r8aYe+#oD^j&tC};57IB54J$CmD!nRh;Xs|!0&^S(8j2%#&lPD_rqjx9ZUx;x%F0?Go86=B+}K5'
    'oocLkp{Mg@uV!izi1qSA*z0t!gW;W5H)DIq;NqYCOgnh#0`5Tn7*TNVf!bq!rYk*tjCivt<)FnGw7KQ*Xj~YVWtcbs0JkZz^82BcfjfKiHD^BZ'
    '97<ZY^0IFkXPzjSaL}zz!+~s*BaJLh+TBE@MnbDLeCXxWeHkh?bK&VIH1XzsXzD#%VlwOzIS#Kr54rW@TMi4*@U_1B?S}f~>4zCCu7m649dqHY'
    'x39c;{^Wj+fvjkg5llx%44vCGujev8TJL<ZA*oE+0nYf0y$9G~gHoFpidiL})JsIau%NiBP{j4?Y;N`|4mp)9OL_2`2b0@dQeeQ3ZnlsMJ2C9)'
    'X?f6oT>0)m<;PNPo<b6wzW8n96vj<`7`p#$3=6gzhD9xY2eNO&fFIa}P7%$*p#4a6Y(Pi(9unw;ihQU>qDG{UH0muOwQ?C8p;blk9J=3_W_Czz'
    'gg@J=eWEw0Gd=&z<sGo+_xDgAbS$4^3Td}_5{|kb`63G^HP`O#A!?p@bVi*8r=6&Ke;%D-YZC-%Bh7u+1Jh`${Xnj`2~g2S7Eym`O0=iE5?vLk'
    'JcJ8wu$ZC!24>4(XbNOWk&6Xwe)erk2)~M=OoAW^!%+m!(^(XaoI}eZY<>rveP3>B6!qpKjmkEA!HN^~>Tb~+u|7uur%w9S&i`;iVgY=crc~4>'
    '^=V!?Z#uQNbfmD)0Bx?UQ-dDu4C5*Pgf->JcV-W|U3XBqsY2|wZ7hx2D`yq!ksE1RnDLzh{%Y@LzdQK(`$@RvS$oUbGolw7IJGw(H_=JGD=N>P'
    '6KMX?JiPG(mBl%gYG`N8`r9U;!7_0#OS~94yWnQ|e^5&U1QY-O00;m803lqQ4>U~a1ONbW3;+NX0001RZ*p{DVr*q!V`yb#YhPn*X)bViomNYa'
    '+cprs>sPS6NJ_M7QnW!}fQPp00x6ng(WJd>7X&TQHnWnbkdz-V_P=+Alw|p_ZBZR;ayY|zeKSK!>CbCfJQ6_~;nYSFBW+hXq79G=UAL8VvLtpb'
    '4E#9>1mPqRE1?<-Y>gzUX*-uwN+VUb+BhQ2sujk{VZRo3U8%*e{bF@9tZU)c(bDLew6Fpu(jVO6LBB?=OI67zy8Hd(PruFI^LMv|k@)V__ix|C'
    'QB=w$=^FL5lZgUeo6aHvpY9wxJo)7k+<BDyY$K`;4JMv1u;Hhcc#H=ibR^?vgtC(SiGp)uv`Oe~*H)^)DE#{A;|H=-vMLEBFY$_Wl!c4#f$+e*'
    'PER({b;hd*HXA9*1pV#}Mw)7XUzLfMN{^;on(;1h1|yoTUP$Au2$JDKT`-JxUTINUuPR5Se6e@ZCTXS@Uu5BUE0nQ(t@R@dam;-Fc%dQ3qH(OZ'
    'Djm&Sss=)MVI{;-S>=U_{xn;Ha+ea(l%&xi<GHfWTyWjh54s8b#CD5XS*vst{G{nW>P{+UT~?~XrDsYI5eNdzx#!LOF9hZ4Mg9sRD=^FxPA~Hp'
    '28Zy@U{g<k9Hi6i!#-rch6+lcR5lFU8)6Vjp<8%>ftS4S)!7$<-*`Tdvuvod{719uYT39u+?k}5wlJzidB!;?<UAdva#5CC^a2UJxfwjY!4jj{'
    'ghDg7ZzaQ0%#8fnDQE%gvl-BJ^){=k4i*0&SttzXBooP=mwE00NnHA<^+6R|Ci1~xjxGSg!HA7a0tc*tV=(LN5K=Ajpw<I48FoiL1V{pEGT5iS'
    'Ee<Sl2jBw0OpxUbl>xMW09K%@%B^p09&m1r{S{N$<JOt|QP=~E`KExnrohI+xsJ(yE1mhSg$jq(EuiuEYM+!$saDcD*7xTen*4V^yg_GAx<s0<'
    '<u0%$N7=0cr-sg)f0l?)VfMF>=)!5UhsX&F8v5<2o#0Yz0nN4G8)>kd<FOD!BH~gO3J>h$1VR`OBj}9W8oj7w%~g3kNH41t6o=^LE9sJR8`5uB'
    'ypT<?u7!Eb2Tl3rb^MI#i~ENU*e7Zx#(|2-5IbcXVH^^HydmsY9J!wDVJ1x4<T$cH7to;ng3o0b+C-I5ddlr5m>97!#6JwM`$<9`u7&jsq9b?T'
    'Izc;fjO737(R*~GS&f31ARay}bZi>Qh`IFJ*ayM^{&Spz@r95_F-YdRl}!?F;|$WTOVG&T&Mn`@9>w@5@N=~6>UQE9(1G7}2KtgMlw!XKm=Kw$'
    'D!t{6Xu|%~)bPGyzLk%C<%|P61nVDSr_(49r{m~ATVbs%=`5T*ofjH*(<I#KVK(rm(Aum|%0lbvG9OoR0nvqWaWI>zFpJ>Hu@dlTZ1k8Qdexc3'
    'ix**)(PJ^t*|8KddWL>F3)m0-$Xy{@N9O(yVE|bH+T?xI>lvdFQt_-d-=yhmNe@0ga95gh$XP8pf0~g45T0nz?c~m}G5xlW<!Rz^vYqEWgDEdC'
    '*VdVfaWk12!#sfj2i2I@j{x8#Y;3sLPZ|!dv*Q3A!8?iv1n-_lF#hCQgO3t)>1F&EbUc4qYZOdiB%VA~UZKIk+xs}gHGT-FdmTk^HUx|@$~nGg'
    'IH$Ad2%b-S3+-pVQ!eqZoivU922e`_1QY-O00;m803lqvX9YbJ1ONbG3IG5U0001Rbz*F3V_|e@Z*E^>Xk}w-E^v8`R!eW=HW0q&S8#oy1Sr~e'
    'u?<?My7Yy%r#)<YF${qcM==vg6i6yrr|5t03?H_XS67F`<UBa@eKSLDHk+Rh(B3h@?A#2>Igo5Js#W6+n{=<*W5JZOOtc3D_b9v<{S2%zqP+vh'
    '#3+Nf?=OQoo2Lm3YxF$Ia<kc7sA1B^u|`<9`gqY9J+Ka~ozkOaQTSWjNXiFc54~#A^46lrTTa4}AlZGwWe_+RrcU*cB%gu)3v>KM8EBn0$K>ph'
    '9DAFVGOt6}b*IgPFf!S<0Ts*QemcbrY7~8axIM*i4@PxIQpL?WtS&AjbQo-Vmrdf>Yaxp}HOhQ@!SFNSW;3#XIQkxh<6Dvy9L82l#GP+>0PB)M'
    '<pr0*3BC<`Wpnk>D?&!nvem<6z}nL}Kje8S!7FfKTcvpZZwO}|eL%uFBy)h##c))|&U?Fa82fkCDv+S<6A;P*`<p7^S7Wrv_+O(%-VqKepHK%U'
    'Ke@L{fr6~gnZ!Vs$NOaW1(un@pHO`^GXxJo*;GDnS_Fr>xy^!t5f4>VTFA5W$;G!HzVTn45+AioeoN3D)8@3C#~Dp(if6suV&TpMikwjWTcG?g'
    '`Ygy=V_jJFct%GUr#dY9h)ygC%ph>(%P&)-bz*Fxrm`=r?q_Neze?Oq74^VcGryJ<wM<C`VKX(A2867eqXV1e;Xu38@GjQw*Cy937+2XHr~j%`'
    'Ei%LR3B(Kqc)XjfubHTW0NwPu!Ddk-_6<V8J&rp*fD?h{9X|!GBpKT$J12DMLu>L)D%0$0dk`PKyCSPNF3Pa;EaCD1U!=ML>u~WlVXZbaE?5eJ'
    'HQ1Uo3-N5*>IouW56T^0m@!#Sb6^w$oR8^rPgUzNCP{vsxUYifJr6Ze;#vG;mXyi|qa4IsVhbZm!G!N4oso%!V3(%LzN$D*CK}JjQ4dP=mqh)d'
    'oqc;!!C`NnXBfg*q#*K@uIiHdyNU=|dwLn#-~arHog;W}APx&`OeJU0GpVe&F^~XGU$2XUs^W1wt|zAkEGd5r)xCZIgTvw#vA>BHH3a<|5On~u'
    'L2xg}>G26R6yJ#}T9h8ZYyUIQ<KT<Sd`HQ7m~iI!Iu%kXYAKAU>t}_-1TB!WBF)B%&#wFaNy>?ec=IfID9FLvWKefVm;nEbF5PPBlJlB;?>i}B'
    '7DeZ73SORUe+|c<!e~QodvWwn1DXm*@?vUyCC~BnX9UNI@|;-<+t&y1`a#1Y>#Iv3OHYuj*LhW)R#+~0!C-f*d!UMm5#>L=t`dV=dO4_dwuH^n'
    'UNnCCLVY8q`epmeWq|)P#X{BrtN36$&ES0f1epX~jC@PiY?0s%Np6voHQ?KWDqf0p`$`J<@c0i<O9KQH000080000XTw*+72IdI>0C*Yz01p5F'
    '0CZ(?ZE0>{Y+q<<VlHrbrC3{U+c*|}&#&NQA0*k56Q|Rn$c_d(w_;|om??IOeK8DymS~%aZX-&L-Cw`o;YF9&NxN9L2t=O4!*l0HUSD7TB$`%k'
    'PpsVww(atqrB&I=va323)s0LA`}LncvZuW$8E36%3R&`;HR2%3PB68vns&>vOe&VkQt)PRb@d6d%B~Pt4&Fb0{)Nf16}yJFvMO2KRCT3<g1lib'
    'R#*9{tP08V1*7!`tlmn|Ty?~1mO|K%qA67?WQnz6yOpUFWvf_Qu}#&L8Iu^0!i`We>#(4LAO>w4m?#TzMVd4R5IDHC;w4OJE6{VW<!ZrxuNY6$'
    'uHos4aizMV)_Qa7(6T>M`SC>7La%Ibb$xw(C5swfV7%GYyivl9_gw9BxpBh>Rh3uUrYhJLl1ZXsmh{0+U^n)`@^od|R#o2f<V}~PJlzXJFL=9m'
    'q_iqFX12yGwseG#7+zgnWnv3T!wUh^l}}8;{T0J6<1J^gR&9}2JTt^aBY2jy;@JA4Osh<myV&d6ZS+1;a_0ph({?6XENSBpffkkWny0cog$yYn'
    'Kf{<<i(h#^dF#-Ae)86uS#FtMRxR8p5lvpE!XMTnLIJCqULyN0X16rq1k+fHaX-+E{14uG<!yN(^OLt`-^9%8O1Z6?!W(%0#fweGL4H|Gooskx'
    'IfhxqbD@$JVHRydxunb<E34P~vM^gJuPwCEpkKqK66`-b@5C=nQ#HQ#X^&(}b(Nx=T7hsQo2h!>yj?DaqJ-H(wN)u}Zd=P)CJGEa6D3p8G5g?8'
    'EHy-<;fVTKv~bjFY3YcXW%+Ih&dkVs-2(B2&Oy1r^Cy0CO~k1yumqb7Ds7-ratEbuozhM){25KSmWB%&7X0Ynx*R-8Z4!%^3h>8mF|)Q!f=E9&'
    'k)aAp7*_6vJY{pX3{1!y(RNLFUIAgRwaYmw9UXxg^OuldH^;Oy1LgXUzSMmvuH<JC|Bj#rx{h`GLa)^QFhLh+<k8R2TZOP$^f&e!IvT29@uG$|'
    'cZ{R?+!!8)@}W*Yw9yS$2*BpV#1T!1iCmH%Bz<9wtDY43)|g7pco>{vg_0|V1TY!&0Dl{`hRlGd1+QUr=C7z}+4UiNq$sts*`skx#M)psv(yMg'
    '+V=7JwsYtI=f62y!A<@ni_zL%Sse5x$uF2x%R@zGkp(Nc#{Zs#qM+>69QPA-Od<Tx$aas;D^ptye<CDZ&YNi{nK~gJg*WvUHX`32*^O0!ls#%?'
    '4Rz4tVr1rHBdoTPTF=A%ndb^;-^0Ydi8>EPov4_dj4B~J(Vm}W?OTS>sWvT+RkLy`-LLi9#+kAHQqDgKx!bqOM?n>oEB6z@zN9+S=>!HD%=9NQ'
    'MiPZ(2y?wK2qtDdi@fa;k5PeTC;}4q80ajsXQ%-#zN)$=Mb?^z5i$oURG;!jLwgDX3DpE7SXrBdqmx>tvOX;wEE0}aRrx_A@=#wsQ$qqmv~$(+'
    'JkhNr9CyIcDQ}cC22*JDVeO9=23H0Gz_4bod^(qsTx?;_fqJ(ZWzLREI?m1fiUJt9!F{wGa^<hCY5@xznu%fYBF&K-ei4z3;Ksk3k$2(d<tWol'
    'B*EMyE2Afw8O;1;G!==dVm6(cYrzn?SQ~?Ojm*r}XnqO~6cp9ofqk&hYDTqgQ%ZF?)p;KVAFc`6>Na#oH3mk*V=xq>i@-X(*pDazqTN?n?EU=5'
    '$M<jFc!*<L<?)?}mTyAzXMDdg-)$nGTuesvhc5LOquN4sX)2T=bYW*s3$^F9prY>2rui}im@R!R<qTZ>yDKT!rX5)+z$A+AY`Q3*b^-~@+u3Y+'
    'HwKECOj}=;b=M}?_3rJv*n-@J8QQEf0CIC`h4O=7u@}co?f^~v;M_rdJmRx5irw*`6^ixWa{>C86Io&sGNvq|?(f_))60SdSM8}5z6aX7Z@pjv'
    'pG(qc41E?)Xx73YUyX?~l&;ceIFt}nUAQQy*!M#GyY~X*-2@@ONB=gxLSJ7_eXB67gXcCFFBW$3HRYUD=`+x7rBD6t(g*A-ZyYp(KL5way$0}p'
    'BjHGn?UsP4?r#J#hAUlfzdhf|Nz-)srWG|Y*H;Fkw`J>RH1}|ipyKfF2&(Ig!SYUn-z9wyrA~xf`e~w01d|p7KEbA^jT+yx+b`G(iRdsR<1$oJ'
    'spvvy%`+*foJrFR9aN_hwX6X}WGG*%Z(g2!;y47~#O18FMH8PF0r6_9j)8;IWL4jw4yIWh=-ci1HAW71W2~m8p}VWK65x}?mjP*MIQAL|p0{2@'
    '%`1@UoIL`!TdfFO-L69$9DP8C+5(~96Hp_*s}Gytdr4AobpKych-Z^m=?Etd+76z=U9};jHS4VG=k;5}fRdd=pqr7$r;y7egTY)YE%#pkotN|F'
    '6n$yoJ#JQA;XloeTK<!<iqMzENC~8c_WTZROh#+YflMn9ruA_C=GBvELe^o2MjH`6H{`<o=L}lXp}Q()K94rR&0a6#;l}BwjaaEQp@*;^5PEn9'
    ';!zihfV<o09H?q_oj)Q9Jr23Q8})~2<dvSbPfTJW#sZqvDLPsldwQ;@Q*wSuLz1p>2X4YqLB&C8n3?Zcajx@uiTzY{d8R8BCrA!hsas};(*zeY'
    'u$LmUcg3nk<pB|Ezzis&@9b-Die>3^UKR7>Q1hhCRPp{zY?7!h#-r4~o0VtbrJwq%;|+CclY|^~hCjgBYg=SGxdymihL6u6w@wrsjR&-g!yqYJ'
    'y&xi5hEV0A7-x+OIhFOyXn5m)3z!LzI&3vvKS?19rW1CSNEFwBI4T)7#}PWCwOZIfLPIhntkk0H`<S49q8p;?Qn%|B^53?p@tx)zW?eYL!_g7+'
    '0vfxF3tq=#4yoGbBl`yYv62dSgPvAL2*teB3{N@XrFYss>u?hTppg*cU4nu3q)E&xY&^!YuVKXUT$U~vI7RotM29CvP5CAS^SlCVoAT&5jd}L+'
    'f@^5M?3BRmGCjR2-LmivE)pFO<&M{*J@zspt~2@e$vnxVs&jsd?M-7OcrpPU*914wkCLPWP)rhPoL+)cSe8lRnF8i@>|Ul9KQue+QMMmx)cApA'
    'Snw=MxTX1?xme+nlI|-6U&SlWUVVXj4X|}jhG%Paj$$dHk(l0}U*H>Z_bZsAXn=tf_$>#tkKZou>{5C$erct}lf$xiU$LkWbQ`~*S+i3y_|5w_'
    'jr<;F(`aE_7stKBMsG;=^+5A!H--9h@I+`yF2(h5{D_9S7(cXXC1ZQjcv<Ywnw*wq<+Q(#2rpcN3^9~t1~0{TL3noc8B8@dFydc%&(fMw=f6-('
    '0Rj{N6aWAK2mk;8AzWOVhZ=MX001f*000>P0000000000004ji00000Ffw0lVRUF^ZDDk2V_|GxZEs{{Y%X+Vcu-3L0u%rg000080000XT#-$I'
    '6=w<n08JMF02lxO00000000000Du9j3jhExG+$|Mb97;DV`X1wWo~71VRUbDE^v8JO928D02BZK00;m803lqv(=|fZ0{{Sk2><{L0000000000'
    '0001h0Z0}A05COQb8l>RWpXZXc~DCM0u%rg000080000XT*hNz?q&%905BE+02crN00000000000Du8W8UO%eXk}w-UvO`1X=8a`W^ZzLVRB?H'
    'aCuNm0Rj{N6aWAK2mk;8AzU|Jq8J(l003zV000gE0000000000004ji<Rbt8W^8q7WM5)$b#7!XaCuNm0Rj{N6aWAK2mk;8AzX-$BTWqq008D6'
    '000yK0000000000004jiDk%T}aBpdIb8l{6Wo~0^Z*z5WWiD`eP)h*<6aW+e000O8001FeoDVci=>z}(aSQ+e6#xJL0000000000fB|VW003}r'
    'a&%#0Y-L|#Xk}w-Ut?@(E^v8JO928D02BZK00;m803lqvX9YbJ1ONbG3IG5U00000000000001h0fjmM0C06;Y-wX*bZKvHUt?%xV{0yOc~DCM'
    '0u%rg000080000XTw*+72IdI>0C*Yz01p5F00000000000Du9@J^%o8WpZt4ZeeU+Xli0EaCuNm1qJ{B000R92>?t2007=d00000'
)
DIGEST = '90d46b15b182b0a059a87858d628a780f1e904b6fb7b9a0858bf0efd7fe5485f'
import json
from decimal import Decimal

def public_bytes(source, removal):
    """Drop only specified construction evidence; preserve every input number exactly."""
    data=json.loads(source,parse_float=Decimal)
    changed=False
    for key in removal:
        parts=key.lstrip('/').replace('/','.').split('.')
        obj=data
        for part in parts[:-1]:
            obj=obj.get(part) if isinstance(obj,dict) else None
        if isinstance(obj,dict) and parts[-1] in obj:
            del obj[parts[-1]]
            changed=True
    if not changed:return source
    def encode(v):
        if isinstance(v,Decimal):
            if not v.is_finite():raise ValueError("Nonfinite model input")
            return str(v)
        if isinstance(v,dict):return '{'+','.join(json.dumps(k,ensure_ascii=False)+':'+encode(x) for k,x in v.items())+'}'
        if isinstance(v,list):return '['+','.join(encode(x) for x in v)+']'
        return json.dumps(v,ensure_ascii=False,allow_nan=False)
    return (encode(data)+'\n').encode('utf8')


def runtime(target):
    raw = base64.b85decode(ARCHIVE)
    if hashlib.sha256(raw).hexdigest() != DIGEST:
        raise ValueError("Runtime bundle checksum mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as files:
        for item in files.infolist():
            path = target / item.filename
            if not path.resolve().is_relative_to(target):
                raise ValueError("Invalid runtime path")
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(files.read(item))

def checked_process(root, entry, arguments, timeout=None):
    command = [sys.executable, "-B", str(root / entry), *map(str, arguments)]
    subprocess.run(command, cwd=root, check=True, timeout=timeout, env={**os.environ, "PYTHONUTF8":"1"})

def fill(pattern, fields):
    return [str(value).format(**fields) for value in pattern]

def main():
    p = argparse.ArgumentParser(description=__doc__)
    modes = p.add_mutually_exclusive_group()
    modes.add_argument("--solve", action="store_true")
    modes.add_argument("--check", action="store_true")
    p.add_argument("--out", "--output-dir", dest="out", type=Path, help="New directory for generated graded inputs")
    p.add_argument("--scale", choices=["small","medium","large","all"], default="all")
    p.add_argument("--instance", "--instance-file", type=Path)
    p.add_argument("--solution", type=Path)
    p.add_argument("--output", type=Path)
    p.add_argument("--seed", type=int, help="Generator seed when supported by this paper")
    p.add_argument("--time-limit", type=float, default=3600.0)
    args=p.parse_args()
    if not 0 < args.time_limit <= 3600:
        p.error("time-limit must be in (0, 3600]")
    if args.solve or args.check:
        if not args.instance or not args.instance.is_file():
            p.error("Supply an existing --instance")
        if args.check and (not args.solution or not args.solution.is_file()):
            p.error("Supply an existing --solution")
        if args.solve and not args.output:
            p.error("Supply --output for the result")
    elif not args.out or args.out.exists():
        p.error("Supply a new --out directory for the generated input set")
    if args.output and args.output.exists():
        p.error("Output file already exists")
    with tempfile.TemporaryDirectory(prefix="benchmark-") as temporary:
        root=Path(temporary).resolve()
        runtime(root)
        if args.check:
            arguments = ["--instance-file", args.instance.resolve(),"--solution",args.solution.resolve()]
            if args.output:
                arguments.extend(["--output",args.output.resolve()])
            checked_process(root,"portable_check_cli.py",arguments)
        elif args.solve:
            target = args.output.resolve()
            target.parent.mkdir(parents=True,exist_ok=True)
            fields={"instance":args.instance.resolve(),"output":target,"time_limit":int(args.time_limit) if args.time_limit.is_integer() else args.time_limit}
            checked_process(root,"05_solver.py",fill(CONFIG["solve"],fields),timeout=args.time_limit)
            if not target.is_file():
                raise ValueError("Solver produced no solution file")
        else:
            intermediate=root/"generated"
            seed=CONFIG["seed"] if args.seed is None else args.seed
            cmd=list(CONFIG["generate"])
            if "--seed" in cmd:
                cmd[cmd.index("--seed")+1]=str(seed)
            elif args.seed is not None and args.seed!=CONFIG["seed"]:
                p.error("This generator has fixed published parameters")
            checked_process(root,"04_instance_generator.py",fill(cmd,{"output_dir":intermediate,"output":intermediate,"seed":seed}))
            out=args.out.resolve()
            out.parent.mkdir(parents=True,exist_ok=True)
            with tempfile.TemporaryDirectory(dir=out.parent,prefix="benchmark-inputs-") as stage:
                staged=Path(stage)/"data_instances"
                for tier,count in (("small",3),("medium",4),("large",3)):
                    if args.scale not in (tier,"all"):
                        continue
                    for k in range(1,count+1):
                        key=f"{tier}_{k:02}"
                        matches=[f for f in (intermediate/"instances"/tier/f"{key}.json",intermediate/tier/f"{key}.json",intermediate/f"{key}.json") if f.is_file()]
                        if len(matches)!=1:
                            raise ValueError(f"Expected one generated mathematical input for {key}")
                        target=staged/tier/f"I{k:03}"/"instance.json"
                        target.parent.mkdir(parents=True)
                        target.write_bytes(public_bytes(matches[0].read_bytes(),CONFIG["remove"]))
                staged.rename(out)

if __name__=="__main__":
    main()
