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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}', '--time-limit', '{time_limit}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '20261118'], 'seed': 20261118, 'remove': ['metadata.generation_validation']}
ARCHIVE = (
    'P)h>@6aWAK2mk;8Azae&x^_kh005d6000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*yrSY2=1Iud>Nui#VGzLkSIz1Rg>WPxt8#a>|VMRM20'
    'K17Z|OSH{a5*?9B?FjnsduB*|C2p}#mP`&goSAdxP;qLKDp!R|GHGosOQ(}eHIulq>L8PEa;IvU+g!SRgkO8gHxa!!V=_CMcAv{~r;F=_E>`tU'
    'nOwQ@gc%!!f9rOeW-^JbN}M*uFZJ&q{}j0{bS{rV7f%>A<w+!_aHYxKi`&v{GL?(z)#b0VZYA|tNixSDy4bGk_@MC+-|8k7v8@j4`i|bo$<3Cw'
    'XfTuCHuXOnj5cwmw(cHt^L6d67tKSxY(A~s1Fcl*-QKM(C$W>e8vDXl73pBp<z9({$#ilOvPea$tt<7WqCp``C2Y0%it`C)gu~QSZE-*vwLHI6'
    'G(YiwY*c2xUkX~%R8EzcooGudY0K6!&9$`}Q5eK0>>f|a-`NMAsEY#T$=>KhwZ>nKE*zH3Y2O24DK|RP?j&+0Z3S23>0La#6#r8EJdD`&@MXP>'
    'XOZ}>-JX}-n^Hf+MTGi*(^!>acOEH>;~-s9j;l?V=Fj?wNvU*_L(oq1vCK`XGO?G42I?p?JLGs52`M;kiUORJ%Bi{2dB1r)UB)~0xFFAbKr;%A'
    'MWmmUD0zLEv5%&7Vq+?798bT*Gj@TtGG$63GuB~XLkn%$PfizX`+&#O<N7U4AX7id*E(h)mPH$5ieVMc-cRED$(Lx;RpACT_fWrSqWBSIl!`BZ'
    'e~U+Y+VB%SPOwEp=DN6l8+}=!t~=W%ngq+&Lop67i(RH3c`Q!kp&vyVuYAF(a$ezFh+mc>zW&&#lX%J@MDz<&<}%aIKAr#R(kHGi7h;2A7dF8-'
    'Y;kmkvM=02sdJ9H^>Ly@M0ENY!=X*Zhc-w<z*yw{T)Mbmsme80^?B;%AP$AYhRXW=fzAUJdf5INQ3y%qbhPg!VI;|_RHZ1-&!)tIo^V1u^re4n'
    'C>T`A)>LJp{sIT#F4aI=v<Modx3^f=_jc7>WA8;2XQ^>EI<D=kP3vf)!yLE1^3!X)HN6R5ubLTW>{gZ9P#RL8*-|><>HQ*Fu5geN$p%|IAtX#M'
    '0UeZK*l<GIHJ1c#3K48llZz*bQXwjdr#EYdwUGai6l~!az?f^zdH`hV2^gjL2D88*sgPTuElv@ahV#*L=p({xM~g<FyR9il+kY#}_g8fBu_wK*'
    '2)vW6KU-|CJ(+nD(ZwD+IdZ5s-pX8O%#(ZR&>yfRT8l+OE%`={5{=B}DVU|OzPx-*@Putuc%J5jAM|xxAAOgI9Kn<`(on)IO2ckXh(Oz<fRtVF'
    'O9NCd$lxM&>gZ}ZvScS5inxg``f-q%K>2bH>L4vnet7T?BP^Z-M=svKW`u{@%@^o#rr2>alVxeX_v4eHD=A8+qz-J+_Caa~_;kUCyTal8Mzwo`'
    '7KzPTn22=d{XLx>n~c15<52>^e6eZ}^tFp7VKYP$e|k=wbaSt#X^$yPpPl8#2Y2aPbQ|)I7ESiC(&afO1J#AzON`*lm@&~MyDg1?jDY_Z5u^j!'
    '9$HYFMa4^y1KRISa_^BjdJPwUU#~i_nD<D@WFL^>m+iQP5Vm*~u(t>o!H21;o$!di#FqbhJR29XNEMb=UJY1@_Su$RzYxGaVF(#`<WCUvMSu?+'
    'X8lEnK);7RQQ3(RaSKF{l8Rdi=3(}J@{_c;u1-WKLpp-YGST#q@&gq72GiOl&L@9~8C>OY*IlVspPL(+VdcZYia=4Dv2N~LOrNh%Kh)${qZK<#'
    'dJarNED}+|Uh6wb`G9M@E^FHd_*d$JDwBS@ZuXM;0`pUMwyo3*nue8ATVx0Dt1n^Rzn5UXZ=qjPhMw1NdMqLm$LVwQw(CsK>-me(`CwQ)59G_A'
    'y^`pemL)`~GTGtjCHX;9Uku1#a}VC1qc&FSH{#7b9_BavGUNd!olnzaL?kn?ou>2SjO?bzd5Q;~7Ru~~$_vGHas4UY=v_8F4hOjIB5FApD`%t4'
    'UQoviFt&GsSr39v^r9_0YM%$#s{$csi{J@^YLwU;&nBU7`hJ$vWvkdpu+Q*T00uj&)`7paYyit3l_>LI8juj0-mb7COBQ!jsGWEkbT@Lplh~pE'
    'T?!ILwgNxN@hu^u()JW#$^ukUlLO84j%a8|GpJYUzQh}0b*q>SU-{rY#sOaI_rW0|GTgJ;fzXyX4d}`2G_<HlGD9Ao7dbdcr|)ha?t<KD#V09+'
    'BmwS8wJ@~rIBB1Q9z3tZTXoojz!Yj8M2^f+UlqljPCSr_+fsfLztf_#>q%hDyZ0?t%2J-1I%_6(!^V6z(`TxpAsqZ5F<gHxTnxtd2{P)g#P<l#'
    '3OBwgfPp<~S+xT`9cp|@q<i5=Q4x>-zmBuP_-;4Ag9QN-sz}cQRGkXASud&JxI(%2QZ~A~*yt|KZ0v>Rn8IJAB(zZ|T)ye`Z3rs(zeuuE=-9^t'
    '=}^>Y#JCA3i@L4nBnP6Oq52#@p3mFGPZIaA9H(x5N1VF4pzOV3(U;TWT&JR=L>S?jq+(}yb)FHC;#3FlA`$?VC&*3<h3^f6lOy3c8iuIJmhFdz'
    '--_|wYOwHplsjk?$K99UMtI1q5j(nLGN>3Q?uBPBli$#ZJ)+36pg+RVTM0a<i)L6BAue4j90q4K`NPo7Y(V@a9XG8KH*YC(ka!A?&cSSa?;Q1n'
    'f8Y{hx%fCLD#HN45|qijm0`G-S6TRA@^6*rQY^&uus>Pmz}uV8Py@IU{*AuT?6D7dLts1{lq~u7xKzo$;MpG!<hDMFzh2TJu(RUbyZQXxuk;-S'
    '1(@l;<It*=KS0G_c=BAO8d(9Z!!?c@B7f_M@eahZ^cgBa*7LDC5<hfb>4L})CO^>n%O7a{<;YqL%H3<4Pv?Xu$xhM`G*|~Gn^#jfx4$_Sxwt|i'
    '414-6MjC6V7l%?mToHy}E&QjVAN7vz8`@Y!g)f7FIorgK*<*t%KQ%g3OotBfwZgq^ODXf!L(MFR)K0Q|Aa$TEYgX!@X^)upV<X=RO6bz?Nryh^'
    '!W$g$1ZL9792K=IWuDXegL?FS`}4GbaPtrq|6Py5M>`+F2LXn2SL%bc2pmK_{deO30Z>Z=1QY-O00;m803lo#X5V~N2LJ%65C8xe0000mG+$|M'
    'b97;DV`X1wWo~71VRUbDE^v8;S6Of4wi<o+uOM<!NXpQPm04?#0u;ra;=UEF{gfI6ZBaHGZ9__l-N66-9xn1onRsd>wzz!z`4(MWUH!_dOlG_l'
    'q*1bzt$Y+yEIHYUN+{meYC)=+)J==ie|RhFiqwiIkqafNtsuHCI<u?e$>h(vQ`nMK)3ut^RdJk?C0)@CJ+K)qI|5;3Ul*CIc5GYgHcevk3+XCI'
    'Rhk#Yk>rAFxhceC3zjXf+Ubfkbs@J$OMKpKc)KSBe<E9<TA3fAWF<;ySqZJllWg~O*OH1WRX;)6q}_|&2$A(1VF)iba@WcBNVI5mOqQgT(1ma%'
    'dKVazxBFUd1#G;!x|-ywE=jKV*4j;E+0?2fU;KtUHu@EE(;xnh<-|X8wQIQ2g8r@RiYk~@my^lzfB*gC&-6LaCHxS~!}s(9{TR`p6q)QwY$P+9'
    '+|uM7O+H||02kqR&0lnyWFm*y?L+uAnk&(Esv^%p)s-%c!Tf7{UeF*DRb9%eKN&0?qeos?Sg<oJLIaCvJ|Xy+8(+f*arA5Rc}&fPdu*;3Tx*2I'
    'xHNo>(sZcCSoFz8wLLZ>e7qmrT1P~}vsF7fA5xBQyga;{o%PDoJ~A&v(C;|*dgtFfm8N4ND=i=T%ib9AS$OZ~R)?kYOR&U&O$Cz)X$bd4BnJW?'
    'U<3(+6+E-SKQaa1Wfw$|CHE>>7c56MFYnUCKCJF$_IKldXP?sp{#X5??D~b};?x<Y;R|QJb|Fm@tByC#XSFfK!e!IRB4g4fC-NlJLS*Uf?Dj*F'
    'B%eG;RJBVT+T%a$kG&Nw&Q$6Bda*0&4KKhc6Nl6V(KyK@CEeFb{$n!^3Yc_>Wh+V@4nSz`T3Wg^w}g+J2zy$Z3~rmx>Ki<uVC)h-y#GLdw(0hs'
    '-p<w$9Udk0mcCs_(PHyDsXeFf>BkFnBk_R3>iP$4-kCB$KhdAT3|T&+{SW!gR;U7|B1P@*qo{zvBgNyk=u7}np>0(bRo2u9u|`1`sJFH>Y4L(1'
    ';P*M*2s8kAveSZa)Z7yF997fS&#nX{0Ta@PZ8|8Esw+f1;@FqTG&~zQi|F||q3;H(x1&`ux_28z_d{^}^nSfK%;3CU!U#HVJY4&afi%j{GMFzZ'
    'Qf+SQ<SH^L=bkr_OFg$b%p#kEZdG<zjnZMB&=Gs{L8WfFkrT|HgWfqzX2CoUo(+Ca?AhuzpWU92;u@VOm|I{6ddmweZm*Zu%Qv5{p`%HSU~ay@'
    'mt>`#`*Sc48r}%?HeuobS1=cE=0XC8Z2K0^9uqH@@q^SL^jFawYb8q9Ch}ZvB``D~ue+)Zeyjy<GT$-q2nYO&&dh-v8hkO(6~w2fEkEauLwX%d'
    'H|m6&DC{_*gl?6zVJB@3jJk$S$xg|P65Tbn({8y!%%E3mdwo$qO?{?J&zS;VJFtl_S!lH3>c~uFSuT}{{!(><1{gBTu)&;c*m7WPxR=^+jZDF9'
    'iOI7gL2zW9S=-#k*{%(In<2A2)g>KzNtkzn`TcXyPeCjbCAfN+4iXG_Z4|O$BaQ9;Jeii=%_=(4OAJ=8k~yOFzo_QsHcyAB!cTB{hBC97BCqb!'
    '*#cqNXz{g!-~AC5ywC`^*a};!oH{Z2)$3=+C{6YpV8B>J5Q&`$C@BR;AMg{UnbmND*>8t5(icP7>naY7*rK5MT((v&ufrAmV>|~zKBlbR{EeG{'
    'A_Jm?Vm4l9iq&<=58(zaCAuIHLun=)>J36nU1$v$ly^Kcb_Da;XSC=QoL_4Te71prqTVrcWmtHSvuN_BG!?CE3QT7fTG(FRy;721B%Y~_7X9pu'
    'es*pX-on01^dR?oc9og4IS!7P2n9xxM^m57ozn%|eQo(cO&QiZc+&J1h6etGtYyd(2{Kn&fCW>%B)nrxy$+XelIZ5<_LAgn-I&_4+zZpdl<+NZ'
    '>gya*-r7*Lmi^687BS^fQxqAL52GcjPEIljh+;16iel=ZG1UNpKw(mn<8?)w`tn<c<dLMTGf_A`ad0}FMoM0qtNYQ@LBY*;9+IEaA=Jig4T9XX'
    'c5XiF`wK;RJ))GkovGaH>E1c|mx>nyl9ltFjNI03W^Kh(oRYvh_aif2V!om=o9H^|<)x_?LPUYsd?ONv7Qe!jI94>lSl50)j5#n`WnpN$<|}PA'
    'Hm_6xwH}Rz^Xi#}omNW#xt|)Fw0|Fqe^EP(i&gu(S*b8uG%?RI#{G5}Os9CM#4I!g9s+8H>D0W~QH4SVgk-77hu6q#H+KX`AqpKhGWgqoyx?gQ'
    'TO|w`CR#W8$4(rBxVU`4cZfS+sjVO?(8OC-Kcrt!MMX3omMdNg>j)F#m*Y8)?dUz6n+wD#9ZI}0Y!>doOFs*Ac82co#)yjICuIP!Ikw;*nmEK+'
    'S2o(ho0<q!FgSV>{8a@}EUGP#69!$Ie==`6fCpoS4`YA`V<tk31#=gv$^QXRO9KQH000080000XT#ToLAtV?80K-TC01N;C05COQb8l>RWpXZX'
    'dF4E7bK5wQ-~B5%*{UPyK#JweB{Nd!I#1TwNnPTk5_#%&by^lBLK0(&WcaY<r2OBn9{>pI;bi7^x3213i6a4xMx)Vh0D1K2(aR`{lQ^oSBRA2!'
    'cB;H7=h7)<+|27F&zwbGIz?2-^65Z0m+!_-<ou;6^I77|qWQJV;{MUmM;bJAiq&0}%%jvPiou{aICaJ=nU`|?bmSC+pPVKB^Rx3tuGdlZ<CACb'
    '_4Gu;JntXDCuh;5sk2I|Ixp{fMV=<}yC>0lmMoj3zH=&BS58z)r^)84C|k<7ug6!=nMznelsS1(C+jFZ;_=WDJGXgR)xCLCNhghNokf|ioqCnS'
    'SHwATvK$zYFJ+cDl@rS~j#-vT>?D<wtP22yg+6-p=!ixx%80nbeP!*uQVrZ)MD;37X1en|d_7X1qjFh9WhKQbst`tes`5+#xl*hV?CAZwH?Lp*'
    'H9UVge*Nw;aM#hsD@u8j09_%FQHOaM%hKsNrj@A`&P>)(2%LzLEXkJMR=@9$oJ9gmaGFY1&L%t&>&88LdvSglzP=n^eE9AB&BwrHkR+R@O$=aP'
    'WSNhgyk5!jHbLIWMcvB_nLR0!<q8;@B4^yAqj?%tmGeQe{JcrlN$q`TGF;e2S>~lbECAprmJ7#_7|xn_DQj;Lr6~$i@buZqi9bAY;7745uY`j*'
    's4bRJoF<tJ@~SVho21OMK8|;Pxww4!>)Z1W{~3OK_vW{Y@Xr_Le}41&^1}5Q*TM|N?Yzu0IV@$}lpx(|YJxL_1?wd97HJ-}wE2R+Yeaqz$?D@T'
    '&o|Q;3@?I{VHqLE#sHBwH8H_+UuRVvWuRbHp591@832;EikhkhM*4~nBF<ntI#P`L+$5#+@@uh{RTV9zX4V4a7npUe=KL*68)mzw0U1GrG8(1c'
    'jT)#iCRL&c^KL|(%xj;N22=w;gW#*1HERi@^U@V=3`znFqHp)Y{h*M7&=gIrQC4hE(mTftePR#fg%;v-a5J&6PX&Cn;ie-^V|`ahukcABvzq9m'
    'rq7+G&u1qVNqgsZ*1&7f791m&vIG&cdqK&PI=PXG#6_TW+XHHSL(ZaakOx6Qb1(W9o*?+V!y7#@Sy$ZckrqSRo&w~|+xS{GZLSYD?R4E8fFA4X'
    'y+Q;Q#sjM!ZS6BL4BJ_6#;)IC9`;P2b$S*IggZ9$MusVxXNoyDC}>si6$MX;7U8&_`s6sS0p9W4E0CHQ`~{-}zrpPI_Z_kr%>>}4XD397Zkd^u'
    'lNW(*L^RX(D~#HPfGN5F!hK(&O~NI_IjWTd#xW(LjneJq(JD`4v{iGky?fc!0hk8JxnH@-!6qEQMzNRWC3vOeiv-Ed2VGq^tQR)b78^uo^}=2$'
    '?fE*7Wg5oGQdYIS_0*0#q&CLhmoe<d&fbWvCEwd*DzDYAR?+FdKl9Le_2Xt;R36PEDlppNwY;l>aoI>wNf1Sp%PQ~yv2cgLLa^O)0QTIbUi^gL'
    'S8}81_O&CqK;xmp3T68jP8fnUti#X)PrndjaV2KrSQxK>c3mwRe-NlY7WB^*|1%3{(1^a6ary%{p9f#>`O`1($zVgSWyrM>!wzpC#*a^}$;^by'
    'CMsjkA4S2}Z0OA%Xa4cklT2j2!SL$71CAI!wHUMBslY!2e;7?ZO#}G#crZOS#s|KMf&T<h!Y6-s;`2!cgB0cX`Rk`)I~ax@BibiK()QfFfye;q'
    'z2P*k0&!Vu1TWKJ97;C29ppQkWAupY9NO|MnS1_O2VD84ZiwL0MnhDT)T_0ulQ|)2{o-88SjH5dMMY8O8;I*_G@w<J)=GnrV2piOEHdzoQD%{?'
    '^?L9k$X*0271~}PsA{_s;G99LAmmeFBRIrbdjYk6gb&cQvo;w1p7<R>*<$UMoM=A6j=>JYro6Do(2ej*&tkTeTHAFIJI||1mPmsNFwPr@YD*%N'
    'Y;_4sf`B%soto!25IVB`vzVtAq1Xp;W0Kv-3?uMuUjE5>g?b>D5n0j>s53bcS73?L5;pt}1GqH72=Xkj!TLM<V)wRt@xGKjj&x0@5(jNgomt*w'
    'v9&*nT`FR331ihq0a3Eit{hSUvurSS2iN_O40Q(T1w1TZ^Bj^c_Ln`(Mh;7w!vRS<L7<Qg!K$vSVB%RaC<Z+o_JkpP;i-A;##Vl0TFI_pMq*YO'
    'DVz!;ccV{1CO5VBX`gU|!9seYR*u<n`P(wz<<qQU8Sg;hPnwHWf;gsv5smapp~qV#v_!Cj@F~rGADe`SZTQtRPdj*bmx@2vysGQgBl4=y(q^<M'
    'Ao6;;y~Egu>l+c7*V7%m5A4h;VS@D+OPk4}1$9%T((__bu#tujNEo3cCjJnd_&Z`*HEXZ1;Tao5?gNhFp+7#}4?&g!fgsWG3JA7#fm*?h*t%Hq'
    'iz>9MgFLWxCtArizelk)-=|E=?=aNa@y71m7%ejWN>^CA4D3HiBaj560g8kko2lc?V<v?{2L<!k%Z|CRr#r!)qoDf!F-~DHf459;j2v(89Yi7)'
    '1th5y&?9A8@7h<CwDaN)*U>DM)po?djx?Bn4#(hms;I;-hhr+<e^}Mwz^c>1`1=qU$Sn50x@~0vq%`>gq5Uv}m=*{P=S^MY;1DZ!IH5eN>w*u3'
    'L{qV&-qw#hiz*pbbw0oDpk-&hi<B_lch_Jz^Q~o^Z&Uuq=|<9j`9l;d8DYi?Lp#?esHQ==2ZZGq$Au{dc~sUB;Fk4r0!SUy7C(CQ=n?{xvdNqr'
    '%?72)T#10Fr71Cs0%uNH1lXIt2_GFo4FRackfsI%a|{f}eXP-u(9}^`%Q)B$N=KYGY);4&1y-uOn*~}lcM?CVU1g{3YO((CUT4eY7PSg{+!m(B'
    'XBM*kA@Z->X~G|{zKdkp02(W9?wP5;j_0??z!B$uI!rf32WAfe2UectF=I?xq!{?PU7A1I1U#;<Jlk0F(H~Jls=JriqdK-_MZ+kQ;g9qfOTp{%'
    'Zb<cxWFBzcjnH!^@}a1mcYqK2ZYl6J(3p&vni#k3<SF<Ci>>{nT3|*AV$P8ME*evdspczCOGsc<F}z3ht)8xX^i+<oisHSS0c5-Am>RG+?!|wd'
    'zZ{3}-j83uJ%588s3~QrfB}F<hqbC@hfl-jAx#kK3EWnr-6a*^!;GTva1J{TlYrb&l_}&(0B7j#aJMcX+<f*)&S@;o;SR|VFpKS8YH>AFECOyo'
    '@M!zo;a3+~m_(^nomL1pe%A`QEDAUVR2l>pA}X%H3|+PIry(8ygz5kwZ0&1E3}vx%hn*t1vhXI`afjWaws31jE6;zwMU|1vhY7QSp71l1Q#A!v'
    'sl%iSVH?%yf!;(MP=R4mBvU=aP-5o1x2SRFn93~@v}8z&5(<5)5*E=C$4&+VF*p^2pTyv2ae5+7Pp86#xn&73dNWMCs%KVv=`R01M!V+W0RSdN'
    'e;<eI#uxC{-Qo-AmO=Nfs6%iK>n4ptP@k~Ds=vZaJI1UHE7*9T7+F}}$T*xqQ%AJ*pd^bWx;r2;1Xl2>fl;9`kpyUSN2XB$(}tDAtpG-BoA#bE'
    'S@*hJuBImA6>?1KNj{DE2P*f6i;wTFKD@jL-@JbNdi+PV`=C;TQ>;*cK$aBo!p(9JhLUy$CToasMKep2YGpWQ`DB=^hKYd_(QTL(?4r3qFD%#9'
    '`eb#c<~(mtf+F;K0QCi3a($ckD4e3hG>8^pY0folL`4Av`s6!@)Atm<q{b_&V;x>=apy#pvn;sIjt6I^UBUh3!!JkF+dA!L$7Q1zb%Mb8dAJ>>'
    '@Z!^`T<&K9bHHMNeVQ_GUIc&`em%DkZ=bKY7n=ekKf&Tk23aELVXe+Boj30tWg#j@dH4#@)~hmamMiD^H(W9I-hzh*9`!G>8&9r_`i?5AK5|ZG'
    'H!WrGrC-VVJw!@t&wU5sZd1QXqopgXgpq(yNvuFxPw*BUh3BqOuCis6%GQS1%&S}hSOWM<G?07ghU?VSCqk<Jc!lMlDi}Nf0{o{?C)ha|+}@hK'
    '<6nV-B(o$<>br5C1_Rmq`7rQ1J{q=RJHV(j8CIvcRs<#z1X}ug>J%u~0ppJ1__wI^(phjKnwg4Nu6%!I(4qmkl)IyLAq~h&@**BhcNQpecEJCH'
    '$KYDp9L{ujXRWiFc`g@VXA{^|Dk|*3LWLA%zERO(!~4#8?Z^a=fI)s@R(sU<R#Gt7zN;LNxc&}KJVX!hSU^H*Lr#cH1b<30CH<7o^!ZT3qdZlg'
    '=DY~5?swO#QhYkbI1yL=kfxbn+ipQ-2D!|9WmogfeqgPG5BmWV;@I72{K1ou@7c9|JBMS>0@}ZxK11dM`QI^|2hJer@1W=r+5?z)*%Jnx28d`c'
    '9NN3H!TyEs;&~jfdO)J7E*^Z>(yR?*e8cU9vTlHg^K`V8do&1k3<49X3qP=7FdadiQPF5P10!_37ZCA*)_e<}!by-^h#IoJZ{$JvRTAjJBv9f%'
    '@o2RAc5u`owlIGOy;b5LD;5!^>0|D(+G(CWywiuxgt2S($~>=mW5?iP)m?|piNDY6f|q%xQv?qO3UJf?x34cD{Q29(z7cdEC;1|`$~TERwd{YS'
    'Q0j*O@u(yT3*VHdF+iTa%$uy<-JE?68ACU13io>DIN>BPs%tz6jvS6aA)zKpo3+~|RBj4bu8iBO02Db)b`q&+_b$U>sLmCK9j-((b)MP>M#I{a'
    'a%nPr{|p@0^J5I-2Lge&`}g=ObzEc$28vrR_w%QUmZg-+g`lzL+hIU5c+U-6?=2>oVA@I!c@dY*8cb#-T+WChF2k8V7W8U=#j0hV9>FZJ;%}2y'
    '??<2{0RSPS)@Mg;fXh)UNP#-O;!3!qBA$H?u{t!9vIu-ri_#&$BD0DUNpnx_DNXX+S)xxy-ZJO3^x^fn_TCyNid0D|fKL+3WE@^c@j9s>@B#O$'
    'vj}~0uJ7I-+2Q};2>78S0FM^eh#qN7FjJ$uefAAK6qeZ?SdUxbU;}a}&+yVup5fK8YCG_c$}+lZ<NZaG&Fef*%{{ubY#{Z4Y|I`6D#fWnW~B<%'
    '9P)&IMah5$oL6PIj_NYm{Ly3sJ0Hq59*)&9z^VdTW1oI|t||3paWa=%or%r>FeKmU6O$8V8p_oHtYqo;cj4}9P4wufl+5ev%U58i$A7iY^&t!2'
    'K!B35gKD*!zUs0xq1Y(|(^xYf$N|JFX(iA=z;7PYnF*QDC$)$P)E^PkbQ6yAN6ZgBGg78T`u+%bv4<q|+!bEA-~%)hZ*r{ptvHinOn=`U4}B@('
    'Ka5~v@uUJ@#@9{E(v_9*cCH^#U`la-@OQ#iI+<kRCsyEEL`jJ!h>7?lwBP4YVgq5s9sJhU5w}`*d_FEI5gVLPD$gW6oX_V&D58dH{^ITc5FKIN'
    'O}BR*`-MYbeUbtqrL#o3KT9hlUI|_oA%gvjQpja>Tx<Af=U$+EV06?!`WkD?+4Lq2jD(w<YowDb)73e5V`S|$P>|ROAexHFV7f2tp`&9BrAR?w'
    '(F6Eim$c5Fi$$`LvEZ%Tk`4pN0UMZwty8gwauUi#_ACy6z66~xd@IC*Mc`ne*2_!y@+~N}Ra5=pcx!}SgVstOy^|yW_rCa3m29w75M=jQl$d50'
    '?1y{i3iOl{0-x?KfJH#4fS8tX>`h?3$7oEr)%T}j>)sCP8{I!Z&eP6yr^nmRf-XL{BqUQ|K7V?E6dHR>gAF}t&IDl}s5CaM5^f^EEfTx&JI~Mw'
    '+mT^<z<JPmL(j{KepIoCAbaZzt3?}EyNyjS5LK<BLIz}n!Swo~^%K6|uk(2|S275JS^x;h?Ryr~2s$Q6=u{Pf{t*?eQMXf7nOreYJqK!Bpd2yR'
    'xl|2HfV~4<sx0@1O&q9lE3Nv0(^OnH{KdkL#Xp4$J-5~REnF2uixLN5kk#^h=AOAC#v{qV{Wx$RM8TwourGmk-lrh%ysvhcKNU6X%J<an-pYEF'
    '$N!g0ce}9v%2adVzQS1eyHd<dr<TIu3cthoi}Tf{>;C^w;(5tjFeGj#oqPhL(lvc}v^V3#_X?g#I)iS`X{DUOPR6OTl(y&cZwK;F{4ul!olKNB'
    'GHCNqb%ay$^A`oI9>W~Qu407XpPi=S&jXoi@UKl&eU+%TO2kLVmC8@~)DE)CW(KANRe_uwz^^g*3YAu|3+X%^!n5ONKMLmyzOth8{%_`#2cLBz'
    ';42fOezqQIyz(|()!XdVv2kE7_>ZoF&-_XPulV~T$TIbJyv*;9HYcWm?)s~zGJKbc`7yDIETGitTpd2C^JRVEO74emPrR)mGz-X72&<V%%s;L$'
    'rr4Zt55`BOTsCP`3doxqdL`z3NeZuX!NWc(v5@KfZXFfgXQA*+wy$PQADbTQW)-y3d=vK^n4wdJ_Mr`3<w)mi@7TMs-@>%HpGAmu`Byz<!N*W0'
    'n*~F1Y@twTeN+S*_{y9So*qN{S#WxM{OsxOyDL{$Nc1IU8jg3F<_W5qxy=JT&wgz00~tBr9|YSF{62*qQ-J2U{ttnRb?&%ch4hNAb7O&(DokK5'
    '^mhiymbCs5*bKy4JH#LsFr$HO_#qhYS#+{{!C5h&C6m@dcdsxoqOfS9xw~#4;^jaGI*Bz(`qg8`J!2qU+drnx>nIKQRVd1Ma6--e`XtsV7ab@>'
    'cd`^&Hv#4%z*wB%n+*G1NgXX^z(PNP3}-s(9C2x~&`5AefwFI<9W;OhS=Am8tb4>omVVDVKZBt9Ry_mB*wvu@tYEr9nZ6&ft$>G-ra52Rz%IHU'
    '(5$@^%p)opmGhNi3N49q`YMSbh{c4*^?QR(?#C!RjnY4(@SDl@AJ8x=H{?x?sLk6ARrGBqs3AqD@MRN{db^UP^wcF`*kPVzqNlb3BjxGr^=VlY'
    '2Bp7OKTVOL<Azy-0{ukU?oyIz%3I{X`m<+0ss~f($@=K{VA{%KM37q0RYmtj@{<eEPH`8!iXgeh+-!DNW0ec?v{>?stEieMiMw6i*he4cAm9>b'
    '&0+x}LNg;0HFryz!o0^sOh~Kfr5ZgjXBX}3JO=6Ai9d0}c{~^x{K7RQ4A4Prvpd!K;$%;o-j?02GceQ#1JivHrG$uI2tq)bLpGkYwhYikb9|1D'
    'C4;iWD2Kxv5~J40Sqs|=SIjj;t&O4l+(fCOS193lNaz)baf16(arlBaO!=Iqjiwy?PMM_*Xd52~7Qbx~rkxwMmh&;XKdd3lF*6EP*i4&qW*5s)'
    'iGyIUb=*o9^Ad2>dceQYhZndjTa_?;du`NHkE4<Ul_P~^Fu3$af?CQ#Mnqr4M%zeE$8J46^@W+nD*T|YM38y2#)lFuNY8vU!0?SNh&7X<#P@rI'
    'YNEckwV+JihT7qEmu6t?(hF4&w+!xtCZ3WFHG?c>X!ppQX&`!fY6Ho1*sTYH4m-Wl7c!M~An}2S?-PV&C?Gn#pcCnkPa9hC={|HtbUGUN&WJ_W'
    ';hyzbC~}nH+|76Xmt=Elf`tuF*^eU7|A9mQyj()4kYNc5vM$db6?keNMylC!dp&)X-4(Q(`2Ro%eZP^-;hsS`6}o=c5KJt4RBKVgC@lxBEh2nW'
    'ME|YAo?+n7disR{j{{*dqwtdcC<=-`Ef)t?s;E*%w?Wj`i|gYKhRWBBFmDOySuobxDu|+P+biAbk(2dKz<MPR_1iC<*8)-BzK72-9A5$NT$HE!'
    'p`PNv-B0U3YT&d;9U@PIVC#;ydEm`a_FC2vesjgwd!L*5>NwxFc6~sgiWJYc4q9FNS|ZQd89EIP-_car?@n>e=9OiCHU529NvBpF&#b<CQFR*Z'
    'y{QVEP`6d}eP>lHz?0>|{g<$`b1Pg$7`uGc06HHI4pbG?yS6{b5A@}!1Uk2|hh#R~BO9gM$T{E7ona9cVuNY$)dj5x`Le#groZ*D9@WNv7cX2z'
    'l)g@VU>w>DF9d4}#x3+as@cKEr<zfpjZOcyM84Pbq^*6@ucQyQx`EJzVn+@xMM4+1gH!*p``;N}2-W7CpY+@I{^a{)gARmFj}m<4pG6?sA;5$o'
    '%6%BRDiHd3SJiTTu}Nx=jk16AKTt~p1QY-O00;m803lpI$3n@N4FCZDA^-p!0001KZe(R}Wo~3;ZggK|cwu97Ut?%xV{2t{E^v9ZTHSBkMiPJb'
    'U$ICZNZFKZCAjt=nE{-(!3Br5K_mAbbONy=SJGPiGMBWa1o_|ZH~T@6lAK;2Y9tc5J3BKw-#e>UuU>t~6Hy9$<TWdsN(>WTbM_=Exssw{tD<7{'
    'MzBPxI4zV&*lZ(;N@Q<XEUFqnF|P$%@l2-s(Z$72g-|RnY9_O?sA|1-$>S|3FrX^RT4wUIV9&DNFwRtwg4Bq8z=8uK>7FecnI`H&6-^Zj78ha#'
    'N)mI5E%&Ufilm8a6|i_C;;qtTR!y2Rwa=DCDq~jC=l(k7&#dOlRH)#>!j@9R;#n#&Ol2;3#WI=8tjWNEcx-qoYYAw^!7+CK%&TOmnoNOxxt2Lk'
    'Sqb43$wgc!aMOTeBciy-6Ra%=B;$}xzUHZ5;9$f)nSEH<{lHXHmMO^Sh3m9f^7P`ls8l_Sxe}}rv^}7j0zj&RIua+|IOQ^9bpg;Jr12yG$hEkM'
    '!06)Dt5+ARs>s-?;u@238hLLA%yh}?O)8ge@*`f&L|mk)=&ww~iZ^MU$hf|+L%dp-yiy|Aa7B262UX-j1}p&-EiNvwhUG#eez6TQp%h<>!Q_JB'
    'Pp<SvitVK0PzL*hr;Yfzs*1{YfO>VsYyZiv(U|IeDKNqy7h**#N(llA!!KUmWCBZy$_qT$QUT@ax37Ws^RC2>V8UVt5fEadtYZ0qac^Kq1WEWb'
    '@1R)(c<o|ZOb=}2nhlv7F7!~+8%o~Z1m1`I31)RdH!dK=oNU_Cehi&*e6TSvbo|Fr%S`Y%>TrVnYPi6=&$Y#1YbTqUR-$gIoIPq`7ESFx4kmW2'
    'E3HYFOmDxF9?`Exr`nf%iWNa66s#h+gxYt}243>H$ivtF_+G!O8sQ;&l1kPp9N*BNwu~r69H_%L-{0I=-PYCK@fDq7@8CYcs}YW}0_IfYGWG{o'
    '2MR{8Vi$|DX8ys(f`5y>d6+?I=IK*ilpktgL>T-Ar(31Pvz{9;u9!H;t>g-^(3`yHDU9C}1mjIqUHJm)a8a&`VxFeTo4^LvO;s#qJ7C55S9h8S'
    'o>0`XGMk08a_-G~Mmg(Q;OuQUKA7Olvt~8B4ZD=QKXizR_1+OwY~Z!iT7V)E$yEC+XIYVml)&mrYJ;^Fd><@>-A#}+p-+CRx!W!VI*n|>67#)#'
    'IOY=nchL<#v&I`(j_%*yXoi>e`{p*>;s3pR$r`)_-p7jcDiQILBI7{$B#V@HcsK~c2xn8I31V?X@!DJTz4Ht}NaFgJ8DccVvIZYZG4`A>nJ^M1'
    'at#55HuR0uhQsQ8ih!e}$x7va*-oqkx&oMC+b2Q@`dkdY1`6>t+KRmjXH_EtB@k%I0afS&I`AeC+(_gxG~s(qz4|A;Z^X`U<#%LZ3~TNw7+c0^'
    'hp=BHu{YzPjz~inG=@g&Lz}RNPh(Gu$sv$=+0>ENePnh^$d2R@c>k#ih>nr~$kni^6dQ*b=P)Qq`CZm~E6eZLCzyAmu8l)6Bsrvgq!nmaK&a%5'
    '0_6Z%T|)qH!yaPsL>OZ+(&(OeC3Uh79n0+qJj9d)VLLSU%m}7<0&iEm>dm%;-r^ukvt;g7q67_W#+V)n)h6FJ5mh1)@;0=!kCsU2aN;7~MoykB'
    ';%}qr6co`TEv7(El>;mTqA;9LEmR;&_VEl(88(SUQ-I_90Ego=Dk@=bQBhG9Gi2>(0tx3y0JE=o1a9DHFi!ty9<B?Op==@LC<bc|v@QQw<aNa<'
    'J3|7FQNsZAs^UtPFR_^ko=5OcQ6XR{&90#!^Ehp=m?5qfQ&vDs6;*L86{~t!pme-Ofwn;frR&s}xNxY?@KNeQF?5{N&Tbyfct>mPlx95@xo_4Y'
    'Bh$;Hdzl5^FH$LrB=CQ+13Ro0=FkOK4Q+Y23%`7wzN3%0LB_<lHXVA>^AtyNiX#=z*TNqMv#ZxO860BYQ98U0UD`Mb^90C{kcwyRn=Z&(R_KpA'
    'x{mh4f%b45<Q>w+|Bzq9``%a^`OK<^E4@rZULNY5Z7?2O`^&5CptqRM9~Pm8J+L&-7a<_?!R7sRKE0z?K7B`DUmhkc!UrI{q~+Hd_8jw9<H3tU'
    '9d~wC29Kf9?>rxl7s2D<xs!EEa%QVqmsXF`&3TY8%n#M$<DX+W4+1QK_fvyY1s%xrVXG3_t?}ZZ4#FktB9YBad96k8L?S4y3j&}lB-N&ig|)$#'
    ';13ZFuzgc>WWqW0bTwW;A1`QPVe0snP&g-*o`KiEf%hIUc4#XA>)M@DB2EUY6}*+{vy4e=o!x8RPPPKU-eCuZ**|6V-12v3`L{X$@etOBbUgiw'
    'Y+I4eZ$QZuN^S)97}|0PPVMvCSaZOGn0WXsOSd*~E5?(>U=T3x7ib(uL7Z82T+jzh98OYEpO7caD8`<sFl)Eostv{ON2834?-7|f$~2ijVQUnE'
    'UF@|usQ_+|JNqE(xEv0L8MZg6H^^#K8HFtgY`g^%sJ=TeIU=lo0F*`pvabQc?e;Ghx7lsjzQI5byS24G<;s1~(l~IgkLzH3cb0Lx+V|UlbTbIr'
    '=P{%{=&sp8ac)fwCl<b+1f?-9JkSp2Jyhdic6~nx{QH2u7lflcV0<v5csOUkLn8uf;<SJB*xNj@bo<VY_k(;|1RH4=ErNFOwB*Rs;oQf(zmdZX'
    '@f=@ifxY4(@H2XD$BvZPqp&sXZ_norVotNRUEqXZxZD!=(+%>!VQhO~=U8e4q&Zq|0{gZ&R{9Gn&?q~iCNnTj8m-S+LRYK#rGF2Zyksc(<?e6O'
    'o+U9{Uhb|;;%w)x{QPn`#2}I-iFYu#%vv-rso@(cI2I(fH8do%%iXnA4Tui6gUh8Qg+x|Mo`zOUGjo8nhe91>4<)&U?G&v@j$vqr>6oh@+FG+4'
    'P7@KQoU);A6x!0?aIDYRsIh!QdeU*!uhY7y!Cl9Urna4NGqs&VbBd<{(;9@?E!x6Dq`ah)ODn!vw_XcpLkln^VMmsePOGgo;K7uRhCN1frat8_'
    '!(r-l_-`u`zhl4UrcbFGAKVEy(A`bm)F?mLBQ-)9&dQAAL`}!)A{PKu`YhkUg;P&0^TrTgLS*q~s%w5`&Ky(<@g+{jOVmFjHY2+Dhx2N&7CFu)'
    'K?hkbP_r{mNEM22T|y<`o;s($-2Facca|BegsZW&1$*Wl^@T>oy_tu++9iQ^r}wC{xt<2SCZ{8dHeEcexJ-L8Bg^n9=LMuJlS2vbNY)}#{&8Kc'
    '4elx&8>cX@rh(II5A`)?SZRAX=X5yTg}n^iqpE2Ud$u7nyuS_i-G)r(dFP&YZ^OMS0<Lu~zBY%;mEcM)Ws1YUZQ1k$LVxRBcoa^1)8DZ*Y1$eH'
    'G<|60Gma7}x7P~GO7N{IUfH|oVZ?qU_k^_^VI$kvTfS037Ni$3-A^~I`FMk~WPUIoSdR7iQ4g7Rbhn<AsgLOX7gIfSoNy4_2bc5DdckLcq}Vyq'
    'Cmd*9X9d0F1_t&SGF^N<GKE$#YlyrfEk~V9%DXe+kE~AFuCuvhc=__9bDIOR=m$0!UcUn1&tbRxF;=OX%rCp?5@3kUV^i2;GPyi6o%IT0l%5p='
    'i2STA__}kALVIZ{;hiy2TaqTu1WVZK5uH8}+e5jAqL<v7q%;lEbNDsyr#Nq^QTUsUcrLhQMWwG|avk3CBG-|t8`F*`^pT$G`dLs@BP2JxEOiFB'
    '3eDK1j|>W9NrpR^%N0HDh6x_Kd7%YPI$6ODo-wR81<f_GWUx2^Zo`62F;>H!Toh&vwW{K8>D64N(V{b|wOrC}T}mDCl5Pk6FP<6jCY|`(wjkXd'
    'o#~=Z=(>ZRpntO~Z_)|jUk6i{ZYj@pHs5U|n;o^DHVa&_fkFYtP;*1rUJed*$Jp@0Piqhxir0O2>$GZ7?zq;axxqnljI;;qLPv8Gc)ttV12n$f'
    'LiUNZ7nb^_(v>=!;yJhN(a~Deeus_@LlzE^NP|+urSssgu;<C4+o9(Mx}i-$XO$Mb9vC~|^=2g1ip12y=@6hPhZ@v~74rL)?wn-Y*+RFE>GorJ'
    'I=Oz)o$(VvX|+27u0iZgzIY}EMy5K6OcT$9IE^gubmP`_!z0sOh%`ghQ%kS4QV)SAvgX-C)6L1=#O3BT^hPeab}yX0Nk8TW*3L0uA3B74X09T8'
    'O&uXnWe2fz+sB7M8bKA2^S_AvPdTw2?GDwHr~u<??)Dt-2w0!6{puegD_)%$BD%+>-nUdIh;_$0GCvtGw{+eFDT}V?)Js1$=v?RbTixzPs`rZp'
    'j^Ysc8rfYnOW^Of%hwgp)QE0`|No0RvIJL^m7%-#9^F-I7;s*Hq_@f+Ov@4K%ZS@y-y06y)rS|5<Aij>9#qh~#8E_F?VMYrinP(m;;$@%*_TcI'
    'jU_xRN1AV1rhMmA6beFf5veb);Gl`}`N(lTLOqp4HJt_BMN`lNbljc+1ksV<YxG<pAeh<C9htrLl=_Ds;p@Sb_h0N<-)q5OLyO1VV&70)askpt'
    'fraiMu-6xuilUrnB8tM$iz4m4k!OEj@M*75TK~M0wQrO;xcDDXO9KQH000080000XTvKzVa_IyB0C5Ze02KfL0B~<|bYWs_WnW`xWn*h!V{B<I'
    'aCx0pOOM+&5WeeIu)Ii0v}#f`ZDD|iwz~yVG|8e#d)Y1sTB2>nlBkfBA29a6cZQT?`LS(L9c*$q!+Cu(LrUq-D_N|GAdPTpBZ-l=s~ph=NQJK3'
    'N;+8*yAlTeoCJb!l8B{HjRm$w64kVw%PFOis#|Rw5oXy6W96`43A?J)eAs@rx*68BaI0uxbWK`V0TbyD?(v{sqt=D0WE9>1{^6(J?%wgYw}g@S'
    '{?)f{zK^4*lnc@|>PsgR1-v$$MFc+GId*vR%LTZzmiufYstye%o-eTBrxtjO2OxAL<7b4jlKhE+cgARw(A%!9RDn_W_2Y;4WT9kL5=vg;73nAo'
    '7d-&sk$Ih-Y^3XqR}pMBQj`h$-5ZQF)d0UL6EBq>O}RAVZQu+>G+jNH##<32!-cwF811~$qO@LBj!OA_@1#xAOwT{d!tqupWBE$!H4AafeExW$'
    'A;+R|thXv1&0MGkLU>^%#8Fx0g^K<(TYz$x648{T(IMlxvd>&_-PQNH3H-!%^IBP}bQAof=|AdDDrH?(s=}pbN)QnU0?fJR&HXO~<?2QL3L+~o'
    '%o9#8^A`q(@XlaUPk<bx)9k}OWWR<AN}yCW4BQ)H5K5t&dw_wLyztf87lPk-K9I9)sI&Y>v+QcwxO?20q?EQWszrImIVj{j9i?(nmR$4#3B9=)'
    'JiWmZquGQ)Gq-Og!&1zQ{L(3C0qm0*&~^1TtE&zb{~uW>4Co{i$)1;a?f^+#`l$6m6<a3q!C;Oq0K&nDjZ6Xutbt=N>+BFxE%Kn&12h?SM?M5d'
    '0%|hYr@k!?EOH0n0>Dg=<qeeqw0{6rpsUKQZ*3lMZiW37Q`zIznf+1N1B>~lfV!r@#=^Od$$u-IyIl(v4y{{2<MGu#DVb6&rFE?D&p9;tZ{B=|'
    '&YpCMG+)VGU`>v)TLn%HojLy`5uw8DZz0iz(`FBm6Bab|+fzHirPu<RYr!|tU^&NQA%;Z6r7RR4*vScmFdjzG8M!rjUdfuP@_3M5Rw*bB(aV?8'
    'CFeGzU$J;Dn_^W9v(5)i`Q~-}jOvT~hY#2%Y9_{kipdZ=WgB4}5`nxS>{lGQp6y{KOxol)vOyQnp#6f+Wf<B-l~8)h?I)NRu`$Fy46uhuLLRS$'
    '^$emTci%ceJ93QV|LV~@bfa00f|np3J}h)>8p(*c^y}CM!U6tsoP+U&kVi2{=DL+l5^v)S(yvR<$l}f|euzDa@loLCXxY{6#5JG;zwHe4C0i)P'
    'ei1MsGEr4}%Nx;z{i&(peZ_n$AN$G~2X+Y7Kg3R_Q6Nso(Sf$YT3OOrID0xTH0-8HxYNUI;7_5oS)Y`-*41S`uH*uu3+3WqHdSF3!INVt;L+IV'
    'F+udIGlv&1!YZT3VxY5QDP;5v{d5+vAN-NKLbi_F`9FjKWCduG_ffBBj7CVsv)X)<rn3b-`1rtGY0e>MwdDM1Mh-xDqCvNlJIBWK+dh`3iO0!y'
    'p7#u<yue&rXD-IgWM&NW1O^;bV_vTTz)9HHaIv2>9A0O~0Xl+r6b}gAJ&$1g$+rd{CFs)2_%G;q{<796n7~Lpd8)iZgM+sZafoaD7*O{*ir{Pr'
    '7-N)ke9v%BXVDQnANLm8&)rVB#J_gZH2ND*O9KQH000080000XTwchA8yyD#09g?L02BZK0C06;Y-wX*bZKvHUt?%xV{0yOd8JrwZ`(K${+?gK'
    '>cdG&Wy5KE*+Uu@C>AZS!0z3CNDc=WhCoYWn;S_~NXoHW^uON>Nxe9677J{U7$!NK8O}WOmMDsT-a+xe><(C~Dp?$vXi5eLtDzPZtA)0**@_C7'
    '*b3Pg>qw32bOH2LA)T2=QN%7}-70O_PMBRK*ZuMjqneA2RyAvdr2`fYe#fOhkWC3K;74O~IEcdL1t|r(Cv{6EjQ^5*MK3N&*swx1q##{Yx&&>K'
    'Qdp5O4W_GX#!R=arL|D<f2#&Eq_10{Ay=)HbyxE{-9dVD!SE*tTMGl%A2Rk0b<NNKsO99e>FV}Ksx+<Jb`RKSR9dRW^i*HN1`&RBbfoKJa!7A9'
    '*iJX>YjRk|$PBcwO2?}VmuLW0%f@e{?%Exv=Pcv9c=hp~KPG;4kH;VDZdlhHZ5$TE#vxzy9K5l(x5qNx3oXUE0u!&6u|K14Htc;A<sOX)=jr{S'
    '&?i@%6j4<<zGjWbe0iVMU3OUbla12ojBQs5ooTi15J9qG-(;J3=~<8%obZg<9Fd5~NNUk0k6GY@4+hcXMQ2+j8;d%;9Ztx5xv{Evpj{_#8GlA&'
    'q`?h?i8;A;UKMq6ne6A21E=zyw45k1+~44Vg)Qi0KR6S2lKtg`g(ogV%X{K`za=;9-6igS;_ogmuixKjAq}wqimHPzS}UEzJBixsBXel(WwBO6'
    'Aq^o44h2AI=;ZoCJa8Rw&Lm<}Sw?UlO**BRZ^0%pG=(ZLa^mz2kJlPRX?OWXYJ<_Ino<&cMHPZ7mnaKW8ksyp>l;2bApTa+BokuK2Ho(6-<^51'
    'Z1$p(C7VbN1{l?JZz0F?rkx9|#W7j-)~&mAm6i6`0v$Tj1oUgzOVyb(cMgkJ?pS3-#SK(YIE?d!+jg2@9$AjKuEY^^M*hcBAIp$vf$1o@%NE(}'
    'DxIL(Sg{4}LBDKfSF4X(ElX}NUqG3B@71Ctkvi@N2SFbl?t%j{xpHyKiR_l&|40Y^59sxC?|ej{rX!}E8ZRU0yeYii7)*bi@iYKmXIiO3ke}(O'
    '76(ej$s)sr0ilasFp7IpMyh5;mcZi*Ha1Stu2W!p7D>-C{lp#koZ9K1L>Td9s<XtpFMg(LDS^kM0K3CfxKmY0sy^*NL*hWl7wBOxWZ8>ejn`a#'
    'K^RTm*JCjoSf*#=lOp&udL2U-K|Jt1ISR;}i<YWr;tSY(ef_~7Bvi@fRQOP=Nj#&uFyxvfzLo!qvqH5;{#8_%hUZqTj}}alrYUAc#~>D_kTOn3'
    'eE~_&>WA;8lDO_R8-$3HOiY68QMJJNOo~{#s9I$%BVa)J5}gJpIepU;$!I%rxWA7Hh8E<al=2Y4wmF8w+r^o^-YqYWK4GFxPhUwtuOlje2-#Jr'
    'xIu<;E5}@h>_j0g<#r}DibWX`6O0eBG09CH_N-lT%^79)J{og)>_ipx%>p?74D><8Qj&j+Z(pP}%=KN9Zi*Fvo!>?xuwfbvlpEjjiM^)~cAmQ#'
    'Gv`|>e+lYZs16&nMm66+E9aa~i}W;zIlsE0GW0O+VxG|w3w3|tAMVR7d1WA4W4bMNsPh<}{k@E|q#T=OlY~L$Y<!~B*mVl0pYTb0K+Z|tdjBrX'
    '1~DTeS1XC6=xT%EJ(A3ZuLCizd<L0F3Yw(p%&}UA^=i1(z*F8Aywj%*w3IT1@rjw9`aIz-o#2(rp~Iz#G5Yf8ojFj<deH-=*JHZ-YSR&#qEZ$%'
    '39t)o1b6Vkj_(g_%LpKSdr_$;(D@osQceo5*K^9Q?*{&2$C6Fky~+11s1p)r_9DdprrKdNp<yMVnF-MVIgLL!kEp66Mcpza7cHI`ck|FGbvma<'
    '<{=&X{uA4Kq@|&1UMW!;Y&V{IJ5k4edgyqbiag;tw2u*rwVjEmkb6cay<?aLda4zB!&&s@f1iK8%m4HH-7mj={xxE*&-Y|-fWnJh<7|iiidM@A'
    '70qSSb~ZOV@$R43o=cb(=YG$<X1;?%DYsy3@+|wlNNdp-m$v#BvQmKu;u<Q|Y%yJ7{g%`$quj{9_Ox`hS|Wty9`AAX{o%&VPY)~C);y3klISkV'
    'qI>*X;~x%I_*r-OK?NM2hS)R6`o~xrJ*av|lsGV&WE7K8Z<9a3(YV5v8Ni?;P#T^f*DSh;u<(Y;Jx1!_-S3x|{cIZ<gjg-`Mk`v-@2_Sqi_f(1'
    'p)m7f`fM$5m~P71{wjJ2b;cs^l^O+By>D)w`6WE+#5exQ;eP;pI+~x%-~+}2r5`_9VGNXU>M9zM`|TR6pjDiG|B?EwjclX^uU?#T9tS=@<(m%Y'
    'v(r$GN6(hXN>==pe-H#4_G50(rJsnW{hyPzj4@MU3Mn97&AXNwlf+9n$x?y(;{Q-f0Rj{N6aWAK2mk;8Azae&x^_kh005d6000>P0000000000'
    '004ji00000Ffw0lVRUF^ZDDk2V_|GxZEs{{Y%X+Vcu-3L0u%rg000080000XTo-2Fd{hSj0I3iF02lxO00000000000Du8~2><{vG+$|Mb97;D'
    'V`X1wWo~71VRUbDE^v8JO928D02BZK00;m803lqAr-UIS7ytmnNB{r~00000000000001h0S6HP05COQb8l>RWpXZXc~DCM0u%rg000080000X'
    'TtCM`$(RiQ0RJKY02}}S00000000000Du8iDF6UzZe(R}Wo~3;ZggK|cwu97Ut?%xV{2t{E^v8JO928D02BZK00;m803lpcbEb0X1ONbW3;+NX'
    '00000000000001h0Vg*A0B~<|bYWs_WnW`xWn*h!V{B<IaCuNm0Rj{N6aWAK2mk;8AzWU_h8rCR003DL000yK0000000000004jiLp%TgaCKsA'
    'X=7n@X>V>{V`yb#Yc6nkP)h{{000001^@;CmH_|&l0yIh000'
)
DIGEST = '85500d610a95c680d2900684a8a08d7fed20229df8c6803204a52374b42f01e3'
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

def checked_process(root, entry, arguments, deadline_seconds=None):
    command = [sys.executable, "-B", str(root / entry), *map(str, arguments)]
    environment={**os.environ, "PYTHONUTF8":"1"}
    if deadline_seconds is not None:
        import time
        environment["BENCHMARK_SOLVE_DEADLINE"]=str(time.time()+deadline_seconds)
    subprocess.run(command, cwd=root, check=True, env=environment, timeout=deadline_seconds)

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
            checked_process(root,"05_solver.py",fill(CONFIG["solve"],fields), deadline_seconds=args.time_limit)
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
