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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '{seed}'], 'seed': 20266919, 'remove': []}
ARCHIVE = (
    'P)h>@6aWAK2mk;8AzYJl?_NU(003DK000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*ybS6!3aG!%W`U!eyNB&-vX!UGi28DJ@8hK~+q;i2vp'
    '#a0qg+tSMN?xq?4ch0?%9cQz{OB-AA{XF;Fvsq#Cwo<jvOW8CB>AcQM)m>z5qpZw7$gMias;Q*krTD+uSL>6*x0Q5TU9Xn9es|a^Qz`HExUp7v'
    'd+3dK7yTP`+e)uZ-Cg`Oaqkz?RaVJ|_XqplXS#m7NUz^@S<_bU4}P`iZVq_4@%t{@%Bqq#K6|b4l}~YfI={%g+#bGwGgTKO!*AO4zbf~_8{v0K'
    'IJHqu)w!Bkr*kFLohe(oDP&!UjgpOCm;IqrjmHl<ZqoCZ9pbuNcB@R5b|(cwxtuI#;c1GX((D#@3*ob^x)qBwgt$BlF?)M4%6Rx{wMds~Ru;yS'
    '^Y9Wy>hERrBJ=9OAGZ2V)g4Ok?&446Sg2e#l#*^Z=LW7QWnngg6Kg~Qhl$8{XqPI)de8SZ+Eqf=!YZdtflK2MlDYVET)$vRB#sRAj=c0rY*nos'
    'ez4uia+=b6AgSJpjWbnr^?-9-Yp-Sbl+i`>cPGmhF9JLUM?i_L+Da6<$xT~(wzVO1YPK^@e?;=unT_^yV69Qy!p{ybqgUJdhWjmxN;l}ZF16na'
    'K)$Ukce~?4wicxjYj`LGEcWQ=i-=&7>m&^ksmi#$*vQ-)$0q>?I3`DQr4RPx5<@xW+L+cM`%xG|Iz{jZwnFDo&<KX`@#D9Po5gCG5*F~`I+ZUL'
    '!+quD&1K5}%_1gGj$VW#2GT2ZL?rk=J^3u5kYf7^RZ(tMI*CD7u8C>z%%IGKa4u|eVm<*NOSGgBTdC_=qtpk&MzGeS?6%boF2)l`EkM2dnp{mV'
    '1=Eu>!Zhf)nx|b%>^dveZMJbTKdifhybK|9eSNO!`{DSR9EPY-oakf!W9$-&Qc)WZ7!{hX0LlTt{RE;SzcM4@BsYzxo^yL)0EDzw;-hi~7^S3h'
    '38xV@t0iMyJ>+FusN#7TuYeErU`rH^CPDhgv(t!s)0Pal8fO(Q!gGxY1n|rq;7pc4!YHqRow}yl_cOyYalB6!=@>P@Ja6~WHo`W*XN9D+Lxn8O'
    '*B#RfcXU>ohVtB3%>SXKpge0dj7H3_7M!83Lx!oi*M7&r!7EQR!nmVAsqGBv<Ybty0{SG+CK#JZD^7iP@e%_T$;2jn>6~N|BD;ji6k{6EtebP9'
    'znZwzPFMW_H3|%|o=F?<bUAS|J54`vFKn7+e1M15@DNeg-}=_h!wQIocr83TTMJ`KC>tY)<pcepGQbxj0p%y4g@NEGM`6)6%?|LIF0w8LkyW}L'
    '-VG~bP1p++NKutSS;V3UGMh7mrCcNOXM2Cg)uT84<pe$k!bW#;h4>56AR%5mpZ9$D99O>$SC7{u03--U0LBg$@tmN%Pu(KS1&rl};b`jONGP=A'
    '>a7ZFdu&4@0FY$VJs{u+<#G?G{Y`+R`4rW7h6CT9K`s`BH3^l)hIR~<iJi=4SyCjpM%7E$7*{{;D{+m&yW=_~`wCl1HD@$R*(EkGAi_rsN1U9*'
    '5^#V=$`vnC`Z?pD*+7NI<CT5;7~8!nxj24#aw`<|9cMe5(O-1^0U3O+$`ZX0J+?XWN93YaT)I}$(j}6^xi9xZ6A<-ANAPb<S(<zLQid02);B!+'
    '2AjGPlP{*vpH!QJ);ucBSgy-JP~xviFYLy$u2-60J~6Mv*h7jI2_R$&CUL!!<eQ^@(I3N2d^Hd=Rs)S(-U7%>zzi)a*GTGM{Gq0z9~MYJ>v!jD'
    'P0L1X+M1ieDsz(M&~nq~K|q$K-a5VAL7h2s&+oW_#GR61R6oU<DL{w%VU1&2LSN(~ZA8R6`EoiJKV!>3mfRM9JpjuGD95ZzSb-C<$sFU$gX;|i'
    '`~T{ig#Yv@sXPo^zoO2{(!d|RK!8*tpvy$Dn%JAqD6_fv&4_%T1A*zV4MX%P@kX^bR_8NoaA7~z2)xlMYZ}FZaRfqIT_lvYPTJk!O&|kw)GF>S'
    'YfR~A!*UJgUCe=$H0{>P6si<*4Wy8hH(|oWvsBpKzR{o+@%ri|YP&@#znaaKi<E%$s!hcYkOD!4(o?1?1aP&lWu<fRIu?hQ?@zS6-$Xg~$I$rK'
    '+_fJ;?9gmoVA{y7g<{b?jC8LAPjwRsDS0P#DG4A^MKvuC2<ij~GP#D>d8gw8(p7B@JA{rX3rk718FsRqv0gfH)QhJ@<i<cv{1`2cwKdA)X=H;M'
    'MI;#2sx5h}=HmC70}@|{{l%ojgiNBJId}c}<e8)~FhPkuVsdKJKmU-^%HUrtj88vh2^)xDF23{qYOJ&;|3|%iy^6-uGpobuSlJ2j@3fauv?Hl;'
    'ttDxxF?hY?BF<@}Tx9WBOK*-?6NN!i6zI-C-O;5ONT_<R$L^K<Fjn=NM%x23bO!vGmei<~+7Z}^8;^hR{|8V@0|XQR000O8001Fem3ZsF6$StR'
    '<qZG;7ytkOFf?CjZgX^DZewL%XJu|>a$$6DaxQRromX3L+cp?|_pczZ2g#|dI8M?99rTcO8PJ!aXcJ&S76`OO+iWCKBPl0tk^jE)k-FH9TVOMa'
    'STYaKcfV9twKk4%v#PnVVkE=+SF2U`Y`7|PHCh^7v6{PeDd(&``h?ffXmtDG=5u~~^VcoQ*!K~`C$beU%jg}8elPXnQ539Eg)q#m1*^cvoi<x$'
    '<u|ETY@wAieBs_PrJ2=@S%`^kYLbA9OR1z2%o9$W1c`N~S-8gV5?34Ln0S`f*_2&}cjBy#SjuN6EjVGGV!WuNwQ^pHj!`P>xLSxbN`lUnC}dOp'
    'XQl0em)wA^ZXDZiBe|1Wkp@<njj;Z{<rPWnjM=e(n?fpHN|<J$Xn|i8=`5h#yp(p$I0OF*id1m7z#j>Tq{pDT2mBv*OSLe9Tl#%RDeq=&7_aLR'
    '!pLcOG<pMO<OytX!c1_1yQYHs7ozqy!`&3PQi=l6fV)?Un0e>&wKnpbRtZ}fStKL@PI5*rDA2WrtSwveN|sypq?;1HSaY=!!God{9=Ft{YD(|q'
    'G#b5(M!&H4yoMz(@Y!uAOJtB+Tc($6e#%+=Q7ge3+XkW#Rd8}WPFN)>I3@u@sV#ID$|4RM>9#}%JxT~^xp=|~X?=nvjLeY~1jl_QF(Fs$7I>GA'
    '-d}&Y`GR7&_tA+%HRRK?C}HQbgiXW0^b&u@$v$QV%!NOl(&sE;XY?`y_UaIO4lG&Ma?LL3hUdQMp&_YT+2==j&t8FhC5|cDfzCT?ex_*$zUaYM'
    'zmiCQCD0FGpT$AdAGlz8h@Ew29hKgKUTZoX2uBa-V1-zsP^5~-@BCHY3=JaKHOBPXteQ$F_sO5c;~iMaiz4Ukc^pk9x^d_QlR_E@HsYT~8c}4o'
    'ra`3KwiX%n&7U$@A&MW|mCA*yz*}h8GWajzu&r(eg_pI>JN@jxVmeNVJ3vrLC<F^;ltW()z7~!pJJQ@Ic5o4We4ofXM`}^_&^?dF_tS?SQKPs;'
    '-hctPOLjtPrKA+hh$*sf$2}HR?Ibl1;yl33E(aXPahpIO9B%c1Ik{yJe8Tu314q8rk6t8y&Ir%slAwq`6Qvb91UOhwx3RwR23OGMjv_{BRCp5#'
    'xv6v!&l9k`VbypK3!Wak&*Fo}C8S;(>DK7Aa&cpfHgR<GT!$Wrfd<EjRhS^PkEB~eslGe24}V01L^9$)*Fzr>%_)0((WBZ<Np>t;9NKagt)Oy_'
    '6naEs&oN|$5tyO5r$WZgGcq?rvlNc!b=la=hUZEuyi^Ih%kBonx*^<e4&5i}PI6gbu!S^@=6HmFh~pbFqD}~2ZTsrw;Jr%r`R?%B9bGN!HC^wr'
    '9Trs;{V*haWb!F~=<@yq&N^jR2YiT|#5@G<dlXzn9R2|e7?w-v{9*7M4d-vd=)6J^(!kFb+B$e}BUD44J0wXLy57d)mzM*%h%U!KCyl?q${TdN'
    'xhQj^OTP_#+Q|l{Rk=-(we0m0LUnAz8a1TS-keQdiwc`sPIq%Z2dQ~MYQGKM)6v6`n>Adg3kp(nU6xowloBfl+K7<VP$u#|r1V7JLdp^LJqj1O'
    'kA0=|IJ3dS{WQ6III3Q6UQVl$C!p|Ro7vJ*v<-`pF2mM^UB(Z8t*}Ub2`e3TseZ;221`>|I(7xUj9x#XxXJb`>lU;9(nrldQy-5H8|T@>L6hiK'
    ')TTzrMeK7on<hSGv$Kh3I_-w3c&2Sly1eyo77ote%%;;54?WI)KjhTIeFR5*MUz2o<fw;QL=PGI4ot_oCVl4id+em$=i1fnH`ZyuN~vfI^%3;0'
    '>pMm3&X8raiyP$JEg1afB_>aPlcI1Gv^tX6cE{tGsX@6gn{66qZI0hjqi(mE_t3O@#B+?+hy=CmEcMBr>qq}O_~i*5m&JpWQ|5z&{vD<CpQ30y'
    'PT>?4M^8vm7^F$fENa|xautmkw^UbxSNkESt7*|xb=)~UX>o~92jw#CCs^wAQ?9tm{^V%b`_T&U^a(RT#L?f-1bYh-EysmQ<T*{ND9@=_^1RKs'
    'u+ohF1yD-^1QY-O00;m803lo%v9D7b6aWC8IRF3*0000mHD7aYY<6XGE^v9RJ8N&-NRr?4D|)aW_%J0)o?x(W!T?StKI~<a8ElftVSPHHMYbfy'
    '6v^R3p`7!7zj}0&O-Z)1ixXgr?5?hNS63CObXyixBV@HMWmT(ZDc^ssi~QNDDz;)($+$_2ycT-uS`P?Wi))72%4TDx)B4Y<dG_pCoXNTtzqL)B'
    'ChCo<nsk-MvQh5aE><NX@GhST_>=$#@QGT9O8wcUm2%@EPf`mcU5UJCL_f@<_^D)Ct5Z}wjq=Y{CY5Z`I9jDDOWZ`G{EN8CGO?3ct7=iKM6*e2'
    '(d<hl>W!=v+$*6vkQ6BAxmp8?of3$t$Yll>3DC(CkxU64OZ#qMEQ;!^XzC~up>Q4P1j1Q5z?7Ls-l8bY(<X}CT4k$1$Z!^jWjON&Ecn66sRT6F'
    'uJn#)mNc_GK%J$lMx*Tx@Kvg5t6X%b)wE9Yx{-OT+%6FBJfSjB=R3DM;#4L{&*&k>4p<;wh-&AZBKOYKa-4~7Dg(ni-r2lIQALyhqo#St2-re1'
    'a$2r;?u01?f-eqL1D0u*56Ysk;3P1oacQ}Z5LG{bX`)eehl{su_Wz<$zay<CK1&O?ORZj<LKXKDa;$0MfHX~4hYU7VtCDp0?=hJd)fVPE&EEw0'
    '>zKLIve?2*M#6aKh$|58AO=7T0`mN^ZJuJ^vb2#voYU<XRh_Q$Q~p-to-|(lO3Xaq%G|z$+cEI62VRbWm&d?5+`*cnqN`*~+2&rJTq$uSG6)u0'
    'KD>BrizHpGj7g=hC9!P5Ung}ag)dx}5E$X;21PrtjLPF8QKuAYm?tt1Gu>2L%O`imjWr((z)NqzY&2C0;TuCH9aL^I&D*VlxL#BMZ^jap7uz(a'
    'Q6^Irz*-27N(ek;macq_FcgUio)E?7dXe_-fR^hMX<2j;ojY*MsTDeAAa+_6aUe3d&2}&f-yMAKc0iUOZIm%a6yMD{{O)}E+W9*VzIQOZ!*9H|'
    'Xo5WHw%r=4cd9A^5zA7Oj-Di47HQtpFm&S*%VGsi2FFM)+yNO4?hXbQ<`m!UrnH?b%b!9rHa^px%Cb~>;v(${O9&Eo-no0>?{=Ox6VT|olQa%_'
    'dX&aQYZg_A1iH>ciJ3;C&=a1+AP@#uM>ckbI!qpsKS1unf(#cT<9-Grz#@omINZ@NV9s_ltVu3ajWj<Lxq8+sEnt}#`#=qt08_h03joz$xghwY'
    '^Tzi(bMN7H9jgU0t|rY})en;60w<@P*ye#)hMWp{#%Sac_ymV<W(z~}n4}h!!EL<S^KssIwaT)s%%f7Kl?x|C9f(aJ)`4ir#8Fn%wKfByoKH5-'
    'v;kKlZmXRHgvwO}T&lzy>5#`x9vN$Y;{%~<cjgWM=Y#YXn7cVsFs*!b{v7;v?KeJ{dVZ#u6G&3vu!dcq;7;pV+FJY*+*Kf62jWd2ejUMqz}FIj'
    'j;B-F_Y$H}C(5cwTF6|{OICyh3<=qJtrGDqg;aeNt!0{X<|>f~Je{O}b++_@hV);<#jhNYkT+ruW)qx^VK&jT`ou_*iIjSvj;j<SXO0@jd7psJ'
    'V81MvejIC4a-MGv3_+Q+z4ldT4n-Y20oze3Z!KWhyBUC80HJe2eTED5%p85{%D<bPy@nnA1}}c~26t#wwXM+=?oN0EoCfGVXNv9T-}N(bg~|<u'
    'I=k@E-1b~Aq{@x6zp_vI$9)V|1&m&Q`QX$*qK93|8aE=%VTghSM;>S+L3qLdwm>oPp5@P2237&M-rfAr{m@%_2*7nW8#&${)$Str&BX%H)78%l'
    'AD6)h=zBgHjs3jP3(+bX3fba0e?J=x!?k7v4iZ5y!dj(qk&i&^Pg^SJje=k|mlunEHcQ!#DE|Hj?clz1TiC#Gs(TnP0mTG}_^s!+huX$TV~JpF'
    '7`TT?p8%e-sdyu_nF3wjq5@Aznvv=DM+U)lFnBwEU>#}_){V^+lbLR3Aph;0jI#FEdI}NUqGsY5pY^GV6`%F-j4|EK=){;aKX-F|sv|1|sAVD6'
    'cq*4$o^p_LEP;_PhbJ3|<21>){lQF0){Io%di`OSLJY;jPU&n-xfJj{%l0wA?BVY&1r*HxO*$AK4oOvE=K+>wMTvWdShr!G&P6aI>M@-WBELKE'
    '8{YQ2e$$6Kz>QB^E5sSnUs1pCZx4TWU%j!sERlD3J}ZjAZk&QKX)RuCd_*ysQ@n!9qg<LkcMQ7m?+{o``VjUtu!G&#ah|QyNI01>qlD8LzjQ|M'
    'V2XKCLmK+DKFDM%k&2%}@%6YEIAN*ti&F+WBzh`wIWlN(qwt6)a$A$ieRtq2u2kMQm+b7|OyK1@YocCJKl63*fEnoHXk|ooCgWRJWR#=JCGY9Q'
    '>0O$yBiR3qipnaD6=1m`n+!<UTK)awEXk&U?W&SUW(8o@qDHuD05x0Yp0xuRM}dC$y~pR=rg;Kj&N?fWGK;iMinfkk>$EK%+I7yrh+|r7uo%m?'
    '(J60%QFAV;W0}b+B7s1BBzT3(;2M)p)32L~D}h;}xVZ{mFTfefO4SOhnX9wcJ{5h2tT(lpiHo92un<%=;_kxgoOBztc?ywa7nY;@FX10>U#!xG'
    '25d~^bVhm3mvAdP_X~ye;0vW=-c-Dm@rL(w8mGV>92%TNr`T<c!R1h{viPPdNU0N5jd<k<0ocDAUjzrZ?Tt-)=9Vf36C4*DTXC$C`C7Rb-o1s8'
    'd@+Jk7~7QW%gz_$2X5z0pwxsw;dc}K@}O3ltmSqq{V$Qd1zeex8|imvaN^J<LP9(bRU-|ybLkutF1C1F0MXgYunTrC!_StosiO*9$D4@uB*4)('
    'VY$}@YnI0Q({73T1YM)rM=Pb0CGI-FSgTCMxSi?9!U)7R0%>1`Y$q3MLCT1VW}~WaX+3gZ(CD_!B%&z8fnDD{jxrE@M*cL~1$Z`%ZTa2lQNV;b'
    'yr7t}_P0a0?dkb2eSgB-T3vm<rO;3Dyn(oAd$#4(R)p34b2!CyLt=k+2Z9lum{PR6!Qt$)I8oR=oS}lb(yKv^iN2aIMu#N#Rpz72_vjEui~|AU'
    '9M44;fqRAfgG64h6<e6T@H7~GTkhi}I`jMPtkSA(`mjsif!_0Q58nZL6ztn*S+wMVJl4WNG8)sS(1<Cn2HKH>-Z;AcB_EC>j9O`eAqtJgb#SYV'
    '1Yxetnjy_X!%!l{>C@$r#;|n&l?Lx?>V44O_PnvpF~!0a;{ZTIwsw$s-}lfJJp+wudIr=|QM6GJBtA=3@uJ}|5I&*NV;C2)UwD1^H0TeUep^*V'
    '<vMS>681CHy;9>9|M~H^4}y_9BPIx|<^irrqb~fDnmQGoH9gK*VyK{JIvB#rtgX#8sE=<xYvfSgLxGJTfuPAid`5GOr9?6}w+kyqGc`6EH#H~-'
    'lZ!sN*mWq*a>fk-88516<_wKERGcgO+I!hwA*XOdtPZK`5*<N$;$;Zj!#}u}X9Qzs;K%C!TP~ArTG#0^QxIOZL_t;%(jbu4*cM{HgS^f0M!e0C'
    '%tpKvb7FvQ*W+8G5M=7dx!9_0QNdoqyaKjegG?AqlspZLIF*CiMEw#~WQ-`E&_BQ~SU-<(qEjF7XRE3`lM@9$yc9RH;Pb*UEygO{DeSv2a((ZN'
    '>}Nf^)AJ}*+<4UdSB)9<FjM>Pu=>#zIHo!GKeTZSE82QwL0S*{CWa)WcKQ?$2Sc;q#*lf4XP!P_nFlq;E4fXxJ#wshzh{p@kQ+0*Kv)N>fM_eL'
    'HRNiTY(g-u)DEgA2)~bd2JQ4-$dP2uP=3My?W<lk&Cnv~*)b#IF5-dAfagG97$Ir#n)kdX{&$d_BnFrRaWVafYNc*5<*(FAK@Ju7Y5%y|dQxa@'
    '*^$tieVOmwv9lvD7;Apgu6esSj9G_|*-p^MJ_Tg9nBg8UVI{xlSo)kRvK@zFh=K`BrOjSb83*dVr`m5Ei6-L9rS`-j2f(WJTw31Sk6MWWO}9P5'
    '&(7lfU=mN#ettLv7Uwds2I-VoXmS|Q2OcR__k421UW|`#%>CGhq7*X)qXsK;lTAdszyvnR;NU3VwRV%F&lT`V-(&g1_`DB>1Oe)nVZ~wggcaMa'
    '_4$N;DosM*vej9`zn3l@7qF%%06x>Lj9{Nww#AH^o)GG%SGzz&=(&SH3rnL!r#`7iqm65K9*B!UQXHeQp@Tz|fhc?34o%3y%AF=GJN4r5*&UC='
    'OlQyd8>>%*8q{WZ)P5c$)C0SqHTX-5<iVxw151C<c4KR4H^_<;eTxGlYEYNZpRN6YRo05<X^VhT*VK?1tbkIq=*dn|Hel_{u?(a;5`D#Ibs$DA'
    'g69h?R=j(@sdT-;`f7fnH)4E?YHxI<gT^N60hC#3Ea+{sQ)r&(Dzu|Q*Hp?(8w%z7LCC(qeY~zc(dDu0)N3pXu=T(sL<<hP3%L?FE(E6H&88@7'
    'enl!%T^bkbN|u{6mRYtJ>q?<qkis2x2Ljl26y!H>P%A4C`@5+nm8o*Dw|x-P2nILQ_}Q*$j?)=U9q&MVs`|RYe41*1+#GzM#KKeHM;<SZ@F{w='
    'O}NMJqXpuhAjhxi4w8W)r-SfBqw?r+D}Ekva{Meo-?xMAM!Fd<*Znq?@ZPJ(c#b#BN=ZtY`^O3qD~TR8=(e7{mmg>*a%ez=Z|QxyG}o1wjx0d6'
    '46(q#7dF}&J6u)Ngyk8Xi~rO3E|e~la@3a_6Cfs#z(<N|g7$U01@9prT|<JA>tvhC8#-Yry5NN;aQD{)S|1_!JQcrlQb^@yo~XD&y<mSa@7E{<'
    'g?tl|dh%-9ok_XJ8?{$zujX1oSpX+Ir|7shU_<FxSeuaB@0oMcyy;DEc`n&^=*&*rl9HrhbvQ=mjT$_9a%g<$il{F@`zDbteW0{lj3U-Uog=F)'
    'cQZOr7NW1`re#sOqe)YyQ#V12!fqY%SD+t))uGwOR&P1fJKXm*fm8L}uxGe5JC^ZZk+8=@>vUQ)l!*ro5=c#Tq@gvmfUX{FkyPp{6lc~0(c)H_'
    'cV&<B?GJ_7ah$`0^FgY?YcxXDm7q6}p_I*rGi^w^ThwVlXJeLb`^KMs(RbZe#WF4T_#W`O<WdP=2CicmoYwR@v4KrexvuTSzzMI+t(9fF%+O@`'
    'I5Xa;_|`xpSCL&B1T^w3tvFQXVG3H%xpps#-Z%^I#U@;3g)|U4-}YW~v(Y%YvESDX=Y83rYw~op3b5N49<k#ZWtokl+q7X`PSv(-_HORIpeE#a'
    '1S3b-@e|j-h)?}1$EHnSc`+QCc<9zb3J$$+)avuV9NQ)YX>=7H=@MHWL`Oee;08AoTq_xKXhf7*nk!lL2=xoz5Rb?h)4mS2ddInSeywF0qIw{2'
    'JR@R0y?=2tH@9?mVR?S9B79;-nt_WDwR=NNVZit*G@ajrzHVqQJ~NAbqBKekRk-0%eDbi-?MZ^D(>oPj_&FPPK3D}OCUfsaGQYXJyjX-2T8X!F'
    'zGrgtOXexLz@?a?)V%ZpU@r_TzpSyPmvTbd0<H_-MXngy3zB(|TzG*y3nudb76<i4f|Jl}z#y2X$tHB-+Vm?K;Z$YxRIK5|wbotf3KP#UQ{D?2'
    'WPy6!=|Qkq$TH0qemB#j^986*J0`s`v@WM_^PNjd3MsY1&8za=-~@0ptyS|ow)b2IQlPSJt~0rIf|>V%CL38bR`c8-eqSUia{(fRKf=4kk#QPB'
    'LsLRtPd`CO`a4FXa0pJ1KyP3xBy~7{F&cianoW@$j(#jw&3m<F>=)C&j?nU>fshx-Bzgabtk_oBGMokNauiQKKM+m46RaY#HyF+#(<Ji-Oe=6g'
    'Cm@@QSHT+X2kb)(6AUjokWEhzqAd;_yJLL#(jd)$qyzP*5bW|F|9Cz9?e|ZAdw=!!%i~k!jmah{I-3Ym@9RcwAy#s?lsY$o$w8enlFy=ZpbM&t'
    '>X1dB{@1vVWa`lV;jMnY?%?a+G6R{CX!Xl;NTlwvbQ$4;pI@Fkfzu~YIb0XOUczYwjP$37%am!0c!86vt~qS0odTa5c=~lnM3Om|-<_STQjEN?'
    'hNb<`ZoyT+nye;1xk0Dc<r+ZP0RRf}OxnKI+=qX{IO`Ea)@A|eYK6aw=^_6CMG|a@`+I$`;}cZ#Dk`1G6;@UH$3D}mYTa%@lfTo9b_oVUkBp?A'
    'cb&<^^q(L*)$dXy90(p;R8SQ7mzE&=6WY;EfKPicVg(?Ig!Cu;`Inh~9|M+PQKOO27oss?P`6%ZFL7)-M2VM#;!-bD?8-DFwk;H`OMW;u3lPk7'
    '<4v>8egk(@OHw3*{g%5#&ZsI7=Dmc_X`9vLuai1mI~3u-&Pr~_A&#Cig!I#^DTI;4WuSnCj6e_JwYi}<Gu)a?Fg(Z%N6p;BX9m<yrDpU~9oyk4'
    'S}x3bQ7n;^)i1^;)w-!UT`MrA-Lf2Wf{^CjVC)DSu*J)_s*!l-cqiGk$lVOEi>FABm4Ha-X9Ax2tp$$!xIVBXq(f0WKyh##M0}9>V`Xrvw{0_g'
    'oX{TEECa?HZe>AiLE{uyO@t?sdj<{;HV4z~n;0KS+Q5=L5bxApUwwkT$$bpU1n}zeSiFb&)`94QnE()K<40DAadbfk)9558J6QJnLzi?g$eLbK'
    '!Bd79^6u}46lU0;9F>5`H|J=Jp5C6cCljbyT&+1__9nh20Q>F&O3*ATzD2prL+hPO{4nVBTLmSU>-=|4&oxr|EgQH5{sJo$P84CNjw1c^hU50L'
    '{{v7<0|XQR000O8001Feb)e?8?j8UDk6!=)6aWAKV`yb#YhPw%VRLC>X>4h9c`k5y%{*&!+emWX^(!WI9{^AwMQMGTE5*Euc4OCVlG=0D_HC*Z'
    '9ttFfBqR`^@t`QX^xxC3c>p9O?Or~_wQGZenVz1We)nLq&9<x>l~${5TGje2<KK66S)47aa-)`2I&ZSFsFl2WFAXZK)qCmF7W1YobK9pWn>0_#'
    'YN4yFSaGLK+N{m{to~9p+`NV6Je!#}AK>TN+1WxbRiX7FoR`HS!|7tR(RH1!baZ{D;7<k}%0}7u+=_pyG^@4xTbj4}T~(D;Xa)-0d;M64<?Jq2'
    'dcW24MlWKOr!$=kWSTdtv!ZU&Vy?OCBAYjnN{fZ6b%RZjnoQ`~0Eq;OI#+>O1995Iyi#SQHdzfIS8AE*d{GAmnPs+z*`C2>31b1{SnY5@Dl2Ti'
    'QP${99Y${DggL;vg#lB<kH+|TEi#})rFE^+27aC+XoJcQpaQjIOr3qz&(p;K&uXDet_yBt+Bg7~B+Xi@hpGfJ)a!JsfeN%?x@oI|kriCpBKy+n'
    '1l9sbh1)c%YQX}U)I@!IIzb%j+M@{cAYOsjMCf4AZu4xOHd_7r$G`pzjJ28R%8|nic9ay{JY?aWpjv6fF#$$Ix-?-^-s?h;Jz&M4D2ruQWM=B3'
    'wNvvr0h*WTB0(VxQ9cCPLk1F5ZZ$Uo!xZy!0X#Jc+GaWY)3DA~L4;yiH<eB|o<uOt2ycXtL+%hOlKEr_ZO!Dp`I!~o53{UEZ<(>;y-A4R$+|4>'
    'C!I|*E8!J}J}3J8)I4srVVVpSiqA2dwr<o+t5hA5>@@3CDXN1s7pTwjF3<tQHn4J<7QiHpUcr_CXBkM?4ah80!u%TElobruThI);C^uPwErwA>'
    'K)Z&tQW#vwutm1Yni_i8@wb=PQ&MB5VFbukO^w?e21D3NodfsS*KQ#UYXq`f&$BFK>9dXW5aPPB0?^48ZXp(yAO*9-8hYa5EvP?5=gl+ocpbYN'
    '^<H*G_9}ypK&Z!Xkv8dxt-@ELe`zXicFa)-Cz|a^HyWsnqed%G&vrzTE!?W97x3H9Wua+ly$N~fMmH(`3L-(kqm-NG*7cj7nzFwr9M0@Vv(LbI'
    'QX4MOSPHvTL!~Y$u{)6Q-G`5W$NTUyR+nS?6P^9#=0D$?#;fS;zdqmm^6A|#rsYj^_6PN2x<!5X{hMZ8t8%G6sE}x}(J7evh29`q^K=`b-QAQG'
    '=-9lhYaFx5@*K7q1_B%yO1o3f%NDf)3Tg%%Q0b+vG+_@GD_gB)p3kGRA8$UsL!7_SYJz%`=6N!{46ar9-Bql{^dBw(9-_F@=?Xi&f!DBVSZ}Ok'
    'X|eiKujhBz6IWzFUHuVhL$KeNz8k&B+Krj}yCYyP`&}&tN6|FBzB7wCji>4Q#&mrj{xiKc+eq+j_Z&PlEtno9z_{1*%B*R80s-mQMRnYR_;mK^'
    'r+2?3pWglVr{0diu;7QhoZo}mYzuJo$hafhpwvI2`9~%Od(oi7cnua<)n!}F^{{TY=<C5i(dz_o*kk|%M53Joe*+5<M}fBk{zW}fH~br6Zh^V7'
    'J&G?{bx;85f@EfvYXi~9&M4@R`!^$9&r_fifZMhW==Lfj4Tl)iy4q>>Xlha>#;*G-NGq_<pc-LmwPJ}X5N8e8&A@S5gKeXIsK`AAscXP5$;o%J'
    's8fgEL+-4YgPA8?;vq$323wVG$q7QD!DChK05aGuSWBa;Aq+^Hb_3*}>n*Jr$c-D9XW)6N8zA?pK*-iOugfa?ihla4%D{(3`>D}zl40GJFxR76'
    'rl33?)kE3lK#O%+tTa<l=WKw%q1&`M5gFJ2boRq9H$VUQ7t$ADfEp+O4Y^9Q!g|nTdcc=UXp_WTuzsDd_59vAj;zxX_P+_-3}L1C7wGR~o42)j'
    '2HV9yK8wzs#i-`63+O|98KZIpD7WI@kRiCA#_B#|uN3uOXUZu70=I4DwB!rp!ywJK>y($g+0a9kjDu+Ej7qBhtj26a>=WV%KL}Cv=Lt$R*d$L%'
    'jD9cma+%FDFfX-lsAlRyg;#?#Qg0`;PWXq~(sP1|R%#17tLfz~D`Cfw!PTZ*fbTW~LG2j6F#=etx9XD6qo1qpPeT!&@BrUO*wAcVBUhQ8AVQ6H'
    '7Coo}B012p=g$y)pUlv8ij)i@Hyt>xC`AZUm2Fdl%_Yv{WujA90izjT4#HX#7i0hBcfi|1@uf7yu!l_SfM`}Ovj)8hJA?u93xvnbx2CHHky{WT'
    'OHn{j2($-KnK>Nwx#iXjqrfous;e^DfM!Ac1YUjJB$eLjqSXkOV>H1^#zi*b67E3;wfG7qKvy%JY4MyUp$xXeItCr_fLYB%-fGMO`yMK`_Ev;S'
    'A*r>#2d$J?_amVVbZZjaJ8LrQI+R(5x}DoF5~CmzI}uL6pFP}<gxowUL`%5ivx}5|vaT9|D%Qm!{1(t})cT$nuz0b<2%%taqDs%pYEcJ9I1`)!'
    'Ab=7M@iDR-=)ai_%)8GC*nlcI7z+Y&Vft9*$bD1kLQNNG<f+nb2W;W@tkJl29a+uB4J&M@#ys}3G>X7qur~_saglAna}w5&RSd0e8c4s-g6J%*'
    'kqc<u0JhP4x31yrg7jSU)Qb!XMP91gf9U-Eo31bHyS>K4o$$C@gfg{*F<hTulnF)<u-L-Bm9SApU)g>zJ$CJKT?W>EKLHIy0m7&TAP{0CL3DdL'
    'jgIgqb@Bp9_VWUX;7DH`U^1Od*z5f6{AxTN(3G)AjOnbvBfx9}!q9clom%K(2r?PRm&5lV!?9tB>1@L7giR>yf!RBx08!e;W)uP=_YJ81;`=vF'
    'o5TuJLHP3Gk6@oKWTIa3XVeMMC+e=>z*guIZNWYMb@{z(xWm7$0D9orO7aRpo_#y9tje#t0OSGPl`c9_w#6kRTeB7y;v)5Z0b*}NC-lkF<+uU)'
    '=#J~&hr)O0){}S}|E;!ahqFeAB67yUN3@R~3n}4ng*!n39}<Y^%6oAci30{sTTuh*JBUm@CD)s-HxD_V6V>PBv6B@OOCJfYyV!cswCUo~1UB31'
    'ZHtTMpBFgOZ-T%q>?5LPUX8ZpHVi;K?kI!$n85yQ!R8<XN0UkLZVw(gxGotPTN^11#bXxd_+Ol)<ymo0rW}0_R_!L5W)B6e6>(iw)s6ZD5NId#'
    '@PQbjE2`i~d&nt9&a-@!fp#SP7ElH*smh$9jt_>X)KCAW$|8Rpfn=(~U<bFh=5S5$0~zl6^AI{x1ejpogqE@ad4gGNlzEG<(25$>1Q^`pIfOGs'
    'p;sv`(xm7-OSdRD7!p9=AAxB#5{wAVUYoid$DgM(y+t>{5Q_$&C_xnTh{4n&2T)kaK(YhXh{ekS0?>~f3PKEKoKNb*#gI|(ggW8`o1L`n!k$~7'
    '#56IA$wP_J;|lR6deOGPDE!f}@d=Q)$+o#p%4PCL=z+%Ko{TL7MTz8VYI$*oFK89K1IZ%Wpd^<_zf1d$*LCpH<8p6@=9Y+txoK~ND--5Qe*j2E'
    'fYP@@{UVy>7?dXy<zcuP?oC>qGhpE!Bc4bN@#!r**_sOYZr~rx!CeAR&Ce??OgLnj2_<Fje9WpW8%mT>i7H%-Y|0eKX4*Uh67jJ5OPf}h5XA8V'
    '1_BD~j9&h0uN+1!k*A<se*rdi$|p(cylm<uq3D#Ny%~nN<~^=0Nsur}5<<wlq@Z**8An|OhOb6x%>T}4HRyW14`*E^hS^`jyF1*0Q0KBBhIG6a'
    'PcZJ`N&AKGd$>v2jz=EOD?4jPkJ1B_?eG+%LBA(goy_l9^a}7jiX54K;Qe4aq{D>}WME+Qwn%@m8w7s3u8z~dFEL^-2#Js%Vl0Ayphl<h|G8{_'
    '+JL;H^3;oCE1=njJo$)LK-3xcG0mI*kC?taL=@yzFzrnyU=W{hXgGg(Vq?--{VWt3$5jy+@33J7g^dRg7mH^pNNpe?dA4krct<&o&}Zz=sh5*q'
    '`Ry+zNh+Eb;0gwPwCZ;DELw)qak=Lz9D3*-5UqM8Fb@X7Br^AbfvNgGrq@8|b#A3n2qpwH9cJg9*J+oYgcs41p89Bm-=G)S?jJ(E0AC1R%k%~f'
    'P$q((`S(anha>-q4HsaMp*>c!M}<ioJ`sQpCYilnTn2IP0z4iyAzBQGY?i-<ma|S#ScZ?%3q&C{;6^k0eaI=VA=4qZTpS7(m9}B!r$zM^LwM2A'
    'R7o=meQM=*CSvP4o}HNqX!^YeTEOmcw5RX(F;PNlu|$-;2Zo)Duu301P+bV{P7X<Q*MX)R3&wovf_hz1A~IcI9d$mW{getsaC(nyy&LIZf6St&'
    'zqD>|L|GOh?|CiaLqR~d&C^Fqq64b*R%CX?jC<rXHo9_ZKlP{CkId#$xW7*8w1FMkWA2Dwn94V9+}=2K5F|aK*9E9kC>|?=+8mK7bP8t45)TMV'
    'z5I#i=lem(J>kiAwY6x877|G?g~#ARlU_pPU7<s3=EsT9Wji*2cOlnljY0^Z!^4FjNZ7l>7d(qiO}W*9+v`ZrNiBdr<k>N$)tg@c;6z}~WWZa7'
    '-{ndlQ+hsz7Xyeo<!I_`kHpM@PgW3+SX%PHR!H^-^&{*oScxCtpTQ0uZU(!*Uyanw5~CoUXXIXE2)m1wPUmZ^oGqx%1AHhjAok&soQ^r|kb+xH'
    ';h&BCKu<obvpHrY(#9n7AuPqR*eus0!$9*r{tti6K*!GD-<u8x*~u}(cYDYw=d<x(cMfY9>=4fRY|jt-m|SCAIEllKlIEsqYBu%;vrOXyVZuFd'
    'GaF8_>?eLVKr(P<dvfwRnh5>3;nm<~&{7p=+?(o!=}->6BxqGqTICYCoq-N#<LF|xKj?CW{5Tu?uZa7Av(kOYtDp%D$k+|_RhKLjyV7$^<DVI2'
    '*?iJxZ_3&MtT%%jFRg3VYohbR&4pzQU?nshHx(9+Eqm9pAHs&a246*VWTa1FmKMElIK)n7x;6z&3eAD_G4ThMVGY1UcEoOQaxBG)3qQ^zL1xuK'
    'I6Kz^f)k-i2-9;NnQ{}#fouhWN5pW7<DyO72M*kjKn<uF^%nkXwDkJ1#tQbqQUrNQ98R8HvZSa@MRsaLh{3QBP-60xP`H*m?Y;RNOuJhHq(J02'
    '(dul%LL*l|^pa3jvp%vW+z`s@u8`<b2kI1YIg+=<4_ox;ZHE*is12(Y&}2wIOoiOe^+*?YZQWpC75Xlg_EM*gh$t2nm<^tatm^@V`s#=0h7N<U'
    '8un*5=KvEr&(*;|hT{q@!pq?b^?V0eY8|Wv8ZaQa%{_?Tb{DYGoU4LvYv#dofUy=Hbm<*|HKEDRy-69``D)Oc#et3}$ImYzbotU!x>eS)Ofx*('
    '+|+2=+KN)KrXY$b*aX-Ick3kgn+!MnT4`pb6a5`~nlUXXCM1xZ36|l(VH)>o0P2s&QMJ?J2+iJ5DzoFF!I#6jhR5z)#IL(Y&IokOfMW+W_F-D3'
    '1|dnpCCQL>Ne=0DQ+VG3hQd|aYb8Ac>I%Q*oMu2X^8{WiA<}JqGX5){7)Us`F0_U4rNpEeA87BL4>3h{>=E2&n01%bpe%+x@x+|E1%{;rEqMhr'
    'cT%-rV78f_Lra~f^ZNu)q52N^A<{sZYBj6Ck6tG*6nM&Ia+P17l>!Me<_|j0Hz~NVpq;ZN9bLBUx91W+qWz8V#{B9kFK1NO#}iX++181GNPG}<'
    '^!3QnDCsVzUeR4LK?9z`!t=iB_9p&e3VTTBpbA*R&G`=lN{$+uMU?LMNQ5x=lj_1P78qi(?fm|A^0y100)`QYun6GS3F_%z6Dq&{nxMjtM(Q2;'
    'hhBXSV-v(X!;ci^z|eGRjO2onuw07hZ4kjvSh_JZ9PS3;C78VZ5dQ%$H5!uE9{g&^N>m9+rw{h1kmwP6g5jQ^W))}`sW+i5RgB+G_VMoR<g-Tu'
    'DkGfUZQ@bOzRab3cFI&*6q2e|zEpX9v;+k)11yXPbePD(b!>#n3wOSHOw3SP2~CL|_)O?h@s<G9{ygDrfybDwJ;nGBSxxLFSmMy_#4UTkZWkUk'
    'JFoL{3si^UU3MYT*afg$oAWrBcsGG9$--@5^ZHYBW(Q+SQls7Kz^j}p=1-3|`Q!$S8khqdt@Qz{3cuiC0+npPh0GoRLq}*}&d!|u{>EqBt`Ds='
    'PRa-1t`DsIMf%iJWw!yVBb?V9r880`n(7E^0rilJdV|<^;5Xv95P(>C4!_EX{Vy{z6hH&O`3F4eHpA~Kns%G(P_iig(Kktp^cDewV)dP$C7}~F'
    'nIAE<<mC5P0wZk~S}L~VVJgdbETU8!MNbWsNx`d?DO^xxMu6SJ{&Z}M(?HPs)`K|3bL0LihCl6ME2IefaJ>T)#bR4#1${o?ck2sH+big!TW`lk'
    'RQe)+0F|iMj=q9hGH)}4^X7P~36?uib&n<|E1VDOGS@>pl7TbCEXOnL=o*tT#PTGb{xNdPhjj3>ssNLXX`X%63pt&XHpv+IUy@CBE#NYp>i_v@'
    '|I4X4`cst;b@#&}XgTCW-*BURys`KzZtEX+t1!L_#1JUoawv0>i3|h(qEoz5mzDB=(}1wUO47W9R|1GFqNmwC9Q^YQct8eGxHT9c&ivcM#OFvp'
    'RGR1Ey)V5^Fta;8Nd%zfn<}InI%CCsQ9cxW@OP_IJkEO@D;#i}-A$=n`tXvvm;+Zl!v9}0^q7tAcupFPP&xU*U=dWM*Mt+^9iLE8Wb6P=tnQ|r'
    'm-9Qo2>$<i=P>Gbu_+~tY%&OUXb?WE2Q-!+*MqNjoq>M-X^3G`L*0jZcs0NQ4Gf4CI3)C{=?@o{Lfj8>aN*HB7iFTlDM0!FYXbX$A7M2m$$EDh'
    'qg`mOens85FU;1WE8JII_=_Z4gi*jmQFJ(kQJ%=K9cclM#V}9WB#x<Y&B%QGae=|l$Dlh0tbd0Iz0>x`&3qu4C`ni5JR+aIcc((QM>IWL5+&d$'
    '5NqA(=bh2PSz)!Uz(t?+<N_$}!XiT7RqgazWJnlr%kZ?Fm(8`pgt_z~!2+&2>~IGi*5KhbeZcZDnuG4|h}{QLwe<a~7?hVc<`3#)JFA<lX&X6S'
    '*XG7}u;C^HgEXf@+7{)`k@itnq^T%?nObKyZ``wc>W)H5z>MyAK<WikyKX$DKph0?&>j7SMpHtVhu`qONBTCB>O?$^p~l(m^B1n*A8Y{e=yPUb'
    'im_0`*;7wY*ff)eqrsm-Ypj-ex_V|`unL5Q$h*UWKYz_BlbGXojFtH?#TvfT6P)xTIH2w7mcSWSaUMEG?ONTr<HDZxHwp*OglA2m$<MxZ1+Uol'
    '+(lDzwzrATR!NFQ3L-7m*_lmwLJOsudtj>E|M4Z7ipv2|Hgx>n<b%*JOJ{XBkIvfxK0M+BKYnH91Umc?tOtGSOwu_bU%n1SeV!yBgd!MxabCwB'
    'AT(!5K}-!c^bmBtC_Fd8k+?~=nB{cWKrv>DniE|vKJS%$qWz=LdGN_4Km8NmeV^~i%QR}781!oB=Unj*npSF~Fw2$0h#u(5W!ERQ-J!$r<U9%('
    '%i$ODJA=FBhAA35(?UVmRL-u^kKg2!pyfG;dR>qtIbn*9cb<3laF7XYyeugG(c2RVU>^9&B(O0p{S5TE-VS&xBq!{<j(f?g(l{F{50J0>I}y9J'
    '@Ye;jCG_efbKC9h!IvG$dMAX*wDMx#dQrJEyN;Uvdz;|U=5#0ewC*e@XO@he?jNES{3OqMz8W~H_<%|6a$1=zm}G*jf-@S~cbhq7dOEX;nHw{K'
    'NttEjne7|*MT{rBcKwmlr1GhR*NYYs^|WhZGPDksS!VQf<XAy$<=7nP#MIKW`Pq|s*(TfQgg#)B<IWP4QEpG+w`i5TsXIy9m-DO$bZB(q>$9z1'
    'npIE%j?egeJs&sdi>b-b=$z=~6lvQ@51PCp1HDKoC-xH3{%1=P#r7#kOplF2I#MK!k^4HLJG?_;8cQw8wD4I&`^{AsLEGs_Ml)oRdWk}O^m3Vp'
    'oAi%mGQE7{dk}IuX&^ys3+iz<!4ygxvv<v9RP?Z;Xrz8zmu1b~X|DI#yj)f3c8x-uKdM!Q0dU=@@W3^XcN{>^*Z5(M$CQKJ=*WI{5}n-yq)kx{'
    '?9+wKV7|hDic&JB=5+PSnHE!VrE?H3)?e>!@zzzf{K9DGQ(J4RqMjP3Y?Ymuzmf4#=Nmlay`;nOE5*Z4QmmGhEiShW`G$v|CQ)_yl%754ZPP+5'
    '_IT*t+bOiZK&_o$+Thb5umC>3XBKx*gLQWT5i8%@LKz)uGpbwOh~BoZ2BGDPq2&uX5fF*MceH?<|M#RDn#NsqZu0C03Y{E4%((pyjm|YoE?B;-'
    'rMWcudi88fwY|JXa7^$+PpOpor9@M2#IgMCj{Ugb-2Ssv+X<HI@yuOIp-z=FlkGVr`TyPw!YUaLw_F4x&<N`znLI^I0^x7k5L2$Qoi4;TqYt;q'
    'J*KKIK15{h<f4HC0G~(d1AnDUw;{j=*iZg}vCJ6EBEojz7tTao)-xx`cuFTrE;Y~XmmEj5v!QWcaj}kZiV9Sz<w?&@*}OeX%3t={ZL=F`>hl3d'
    '#`XlH8GMK-=Zg-VL2INe-WK+2Vvue{Jc0kntAF;?NMFWJ)xf(oZ<(oA^QK=|bqQn}K>#6MHDCSW+aZmNVzz-gS?C?#Vv!KtOw8risOSr98yP-3'
    'LdsZ!?)X=#4B*IYX;ejB=G}W6@HFKnW4mosNB_$|8sy#0R^~@;;K7||zyWk<*@u@qbucfrNt^jv7!_&MqII*NxW)ISqz{=eG9hVBsR+9R=In%*'
    '2?2HA7VhE`i$@2#D<1mQ!Tv|d2y4|l=;z~wBIBWzn)Bh6uG^dxMFlLLReIsR)1$jH1dFn5;0Iaw4iEO2&mwnZT8EebGYJVf*kO<A_1Dqw{=8k4'
    'Gm7SWS=3vEwZHqq_v~XBXVLAJoP!w1#CB0fuaoG^<ZzUe6?BD!cOk{e@4c^&!y$9*zOVC@F|m1Pl*h}?H}p&`bMS3vnbVlt3>BtFMM~f}q4M5Y'
    'qhP+Xwf>SfkM~)mT+L;6s_(aY-m1l<U&r?j0I&`xARV=Ddpd7n>h5G92bqH>FZpR*L7$V3Fl0Y^m7LQHkt_3M{*rJU0sdRgEy*nY3Ed+QU*nfK'
    'd*(E*<;zcNZFGlGaqNybX9#~C7*OVeLfkseJC^K}h~qs{KQ*->(L7JHO-)}I%i*(;*%o_S&bRw(VqyP$rAY3R-}Sa*Qm6iTfX)lCQgm+yY7R6U'
    '1RyXW3tqP~wIAt6&+7-iL`Ed9s}_2v52!I#coj|0hw^lhcNECiEr+5)Z|PbakL~%A8%7DXZwsr}7}VlDJ&SBf*`TI#i;hPOv-u$daO6Os)D*e<'
    'U?`7oBR_^fg<*zus6X*kL_@i+N#C{V6lm{b^^j6>`q^twWlKCg#iNdXc7uO_8Ct%5Nh*Jm5Z?QhKSG{DSiIMiAx3!HOSh=kmA``-Oa;?GJ5oS1'
    'eJ9GI{mgx>o~%B98k3KtzSbA*9vyXot?vL#yRSOVfIV>PW6!sdp{-zr;h!(%JSo`s`MvfJ2b?NkIH+=$7-|<bFAzX^X8u|fig9@R!7@3W=%tC6'
    '!FyCIuI6J{Z+DFAp1cspgpsTVWghEon|!L63klk!m))%>wxyZG?wi-qw(;ecZZo@afc5sF+h8ElWj~(B6Ng4%=vr4iPHe7x9^F){77s~(pf_RU'
    'bsOQwrK!9RgW=Ff7|<JUZk>Ffi)f8MIr&tX^vH?v)@S*h<9W|s91TNIw+Ilv$rjr}zetAi&$8@UJ@Owvt;tEI3#sRL7ZI8zZLhy`H*-qNK}#B`'
    'kDBk_f_NU^f}JjNOh%z2G%xWp=tg6?G3NUn(zc-+K)5DKw>qIP(0OA$=kP$*hPSk)720zM#TJ?_HWZ(U;+kz**Oav48!z9dpp>}8SUq~q0bi@)'
    '?iNOpjLc#@UBGvnb}wi3vxYC+x94g|?Tq4|vY7NHHAM5kc49$0@VSuCmD`^6wmTY^?;LMubpJDkv;^4PKF&xacqdF}l-JG}dI<IxZTAA%Q34b!'
    '@u~2yAL$b4*t-xqR-b^8<?%oCqdfhD7bnT{O_eq4jRqYe4Zq+g2skzUrVF1nK3%`4Lq+%T%BlL)R(uK^$0sOLc)ti<$xJQLC`pj~Nn-kls^Pch'
    '<QxkM9$NJSuWJ)?GeI!1K@X@J2|s8tyBc`gN<|X;i`_bR^EGh~YXMB%1P8ZZAHM;cuD)Khn{CM0#>!lQosl}7T!Ay3gYJg)788;mkBzD8=m9oD'
    'hr$1tfJ@xpG2bFYo6a{Rf!59F&H^GG`Tj|QIygxJ|6cHqk2M&Tcl)dfSwlx>{|it{0|XQR000O8001FeG<%?}=>z}(aSQ+e6#xJLaBp&SVPb4$'
    'Ut?%xV{2byY-uiVd7V~EkJ~m7zUx=8yhuv4YEraCV}OUYy9H7-$)ZVn*)9lLqHV^KsF0K&F!sN9hLmLav29TuY;rimd3`fOO6kulS*(d5jc{rs'
    'iIKLe9MJ|yg|6F5I$09C5(fU91cGpqh^0`C1-3>K)wG?<DW#FBTWuT>X4wj3<*;7~yQ<WD*nYOU8P>IMt7u_#O<Gt16X_4`@t|L$)`hBM6y5*+'
    ';iup3-to7$gpv6E)wgfn#8Fhr1?d{~rIU#QUYpJ$0-x?2J3RU20^C{4eYO!*hXxbR7ufJq3p~aH5IU0aGeTKO{zSn$W3)-=ZP!++z$pCs@xyzv'
    'P_ilsB`@)cbd-gQ9)R%3yiQLx(sjnG2sRrj$^`xH4Mv)3fM1n~mr9SOT$=GVa0VlquAWQdtq79gLR~P7c3x>wTCXZcrF_13(k5x9=bvTacq^2#'
    'e5Li8g*awDf4tC;W6?O)Ta}JxE>r^{ys#4DsI2lrMSq$tK)FkaXiC!PknvpEXD+zz>U-S;eqy_Mt*lkL34YS_A9W{{vMwuC;nFiDhzJA$=G^n<'
    '{uhFB^&)=-krf!`38$C&3xh*=XRxU!Kn~Jr_F*5gUqb~YP%0Y+?hP>rrO?eiz`#ph`0DHn!EZbt$XPbjS^lG0cC~EWJ?>0WN?RD!qCDdq6mp)9'
    'Qn@HgE_#84-rNkH-e8H*Y(k-#+qaToDP~4~=@hg8_Q?$Bx_X<{RfmfIk1P}hbdrf=&&xb_fFv$`)cT-`Efe`*Fh>^v;b6o@CV>Oiz%iJ0b_l5!'
    'c~I*Cnhd)m9|9x+H5u$v-xdcJxdU(kU?#}&hROiiKL9JxRpr*VHV-(r!v2b>>~ZVN{wVB$#e7phT~lCV;atb$zm?A2u7wJR)-9m%_-db&OsSUA'
    'I@b5+9Gd($-+hnHo^**cU&&oyO^&i#1x^i}IsYUPp~CEMA<>1?W)G1Q7BuwRQ#-+>*aDhs!8g)iImcrmhD5}rEEFEt$q9ro9!Ag^xixxT$(pP3'
    'c#vLJDJTxn%a_t6=QgBYv3M?<VpR*X&Ie8T=5_px>Wlk_57;MaCdPq^$q+kb8(|z0fxIE?R~)&X?O`TN+T=L0K^M@V{esVB7}`XYP<qPkCzu$q'
    'F~mO%u!l)P9<PP<45A}<-#S4%a*X8v>d`xNqgjrEmmnTKEOcxd$%wi1>(~dv0seEGgYkusM=?m|x|K~5Z{rNouS?L#;?6C8h&_t&QQ+rj+12gD'
    'HJ}5(?F{rKTPVeT5ilV#QB``&8_|UQsj1<8#e6Ft`^p&yb_mu##7?JCAWp~8fwsb0S<+cJdpa*P?50V$)5C1wPocG0pOm@Q)nz`e<N~4#<>FvA'
    'RbdvvlVd61(b(uQLG-FKhZirxDx=3@ptEBsWb_REbQZ85{E@ptwvOESKZF5f1!$A^QLkr=Mo7i8+I*9yvjsi)_`qFh&LL;D<oszy4nTOKLAR4T'
    '$Hw&AK9;A6$H{h{_Y9`Iz+78rF2>DdW(@NL1{_plUatYbN!ZwMv7a;?UT4PvI)Zl;4+!2pk6`@Cw+0_2=+evhFX(vwveqb=z(_oKs=PvjgSQWH'
    'h->^9Q1?2D;A{vOW0Z4z&u~s>(Gff!_ZHgE-A=j0zjo3z`WsM70|XQR000O8001Feoz2YrsRjT5l@9;_6aWAKaCKsAX=7n@X>V>{V`yb#Yc6nk'
    'omWkd+cprr@2_BVk>r(?b-G=oP8FbO8=ydo_K@~s7y>0xYbFw@kkopeqW`^*q`tiI_D~;ei5$L}dGo<>5ClISSow)iqWhxd#;}TXvf<^4NJUDf'
    '46k`f4I{ng;+~iT*Q8UjXjmI+(o%C^_<~479+-kKQ)v(cSG?_{GUTI{;;L4%B^^W?UXWqq54?^-Pz}hEX+5o+rboltuI3H9x~f=BN^5Pzg*H@_'
    'EVrNu(X#0cm%_cq+be?4k(<MGHvPaX7*(gAxMHP|>J-I<YEq4_{*e7BX4N_<k~uS@Nh&5UN#NZCC(xK$|AOgkDchEc3g>q4AZ3rN><tB12?^Hk'
    '0$6HP<RJ6h+Lh;VY7NZ=ZCMmL=kl6S%?sXeb4t5Y7{|$kzxV{}^~k~!_l%i1RSeubum~Xb#7I<d5pn`K=kqCu>`m93LFt06c)#FK_l*G!b7WK1'
    'i)i2{AtmihuUPJ}vJa|f@pPKkL`bs?M9Q_}D~h*ghARdXLH-Upsx_;EEqPBHZP{i@Nrm^|!+~ASQpCP;dSGDHmkcG~H3t7oI$RPh?T{T45fi1X'
    'Pz+hnn|l2^aG3-$7;T@L=Q22RRggB4R*@Gw^VO4;dS8GHOOQhTY<ka3G<p{k)Sjj4f06K&-v~z6FjThgOB<oOZ<^D>`2p7(;;YYcke8Cx$bZg+'
    '(Nn4nfpL{yv68o7dMMzZ{A)rQ3I0nd40|-QbggJ<5%ehkepqlKRx9u#y@>onHi}^Rskwu;=phw-%M?Y~#xLi^iV4|r;g;t<v9!!LhSEIF3h|P5'
    'XaU(~b2ICc(qzuGfr4GQXqVxB7b;reSybUZPW5L6<ms?=OG77BXPzzmaLBuxeSGboHv4#GRoaZ<dMxuuCk@voCJYfDh?>xBQ_)!zHd5;_3GXQv'
    ';k<jycDuoZ&oQad?LQMP$g|#boFPl_RP6Uoys+X<$6WXouj|b8$g8MEzMF`y3lB~cC;x?a(drn_X86k{o7E24;0Wv+t8u2>z7OzAC4(Ct3ij<j'
    '?PIU?lhql89FbKe>kMen4T?A%_GcfyN+jz_;xsOD|A?C)dZ10u#;^@Z`vq59Qc%tAZm$*~ekCpLZe7!0k(Enr<)P~JfRs{gP96IH_x0;ADP?!c'
    'Tm{Fek;Ta{9mUCA93yufL`ZeXIU?!ILOZEkZ;Fik!~~A_!aQqRf}-e7Ho-;bM0`KWoLLs%8zzg7L$VINc#&~l4bH`OLTJzr-Aeq{X<lt^uU~z8'
    'w^fuQA^)=e{cO9CjRCwx>oJOc^tUM)8|jdhiXJm>&%%^wrf~4z8{oi@n*Q$aZm(WnZ_dmf(3q^Pt;1U{dbG(Lhw0fW>R+Q}RJozN8GVCI@r!Ig'
    'zu?uv8;IYdm$Y2tswoeHQ$EC*=u+G5ioULyvZzUAW1hK~pV<sau4^v1nKCV<O@piNYwbb`FX^&#q|v9IKkJjk_5PDj6YF;}mRsURjwiYNG)F{+'
    '`f=xWA$#mlWE|HaAZ3N>^h#$Q7Nu->%kp_=sATv#uc649jWaG2H&BK97a81A=+^uTVo~4SVob8>nfpWtZDf|`CqrIj;sQlSCGFTchpA<TT3-gX'
    'a24<emMszeQr;rjn%QQ*x(gqu;&!BS8egr1wP)OGxL{P}Hj@Ad)-DO5j!f@1!r%Y+@XK#M{2D%Mw?Bhk)H0!MTYNd3_QpTnWWEFX;Hdm2+^_sI'
    '4fikoQ-K)0Ih+a7raRCvbShi)kR=Vc40FYhugndUio5=wi1<zS%#luN{DD}CIt>W$gRKAz;pP<C^H{*$mObA1$IW)1soi$H@oZ16H~Wu);|<Zr'
    '%t`|2+M=u?_qG|{+{>%MN6edN1pN67Ph+q#B1BzkzvD#t-}rm7-mvv|Hk2)WwA=W0+x8dzk9OBq;6gARA->tzzfuL-Nu?KM@3Cm1Beg!PtoiF`'
    'vp&SD4!GZ3#+)K!lN-t5s>eeXOdHGh@c@ZPAKzv-j!rOT$r>Lwd#B28ZRV}bv~|hCZf)V8x69`M@h;bBrJBgjxPkB;YZ}b|!<|1E>pM_NJB-#<'
    '^mmB+&V*Z}XhUp&*ITkg)Px%JXMsPWn3EfuhNp3~t;l^Ni?8&&Av0Bue+=s=D_x%)h*bO@10l4XFbMF{j!I)s*@|TB26NeOQP0!zg^Kt47&z>l'
    '+2j@1?)u1&jNc#Nn*H0f%*A_(KSjvB)k?(w;8wr-7f?$90u%rg000080000XT$6L}UPA`}09g<K02u%P00000000000Du7i0000mGGA?BbZBL5'
    'VRUI@VQgP*Z)9a`E_7vhP)h*<6aW+e000O8001Fem3ZsF6$StR<qZG;7ytkO0000000000fB||3001yFUukZ0bYX5|WnX7yZe?;|bZ>GlaCuNm'
    '0Rj{N6aWAK2mk;8AzT@;uTvWo005pj000aC0000000000004ji#SH)eFg0IuZ)|pDaxQRrP)h*<6aW+e000O8001Feb)e?8?j8UDk6!=)6aWAK'
    '0000000000fB_03003iXWn*h!W@TY>X<}(?X>@rmaCuNm0Rj{N6aWAK2mk;8AzU<jpsncy0040e000#L0000000000004jiDnS4MaBp&SVPb4$'
    'Ut?%xV{2byY-uiVc~DCM0u%rg000080000XT%FC#{HX>20F@5_02BZK00000000000Du8TMgRbCbz*F3V_|e@Z*E^>Xk}w-E^v8JO9ci100006'
    '00sb#0RR9YO#lD@00'
)
DIGEST = 'e806ed680ea47723fa3e5299203edd0072f1f1a24d206ae2182a8f2ef798aa68'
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
            arguments=fill(CONFIG["solve"],fields)
            if "--time-limit" not in arguments:arguments.extend(["--time-limit",str(max(1,int(args.time_limit)))])
            checked_process(root,"05_solver.py",arguments,timeout=args.time_limit)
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
