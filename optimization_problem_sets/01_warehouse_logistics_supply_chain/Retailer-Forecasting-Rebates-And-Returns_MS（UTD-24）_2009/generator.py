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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '{seed}'], 'seed': 20261219, 'remove': []}
ARCHIVE = (
    'P)h>@6aWAK2mk;8Azb>|wtLkP001*D000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*y*T5EILMza0RUojt0j_81lWX0ZHOG;I)9WAxRRZ>xI'
    ')vXd_)esz#xC8+T1LzT6-rv5byJzqqX*)^PZY*L3Gd=w{eYywHG>@y5$;vp@)^2oBCUI)Ey{NKgt>dMhn~h%Cl`a<{{<SZwNoVkOrHgrzU7RG@'
    '-DYm`l_`rC%+P6?KTQ+6PW8*AFnVcw(Zpcp#&5Xo^&)HHGRd>oo1fQZveKz4%tV()#d%g1Ixf}J*kqomr=(mclTGuv$@0poSzee}+cL@Kyi7Hz'
    'SGvvzt<id=_bQ+KFU@&0N@r7gZZVK#rQP;^TNt&{SvAANsxXC$7kO@tRa#jrlC}g2jvnr>!vg;=@2~s8dw(kPP-zkXM_=jZ`%P=sHcHK`j5hdl'
    '5aam(&wq+mNybZk#4=Hl%ok;}9rmJ9&o@8+*S`jXYpjG5w-=V3bPA2&S81NhjUAT5ZG<UP_3NkN=sLXazl!GOK}D%vO{SWJIiisfM#AHMPknoI'
    'GH`?adUPzKgJsA9Tz%L^QLnq;@lb|-b#gf|pgIeU7Dkm&Vpqp73;i6FxtgSTyj1y2-H4sk+u?~iS{Km2nX2{h|4-h%{d<3?$P%-puw~0Y3T_nV'
    'RRM47SpJN+gyD1SWikuP!D4Z2)}_v3!%mY|W&4%kj<a00JOw^k{W&j5FleCpm40y^!xEKG`Jna}TD2EM8`ydThZw;jM*R@K#`rbHuW>)x2BCO('
    '<7GEdl0}<QIL4qNC1q3S2`Awl3RCJNg#=HFygr^~iE|vTc!VM-ZV*tx%|RcP2Z+w3^d9>K3AfQCnWxdF_sV(BE#{CfkKoHA@5>|j@~D3Y&w15$'
    'GRz&*+%e{k{oFC;jxiVO7VP)rQeK=o1}^_f42;5&b6NQ{?t7;`@m@W~!)D4DFZd~M{FG*uV>kBef!FIXe$Sn_mZGf%|K4EPYj(bF?R@$dS7?s+'
    '{hwZ;j_K3gpiZp9|H#*xfPLelxCvW{+kXrOC-2@JBYHnH;i8V9@BUzL1l{!2JbyGr*7&zIsauwOcFkEQS!;PRE8*GV#}t<w<m}96s*CJE2@x^_'
    ')MU%O{ZD28(|Uhe3c@3b+6(QAFg0;v@rPwVvK-QKc*{_yQ;3*phKT|WxiU6XS&nlht11Qh7)nwt@KAIvpGyc5c;N)cba`)G<g=ud)#H2xaiHIc'
    'K@Q!8tgCEciiFfZHM1m3=qYxe<}2)kKj<_`hV!lDED)h$yb=JLCC`Q?tSh%$gD0dKz-F)p993ADgql`jCRTP3V`R?+!4gj$+Te|eo+Jq47Zo_S'
    '3q+==S@Ay!1WG1VDeC>D*<y`#4f4H1^)#g&tkE{l&LEG?Q<D1;%posc)IwX8nK}G5nLwvjr;o@F>QSeaku>5#@*9gk$(gj<hBQr%laY?n<ag);'
    '8R~aa<U{pQq{OIsc4R}uC!tpP)TCtA7}h778m}UOUiuB&<WoU&ttLsPA!}P@-nC#>60*uDd$AFrKBuDqoFE_>G-S+hO6O@9%U3vJk!U(IZ_?JM'
    '3NG>DP+jhr$dZl3&5HzTFzE|a@@RA_42MjIByrn|ekqP_E=K(eXSy(YU|5ys<NigBB|z-E-iL#t-vpxEMsOM+d+o}4Bkt7Ac49p7ZPHi!ox-GS'
    'MD|<~80S5DuEkZC_applL*C{67*9fymZ#G==-7jj0Xd(f5t0O~Rc)Ugw7Zw0i7qhxhNdGCC6DT4AV0l&YVpHs&SiIO+O>u=D3EHfU2*D;@3R7q'
    'qIjB@{eUBp2ICU8NwOG>nb3mOW1iQ!^?Js01Gcb8$mvU63PNf)bjf}W__1n1vGPQ?SQ3)63~Sb4Vp)m60MT>D`#R#0(e`59!P5#WEwlV7HPg8{'
    'gX2T!4lk)$2!y~up)5g9o2Y~;neo$UPT(nTyJ!@T9IBDQcEL{pyaC{9C??l{L5brEj7Zqf0c3#+r%9{{B_~d_Zt%G9YtuQ#393E@1keh|o!J?-'
    'm?1`aO>$wEK{)*h<T{=xKgeHxLzaCAi~jqFil)f~srcKdq#V(HkmlK(S-&od{HZlk`wv_zD;Y>10-uaqn3fkff2e|@HORFSc^$(yBPNi|I3f!_'
    'EF78zUda08`nYSIG)nXK#46>Ey2yVjdACmMaSo|~d1R}Few5^r)CsGN2`*oe!XEBFcrqpNRO~(|>j$J9#=YRf1!1J*^sHO+2~FX1e(3UOp1n79'
    'sID@{0IF1zQn8@};4&`}8eTh+<u&Pez&Zv2PYsffk>n{sb+D8ynMkxWbk<d|pXVc{Y?wVC1tA|VP(eWoGi_9kX;Sip@Cd9%)r(k#r^3%Yfjix;'
    'xBdoRlsr0Y+ACVH)|&EWCh^wx><drBA)G;B1cD#FdSF-uvlldFnYRT$q%s236g2~;-H*@x)X|}-Bbo}U&B~YXl}yM<Ay0`l+fZn#+t+yq%S3km'
    'LcFo#uo}q~L2gT-S&X-u-S8_lS{;{^IVBAZNS`2$(jO3_CE(Lx&CntvJKU*6A;-@tpuj1;#x1yBtSc!X3s+BL9Kdgd-!LSCF#WjKk${`x#TxJT'
    'YE-HnzgicoI%5G^D6bf5(MV=#pn+T*9-3DKEH7&yY}%wNM@VYeB5gZJ0+9l{vh)<vg5$+SvL+aC@dOZ^)@i6!_(PE<;b`!l%X~TcT~dGquOPW0'
    'Vkn@9J>Kstg2O?4o!omT`iPcIzYu*5ajH{WQ<wNuRwuYK{wYNcfk<tuLm>)syQcD>G0>ju!ZO{Sd`75ZN71oqV%Zt&%%?`q`YyS8GV4r(Awqno'
    '#a4ciTuWfVggL~6IIX5qFum+i1LSj#BC0WO!Vmq6qxHAI@xCwkKcL{h=??&`Veb%a5@cuR4}iTm0d;$*Z0n>L>p@(v*D3suVnZr0aba7*g~h!%'
    'HG1aII&p0bs*%p9L84%KsB)Hgp60aHR8hpZ3^_Rqw=;dGsx_p{|E}4I3s*LEw|bi8)FW*uimwG*p5Utm^^%x$Dlqle8hbT-bt;a5uZH+U9G<N`'
    'lwW_piE!P&@a;if`A2q`6j967WxLJSJv97{YBV;Sw6hX>@Wf0iYfOWpe6X$bvfJmYkWSeE2!QwA2T8>9V|Qw7ky0f4`oTfagbfIUi<2U*R+g7L'
    'Q@%R<5-_cR%mhan0S`*N>~Pn4w|M{9l<Wf9UDG!iI9_P_7sN@h&b1#21m^|u+JSws0BMf`<cqu@bdQ?a7YtUt;ebEojKW1#*FN7v0^wlSpRO)k'
    'sdN2lGdS5E#ow)ciG%T*X8fiz-U;Pao}^m6KvtkDgFKaH1LF&cfJkzX9@hCtw2eVd7XnuUzX~+-D7kak=^@LR#B2YlS1Wz=;L5a?&#oa}d4K%r'
    'p{H*B8BxCt+}~6Q-bLZ`nPtB!B>_6$2v{{tKS2mST?Gz7bt%Owfno3vNmujJRmju(LD(uCuOZV9&{kbe`)wck=k(YYnk@e}czV&6{kFBrp!MqA'
    '568X=w>U7AlfHzGaf{9ZSy8OzD^2euZA9F0HgbPf0hbRGBzBXgwf7Jvleo8D-*jv^g8xOwzpK4qnlNMKWWH-ja%ahGQ^Y5A{brmXk@Pa#hJ1-e'
    '3c7-XA}DSVTjE%4H~47MvT+0T)2*Z+?oJQtzsLPMRy^sU&UH1FNiwdXtQ1kwlGJLZAM-+Tjux7*Ag86d&5)~JcOu_kaD4_Sq-|GPmu<JbRuChG'
    'g{Na9pCg+0_{^;K*L2~8|CaRMJ(A9sP|in>!*$(=$4|O~>Zw6AongsM$E<_pc2oP}R_>|#VNbnU5?$Z%favz!y1a8cwS8~dZ?@cd-dumVW$P&i'
    '9cy<Ne%e0IwL4E|&3Q{yT4mTRBM|dD^&czp;#gvx5#Y6}S@3$WU*&y6?plE8uPL{}uHH^NEQ<5%feXWO0V=Kjjn#`?yX{$u?@~Tp{UL*W#ZsR)'
    '$spc&_@`{MXAQph#NU6!8gwIZvUl<GV<}XD6<e(Y=%_kuWoQrvL2ge1h@M<TUsKW#$GvtRkU7V8dER-0@$7I!9|~vdX?9Zh*8aA4HQQ@HP`^Ay'
    '7C(~fuKK=$nqrK3+(prZLY45)vhFNSlcFvpI@JQb2i#6FLe_4T*G837(i~jYdK&9+PZ|xJ`@DE8&W<R2LdK=erQGXnk2LoB)kTy;N?qnfrdQ_m'
    'Mi=ua1TEdt-T0WC;CS0p?rPj8Xd2qyw$idUl6y4rnHt{T%8?Wi{tlhm2Zcy*EL{iwyA?*S8U1Mt^*)W!KUeY||6YFQ7H%_YmsMzL-*q!+E|)p@'
    't1fg#y#9y)bzQ%NP2qIkHO=$-vJLu*vK+QTN{q~Ez1aLByl4P3N;aknX1H~C8l12TuwibT^VUGAN&e``l^C<i=n5&LrjxW(^E8=OOw!5ZauFgW'
    'b(b-6n`rT3skT?Ye7vMy(cj#~yv?g3HjQ&mO^RZ?bTw0!uc)ylSJVY~be6Z-b1e^*b(G~%c2XHTW9H87Rh(gB4ABCV*iuI|pBL1Aw?~a#6X6h1'
    'w{51bi%EjVVC&QX;7W2Q?&O##EvPk=y>M@xAf`bTHl^=$k<$pHW3xLya-F77Y0*qeUdTaP`*wF-Yx~>3iJ@qv?<S<4kqdym7JO6VjQbaLlhoh%'
    'UUc2=+qT;gyCo+;@RnvTIa%n_)@5y)WJ`>B2nP9CCF#rV4g4RwZdR`@x--Xp#(BOr$DqH;=7*>5p?{-$9=Wpqe(x(3hl*|L&IzNr@2l@u#Mj|%'
    '4D|sa&2hiZ_JT6!f<FPrnax*ZmDwzb6Xw~<uIQ>LcxEmjm*u)Oqq$dcMXoO0_P*k#Tg0@ojOqKOrf(TaA>5RRo}lwh<l#Gv&oYnw=C?FX4s(*-'
    '4@5jexdcPmZ2fm24Bxjs)xvKC!nTFh1lIhe2*QRDdhh#?18a<F4N2QyOa&coDp?_x2$ik4?Xml1$=f|{(aq~WHJ_Qqi=1x6^VtElZGHV=QGlG*'
    'Z8ao4zPH3Xoo@TPH~wDVx7&B`{^bU?)-?3YU7W7&!!B7AUUDPfS@~NUxkx7=aKbd1(M1^doEHv}4lxkA+}h<CJB?&%L3WxsGk5V#UEo<)ev<Zw'
    'uCy%d&%T-e#TM=7`YF3NHQZs7Qnjd1d{yqNJ&qoy@x;=Bw57s~7Bj4t@`d!3<)3MTcY6TcV+9SAOpO$bR+``ZEyUg{*Yt`nE!#7FCqa5{2!mmF'
    'BXQ&ZyWcD?m@LVMeLM56cjoyf24`W;C#`;^#$$jBUl0dNyh%JPaL7*y@2f`aamObb=hW7mm90BW&O*!cr8D#;5fuIze9_ch@*%zX{0})vw?^K%'
    '7a6MSoO_Z$Wa;(7V}v!aNR$vNY9jk~2zSD*)pP1CMDQCuFEserjj$dYBedCKov5-y$v#4MDXBP?gynwIFDZA3rs{tZorg*Y-c=TpJsu^P)UW;y'
    'qV?Ivdpw=6|2^6v&7h9R)-UjHok2>zpt+%R6PvAi`}XMMxF4!F$H)H&RSiw2gTdQS?R>EHjz8FX<G!?zZ*(y#Wazrj0()kp0GaaT2E?ioyJ+Cc'
    'e<=yx0(+@cPfY5T>HBme%BYXf6i6ZQ3!{rceY@1kd9815q%Q=Js%)8oxx%ES$*lhfgmWhW0s$`D&{?`{zOnJAU+Fbpe1G|3zRX*{g1Rrm8G^fP'
    '4oO)3wA_VURt74sN{diyZgvQikSn~Xb@Q`Cejx`BsSmwQO5-X;{}q8+CG^2{yr}Oq#7%LK71LM#4#_zyjFZc^X9QS{$2$m|<P}~21;^(uQJ$X!'
    '#J}+%KBq6evYbj(e<eq<l2bnF47QdJmTF?p#ND^?cwv%;>vnJNJ#tQEKxSIxo?E<apan=#KqC?5Gt2kcnc|C-BF~aoFg)YF?{D0z_rKMXmNKN)'
    'k6eWDcLgYbASPknlnasitpO*inx6SuB-Jqol>5HVN&(_Kjm#J7@7DhVP)h>@6aWAK2mk;8AzbV)QE!t8000IT000;O001yFUukZ0bYX5|WnX7y'
    'Ze?;|bZ>GlaCxOzTW{mI6@JgJ;LAc%B0IKonXJ27phb7k%V2i0J7^zVL!d3%X06+Za^g(j|GwWjq-05%K_6<sHbtI0&s91ri>el~+Lp31>O$M+'
    '|C%Ci)|JeYBD>gBMJ6_tT-UnDjc|wW-G-1xJX)Ai*1J@%8i-GLytugd{P$me`&~rh)iaq)Q*SQ(+fY1&Vu8PRSS^F_LNp&QQ;9xg1U0=6#mx+G'
    'w3toteMcL8@DvItg1!f}>5RzI>c=~NS_UUbkf@DV@6>wluZuj<By}h<WsKaaV9vz!M&v~;+VgqKqLSJu@h_Pk)Gt+4RDOf#2p3hNb6LH_`5{}W'
    '%6}rrK2>dWZfcpYl|2o`V=!d!`K5I9YpfiVaUAC|Q*j(L<amFasJzI)wJs_VMPk|^rs_kLJ1|J3DgxqTD<3XmlNPde9QefA=FvBG<y)vAAi7Ri'
    'Pv`20%NGCm{nw9<jAt<&JG<u$lFDbl%D17|=*rZg$epg{P_kP@V!<a%-rYcjSm>ObZL9q08NP!vmSw5(#CMO2(R3-U1elD;MRi^i-c4X-T1f+;'
    ')v>N5cqRHND-wTpcTbcV;E?OukQf9BI)tyqPZlL$iS${bJg|ZiH?uozHmUNNLeR>u`|`t4yDIGThLr9~JAwP@+>%-7r5Fj|W%5YqEY$V2cnF+6'
    't;h@+S%Sk8A_1FpPu<<TdV8HGh!Ah10juIfn>EgqhnsZ<#i?6$LW`oStcsOf=@c=c44@W|{sHRU-CHvqNO6{6*~FQVsWLuz;O4(LGdM}iA@iTb'
    'C98g<Q>KB{Gm-hKOGaC?LM=mKH~La6gC_L0l`MCR<QN@cX9HA~_^+_><#*_{8_toYr{LQbE1y%c(h+Nj>AjEzx(Ys76`n}`V{3vZRq4%(pU7I`'
    'R-I@Gc^qvmyhLU21JAmZY`0UHtrF?BSJ<B7QYAl?p;(7vk3FWk*sGT%bH;*r`(8<MuIXp*1>LBgz_BI1Qvsf$6hDhKz7u}h(+VhCl~bOeWDZkr'
    'bgH~A3A(pb<$lt!oK-v_=7|||qA<SA8W|`e>10TzhrIUAVPdTP9S&SE1Ijs2*b$=P6@AACS}ZH#kr=z1H>&oJ5QQ|HiJu}tvL9JAT0Ps7<6^QD'
    'KS!*8!z>t3B}WB#V=nezrh_mY2y{l>cJ8^-PYM^k@YJzXYX}#!_h84IHQ1v>n1SQM7RP~ep2gZOtb;B|6!uXT58Fq(#}pyrr+<I2>yCJ-B*&GN'
    'BF6)(Nqb@oS*<uVp2ce&oGHzF`Jt9NCCSM!+D5a+E$Swo=}H4CTSpBm66>Ic&tf2H`A=|lK1O;VqCKcqu%-+UTAvW%LXf9{r8+7_WS<xECyyA6'
    'kcJiVM`|IRfp(!t3wA=Y@czcmhs6iyZkFb*n?J~h2xX8{$fp$ADjQRDISJQmbO61`dgCYW<B#?V&p9a5M`R_=*6RX|Rj%@yQ!xa@-Un9cS?TT0'
    'ZX@TcmZ$KHXc^W;3B7g$L9N!nwT{W^+a+BqXFAvfxIyS10bn;6bt{=_OMtGiq0rHjz-+2Pi=oj;WJ;nQv?gl1i4`sj1gR8GDB)cTU&19;_<}|N'
    '@{Tbob#6A?&iEzu0*p%T(-Vd$*c7_k{SVNFB15O&fIgdM0GxjVn8ohUzhWI)62Ti9iu{+6b|km6htbJFrY7D{Ozv<MqZB{1fO!aK1n#`zAA6r)'
    'RaL~Ld?6ebYeEvax@C}hLfYYsY>S6;B-iMam8Q0mg=t8Uqgxf)9p^k}8FS)ikw=V7x7Z=TTt`f#cQUmnS7IMp-rZ<x@0n6HM-nCFu3@gaA_PrJ'
    '-zaJHDpg2Eb&iI;P0^MtiFc+wLQTBn2pKg#*uA`fib&Z)KuqtwSfRKj-k{R9U;z2pg4nJglY52Qq!NUWR#hnUxj9%<&xgj`d!?gO{Ho`ZS#t84'
    'uAg?JsF`)nNsbC^bT`3gdNsYDOfP*sng)O3_By(~qE?eQ20u*S4JU*IVdytwNvxBIWC+V>HVN0!ZFqV4+B78d@!cuhNB(Rw31^c_W_o>n->xrj'
    'f`z7}hkH=f69;t6eMB8i`u*g#(yj!?seCC8b>tP5-Xb%mBio&hY;!bXpwZLR3++bqN`uh6NsFHPa?rK{rz*zOX4LvnBa6nI*HvY_&|@=rbEt^E'
    '*0bHnoc~TeshST(1aS!&gF<8BBP>Fu6NDTmyuM;0S3d^Gvpq^KlSi-KA#X=XnZ~Z;n|sLKF1}oL76op1r?~8pcazr%qqo2!6>PgO_sHqLgnvcr'
    'QVS*5JArWw9xp6mLG6~;G_g5#Aa-;g|Hgkl9E<$mbp1-Vd~$AUOI<sz4aTWkr2LEqk(q@?;U(xdwXQ88U0MX(AJBL@XOg2H+0u<h>s_HSA1|gD'
    '_<7z(6wiP}6FtrRHckd}6vXr?B&PvUybaop`qA&v1Q}3S24Mq(n9|}0aWj~n_bqB~t|W<W9vrGlyU4RMa;B3cRZPLEPe$oC3t^*m!;JF~_xY5f'
    'DS7y=>H;@(Bq?ilim%&jq%o>5f9Z19+c9UL*Sp|6n7qQb=fX0D%g^baZIDol!T_CIfpg9lXg;wldGeUkgo5E?&iS!P9YPKU%C|WJK$NhX5P>`c'
    'l%_qJLkQ}R=Ko)F#MT}LZja%hSqDEeZ)VM)on-oB%;{v!HJJUnV<qjiwE*$l<o=A}s(B4J{&TfGWYFRhJym|tz>H;*#L^x5-e`pESsv<9qAO@x'
    'Q9i7Yc|KS4#)e)YMfCdZ`{<MpzJmz=aFJAP$vFs}g(CvSKM!=aj*(Z=KfI0pjQ&a`6V~Aue{bi!O_3(txDmCnRU?KPXw`_|0B)S^apr?RU9A&S'
    '9WfKe#hxF74o1aQm6$8{@(VSW1j4-s{n^D9ZI+!1cSb*~0xhPq2TsQ~GYZLDYFQ9K59kEM{oUQoJxvjiRjdxlR&@u*PRMY<XC2>E{T_HFDGmGd'
    ';&q%HveG#3fuqPnT1SHyjA7F^7nO;8)CkBj_mHDxO6?_vjOaazhoX+k`wv>{u|h3Ml<ytt&FEnutFr>;Vu-<wPNN^ZPs<dxBTu)X54*3SiV^p>'
    ';-C62-z3Fqq=ifjQA9__j>E4UqemW|t#+P$rPy%kjseZbcb;<X-g@*>5G6EkOx(O67(Z9^W^46=QI8ctoFPj$Z%=tnj$?|tIClM$4Z({)08mQ<'
    '1QY-O00;m803lpnzt_jG8~^}tQ~&@B0000mHD7aYY<6XGE^v9pTw8P7xRQR)ufXU$h_ori&Y7K^lFd}j&KXy-<IP;ooPF`CRFnisj3`nfDa%gE'
    '|9!vi20)OKoy_dRIu)B2pwVdb9Sx?NZBf=LDVN)%tn{l??mt#V{%TPc8#ULnbdzMty!f%mYyD71>L2o48ZF9XR;NW?*=9H9fl4a%o3z;`^(srJ'
    'w#Bcwef8?qEK90N{VT8bTY9YL!A}n}y`{e4=#|3H77fsFt{1A*yM0>fU{>Vwl$u0pqpK=eYST7dsJy6^doNGvr%cjHtN%{2z5b~zi!!hs4d{Ho'
    'nd&llFo5hx_2X9Kp-OWVq&cSjTNtUne%R_6a8-#~q<LCv^`HOz<%5CI4-JHRU*_sJ^fp6GllcUgRdtfrL0zo1o#7E~{WQN%vUKi)Reg1?q?e^e'
    'LQ_n#2`!ex93)7qlt-BXb;8)Af*|!U1Wb+oMM>=+hI5@4n>6PKajY(t&VW%>6G1!_{{S@vLqnJ0WRfQvJ(*aXswC4@Fi$IxYS&=2Bd8Zgc>ESz'
    'w1`#hH^D)jDWF1_??SZzLby860(?rh4Ee5an593Clswp$#Wb0w85Uhv{c&i~+2|zaJ`F0;VV&ml{+O_$#Vm52*J+aVk1)JcuT2k7OZUeuY`wX5'
    '@VXmZj@>e8tb3Lmf-*T6G-z}cgQy3KiN#LdynvOkWu<EdM@>Hq2(Tri_!PA|gF$sRuMAVlQi5M&%kYeY%q=_`hMT@s7XX<T`L?J)-+RpvJb;*+'
    'a%hZr3Kp3Ww|(kT6+I&QHJlaO#~^G?{u@kQglYn!&d@{myJGCCi~hd3QThRDhY`~GteB_y(n;e>gtP00%QhzwF)bEtN?L%PtT8D)*35|SRDwBm'
    '8+F*#G;JxCvP>TBSPvlYomsDYk%@Z}i1vWOLx-2zcE%mIW|C=AB19OvItb<u^84;$tlmO`%`>#Ag!)9!hmcUWD$C;2CKE|CK)y8~SkQT_ORsAi'
    'Jppi<x$Gb#QVyMIjnqLHZVgjVDTnH3(l(JgLyrfNPpH$&r<VF*wsb@Fw}*^4;(>-GP`G}?^_|E)H})yaZN^VV>OB#h)Jd96l6sQqq^g5Yk*bUy'
    '_!~6~2A@JAE^Oywp+2c=EC7^NqmhFu4Ap=hI;~BQhE{Aov2s<wqdKi-|0ws`Hs&UmM@?=LD13fM^O>j16r>}g_br6~@&do!{2P9KcX8oalUYri'
    'X*_~pTk2UXJsaIXq{xcp1h!L`Smhx1`Wuw;4oWACMAVoH`*V+>fxr-CF|G(;x0^Ts)Gh~(6Hs(tK`t1ed%Df!VS{xBjlRbKEz~RDOg4>kG|o>n'
    'c8k?CP0jkwGpuL6ADzP1Etc!>mT*D)>}309<xc3vP5Pkc1CpURBMuD&=V$|0FNM#b_IatRBD*Jr10V1ne40!%t!OEsvx>ZLjaX66bvc=>^lTlh'
    'psyNxy7G-_*0QY6tMS<?$(Ndh^K)Yyi1Vs+nTs`L?h7tytVjg|T&%(l@BBsQ;F!}4I(H9aVk)^AE=jdT>LP@qAhh6@92yRRtm;w|Jt1+eDLfE5'
    'M&}q<ogux>=dm|<XL&_)dW}f~LkZnX-a&87w4PV$W^!v3rOsYnjF%mXm30DG{n#5a<N97BE|~iYjg5Ns?6_Yv-@d0ylYxf>&Z-pPGap)~dRsu8'
    ')M1r^B{5N$Q8m?BaiE57^h!72|E7MZ6#-MX>f?U1Riwo-y?{%QZqk|n)GMu432`%)36qE6sUL^xKlEckhML+#NlR~x8D9<^^lD$;r;u%|_;0~w'
    '*j{vx4YRfv@FfPcOYpqKXcp&;2C{gN)jcKP3v~7!z83C-7+h?9b$IS|sdWIS351B0bw5sq680sD)vP`aD!ir^9yb(&4`Gt0Z1w5Z4aN<U3_7!e'
    '(A|3MOzb)mD{FfV!62I|2*VdK%^KJLWlS4ijhr73Q@VW#Q>@3M3sW8~3mg&Dp~-<$1JH{rkI>|%78S3dV8PD`LkrCJWKO*Gf{{%z*I6)6>cocF'
    'k(xzB;sm@M81IqZ->voI*ernN*#-SAIYl%2wWeQLvYF14e%SW+E=Z3g^y`w*^<hG%RAeM6dYwQv7AXXUiG9&><{rtV@!G0w@>nbuCp>xqJJ*|p'
    'bdYiG-w}4V?84WFqR9z>F4D5HFy;m%4BK)=ahZ+S+Hmgx(gaCZ+GX}q%Uj#hdGv(R&Ex|d$i~Bj^kTU*6BJgN#h)D5JBvJN;Db(=D|wv27lS8|'
    'jGw$%VZ#0>!+nR}%N6&;MfUX6rj%n^i*1Q$Zcc+ZhGcJ?k`#~!AfrqhMLi6aj$8qs@fuEwh@6>WyJQdA2h4YoGO3~?-jg066u0A-Qx(gMO(y6u'
    'Qc&5@k)%l@1#0gX#Oo#0Ir$Qi`R_bg_%k#lW>ix~ia6K|Zxu)*cDqQGk*Y}qZ2LRPZj2ccU5NnfIM$|Lbw4}~nkm#Vph9c1XJCtTPSJF+ud8&f'
    '8;qd0lQj3#^#)Yf5E&%SSWzA%GB+9BGzdFV-0?ieDmF~8u}rW*k3KP7LTQy1T$w3dWR2GaqI$inkqWkGRfg0Il&{4t14=acqY*6?pN`1Tz`X+k'
    '>=+OZ{$q%fLCAk9TyI1}fmSr)qfa1j)f?1nAUgx79sZW|w~MOz!(ir`EG+w<eWvVW`Z%#mGJ%hfPhcQ8f#LI8Uo_AQt<m7gs(MV@<F|&-C~~0*'
    '6ItBDWJXy}(GysNP4W<caqjObqkbhCvwERLZ}1Z<d(7qikHFzx2tHtXTew2)0aLqqcFQXO;p@Nu-Suo>8#2LzDXMxxPB45E={+gRNvS_VYtY&{'
    'kgjVn{YaARFO{2b+i6>+q_W7ZGh}&348T{n9)WUAl1Wpd4nFgstITAe*3XgU60>Xi4WthbgqLsd(gPyxhz*Yd1^NN0TF{tyJ_v^ScRV1JEw~TQ'
    'gZuGY*OoziFfa{>6U%|86EKCI!8=Uz<-{09S_r)AtN}}YYaJTWwV&Vi+ZiF!WR{M@dve;z;X2l7<Zyy>ixR;<nO9D7!__Ba7QSj>ZoyTIti5Zu'
    'sf!GOGrTiyBf(W&K8}v*;Gj(wSpjz$5yv)59=YFVI4mQ@&ut<MPmCAoX4O((ns*-5FNk>1@4ykt$WxS6<(oQCH?pW0Ggp`CHq*f_27OBURmT@@'
    'LxDSehV>YcrGWt%k&Wn6603f4?%53HHJBFreBSLyDrQf1zTbrHY=m^lISC5a@sj&ilOoR^>Foj$L@Mr-bOpxTfjYMsk_<n2X*pr^0lo-&FEcn}'
    '*#yxHOg=-#JN}E8MzJ-mXS%G@MLH8z`1#4ss-OrKoCG_6(gpA-Nep|+S+GhKQ0_cT#}w1i@Z>8JzrT%-n)r_OY`EVN&jub{Vnd{i95L4~W~|Kc'
    'aSIIt>aI26F~xb5hGOn(^F^B55rhhG8!NZJ<sl_Y9QT{{z^H|3>y5Ya%^Pk=ZgsKflb70Ez?i6IeYWE{h*_h+jrd7~l#n$u+2;&I&%bUWu6cJJ'
    '&(2~4%<oC3mC55@!M`-(-@<x9YAOB1)Nf*2?rx-N%=-?WV0EK0>13HBQjC#0X0}M4oDdwh$KzTP@6vW9^Djk70@QnYoTzC!Bevr9ktew>FC>s;'
    ';8y;zX&RgU-E73sA{N`4`MR@Iyw@Ugn<O>ZJ?B8mQJhjh+?5D#q}k-rb7r1Jvl@RQ2&g$j3H|;6SJk=5559~15Qa@Aj)#0Q7G|NA$!3$d%~JYt'
    '{x(DQ({MJJhM{C975@YH&;vAY_N<zHku6_(Nlt4Zc@qL*Dx=cQ8&Pr!EJG2V%^esT@t?cPQ8!(*q}Y=<Pi8^@Fn76OIPJs_P(-A94Lq;W?L_L+'
    'AvsLua|Q?BKp>GrLf~oMYuqfeP`y?GM(1l!85Rec<K4J5x1FB|b;ER~)1m%uEZfECDGSXT(ZO?}P<yV>zwDLX>wHfv!VA_3eA+$8r6ez>)idIb'
    'Knk8Q<~t1urKw=jYS<PW&|sKApz?V@@t=!FJS3+YZuG8E9^~ayzldCuSTZRDXhgs6F1;Pu{8_D{j2L&CcGRMYVjiWJcwe8P?6dtQmy82PwI3#&'
    'b3LS$mQf@J3>5o}6U9KBo2;^8OGbV$Yur;Y^SN*5KXdG9+#);s3rm1=CXhT1pPWc7+KQPn%AVOHL%#(xA8m8l?upwDo4TtNr}F$n@$Zx-hMiF>'
    'O;P4%n<2s@DWM+3y$I{D-k)??3^008ZX^c<mm8we<b-S4O}}s>o7#!XCQ3I8ZRNUIX=pIwG^=;+7}(hG%|o;JE>{pc50k0bbl%y{O($EBV^aba'
    'h)E0>Kw%ee+sxaRd5QH-pkVpF1E9l@VmCIrUKIkV|DLwa(v5omyV$KtNp4V0De+kACFQ_r>$s%-Iz?^;uM*GnUUNNxdS6#6S-|>0R8u{}l8R}<'
    '9I*!JX1|dg23m|^zr(tVQ!eT$F0=ZM)?q99#Z21i4vD_qOHw|f4Ma6YWJyT#g-+GkSVWZQ4sRtgp1i0i0?`x^YmAGrQ8qhFU}A&nFLZu`&VyF('
    'pG_yQ*jk=gg=NEUh%Uh%sGnbbkwr+qKHtFTg7DR|oKop+QWAkYm?u;hp*1ng!FlQ8FiGYg_Z6o|&2ujXe^#q8%mEl-z>7Avut5<M_8aK(09RBb'
    'qUZaW3Bi7jOcaJ|o}9>1f_~FgW9e41(6mi3^$eiNP%RVqL`xz$v(G9r){Ho7nzd5klrvglMSdpZ%+88arGO$jko*(Z{H?D%Ptsh3W&<~Il2+AT'
    'BJutY%9Q}YjikIBuBt61!P#kr=P5hMB$cyOQR$rNHLx<vA_#Y|^hD1WtA_6!uCI9x1GNq9d{|9MR^Wu#in6n6a>aSrCZoy3ToT^`a1yq4AqkDq'
    's-W;wQ@^!LH*h$3fIsiAn!U{U&uo-)#~H01(__oK(AJlslD1W79U8i`t{9nK2}vl4K>b0onK-CSwI+0095o$?k>a7A?dD#1{KK0xGfqz)`Sr~r'
    'AM+T^nf5vxseU<f`f6B{DO?3{ar*xxUs25qj;JI!YV8CO{mgdIQ2kmKMvBp<B1;0-ATRP<FB9VRp=X=wa$m0&`wZwHmXd907%K7?h!h`K;_yKD'
    'c^#q&W$YL*HMlV%z#&A-oAHtbLeKsmWaRF3nJhI}z7ay`MXJ&v8>e`um<4a2`xBJZpxpuCxE@Z=`yZ*#`ubvcav%Lmo}6{o980t&zy`zR3G5t_'
    'wT3HH6Lpx~A1Os9)ER6;PL&PS4_U^xp8NolYws?CY$x-w(i<~Ovo*|anw^#eXh#19&wGX*yE+fD%fXaSU_a%@Z>@T&)bGJ<bQ=yh3Y2S4wQ*_0'
    '^b5fL?gM)ly>r0mx&_Q%p*ECXDJqdl!!Gfbr3TaFQWe4L3NFT=)YzK|aZXw)*=r;vZrF_rra(iin-mz-MDlv&A?ESx!cPjlawHJ1y31bAtL=_n'
    '{xjSrK>NSY2xjkS1}P9ol{%#LilfUJAqh$Ni%b|X{npp<1q6JpD~SuCNbb`_-0poY-Ya`{eyNP;dT-a!DEU>Ve3&aoIt9hH&)07ex>WuOV!)e$'
    'R1<~y*Rqd`rH0=O%M3qBt+48@IH_jc*eV?M+(PGS_&Je~?eteK^R8o@8O-{GVg3sY@LpD!SU-D|q91ZwdCn@C7Wd5Yn0vWI_z7iLY)G{dYYRch'
    'D<>~T><q{RXJ|iEVox~RV>kmr&!e(s{qjb_mL*3CP_tY`JrKY9Y<61XiWlZ5>)Cv{sP|=eO+WB<z1cD8|KsEm%jyQZ@a+X*RTUd;os->AiNqvg'
    'z{r@npp&aj$h6?sj`CPeWY(_(Gppdz%r88n5kezO!S=ii&o+~Hcs5wSmL`qiGo#Z0U9aMq+TB&FwCc>45RXT`I{Da0CAkM($^0tM<|vOGKbJ>t'
    'MDj$8Goy40FCH0tDPy04gV$06XQxtPS*RY*;5u-%>DweNtD&OKED4g<*jHLA-rUw4Nq?D6_w3}bfScuTDe~MA#yx6i<u;?p88DXp2A9;r?)FH1'
    'DdpO$eP*k#au828{P4_daoU@kCN=JD7zo)L!U8~Zb6hOd+G-$&)q>31YqNMhvvdrzwcGLnP?sWaxe+f6MV?2ncqU}-?g~8D4n{R^?L8bh-7<?N'
    'e-FC9dIq_ZGw4pUJA?e|XW(zyy;aY2{PF~D`aU0ef;MT&n(bP7Cz2-1GM#hTQ?!dXO=X7q^69l3NvOm(&|y~#NLd|o`BYD$hMrA(-SzloZ+w+M'
    '*I<TOq5%V38y!m7kvxKo2fNp=FT()?Ill~B@)q0#>$Bj^nY>&NF2m?ecpl_~b$GT5U)yainq*U#Vm9pOQG2uXYiGQTX3;uIfaca{d9@hb1au~B'
    'ezzEhVHEVXy{I?C|26(gn_d`RP2<afE7+>y&rerk5#yt}EZR@{LP=H`)$!d;KrK%cBldO}xy1jv7mj_-l_D&34zDjpM^(qY4>p*v)S^len<FR9'
    'H04^Y5*`RtBrIdEu`a79i+!d7NA=$I!l?V~*6XvYALGwxHCoa0Q5N++^hU|q>U?^Zfjl6SsZNTyY(ebi<DhnB3p`ywIj*-7+S=~*V0N|}lxJw_'
    '*E`X{52?UqPKbfbhu)J{k`yxzcsRZyw<W&2=bJ%tCTxn^cfD~qm^SyfxIbS<(r|oLOh3j37kbc`*6zUXdPD<na3ZJ-k0Bztx+OW%bqpHuV<Hqk'
    '9e5=^jHtXHWYXI-TJfJ~<v)x7k6wH*mzle4IEN;YoY`r}xc2V0=T$Eqv(&$G_!oz~@tY)X)N_F-SJMFH(;WHUCDdqt1A%=yOSiJ+aGw?#U-eo_'
    '0l4~d4^NhsX0gvBa&?UmWkq~(wMt`p#1EvJJ}a(Qska3h2U&5xO2gN$-?S{)J`XlfMsN8d903|`+aW1{Z+x_}!k&Pl6L`AON9MR>M;#gclkYd%'
    'M^ZldHk!h3|L)u9Q<hG@LSsp;Y_-qVV1{v9!FU^x?NLRgOL33|WSiJ>LFksTw|Cc4JHo>qa|JbD!Z>(}pA=ThE*!n{O@jTA$=JQbd^-f^(9Q)E'
    '8g7!3j*A35Sj4~2^Jq@B;&JbK@jVpqFsZn7+}!$$BcvTpzx!5JCm<pZ$#lYwR>8E_8-6V4@a?cJrjIq%do?@hf>#)Qhau*gyZ4f6mZrVXXGFHv'
    'z;^!sU~sYm%-<q2OMdIYJ40?d=K;BJ>vK-mW<3U%SD^g_aZsEUO$)kqEu1e1Pv_z~xxOUHm7Cf1mTnA)xBe(6ME{?>!9iIUucl8)wPjPI-m{f-'
    'kSw?&BmWTcS6ZT`{$Urk)h|K3vgHnE(0OOUYLGR(@*=mmz1Wxc($4~8*}`ahmYuI(PeZaw-05%X7aNez%A%qa48`4aZ;JG16sGF@Uh`gzn(F$X'
    'HL#k0Oh`j=s9qUZvxHvIF?=A%dxVIP+$IAhty;m)nv=lhTpnc!#kI?0Ux9j4jfh3UtEP5=Jds@<I-4rQya=z?*QOdHX`MIONB8jsLvfEp|K1Pw'
    'Z#yR*p@aA5_bm<F8fAk~Mth@cTN?P@d+3*Qi2k?<_HY%~1A(#+!`Fda-iOVz&{BdZ(7=dj!_Xs0c$JfdY;l80^ijTSQ?Xw$`V7@MBDuv&a?eJ+'
    '3wF`?89_J)JLKV0Q<X#J$z$s6*$K9GJS1mI4=*wz7!SV7_G|@@#rE5+S_{oPd9uR0to4Sr^o;C=hSSXXFv%HJHD^eO6C-(4930E4RYFOjGM&|6'
    'beFZ}twmwDh19V@NO;z(@SJCpg@g4~vWliFn#n4>O0sCmv&zD&WlUm~4VtY#@=#3-5iB8O5V|QXZh|SVC;=m5*=2d>FUv}ng{}oq=$40EPkD3('
    'NXx<cbrL?c3q{F;ZD3``OT0a!{WDhw|4djS920&M6Gxo#(TjoQGRbKeEk>ol3u41(;L4Qk=^L)-ZNN%TKa`i%cuPn~tcr_oVtIPnPlL70DCgoG'
    'q%|t6D)!|}+Z{uLuQ7ZP;A*Z^hyy_}qM>-RjV_LZW;_(Mqy|dp715KHO{YDbz#eFuq;oQV-Yv|ZDdg+@^6MY(|Lcd_o`;IKK<*y4LuYcTNG1_O'
    'o(V(#;{r9osCUylE@|%+%toc=9FjSu6o1JnjJ(7cxYi*y;gp!Lmxt}q@V&fnmGP2WXtWL(_0%g_YP^(U6tMD7oPM*PS8>HBsVp?-h)wE}6RWgX'
    '&c<-n3Dr*xvNYF8sakvA$*}j-a+XBT$ziH_)JmBdN6C1@^o^HjlhmumFFtmi|CGPgDygqx8JkZ%_vYsKch!qdJ%+56DQ#?Y-d9D&iADP~^xS95'
    '7l`f5Wlv(pFC;A-fIOy;Mm#tNtno`d@2)weaAwYNwt=MiB8%DQB?nf#ULX;`ZX}18-g+;B##=V-E|72YGlYvjT|wMR2lvD1`?LJ~vb9}7h|niT'
    'zKQY9`iMM~F6dyrT<`OJ1*nuc@}AMY0^F539|*SAu{rV2)(|~n#09kM)4f#MCx=!<aFxdGBkErcj@Vw>0O<>nk%fv8Ux<#F%Z?%>^zkC3LprZl'
    'C*GfmlIX`CTa3RVNMhKAEIhBy49sfL;t+r=n`K31j!LGZRQiu2cec2!iww?PLVqsx;QR3O@;K1vF+*r1j*^1&SiUpRD7v;pHIG{d4aM_k0RH(0'
    'QV+wl62zTm4<osh_95VB6NCG-ni%x|y=5<h#^Ocpn@`ct`cW=g2V__u4K-bMNMJs}lprQ>pYkdzsUtI=8yo&mF85Ss^eewHp8}F*RF6y^8NUzu'
    'gMl?_{iZyKg)ZWg(lLEd?8W}YzTWQZzuFr?E$Q@43J47oMVMlO<%<7KpGFaTUoI;?%En;$4*{y0?;M$k5zmGMb;3}u8N|qR)ADr$dTqX4z&o^4'
    'If8l-QQNUCa+q^Df3rc+J}gBVCFT#h4T15z3V2{k%po6P<`1~oPbS6veZ3fb-wz|1gdDDlf3vrCvorQTXm-5i?47db#JhYAp!JcXT-hc{INd+1'
    'U}i;qSs41BQ`0%qFgJ%OobS{bTl&MkCvuMY=o1Fr0q>f|<Cg|MF;@l?Q3PPV{UrCzte>4mgQ@2lWXU7=wjaiE-})E>yZOgTa=`5d_m`cm#w4!}'
    'x{TW?89MUcZbiHxf-yXlv}?+&z}zy2V*zeqIFVFg)<s#xK|jL35y%KFSsW&LlE*CZVbo%w?>pb1@GAZ2hj(S|8G7%N1kWj==Ie8ja;nJx+)YTn'
    '4LXimI(ARO=zk=PPOieT+Kv55nv+&I`h>)+1Djo5`>86^sqt=@NL-leFYm~$zB{}p7hiFDt}kUY+@&OZY(&*A91v^4Wc14vJ0ytIA<c8fu(Lh;'
    'f0;rjR-i9$@hGPby7rwZqncaU`IXk=&UwCt#nsgwo`l!XuM5q-ISq?GX~UFqJx_w~t_D2bdIhDB&gdAWZbt~@{df^U|MW@U?g-6>B_RH|DqywM'
    '4Z}*jx)VtyC^;CX$r=rnY5aleGTb+8`i4KgTBMb=U9AsEMyey#bS9EmAbvwdr~Ut-{naB=0b>th+pj_LX7OY~rhhUqdP)3%SN{u8O9KQH00008'
    '0000XTpg1u3F!m?0C5Ze02KfL0B~<|bYWs_WnW`xWn*h!V{B<IaCx0pOOM+&5WeeIu)Ii0v}(3!(!u}_ZFdW#$Yar@y=)f*Ezvf!lBkfBA29a6'
    'cZQT?`LS(L9c*$q!+Cu(LrUo{D_J}eK^o!IS`s5|S2>~$kP2P5m2|Qsb|nn_ISB;eBoRxY8VhWVB&umUms3h3RkzwWBFwTC#>!#85_VOo`LO+B'
    'bu+AM;a1VY=$f>!0w&TQ+~GmLMy(4~$tb$}{o~K?Zr}5_H-wS+?$!4{T*pyV$_42f^|h0U0$!WWA_AZ89NRzn<pSJ!l)G##stye%o-eTBrxtjO'
    '2OxAH<7b4jlKhE+x5j9b(3`HURDn_W?bF8(WT9kL5=vg;73nAo7u^Hlfq9*tY^3XqR}pMBQj`h$-5ZQF)d0UL6EBq>OgT5>ZQu+>G+jNH##<32'
    '!-cwF811~$qO@LBj!OA_=cG;2OwYf_!tqupWBE$!M;79k`TX%hLykq`SZ`H2nz>L7gz(Hth@-N~3l;rowgBZWC88-wqeI4XWuLj=va26-6Znbk'
    '=C!g`=_dF|(|^>RRLZ)nRE0}VlprDy1ekNroBLk~%EgQP6+~8Gm?s=x<}VBm;hn*zo&Y&Wr`d;n$bJnKlt8Jh8MrsZAe2Hk_W%PgdEu+GF9g5w'
    'd?07pP-pp1X4%!Uad)^gNhxh%REzSAb5O{6I!fiDEV<|f5_)wtczT5;MzaZpW^UI?hNYMp`L$Ef0@!CWpzGpoR#zP={y(x%7|=;3l07f;+yRof'
    '^ik`BDmF~ygTWkK0EB}PYncQNSOdpk*2y8HTI4~k2WT?v4txlZ1k_}(Pkmb)SmYMK1%R0#%Nr^KX#W7LKv$I;-`YIj+zR_Ern1MaGrNPZ2Nv^9'
    '0d-A*jfHa=lmAvax7!vf99p-4#^bAfQZl7lO6yqPpL1yP-@Sf=&K`A%G+)VWU`-CP8wE}cojLz35uw8DZXnTx(`E;e6Bab|+haSyrPu<RYr)sj'
    'U^&NQA%;Z6r7RR4*vScmFdjzG3Ar_TUdfuP@^FxzS1BkC(aV?8C8su|->`Ttn_^W9^Oz5s^7VE6jOw%dhY#2%Y9_{kipdZ=W*cD~5`nxS>=zul'
    'ob6#IOxol)vOyQnp#6f+Wf<B-l~8)h?IxHQu`$Fy46yr2LLM%K^#r0Lci%ceJ93QV|LW0ubfa00g6AL}J}h)>8p(*c^xN16!U6tsoP+V1kVi2{'
    '=DL+l5^v%R(yvR<$l}f|evCbe@loLCXxY{6#5JG;zwHe4C0i)PeibkwGEr4}!yD0r{jsUxeZ_n$AN$G)2X+Y7Kg5owQ6Nso(Vn)#T3OOrID0xR'
    'H0-8HxYNUI;7_5oS)Y`-*424FF608D3+3WqHdSF3!INVt;L+IVF+udAGy4}W!YZSOVxY4_DP;5n{d5+vAN-NqLbi_F`agsLWCduG_ffBBj7CVs'
    'v)X)<rn3dz`}n|JY0e>MwdDM1M)p8>qCvNlTgS%q+dh`ZiO0!yn)eK*yue&rXU@jWWM&NW1O^;bV_rW3fRnJX;bK2&IK0jd19SxMC>{{JeICL1'
    'lWz<@O3<a3@n6vK{AI0CFoBVH^i+9;1_y8N;}F;QA)xL$ir{Pr7-N)ke9v%BXVC#XpLQ17&+S&Z#J_gZH2ND*O9KQH000080000XT&zo`imnO('
    '0OJ|}02BZK0C06;Y-wX*bZKvHUt?%xV{0yOdBs`XZ{xTTf6rf`st*wz%1I7~>%oo|=v^<^MYp?$cH5W0Fer((xTZ*1q@4H``QJN3QnHlzZtwci'
    '0NL<!IG?|n(Z+H7W5tVI#3Iw>wXl|#QKO|Oj*)Jog11&|M8PbNIwRCJvXwAV)9PIE`qD%-vlWMb;E0S4yoJNOoyT!}A?ilAHu`L|y4bY3jv6>B'
    'MIMEXpJCb`f~SFG!HpSKj>FLMy4eWHFD^>Hi42q6thcQwlag6R_taS6jw~)B_;C+yT2@%0mFb_l4+{}9(Y-sj&+d~wS#CsYY=(3m;u6GAWxRTD'
    '^i~hC+l*IB^=k(T-6=TW2=20)Jta4^7AjFxD4XoBuWw1}h+N$g;!d^PcCCt%`(!suzM1*WU3yFCH{>c&>5k0y<XT;LQBlZsp_N7U*9Rs$ZjzD)'
    ';r^h+4K3)7GGMbwB&+k1MVrNaVr-j~51SPsG>My-#s&QD;Mbpt30daZZOS|ib~M?S=Ox%`BP@(O2jC}?<y=zB+d2~PsApy_z;q@Fj5@W`mfGy$'
    'KEaa@JAPadcO6D}FNyc?atpsUCad9=*hHvScbVMXELtWEkN$)D_^EAmo5UaZ7F_Vaqh4Dbc;mif$_jg=p!OUc7#@O6Wj4Hx$w0lLG8;P;cvSp0'
    'CiLan`_Y}fJ!W6v)S|-mg{1L^c)@1XRX&rT9#GSR)5t3O0-`OF=Bg#LV`_V0sS_8d^eTEDNPFG(*KJzN_GvqVqhaYHXvA=v^q!CbGausTlb#Qm'
    ';{g^|%T_;{?BU=hDVupWh3VUPMbi8<e-HDk9rXuSOPznt0x!7WNOO7S;kPmBVDvaD)ISeTP(ON)al~x~I&#aXD7TvKhI^h-zn@BfI~=OqA6ktU'
    'DbT}>4`C>W;mLDQ2sZ1*@bC7s_k&P|pK+;wtDVx1YVas<qOGWTaDw2H$ntrQe5VSooJ)em8wMy^2mn9~$%D|+jp7L?0I%b?XYCeEv*{GA#I_1S'
    'Bz1PPtVD)OZsD;4WQ66rN}McEXNlBTl_1yG-;AROh$S_E(Hl1)3!nzm;e^u!5U<B<NgcT2s?a4r;gO4vS8x>YM|E{`MDS4!&6(lfeM^4<?Ef8z'
    '<&G3pr*_~Bt0}->&=@$(%VhehhxCoq%qBgd{z!<M2f&sUIfd{9cDxUdh~W>wd<)581pEkClf3Y1Z=4ePA1}<DH4Rr~qMA8)j;OmD01YM#5NXR3'
    '_ZW5mUMX7IW5cufZu30=@SGW(CSf`@j#uqG|L$9FodlIUFLd3skV}(1j_02>`03N!>ilTIULJ3sP;Ac^q2Iw1C3n|jW(py|FGr538|%0&{|^aA'
    'YH<FEnqA~i7TyMROHdQU#bBQ+90z-(w@c9dTI$D4>eC4v4=4J#R@z24ckJ#KBiB!gy9OtL#GCOeXF~s99O9i}9R;f91+ay6lM!3RqyfwAJJIqo'
    '1iy<cC`A^*qJJb4ITNwEW_W)BzesTzD6$z~-Ylt7dAg;v>UsOkyNGdcH)J+Ko0+`YUFQU|lDqWh=%bQHC<-C<w%WJ~QE%MbK57Kdf&m6{b>LDr'
    '+(bFIkDLQn<!6Qn88NGC6KE9-H%h2QfkCLD_?EX&VLpjk`~oAZ9bw&ytpHs{JG2f5sNt={)44D0R5k|Ck*E}1ge>8eQb0+^4OSw1MTVT}m3c$%'
    'c6Wa0E}YcU(L;9Qs0>RUe-CN*=5~r6fWh6>VS>PuS88}=(FLrXAn;+dc;dCkkNc#9QgN4hDjgx$i60)wX^r%nKn<K|PynfHq!6-Hm?0<Lp!{8h'
    '6`FB%#o`M<=K|vvHnBWg#5b-)b8AT93fw`F=jXw{Fg=Z&x|yAE>%oWc0)*9XIwCk8)Gp1ef{LZTx34CK#y5k7_j0lW#A%3K5<Kk(e$=XT?u1wH'
    'edmePFTt#L*{A|U13^V$!O>M;Xd2w}4!6kxLP{)coYWP$a?(hW?v|{gd4-ZxWXUAWom7%6w;6_&Omo@eIaa8lhe);%WDs;Y8kd2{6-gU^Zqu9P'
    '?bs}pHw%tEAu^Z;OHaQv14`R;cg@H%oj4s<uqRsbwTYV<uo<i?ezh&}9z*_=p+}sn(RJE;S>!YpP|UW+#RlE*SLk|?{aOB0@WzhF`kNoL;yriX'
    '8gGz^2pm7c1Aof=>iIeivZdq}dxsi;TR^|sLzvNBTkuf%nZR#Id=%*N0(~J%Jc|^cB8~@q9NJ{WC**Bl#IuD_9wlC16jvrWy#!B7go084O31Y+'
    'G5w9Ekp8g$>`WGa{Q1+nfBf}*JYvO{K*Jnz2bVD9<=P98K|CXe?$6Mud5+@yc<LA<X|rDHmNN-pT>A1a`&v;*M;{QtYX`>G{0WYD_Zo5g>iJmd'
    'b?-In4iK<Cp$<6exh-#M*sQs&bP2Bf)03;;U5;Q_L_%WmGc<IrZ53^xB(sPGkH#5m$T5xJ1%CvuNu^MnwUO!CMs~)hB{q+rC&iM-xdOkafEJ(#'
    '>!h7l#-SR<&mt5*o}B99*QN6xs<$wX2K|}LzdheVw+6*hAq?J*>A7WywN|hkIG^qtEj!nz^n#4a=iV=%w+qAA_l#fpXfY5_nSrA6X(+%>b?K<O'
    'n}_>^%p@Nw`V$eMHZpTHFBY)A>IEhe$Q$f2!`;zFa;la?xeLrs{TYG_UUbPa`_y*ek>Af0G)&_r3K;?F0Ccd|*NE;Z4&DTFH||ttfGU1D8m)m|'
    'Kx$aGOvpYv-a}c)hZpch27LjVJ?}Of-r{SMj$kRWn@Jz@_2$Us%f3PSN@vtlg%^LLJ91w3szZW1qYmj&l(ssvf38cyAO6%hu*!Z%ljLXzwK%z6'
    'ND!=r#z6v77E&ATz8OA<h4A-Rw11MeR!b=E82-8C>G$Nkc?Qx~nWJ!uIQ%GBX2yrkfN9f+IxUa5?JIvr0Mmv`8M<}fR_DTa#s_34)DQi60`%oN'
    '@SdA>VE-?Ze3_gw9{mIg^P|7>qaS=c@D^x3`k4zSj>8u!a46@YZOBLXO_xSJP`GLE6X(Z>a&zFeGzot0o!%pJ2)=S1`qJUM3SM;Dx*Q>@WJlfE'
    'OOj=mJv65tvs3R|sXLb*ZZ8)v75gP_n1Nu77rE9ld5zQf8TlorQ<0{el5ukR*k_7&KVHB4Ck=fbaD~-6HaNY9`PPoQ^uj^o$Ee31w-fvN>QO*8'
    '>c4o;KXF8R)*k-`En{JIdxQoa5WnoFV_`8bICi7VeOyn5QzW{MV*hcz@SPHh8=txiU84@+-h(-sIe+3sXE7nrC{BNfDb~MUE$cP%wO*4sGP+i*'
    '=E-H#<uVXn5B~+w952b4gbqJ(n)ZG$CjH7czyt>l>P9BgQ!YA3av<``Y!f2jLQQAGqa%flzBT)31x=j(OJd%3DhVp0(2+IZRebGf`7AL`4+uCT'
    '(h$E+WyuTpeC3-y$bd~3dN7YaK?QpDzgNKgrF#b$EITMrS$Hu%eMWYEH0A@^6_vPh4SMt}?(8OoR1*2-hO_!5d#=jJq9HC4e{3RafHp4+W>n|g'
    '{;mhSARR$iLsk7xN_ZvrP_mn@Knra;DUT!J16|L^#eV@%O9KQH000080000XT)bT-X=xb%01iq302crN0C06;Y-wX*bZKvHUv_13X=Z6<axQRr'
    'om_2m+eVW9?q4xiTUP)gkdb7^@u|#I<-F0xcUo<1r|!e?SSXMfiikh}0zit2j{p7o>7D@wASrv#mDs?%boX@k^xF)WuFIloR9xMaaaHSAsl5MD'
    '7x}AYRjgH_7wJ0Al<D}Zyh`7)iWf~<<hAX+HVrDS)h8KK#?2~A=XS(z^!n=6t1ln_`<E|jqMp5)pk>~b^52B&$56csLglS>l5W;$ym%X`%M1FS'
    'x?W$RFC$Vly57=+fBPX+7nkpX{j1ME-~R0g#3SI2fDsTMe*Pj5mfmxd>S`Z7r&s5f$sWVd5UMm(>p(4wO38bj{;6s4x#IPV(?+jrKX|3=AB@Bt'
    '4AJ>!t*f}vKF=bog!AU(-#`8iq*L!7xh7`U>0M4^5_P9@9-WMq@jA_(2t?h)`9iBWPgL5}sxGn(GrQD;CEpf{7_Vb5><Cca?<?I+UBp$D62*C;'
    'YE4Lpyo$gT>rqn0kE)@UdQqiiGge>FUslCd=PlNG+$>gVQLM{MH$-1ut4cp?(h88XjL6X2G|@DC?9E8ZiC)r@)-=^`blngmXi9vigDa*mT@oRU'
    'Lf2JGauuhwR{s@e8~saF6_s!27<ijJec0%znE#;{jbFxTRU2^B1nKQxS<c_<r%-JH3H;}w9Uem$jbS2a0L>@GNH%4b5+}9#k1zkY1q|h>GyL1h'
    'l}1jfVMgc}Ja<&O*;EY0P+Dn_7%d9se&aXAz0M7-2dnh*B44I?YVne?%!!{sE%RD-E{a6^BrOX`&|<@mvm#Dv^o`9hZ__MC?>tg?-rdoXMl=(%'
    'hg~&s|Hx2F_GGY(PzmcJ=4Z4jiu*}VCYI8&O4n(VZne)mGUQrycq(l>SnsC*Z0N%F)Vq>Ekp{-Z(JD#vxO#FK;|1>GKN(O4v)+*v>R}~K>tV#6'
    'b#-n4<`ki{=bDOl0=JA8#fIeSeeVToGEo-;x|s|h(sv|D(no79TjJ|Y){qVz!z-O6$Glk6>KmH=le%EsM1$#Ov^<wklL9Sb`iqn|Q^lq!H_ahN'
    'UZ+ep%pyImeFGzp*Dy?(u_S$wrL{F9c6gGKw1p&X`3;Kj#-M@@7U{94R^%2odCMbO(>kpQ?44SsI!kKLN^lKB;}h*0Qd4CobkIUtL!3mU3lrvY'
    'CuWDrZW<HXiJO;v8hE$Q4~>W&ZB6}EZx6X-vw;Y$bX+!!jXmiWAsBUbivBFEUHT6NVi&^$St6OvO)HB8uNK}=D&!O5CycmjRuBlU!s~M(b$QS_'
    'vKHbCY)CsMkYBZk_tWQeKl6^VfVW%=x-$=-0(Zxny<_Lw#SWQd2TmM8yL7b8>e)W+X#{O-YLUr%&k|Sb10gW6meFJ&2E;=Y(%UDYCjjBB!+F^R'
    'b)4zi&*H~WJ@k!zP3!d^)ps-}_jl-KA<@$#*hN!F#-IH2z=9%00p_Sxm?UmuVt)J>As7kOVx<@N){(-6gSQwo_3WG|O~|Rc`p3fv9|ulkft-;r'
    'Ks60e4TT>RDvTB}`Ma&I(q(E^UN4GL8`hfWDo^wd(b7afP8oyXEQ!WY-G?fsUcd7#Oe3~hV0SAkj8~Fwc?<k??{T=do+q&v2)a4JxKJY%yUQ8C'
    '^ho%++A^&X#X-xo@n*c2&Iz8=sic#P%yOx#T5;6-r>+XGXV6Qg>*A8)KE$*H<dP!K%Xb`*vYsq@)*cRpn=jP+iCU=ls#M>rH$A8A5zQ2u(P*L}'
    '*+}TUDC(wVe;Y*#m6`4n6*Ezvd~#iHSY;4u^TTVj2wnH&d9Y><O*8eV)4Nr}{;a4p$+dw2?_urZVsk4z6|^3i1mF7=a=AflVw+_+X)pPpyDBbM'
    'HOF(I8`F`7HCjY$0l0gzUbK2^aZP#3tZ)4>5=7jS&H+rlDUqJwk%*ti^E4w}(6vJzn{9@5U}OMoDzIh{oF|c7l%y0*Q>5&%#&DoqlLDJK&-P-)'
    'SkY<tj-?k=mfV?Z@()J!S7OKZqLhYomF<7+82laa5JUZSTz1<cR0G^WH{<ce83Q_;d6tlfBPjy1R^NZGF5$>U&|v0`$EKJ1My7wrA9%N2>*pQ='
    '*VY=))+f@ipC*cSp}=SV2PVj<Bi_%T*iFx8*au?Kv&`Qf?pEmM7LwcrE__PO;w*JCI%QdSfCYegzi(-+8$7&bsGCp#|CyGs_q*xE6|wOc5?)MQ'
    '#tYh%hw$MzggqDCLfU2dmp{BEr?L%RSlZ)Jtn0XT6$lD#6v9ya=m`Cu@-6J_DLhoDzT*XrE@lMrV&=lA&DI61__6H~)6n%j%g(!^t^1f^tL^BS'
    'k<jxKJx_a{l-KfrweXmk*p?L;HMr$RK~_)6ykN)h<Bf5AOUihf$P6XJ7s+@ukb2O63;}DQXV=cMOwq-o@bZQ^{sxa7R1$g%mO9`pyaTPF@R~9-'
    'aXkZlwVbVKm`?m>!(e~c3lD(lNHZY~_5x>-ETcM$DI$QFSZRhsu|;<vk{CKtheLQd&X@tyUFIN&=`iyCgu9`HGfA;Z@;M*=daV-HNR%R$ahh3m'
    'TkANF?&1=wW+{tw7z+f!)QR|uN4LF4fdwLtt~HO+O_;f4(jfDqOoD4MWVsR1Jf;*g|7vMTcNCuKo=TcFjz)@gS>zPa)X+)mzDQ?0ajD!)QQ6$6'
    'q=eDdnN?&^*>gU7*U>EvHIN;8BVH(V$qw1G>ymk4myQQ*s)TS${VSOmZ1Ka&2$_P5x3Ay5k-#N{(R>Z>!S%I6=ReRz$!1&>mmP|Anj{$*<+u8N'
    '=Inz&9WnCvfDsc>bNaue|9w~B0&yU1(-?4U+UN>}K$x!M^t#c#-Yrnwno#gFVq~r249Sv_FNAIe6g~ZD>yBS#o}>&BB4Ic!;mH|4W1C8xR6HVR'
    'CZnJUrIG^Z6p?gqckwV_?_k2sQiIF{oi-0Z>)RiGcufJS2S5n&D9%mE#{Ve>XTC}9bi-@XiMAn|WDnz*020P$kKfrKTctBmol!@lprNdtD@&D$'
    'UO~=^97j=c9RpN&M+;R<AmNbI!9#vQZzhHCIuH>&VpPRBmwTr!*Jj57V?rJMN~2rehqm>`v_cACQqdR;*mjn~$HA5~qU5CH3aN|-2Hkh52~9_-'
    'njC3F)|72QXH_F7v*QL6GWxCC3QjD>IE|=t8U*>M$KgV`*g;qq^LQL8%yn7No~k33wN4CQc$;v|onqYeW*xPLoh??+(4PR^nf-{>Bmzu{;+QKy'
    'V?%)1l$^au{px;JaDpFY{DdlLq-pcfj?>ZnsbQP>`VuDP4U%fwY3~9zpS5G`KH2xmX?~ZRO280=HvC|9G&wjetU)=>f0&Sysqj}bIqxU-&)x%}'
    '`Q$$UeZ`Lz>lr^b!M-gm(-O?ti_dlIO5dexTkg!_Ihiw<SMSyf0~mYh=Xm<o#M2$Gx-^Yp$#e@-Vr0S9nI}H==~df#mMAHv56W#QnR5r{eh-`x'
    'dAzc~AY?q2Nlq|nkeS)QiQ3{-ugc2=pxG%?br@~2Ztt?%fVCxKOhZX)T_idSZLi_yP{2r3Fz!e(AzrhhqTv1%n$iG8%$usrHeEU!4%1pDloX;$'
    '%Z#Zv1RT~GA4o1V5W<zwauU%ie)QOTkOW{G8Yni{Iut;g%jZR&>${kZIE7$wnme+AgL<y7x>6PPWE*4;cI3XBHYFv5DB;f69BLEtxxCn5+u>#>'
    '`*qtz{B=}<Xz)vdQ3V9#VH4*~+B}g^8X+X?+K8leUm@^kOF%k^Lym0?y+ZKTC3riP7_Q?W`8*V4;-_M{lu{bdB4%y<CDYHU(Ji4NY8N1${;il3'
    '16qs@bu&t5l$~rme?!>hEEIwv`xRNaM$Jm+5$8^DIaXUeq4$NMtk2}|GRj8CCQ{4!-bRuzDV@$<9dH%gbN2H>myHqHI^Gd?p)==S(V0q<I&vMA'
    'mi6%i;WttlDIZc1u&!uq%MA~@haLU+xt+Ingba2~y^?~FNQzvM%#DgFlH)JYR&I1p0kJ-jV{eH@Z7|?Wb;@HUh<769R{a4N+8T%By3&tJSMc^L'
    '%T`*e$y2*mcl)exB#_zBH~rB!!_m2J%$8iO3=3&8aqg51E{K^cgb=_(@0SPyFe6(ruce<KrR(^KBh7qG-9SHb79vdg_~A{z@5br-Y~~%xk{Tl?'
    '$c{w4S&Gy(5FwUq#n`EjZMiumSP*rl+O(vVZU>@mk~Hu7n*`puGLDn5A1vPwy@9Rk@JO-cOOGAoUTxDN<HEuGNj;Bv$i6NA3Y#q8nmJ?N2FKZ<'
    '8E#x9rMx)#Cwp&vWmA-c1B8FVUqYYZ%LX2VU>>yxHt?EragfaiE%~1EMc<}|J_oe{Qo+*J2=Wc9EModL3}dndQfQn9zrce41c1f?qjhElozIr='
    'sErk9%`q4GryO+=y4(K5kS#V=h7jo53z@LCm2K4Q%GJ%VGv%iOlw+!i^MbhS#c!sHgbd5b&*X45j{BQ*k(MUG!^xN9rdka_UHwpN+Ht2+z!zzN'
    'Q03A9MHe(!ZeV0ZQR|2^v`EOg;`JOg9<U!aIKApb;m~;1tzqcEPJ?Wx$dw6H^2;nnG0{Yy-0W|Ak*B*=+sJLdw})^Gon^8tKhw)5;z$)?Hi|#y'
    '&1|5*sGp%ZTfM_=n>p$VU|X@2^R&mp9y%>_nvs30MQ$~^Q=F=E@-;TFJ~lOW3YrwB*eYHw(_Aw}IJAr#zORrcoYRff-!UKcfM!KqW~u>JY;|SM'
    'fNEG4+}=SM1BB^aQ)!a6?M5=s?G$}wBMaYj3w1l%zE9^|=V)0X9T(Jb0juP&M~oLG_{kIX>|jP103M#sx!2-u>&u_~i(qCWm1L*>g%tUz+h*oC'
    'YobO3lgtQ>7}0=k2hgl@_1=zq?^enjd{*=2wU-|v-iD!~Wu7UV+WNb5rZ-^9Z5yxQA`p$@?B0O3`g4~Ra|%sF($)@`MDzb^eq+icThl1~Vta>2'
    'v2<mn$&qmGA~i5m*(SAv@-CyQc(jSlbk-WjuGZVJt3AI9ZT$k&9luIJK60CGIn+2(e~wN4`KOk=pf?-KvIhib<XsR{w<E<dGxXjhdj{joolN?t'
    '@O)Be2;+-A6+QG0e&zgSg9me<S5Y?KQD^)eBavWC9^EK|Sv!50@kuvygJUuqk_9%_7tfKkdBYjIthsY>gJokib80564(G?FqKYoy;O?25tF$`s'
    'V9dbnmHPNu-I3j9qa!6HYmUb1;|D||@pqs7U&GsAbkC+B`Dt=)reh+{t2GKfWRM!%9?Vj%p;~*g$=ySMilQYk8ViD!CL|$Nya%Z);Xax<X9)SS'
    'A8QI&*-!UclR0tq73Rm7VtdeLww7o;4%|8o?W`7y3X?nWwU$dd8D`ge7nd}d{>BJn2ts9ce^-AtwlbQNc{PC!U-n?cK`1vr7*WtORRB-YWBBjY'
    'd4E%}_a$gNh-@AIJL19p{j;bFu6|=-2#k0hDWdRa#O?hVQg-1LIpd9m9sqBpH)TBiYm_f>px0(fJsoT#SQ_hk+D<@WPap@8Q#*a426!k_<KqMD'
    'dQ`OI?0e3Fj+_=-<+7X3yaz_@uO*d%CS!km_HV<R0L6R%h91u1@BH$tif)4M690kzkv&wJH|x%Si5Dw-2uRUA&NbMHi%%y9uQ6beQ52OhD^Q1A'
    'WSa!5!%>ULKMXj%)#Pd@)mIcxq;k-;z+J+v9;+{~elStW-v6YnMe>j>k6j6aCzPR{9Fdreu*mjIFQhP46>PS}9<`?zgRz$<$L5he<iJ?VVv{Yk'
    'eQYEx31=+=o4@8!6VEd_oLdyxW}VA19M{TjrJDVi+Q5_ZHBf*tu$+$4KFnsFi!(>9UH6f~vxl%bsx#box>BQsNg-Y$h!<ky#P^qIHF5ICrsiWl'
    ')9%nH?0N|^10PXbFk%Zovq*?XNYl-uK_!jm=@4q7&1EBVgkhs}BaHpahe8s^*oc+mNgODe3SG(}F=t{XfW)PAIM@^CK%(f8E$~HltJda7qSY6c'
    'Gxw%N6|w0-yB*d^kPTdWmT?s6ZNvw8b<?7YU=rGV#i%Tj{^&THucNOsno(UFjcnP=>-aUgiH-@k6L9~KLb6eZEJs{n+shi+_VSxOa$xaA6}jsQ'
    'w<;y|rPolINYp?!AaKPg#g)`vWGdHu`CtMOmgqJNn8|SPy3}!<@@=6fj}KuMxbdCy-7FIVySZW5<$pL_)0E8e6~o@`Gp19J_tIjy;CXPW(K}wD'
    'xziTKtUYPrDgQ){?&Rl_iDlN(dlqneCCkpV&Fr3O<h~zU;xq}H3Eo4j-dygfiWr^x5#KIuuQ5nX!eu1E<|4#Ve)1c4cQPtU9G7L@@$F##_(R#*'
    'HF*qeAZI?m5u{Pv5DRmZz?=ez+<yT3<tlY|d$yC{xc6-aq|f3biMg5}(HCoGgj}7*c&)t<JLH`>B=f}4Vy5t?Qz~G<x{RuK`q*oT=EQ?qE*3Hi'
    'Lx+%{r;UfoD=a|!bbw~&Y%vD}j%`Qg+KOAsG1@0u^L}!4uB%eEIMndhL#^6nPyF@I23qB!TEwM6#H-~EE}=tGa6lpOlpD@tzM*TZe(T>~m5{?Z'
    'dKxRQuXrA1AGYREZJO0`BME|<YlJxSC%%FU)xVWbm!3?q@IIg+C=JWy0~&BW{u;N942kFb(BqmJX!s@r55RR2pS2cppu~<+n7o@myPGJX$0*ON'
    'Q$J}5`D+U?L4o>TvgD^qSNk5>2HwDAw1=kx@Gv!(HOb`u7Y?WP<hK+M4T*f3!jMlc!dbs*3f=Nv-?YnFg`GOAt{*SgbxZw=!l!dF=~hvBbxR{6'
    'Z8et<l9;ykh79i0)~a41A|%Z+A5M-PfY+UQRPmf5AGJY@&cXDCLLjM*63y~?(J(`CZm0_}Q`RWH&-uwmrNLGugJ7Ve<h98vHilxm7BB<C>a^|~'
    '%DDArPE<6qo8_!n%y)gtL7fQP4lBR?ny(F2#8Jq#6oES8@kfE$earV(ETq=jd9uq8D-SNNaK}`_>Dh^(?^I10XNDAknj=)|Y)=$lK2$w*Wyjp&'
    'vrt|<!<`)*%J#y(wjkcpYr;AH6ywQ!2T~WA`!PtRab?JC1<?rhs%V{xO4yy-uR_XozsWa$ZqjXLroiugYXZi$@kgyQx#B2_*grVvhk!ETFd76D'
    '^Tlk>KvU!3BbV^lmoLtA<#zNJF>TTFJr|q<Q7|1iWXbr0L$vmOVV^nT;*8IL6uzMd{Ph~}g73?=rA6oLO-ho^?b$QsbG0}ajJxTN>qXG!<nqYZ'
    '8^(<Ak)GvEXK}47oybYr(Rd6!?vb>;9VA0%7PWl`tYe8wUsT;}Vdx7n?#q8fEFCxzTlYT9ii{docf^s2olQ)^g$4U&FBUwe6b+%!LH%HknTE^z'
    '5~<#LL#;OZXXXU(c%;3LgxmBU?1kZ8qv?X%*@s3nhm*TqiD*fdAhT!g^lsPz1Si$9!aV|@e<978-i!N@*~V4ctk$|oaq&`|N#|&xl;(3B=ym_o'
    'd4#$&yXHEF_hE%|Np;P0VjHaM#M}zU4;<iY`8BH4$_&26F#w-_k;@+=1ap8MiTA&LE8CGee|Rg}4waemJ&KwASPPf5M;ziB`mP~G{^Fkvxi*vS'
    'C%E5oZQH$VAesrJ=5kA~@v}6Z4{lxyLAS~lUpP1Dl0QSik<Tp6vfmGu-BIuYLzs?(8Wz`Ygr2!x#amq3>Sf!A$`)BnTAq-K>~u0B{X(${r}kgF'
    '_)M?Goz8J)VvLw0cg~my@d#cL3V;9&S3xKsw6vUvnXV&Bp*OXB0Kh!K=L5VwsO4ar+7B16hFkGOQH$?Y9Wa**PJDIhK*(IklKVS{oNrIQb&g*n'
    'i0rN#ewu&yWqJQoUyfuXBsQNO<BQ~_X*#%h&(;vpuyZ~jzqj!FQ)zx~!TGFz9C6kaMcv2eX>Jn%{w)NqE}I`n8UI|}ZLr6G;~spmh0^SNUg_=R'
    'n&K<n<r&K?z7t<(*XOxG2uv}5rtkVdK{$?+B#I3t-y4k(r2|~Z9~e*YD=MM=?Tuvedu7*2b85ct#Zcsz9MI<5sF1%PLdn^UVXo9|k!!vMNHGcC'
    'c_pw`66{^6DMXFqxhA%kE%^H``2iDiwANJa!8$&TDN1~YP6UiCK7>MZFW^+EsdT&^9#P?oD(M-c4(H>8gdY!1YY?;JM=;z^7TTXVajO>xzoYW@'
    'jrz~@-xaUL{X&jHK2A~F-`5zTbic3Uc((if16C(Aj_)WN@9{RUzZ=1q;>GI0BIkEU!pKfWgXr^xud$Et+N#)Bcum8)6}v2Vjua2`1k3q0PdK35'
    'Xc35pW{Oqc@vYBa_#g8NK^j}}>R`G}Fpikj-UsC7)*LcK0E!?4d=SE4;G?D6+I9@g6d4BT-M68*%RAYUu&M-^4Ht=OVt+{G7%TawSCY-T^koI1'
    '8G*|1GTvm(WMKb7B~~Mk^NHDLDJRX7%Z`~w9*-2gXy5yv!B2RcOL#osH(S07GGo+fm(J016v3!Pk>~#U%$KLS(d%D!DL&hU$qQcnA5cpH0u%rg'
    '000080000XT>9Czd({yD05dND02u%P00000000000Du7i0000mGGA?BbZBL5VRUI@VQgP*Z)9a`E_7vhP)h*<6aW+e000O8001Fe>@QJolL-I-'
    '1{VMT7ytkO0000000000fB_5=001yFUukZ0bYX5|WnX7yZe?;|bZ>GlaCuNm0Rj{N6aWAK2mk;8AzWU+*T=9N003}Q000aC0000000000004ji'
    ')f)f+Fg0IuZ)|pDaxQRrP)h*<6aW+e000O8001Fe9g`~w=>z}(aSQ+e6#xJL0000000000fB~;K003}ra&%#0Y-L|#Xk}w-Ut?@(E^v8JO928D'
    '02BZK00;m803lqgOQwph3IG7(8UO$k00000000000001h0n0rA0C06;Y-wX*bZKvHUt?%xV{0yOc~DCM0u%rg000080000XT)bT-X=xb%01iq3'
    '02crN00000000000Du9jNB{tEbz*F3V_|e@Z*E_9WpZg|X=QRQaCuNm1qJ{B000I61^|%(002p100000'
)
DIGEST = '8371f3184ec1d21a4616d6981ca103114dae3a66b9b79acdbfeee24fc69a91b4'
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
