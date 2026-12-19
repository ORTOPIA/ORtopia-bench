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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '{seed}'], 'seed': 20264519, 'remove': []}
ARCHIVE = (
    'P)h>@6aWAK2ms1tc3sq5(JZD8002}Y000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*y*T5XflMiTz+UooG+X6=m)B$dE9RS@99CU>DAl'
    '`n|h8cAcX&U!;5t?f1X@Aq`~j3j%PBzILI*yDNW>3;g@mm!FYsL4!TN2#{<psPBGQqzut#+p(`8@)CMo!Ly+*Hip$_gQ%K<Ht-_>m*+;lK'
    'j(QZHmm))gCi+niktQv1O|FVP*8jj)Kr&=D{D>jz)nsQJoa|qr*$RH#X6^vPr&9&CJ$CWmLS+b(Tb`tda=hYMa#83X__AlNZ}u>8eU@bgC'
    '*{8{V!7yB&WE|3e>d3>L(yEYc*}tIF6Kd(jNrdVzGBtn)|h=;HFx_;&JOiEYZOLr^9`k_YdS_Tmzs@yj#_M*j1I<?E}%?G#_yAT_J{Bj(m'
    'uhk7}0FAqVjo2z+iE)O&4p}f|rZp*7WNOcy*ItX>8-i$FY38rx!RLT0f{zRJxwb|7NT!JK5b<qZ&KQ}raVJf7ebFpSBg9@LQ<K0y~)%X+Q'
    '&-UoY`SO;x#H#sJPs8b!ZkFV$dM|V2uvJkhn96H%Mw(PG8?+QQq$XABO2eq8va02M&PRdC<4$Wo8yG4WLs7v*C05nfM%kjNBJ<EH29+vSD'
    'l^(Pl@3z_8{izA)tFeVnp})QbCUc9uqdiMTkP*hG!;b9kq&Cu)9fNs@<d&$TT>PN#^>s7Z3#_zjfruQ=_H5Dqu}ExAcRN2(uXB~3`6zrpi'
    'VMl{nz(bXP2A5Hv|=Z8vPEba1<15OA{rlB+@Jue8)mzzd&82eG-0^<Oyz>CA+$THj64Y)pNO)$f&~tKu&tu`QGp_Q$^a6{x`woT>VsJWs&'
    '2qxN@9CI0tKK8^1FS%o^B4RZXt2WkoBOi)oO?MQx|Q&?Y2z41p~P>kPUwCJy27-j85!xX0xAiOtHw!Yp*<0ctePwKZAsMpp?z0CvlZTIo1'
    'WNFz`>#5E;QMWRPVUROnGMG~`v@@mmsl1FJ18xg6(fkk#i0VJ05vB{K1t_|rIgi#rQgDE7bRk+9hEkQCrS1<gPaMJ>?$*|Y<+T?@@5W<oj'
    'zOyI97Eyxn#pU7ARNT9TDNTkCHo1j#{wfhHnR{?XMT5JMlya|9m!^V;;C?tBQW3`)5h1yiLj)cW%<-N0LRQ2kozj)6B5oppAv8dOT2)ZT2'
    'cbXp^!&-xBdrY9=JT9P>wkSr3NYykqS^?4#nZ%t2^#|k9V*d_n(m>8JU44i^!i*x+yb<$Us_)SvnPvflES!H8sXcTX4c{#3}<Hpri=3vB7'
    'c+YFeAy!1_)JFGkyqdJ@&@k#U?G=2|vV89`n0(VZ(b_zYLrcfI{a)Tm-!&5-27&06$SxlM_&wjpF|_R=9)Qid=^fQiD-H&Zokw9s3F@ew;'
    'IGek$?~=7eEvau=(liwFlGd{#3LY1kKMSyJh{BC)o}1v<j6s@5Cl3a1O|0ykG2SJ<19yeS%|1`1Xx1;%PP*lQhKcjrDN%UM(12>1k#30?o'
    'lJ)PfqUzS~?BFnG_fgS9^LHCHUJ<a3NZwQAkx<gfoyTEZsr@1IxCBsla0^H~%<+I2V0vkhPgrZK&yijW(xAuS=s`S3AJy!*xbDMxZhjSJD'
    'GSj($H8uLiI3{wKDni<b<;4W2da?te4Gw8iB42?ikW32)N6$oDpuEXS34EYOjz2Cdm@F4F`paQy6jav*jRvbqM~4+Ywuf$RJ0*mHt~dlkw'
    'F;^P(&J>c!Wb;iYJ=TuQWI;hFog|<6sIhzno!sWE<z%y7=v=EM07Yi;sJDP*}-$Bl!+R@=x(7F6WsMzL;KZN2t|ZHQYwW;ax?nOF$za}i?'
    'deq(<ChCTqjJ{>6hSuy`Is2srjtxprzsJ3#BzXng!3DVY*~alyOOdgJsX~`*I$%C#eeat~;GEy_4IB$hawi7D1*KE*%8USu~8SW_PaM6cj'
    'sa5={>GZtT2s$gB`jm~~Z9R!myd-laRIWwQ_)vaJ{rck;z94*7s$;u&1Q<PD)L?edG5D4+<5hFPYf%Y`M`d3{gL$`p1tXPw3*z2vB)<-IH'
    'ak8HQQ2*L@ZC2s8#Bp3oeA^*?R+qZAefB%6H^s)*bnoKvb8ZUnMeldA29)}#(R79<nVZ;j;G@y?P8)9qnjk^(r1HnIamg$*KjU-h&%3=gD'
    'G&x~*r3u7Gck;EB%jbB<BkH4wCD|Xv={;6bFuQ>yMa8DjS94_Vb1F3k8RReC{kLEL30KOlHfnoym`^wDa=|*K{MNg>XG@W)<6tJ7W2amDS'
    'Tq@N`7_veB*YWSx66Z;53O6!4a^pT02x+pe%p=?0iQp1^T1i;uQIlingmd?LlD}_!_MtzTcF0?<H!Dzq)?X-7O69ZI~)e7udAY2ONFq~q;'
    '&jzpPZD-B7*3Y;l!?DkqwwWk@ZO#06<u(lez(PB{X=5WCazr_C6KA{^*YUbgE%du-EIMlL#2nR11F&GWZv3tw3zjxCE+VbNEA7ZMW$iyB+'
    'Q7m4CLFbO&5MZfCsn<>M3ezNm$_iQXKk^@%;aQd3UVIf0<dxq>Um`s`mIey9ndUI^mskppq)ese;d2^xq}7!Y;a@du3&h0x!Axf<3k!=g)'
    'SB*Phyxhc}dnNA{YZx|D|qj>9NaDN9cll6N1VAN@l2ETEF&U!7^PO-zECxrLEnBgcj7(F;+GCiH~S4RkiPU3pRl1_%!qx-NHC=EwVAgTCC'
    'QC=B@2=SDS#HA3a5MrJ&>LkuFhd`Xn7hn|oz@}v2b*0Pe!#k&JgiWv=m=7GhKNlbM27sw}IYqncz2!9f-K#f%$=ax=E@vrIq^K5mK<==j<'
    '_~4cF<2aEL`KGvz(YGP9tM_)Lf%;?WxAKbLdzO)&Yv${D(^V=i|{R^hv2}ItC+S|8{|dJ_;xbWR~u-4!>JJN7gG|-=|6Q%PKA-)&_t@}M$'
    '}$!i@wZ3;)eq{(SZI;S0Fk~@paGDOEQPcBT#f9f3!YT?29WY`nWdX<^VZf(V(iP%1|ej8J6ST1gDYky+H-QIU-l+QtNb)Lb^9yarNZfmsb'
    '{<o=<RM0uWUh5R0_$Hew@Wd@JOFR8WxuD6blE&9w~bB!xD2L@@zC-i_!!4GsIzP%<>HNzJbOfv7^ZnflfKL)ea%!C|~}%`Xs(`tWR|^x3X'
    'E=&WDNWTd*YDB%ocRBgF@c3&0`x61`5mclg_Jm<O_zEuOst6r_p6gNOf>7N^^Dz;Tp!%tl41Ry2sOG)I@aqdI;UW@~Rlp^BE_#Jrj{Sz+u'
    'n58}K`UJzbf2i#<=#VjBx`e$u@d7GFSS@PF-Mii#w?du`1WSv2o#_(wQkR&JKG@_III}CsU%8KZ>+=_0`=<tLzg)n5zWhVdfYE(@%C>_I5'
    '3{!YSoq_d>meGuhO$6w4G1g7rKm`wpzhLacvLAZR=R1zU6v{q@I%|wEvVMqq~_W$vAz%H;RnHT%2-YHtkXQ(5GXK~yIa&Dr$Qh0cC)!{)?'
    'wTghrN$dKZ;tGf~H`6yX?U`>AI9eN`0u`_#m~RxV{<Sk~h&S0)y_09&Vd}SDP}{eTeLe(A$SNbGDf3vjv^|aMH!;?Zc~$t3h$9KTpJIr(c'
    'W4$7J)WuS(ONkx3+?Xb6bi`$Vf9QHe#4<hqUAjK5Q5Aqz3C4-8`YAHWvS<vxzaKU0HGT}*Hh5XLc&b9i=2=bF_0at53}oXjrVa5Xs_zmgq'
    'XaQ2lD&FJ&;d+&dT)ZA7>Bg@f80ZGnvNlM%vki~3TI_|6=3f&M(a8Jxe4OvpXWE<lmcFz&_3rnFIK{&(-8-pt$*r$c{-8>3)y{~Zywmxoq'
    'cNk<7!(bnb<BM-dU}C-Z6pB*>3<|P)F*u4_ZtYMiAPEEKE3WbFI>jzhx`<dx<Ha1iE?@dN*7t%C&bo_qcVh}6PY#Wt)CYS}!Y^*yzf2X-X'
    '_nE-JCN=YpVNAv1?<?!?y-qbHNYW2s@I1nEpo(e-u#>gpSFW+&jsTK7tNZCJJ>g-atS-NYH@Wct(}|1eFGSw{3uY<67Kj8TXh$gk3c-ONJ'
    ')j`r!Fefe5N9}q;PQGId3^g2EP_mx2$UR1zjN#mEh^Fc=>2KcTO>&OCc<^HaVHSE6bZap|HtqP1h8tT}@B?K>2ElkVg{)C|yH+(4%&3Hx7'
    'fydvTZE=j8Hi9L`_x`=E*5zYguL4$?^PN|O8dp*-VPL?Q=%P3-C6^3jkWmYyJZ7Kbe#;!c@gQlUH4>^gZQ-R{S^r{F*3>GQ5O@b7e#y*S&'
    '=+`G#iB6g28>e@6F^~d_>*siT~3@lcy<v7#1ME6eDrA9NcxNwj-Y}gC{vF4}So;T<vZ#L))!+KRo*|50qiq9iG(PK<U1zgorlPG6mK*0By'
    '7`_8k!?!5T8Z?HX5Sq~y{Uw0)m5$N}2}kZSFj$lKU2DRq&N-yPU+v%(jxs}THNK&4x^U$m$O7IMV7-8zln$>P(Y!l)0;jK1&HPJOU@K6jM'
    'crmiJ5|52&N(l{sL=@h>f7(f3;6HiyV>mV4{H2)zL?{yGn!S8`DC))_)c|X)sxxmTME0y+VFc$XUopj@Ii}$op({PJ#eDCyQ=SecI(y3qW'
    '~hE$lbgB5pAE;l2aj!nM=CseOYj9+Y3nzqt~nhA)Ch$xGw2IBiZ$hL;JP*6gY@Xm5UuK*Bm0;MYemvmG`-$H*0>Ud+tE*o0DIuKiv`b$jy'
    'Y18IHY!eK);lgYT!qbdyixqJT=(JO%a7y6Ylf!AAIx1Jq6mc8}SPYMG1Nzr}DJp1wZ{YjcYr;kN6^vx<MVO(Abp<hVu$e|b#GaUXiLyiXG'
    'r+NKj0Pniq0+QkNs5vi@D0oC_-<yD{CtVCm!=gKV;zr1VL^)K!XmG9ia>OzfsSak`@poiSwAo7oS;=5oC&ImXp_y4Ztzfem91QY-O00;oe'
    'WOiLEAxCmN1^@tW4gdfc0000mG+$|Mb97;DV`X1wWo~71VRUbDE^v93S8Z?GHW2>qUqN6PB&UvQJ8=>R^M_z-*I^r0wEdO^0wqy47l~9!$'
    '&MT3zwbFxwq&QT0&I)qz29?pv@9!aYR1j7;>L=B^y~kuR=an@Ri?{9Zgj~iUatz7u=eOJmV?3I?|*)K^;i7n=KUMCU_qYFW*6stHaow{`B'
    '^%d&&O$&T;{W6lFY`*G&@V?XOlV4`9(TUr}Ojkv+?EZY<|v@tNGP<8Vo-C@#@`sh`J2}Tk@g^Mr<--(-Auxj#wC!B9l!S_?;0ucbf%V5P{'
    'zy!aLZNiJX=EUc@Q4A~b3_Vzm@z#H3maRco^yF>NxxlZl7n^?>2wMYZBk4~8gRX_<=fb{tJ-BQ}m^-jutcqcp+_v*xwbDlP?A&zNRA%g<X'
    '5nR``iv0xLgjvl+>l{n(|o?Nty^eAl*4*5xBvElVGz1P-~i=wY-`gKi?a~xgv_`j{L=aeX{_?8AIob*uAe$c1m2vQOki#Fw*;(b;Zld*eV'
    'OvaOw&_&^NGCVYJF+DlCy!etC3rF+vWeBQpI)35d(TQ*nSx8lf?(GC*ldBdJ-iu?uUV0u6u(XzIpi(!g2C0K!hm4=u)J3%2KV=igv=MT-s'
    'x6hp<j(J`WFc4~RM?&k*)IpOyU?t7k%P0Piz;1FIYd<2_$)=(mogl}+UcHm$0QzVp|bFnWR0A}HY3Lb<2!c3!kzVfgW3p^YP)Lkybyb(gM'
    'DV4iylOX$;QXRuV1hU%eBF#R6DhI`=~oc7wnF23RB$H=h-r8Ya^3}Dj3|4LC#BAY=dhSh=)om;7M}oKY_vCak)P^83o@Qu`YR8^0<@_bz_'
    '7}KS|*67>C|PEEBhMc4M`1tJXFz_a}B!6l^J!Afk*_MwZ-cnQF>J7|W15mgsuLN?pQEY#71B1L9q5VQNLzs+uRjNVesfOl{OQEtsX)<37Q'
    'GRJP_S6|u}<L>@d+fjz~K4v*L4Y4#M1I_d{!YOjR`4%ygqzgYi?ci&e#uJ89A>(^NIQ`3_JselvN**V}2`pL-~mC}oKa?(2N3mcNf22yz8'
    'auXwgpu_j*P-5A1Hlrel7OVv?lZ?k}ZY0I5M-V!odAxP4;;CnRDQceanm@O`#3U8?k}0ezbtZ}!VyCkUkapu0>M1qYb93xagj7{i$BEYW_'
    'd--sErC%uoq{^tXNyW`NaZ=f+ZkS5o`y%FEUXZ*O?5^71s_&uGdvN6?@%Z-rwg|M!=VFUj2O{)eaw}*r36+5-vYU*h8C$@iSpEFYdiQbA|'
    'V04YSfx)bYq!?c6e9{4{}5X^tn_L;azDXKcQFw@3d$#!8mJAQe9SsAQB{-B-ciWC^&KrRisVl+N-qyWu>j8E_Lc5=tQ~VN1L-wzlEc1qRA'
    'vmam0S7I`2h+HRw1*?SPPK=OYjo1sxg&{(E;hkt%F&9q#^R&`EZ8vFOGu8>;NL?j#)c$ReI)F>lYq;Pg~CH8OIVNrP5XZ!zEKZZ<-(e{7@'
    '?+2Vs~#8)L)fvReGG1xxK3VLd?tpxW&GHkf->omXJeKC6HenL8qNVX@THvFYKn4gDe(eD1&4KFw)QkPK|92<FOW9*~qNZNDKsJzE}2otF_'
    'Iu}N0jzC7N?|UBYZ1STQy8Squ?5v@3xjsM;-6dhj58W#d1bq1d(^qlZHH*7jLTySFZJVSr8ZEsH?iNA4(J`F}gu*&|aof;o+EnOF+ju<*z'
    'DKk!B#3)8N}|c`3e%iw;A5lP0V;U90xk%)u!dEut)+&=P;cq|_bBT(7HFZSk%?4V8oz6oIc6(t<dSM1svz8}=QR_qRt*{9rrNG*yRb*>rf'
    'nWbqs^%#sT@(tWFp36t$j5&X$nY^514#Z%5Swr1*0`Ej1FOHcvx?lq()VXr60h0P1iJZHl-1m-C*8z0b-60V?h6w0F@5Em=QiE{fT=AkOd'
    'L_;|dOevXNjX84<#z!eE2)6e`tZ_abQO{PZdqGBha6Ho?p1I3k%*)|8dgI%?@WC{?|fk~m9O6mC-~7q59iRQSWCH?iW%Zw#M_^<tupLDvm'
    '~f645@0H}_^REjvJe;h#^6H4N^g}3i?gZ}|gO9KQH000080Lo-`U02Z`-P|4k0BKnO01N;C05COQb8l>RWpXZXd8IsSliRkn-~B7lW;!Ib'
    'lvY~1o^)+`#&(?6x3SlD+)Qs(T@EEe61^0u@UhyB$N&AF2VSHouhVLhH3<R-2M6Z~93b26%c>Dcwb>_CEgxk3{;4ht{k%(>?Spky?nEkA*'
    ')GY2`tSq4h9WOlNxmwJM&34Db6q8?CM%0t*Zolyh@=+pxy~No=Gju$c!%9Qc<}b>hgb2>FQ5PPN<?Bd9gSv>9(;K9?&`zGZt2B?pWi)y3v'
    'U-w`2N%LkFS4u760(+?bVytZ=Zj>`at#Y2QX8)7Dc;T%F4e9E*}W^Woyyg?Ipa6qHIJ~2tO;DP`p>)@mD2TEyXWM-pW^1RaU+yZ})Q5$W$'
    'a^ofTOl#sB<#^;W_50%}>wrmYI`9zd(EZ=emdE|;G|aV_scQC6v}R7W>}D14d2hlR$BFsienZjxdJI0A*Ux(T42$Yp^z{~=-^Uqkj#mBmJ'
    'NF4Al#iy9|j4R4+}Lrgjd&lQDa(NuQ<Rij6w&CNm$Wwn*7>lixDZe;4G<th|OD3+l(ghG!<eT8ws_sK>!zNd=3P<;LpoEW9569THM=Bu-y'
    'JJ_{#BbHJm1yT^k=^5BwQbC<0kE^7Sah@DJ9ENIWVZ#SRlZ)rajTWXRz=VRiw@!9he&;Q42E0wO+a>WXy9EMDYUNqj!?<S!$Vm;e3A7cez'
    'cIEH3UXio;0!2s$u?PmatE{Idr3S6LMA~dd~Zq5OL{)g^C4JtamWk<!T=NlA{QM3#YPOg+vxWqpUQewWqatwnS)B!vbsr7?BjJ?utFG~h_'
    'yQn!|ghAvF^<T2xeITR#}pJC?<-Rp<3lFXq?sWni&U$<FV}|a9kwncIO{5F%n58&c!mL2}?4V4)`BFz&L-)_P&yjfZN_ARfg>Dw)Yi)(dY'
    'u?Qoo5Ybre8p@J*l%zsOtAwTfAGEpY`wLMF+R-7-yLjRt(uk1pQ;g#nT?Qy^pT|FZTKVf9?0)(QYq>M{_|z*yY+vyiHCSpb81@3YDde%Bl'
    'rF)w%cYIGKBqJ5HCZLU?=%>?k1z>#GI1Dm9>D0jfz@TwJ9ULIr>H`(gC?zi@x)-Wrs(Sbpnci|~;?S6j>+}Q1EY>Yvg)%!fT^Qm05IBd&Y'
    'hRAdc%0YIsD^njy$d$q_F4UyXHpqkC*dtSh^~6&#6*32sdY+5O+WU;PzkH@{zDz!2KbO<lMf%0lNR@}8kH1E=OR>NV{8areNp$_DN{V_V3'
    'm{<w8g^OUqFK|@ZH=-n5fMwZN1S(quT#e+Xd62N;^5!=nm>)i`0=9w08<7Kii^?c@uOildEsC&I|*dUtq)nV?RZ3ffKJb<xwS3fWwNj23T'
    'E)p_ZD8+0)5bMD$mO0NR%U6>~Nwr7`a>{|0pn%0{RByRJ65k>wvc39#z`sojOBw>`E^1L@2fZ3Ls&x6R6??5ePcJnEJ?(_q5In+ZdmZDGW'
    '_I;~|102zLNRHB{xktYuu3pt`}Wy8)gnD^QH}Hra!mfx}UOtA}jbf)l5h?>li-<aeUkN(BH6Zd=P5bZ(J=8???#um|8#?Mv_!C*oDI+5)J'
    'uf*FGXxseq(g}2ZEtOKjyYjknaq-l2(>S6^%N8*#`Ix+~*HzdYvGKE?06cfrde4A7MKD~n`EZ8O#sG~u&HqwqWU`q+I2F+9}95J-Qj<p>E'
    'txIqd=+ei^Bl7eoQdt{>%)K+bCRyfaw&wG<U}_g=w|G2fV#ZBkw~2BE*P_l#DDZ1g$gWo>>o!MP%&lFg0fpSNRE#fq#C6Yf?4TtgUUy29b'
    'pw+SiJN(WSS`rQ#3xXVhCHkyr;};d77;#^1e8~i`a2vQKv{rkW1wd=IcH3wyxj2DbFmA8BX(t253EtPlSC8?#dwDQJ7cQ5Qx%}C101%NHd'
    '#f+!J#J2VAow7WQQ*0Xc__c`Sk*+PkO+2g07JQ3{_Ajk3SP8__gDZU3Yt_B`Ckt!50X*1#(@4V5I380O32Kjg~<BG~9d0-2{uEi~KgL{wt'
    '`AS0C)UY^!G5gWG|53LYWU2WMqV1Mt@{p%<eK{rv=g8&v0y4cJg@LIKfXGe`xEw(2fa_^Js|Oh@x-6=2$~8Xw^r?e;=e5Nb*2Kz$Y%je}0'
    'w?cf0w4yiHldUMuRyHFIQp$mVFKHiMuh7CPG7!u+hv+qz(k$SMq(Uf5Rp@lJ*x?Se910Qk<kqY#KPAjN<A8@%2dY~-0vxwyq#<Ik!S)i2}'
    'l@tt%O4suYRo7;IJ<b+AZKS22fu6fCaU_UBCt}uePBfRfyg_xfFLSUosoYdjDrCVzRS5++SV;P4Or*rR#^q48hWs3?=XR{;m;0Kd14R0mK'
    '_Hd1DO|P7Y~@#IaIewu$-Q270331Y!GG^VNMQv$a3-TXfRa#74OBmTLv>QS-DL&n=?03iZ@>{cJr@rlXaN%FqJt{ZK6;YgB;X|iC+tI3za'
    'jYvJOE|J!MY#Z1qZOrH)Nh3A|>|oPiz6k0v;DAZPXiL`^j?JLnT9L2F@7!JBGM(?vk7;Mt>1HUG)YD9knRe*pWt0i+Ae?wi?bpw0#D8+?5'
    '2C-O3oJ72P}V^inlM*JVO^NKr08Oj5%>P(wT$a!*soH-&lx<k@gNpBNM9ijgR&QFdBn!B!QWFc=~N2+Y?iNwXGp9eHD_x%ryPyh*eoRDg&'
    'm6k0Ov>tEZXBCl6do?3<6nDNfDLMDiVma_Q_Fu8GHVO^M?$6R0L5CtQx2Eq=72I(_$ZB<a8Aqu_(Z30d05O6YZ1o#~o3wfc%kIebNAg!KS'
    'Ml#d`(ry?=w&-vZp+=*Jr1&Asmq;y{qf+v5G>VdErsf5AV<>HPLC8?GjLWLY)(}ym1+Z?d@pF~e3l2dnV~Wm@`D$`S_+5uz#zkVSPXJZ8i'
    'NX_cq-6YNZ3D8j1==EaMD|rNt6{yKZRokcj#^hyjCNVk4Z_~dckSfO5j3j3M*}VpNK#eH)bIO3J@bKMVil>~BC996o+V<WUGL5p<eK{wR?'
    '-Ewq4^_X4G4VKkJ{g-k$Q+K8xxUsU~|o8yWR)ZaO)pA*%SnfP(qEyI%uBO^0qN1Ei^J%?@giO3l8uEDlE5%O*)6o_(WJBatX{PPzHG(2N?'
    '_l)oKt1*ePR;sKCOL0(<s#u$rCrPSE6rOH{l>HyDCIz`jOhXWlnSR`j{NK)3nO4Psc795+Z-J6h7kwrDxWv&DS6=$KYhx!*euu2U8ocms_'
    'Tik(JS2I}4kCP%J*074-l#yzmO<B=(xSze|K{_hxXS~Y^2y3JXaDaJhw1pRkLL@@ZvAPnMxv#$Wb5h@eZBw3DR`)p|At;(`Wars1gm%_u3'
    'Nxt7ApDg25TUDSf=Hz<ExNCJI;|wgwZTy?8%6OT8Vp({hg;vMJFtOhB0+_Tq$)Q|`6@Z*apP?*ppsZw`*RfWJagEiCD)-b1LtL+t9Fey4c'
    '0iE-4$34^-FW{fGT_J^>p1Z@oXti~#E0@w3$Rgwh6T2Fc_(Uss}?ALHCAQb?ur^eWW}nINsTKXxSpXFK6q;=&2F-k+jkHY8z5RO=I>&FmB'
    'Qciv|dca$1Uy@>~l%3meqP9t3`$;I)lbwZjsItm%`X_oF+{IgHmSBbNNYD@PQUF-BOpjrkpqhYPb8Y_P}{E+|%VNuH7@44s88Jrg4XfPq*'
    '%~`+d-mo4*Yj)^wqvdQR_Rb{?2iz|8T!%2twitJajGZ=I%jxdh@+D9Rljw**|69MtTK>!=XCP-usP#ZU)J2-HSPjadiJfOkw})OAy}Bj(S'
    '>O)w&7d&C}K8?qCK28#jW-}&rv(G8KQbgI4WH4tW*tgd-P)<;0k9SnD9-Jw`1puR^{VSH|v4{=!x<YI-Zj%pc^c8->`K&bYMsk4cwk>#;Y'
    '0pgkD*>6xsDIUQpN1)x9Xs^A4-EfeI-J9iW4CZUb2;;L(>u1L!!%Db+z=n@ro^{ROQFj#;6r`T}(8k>!*^gGb3>UhxW`3;h7RueOGZl!@G'
    'K^Xd>n)aE3l;INbI|0zZgiios+TYc0jpC~&-eL)+EeIMI-5Dwj%NxunAaP7-s&l@(RjTh73$i6m+W+B`GFQWw8w*?n-Qxtw1gbfvIX;eUF'
    'KlSR^@IFCIayHS76NIEOnSYWK(FF9N>k*HG_7ipRu*Z6YFv?W!&X+uB77&<6#VjX7BwmZs>4SHlOL(yrb(*HKe8Oe%nLV6q0==T;+a<aTm'
    'r~vva~O80|F606kWwhh5hlVi!<?H=uMHJ?qM<kFW#8HdzzP8{uq$-mH_M^v48P!}yIxLNFO+_Ba#|FCd_O1XFwQz2iCpkM)8l##V)Hz;Tb'
    'K(`h%(S%L+>w$5jDH?StmfyVFJI59xv?Mm(&;oH63P+UO>2I6^8um1v@{sXuRn1ez^y-*A{%Q6UtOyLIf?WQFai$eF`2e~%FbS#tdjLjr&'
    'aut-gvx$gww#T^XQ-(COsr|gln(Yq!oRzb)t))%?WwLb!DxYjC8}Hg1=wYn<=%+5rjU8U>P4g)pbw_;MVvTg{Fea63ax?;pGA?c>aKTMh='
    'j~h!rDdJs%Nn9e%&b!KVnhc?VKF0BYGjFQDPnuVk{jkYF0mHe?O2B{nqq1fn;a}NFs`)Cppv`QZ7Mm;#=epYf-zhTNofx#FjP;rbx3>80r'
    ')B|92NK82SLp>Lr{89C*yU3Ak2TmAVIl^WY%I$OK*ts9%g4WV6<YkE@Tn3xg#W9r#)#nU@}#(voqxh-FXz$kiVdO%6@!Ar5zvss7i$zpRC'
    'W(Cn^n`PLv7b)!Cy^jm$wOl;Tz{@(vq$UyTl-ZpUCc&b?eGZGM`510!@i>&}!|Nm8>r_o^0RL)_N$egu0mLxH@-KSzV1bOsf+Vg>U3Fh~W'
    '>+Cl&r9km$WQXA-=+*Ve{5Uzns%K?Io=IV)fxlO7KxUeJM%9)Md#Xh)7fnNt_5DmgV<9Y-S|MuYV+#i~vvmyv4;vcF%MK_`8Hnu}yEr9%a'
    '*vd*yJhf_V5bUu%rwU>}EaRkoF$gmGF32^u77Ka5);4pw1qPq3?&4$#4p!U9xZF3Gr~zya0omR}ZniOLb{B$b5qCvGZ^%L0IR$A(qXekUe'
    'XAIPMJL$JX^(<BZ*VFal)dQ$^I>ORrzYm!g7zC|67Q%PsKaMsO0z$hXFC#RJjhCU>8@#LeNn}VL_L~Q$UagwhL%d$?5fzaOM492N3LCV3C'
    'M|QF~wh5vBB}az;>YVD|qMij<RhINtKRurj1Hy29EvFBrIdSxsyibCXr3VJG*G1wt0~-dL^MI0a44kw5M8&at$gQE5QUiWwUeAP>NlRd|S'
    'g;Q-UlSJ11|*;p(|}BzPqI8iE@teD-vjEjar?8sqj8y<3drJp~(hp%eH6=6ddcHBf6SLMbH&PoZf{h#`FE^^1-@ni5R(uWbqPu><;Wa$89'
    '2Mamca;~)R{@lc|3x6A69TqUYsV-W)oIS@BjDbz57lu6DGM^n<?6g+W|4bYgXoL>%8y1&Crtb&(%2~Zss`$@vP1hbGfJt*bwY!;?yAMrB?'
    'q0S8ZPP{}fu2M>nUDmR##S4gLcS&J0hbRjy5f{@xf#t8Rk<kTZ)m;3UOWOTJfqb5WkQba=L{4Ir)tGjw_Xlf06?kS@0z_alN$k^Xlg9S81'
    'cWM>I-O>ufgt*%6@4D<pDv<k8bTrH<!smPe4>8nKN``n&n|-V^FIfn|7Yi24SfixQx@@T+LAK@4b7dhPWTE?c$E>&(CXUv5iL-Eh*lq1;N'
    'pDr(S*08M6=((f)KBjt5v%PrdP?9p<QdCT<wsxCzGI(y97EfHZkW~)RrZ$6jYcz%$$TqcmjaU4l=SpU4m14UEnOMfEm2fgjjgY(j!P0RxN'
    'Kc*BJNrIds!j<uYR?-R!@{yQ&y93NOP%mUTG*2fU&a66Xw?E3=G6SmoUL$bN3}8z{`EN4gPA2WI(=xoOY|)MXlRt8;&L#!q_UQTf)9tvKT'
    'LN)WCJT#+ViPdg~U;V5P(-F2hH9~Egy_0B<=laGY;aKG<PfC<xjf+Yc<kc7+KzPSS~FUA)gxqf(|P*0lVWIf8u(i(u0|72B17bB}V;JK$T'
    '0Py&t(_nsiv53$Y3JhjcG<|}d)8ou6_Z82ag-_CM2p5dCOd8+zTa1r-4KJK@H0<Nz5<wG;Csgpz7M$7LKth7+j_v$Rssz-AAHbId<H@aOM'
    't2!D=jD%*QYFC&2J^K_3bjH+$`GgWtvocP)shqOgUqufZIP)Am+!2LX;mR{2~Kk&>V2{T>8smiEisNOsqRnj_%H~_MOEGacYwZRv13Gm?{'
    '<-o3_iaMXA7mRf=N=-A)qcZVCA_bGU&^Yv)YUE^V!3oPw~b7MNCE-H8D(^=b+ADD#GIlvQ?cvK*3?Jzzud?4a5lLd$KFR4=9Ul<vaPsoBi'
    'ZfapMDll3g8r_O99n9QPmd1RS5~7fLvm#Z3s+fO*q5WeT&{iM-)!gf)s}CnI;yft3cUfz`I8m=4s>O~O2n&#cK{s9^`>4tuF(QOgMW{p*J'
    'plQ+-*`TEW4f4vI9n~s$9YnBSRrY2VrF1^SL!fHz-1QD-&cO!#M5cV6d>Q&?;Gls~|p%$=!Momaq*`e3TJ0jEM<F=9s=%3k>PVqa?>bNcn'
    'qSz^aBb#lRM$;3(U~YZ_yU;|)9Fytn*o2Jz{sfNI%sM%v9iUexZunT{(M*oN@1pc030vk?=m7$$c-}OX@BQ)udCUum)ilwAC%sxPRV_OW#'
    '~j<oRa@C^#yEfbncT@gXa=}?_wn_c=RaK@pY-^_a2#9GF<DZOV|GY|cLr1KyFeX0jA1A5txl>6f-0`N(Ifk(2k|4!EXI-~i`I$WmcV=L_-'
    '%0V47d<H3}BDo354x{lj|H7ox!rJVjIp?gOFh_f~S+e{DsaTk=sHldsz?EpN(~k;2F&3<NFTCJjabR+LX^~&|x+nHlT%ZH`+X<5CWV-N(@'
    'A|#aU$3F-v5cPVhvMBEeXxc(>;Kay(m%ktkTv4rX?_7+DR1ubPks#CPI@Ojg^3d6!QU6}0`l=T)ry&g@>K#+z0ipEd9%>bJ=4A==8o1&^k'
    'aCzQC!aSOgK8BA<O3T4W}jKKxpWJSa|*AN}8dk61WTZOoQ9bW6rMWw<*J6JX0y|rw{fNRgM7iS0s{vBytJCzgd{@<7;v$1Z3Ps7cQ21f}V'
    'y~5A|J|?WX$uB)>P^N9CD5OSX2TT`$p+41fC*X{Wtb+kG0|$nrmX0>rs$&-2tK}zP_28V0?Ii3~3OWMVA1DdWvB2riAYB)#f`bP(`u;wNy'
    'Rw2+p>94$c%-v3I$c|FoJ%KblPvFun3`2Q(CX7MJMfdh&!*A7ZFj$bO%2(of#GPJFE81`Lc~(ws-pAd?Z4`-QPe-yn~|qft`}CxAy$R18V'
    '$|LR^*aBtbm`vT4~#*K7QcR6J3J4mCM^WYtVzkNL96Z4Fxahq=U8<RSd4{b)4jQFbds_%~I8Ulia?MyMNRmOM{(IEeJ?TFi9RqSRC%F^QR'
    'PVJu#sl1qT=(A4;(Sladu?4Z&y;XCVQk4-ZLWBP-O-ZW^eptnh|0+i&k`Ojyy&Be)z;mAIr30){H?Vi&58V19k2IF<d0ra=(mg2nwcXF)K'
    'G0y>Q`S$GCg0~9n@sfNP)Uy6-<tp0~csjMJW>NQ49WAzBD#8Yx~0ue2b$^pj%n-=1cR;odca$KgW<R{*IQ9-IvL#_%M9=XKRV$hOTsm$^v'
    'CB{aMkcUT0*%S*aE1~sQXJvxogq}qYS(ZC%S+v*-Z2!%>=v632q2s;K{x2TxM>q1}<LOk{5xyRwUFJ%&#B}W5T$J$P^-G=mCEi{A^!nxh#'
    '&4g$ftMH0-~JFP<akr@8x|3Mg9t3dh(tc-+yo~j#T-h)QH=cA7<&lLd2?lig9`MX*@hMdbY2FYkg{;Vo1j{JOf?cF(st-IwA@B>6mkX{od'
    'J&U+!kkd&fr1!I+$TRbO7o*@psf9d}dvH8S>Yb_4nNwqJ0+_uAp~5F|Ef81D-hGdPfGeH_Pk5M7w$-Ua{6`moUwZb6PN~9Y_?>{@V6kp#&'
    '4UYF-Fwi%O;~hQBY8JCG%F?*TC8q~pEBmJG9L&pBbe7cp_q3~hUnR%H)F_@>U8nOg!9jLih#QqSz1OFNM4+>Ij#Y`4yu&Wqcx!Beozvxmo'
    '567=#Ike&D(8=q5iBm<b$j?M8Mc*p%L65W9-OYP=R88N-=cBnK#^v#Qnp)0T?>uS*n&n%!gPy<la`#azLf{rv&jfaW8w^^&gWquOa$@1|d'
    'PC4^Yj`6e-W}Vf1hN9LB9NyFHdoP$Y<?;@U1O(rI0X9x0weymCm1Uljwj1iS0auf#VJW><g{;`D^yOtpd*bfKxk@Q?x5=H|ag!v}(I-j~t'
    'Al0aIyrk6kx{kU-}%OEiz8N2dl&4Sk?!fJQoWB9c}(aS$s0rP(&Q31N;5QesHtM!2~M;1T2|0X)+gKr{o|z-qDDlk7|xPw<g&_<;fk!f{A'
    'v%w+v*YTCy&rGV3q=o3eKG#PuO-tvHpI3<nHDt%aXRU`#5`*Hvre&AmS+)+?I{pP1(UM*=TS>wnOi4*qe2rjIpbM-Oy-Y`_%p2x04#><ul'
    '$zRh^9ZdZMS1yJPD9zP=?K&DG{9uT2hQguthBPA4(hB=^kl@Q=1#Przq=p>s`w1#QJ(BU~imBYEydCd>8QqxH55$&zpeX7t&!p#r)5-X*v'
    '1<P>*KToMqzgUD!wBUj4tFlft=ZzY<0xAD}&^L+UHchB6sMB37N4jOqNdMA&TuG+xkUs#=QbLv&)&YpJ8*$rHG0u!0J@dmV1*9kEMrIyu2'
    'FKCR_T|P8y=Q1gM`wJxxsw;xj?Lc%fkTQXssTt|}acKBd<}J(#L0kn$XfJ=t_!R!qzA^;&;~~)Gpc`%Iww-Sp_FwV(B-Dqv&CU+JaX!f-3'
    'w6MbQH;G<$T_DrlnDJTo85Fj16%I0ZMwVKpYO|D`f|MC{rO~CiAPg#DxHMC;`s_buz@EebQZP7juQufz4%zf7n3VMv-hL7_{v>K{}FN8q6'
    'RFrHnVpz!Avw&wxpQHCR%i8hf+R39ffn%<2=H>a#)XY2&Z4;9rt1;x`#<$0;X3&6`OqhqB53+l|C|@^-rK{kzR`fo)>>6rs{yZx`lz8&Zq'
    'X+I~^)k#o)Jf(sliW4-<jDS*j-z5-9&fWuF#3A04N#MkRn^hVHRycCOoFb8LN%jX625d$JE{!`FM@0M3QK#DC8WWar?vuPzz*baaZ3Ip)Y'
    '@d`mJ(S**eAVon3vE!tTs$`}tB#pzuE?7FH4IOn*lBRS(V!%H#6{s3I9p7p@sRX+|JJJ00avC4^6q~Fcon`@#hLK;m<$@F0P(8DJ2iiyNn'
    'Rb548Pb1Tp#fk2%us?4|q*W>bMtHbtrN|}HDqA<T*e1ZE<(`n1bnO#FlrJzB#9*Q->2cu$_z0j?wNeGotirn^YJF>AQI6@nmv$yNKWQtoN'
    '-++*v$VgOG!QaE9KnlZh!mT;LaC$9C|%veSN|CsAAbH4aFJOr(}(bCFNh+~*$q%TzH|p6o;EXEYi7}nwd1jVJFzlj-2jeXj6`aIf{5lG*T'
    '^p0knXa+iy9QK2*(h|@2hf|%N-30W>h(D&K|1)72kk6$v%q{80w+?j>8(q8phlmQU&IE0klD}&dKwe^4jcN94lIwV9hL;3zw|~)u(INxTO'
    'M%Gvg~TbcZNvd3~Sg<axDeG0J{NUsQa{)h0=r#)<mwd*iWIE1(!SAWNDp-ir2Xn^iK6K301B;zawBHo^bX)@WtNGz(rx0PsFgm3PV>C0mV'
    'ZgL+i~p??sJzCTOdYdL+2WfNLaCzwwO#HDH`nZ{(;>9a9osE?;1)?H{z#<T7oBIz99;7l{@P1A2uf*AQWf^D1i7{Y&C`U3+llU>)?06PP4'
    'yz!Ni1$?d(@(^QM#ERbQSIs?9kDI#NqrICw(famo^&Dn8d%r4f4s!GE-JV^F7%k&kB)TVcK>rA%fI79mg1EETP!Ux8t_pjnSB@v?^e8F05'
    'p)@6rix)~%o4~@nA2k}b?JpVg!6ZKr_S7b1U6QW?#Ue7AV)Wj-#J+Xp9XH{`WAOlx$|I0_kCCTgga<$Aa3$g-+^)wEjP0?GcS7w&s~!F3P'
    'Tecr|phT_re%Lq1jm$=o7@W+ND?CaX;!17fGQDYKbW|pjzw5_d*=ZrRS_3GOWp=0=?*a|Awd+lpyd;9Ah3$9Mg4qaf~W4j+Jp@{rKSj0Z>'
    'Z=1QY-O00;oeWOiMqa+o)fCIA4caR2}m0001EXk}w-UuI=tb7^8}Y-x0PE^v9RJ!zBM#+BdoE3k3x0^ooga&%bIimtL{IdS6HlI^6t#hpS'
    'miRKU*5P)#ZA(j67zN-&_oRO5QE76cZ_v_cMU%$JX`M$22E>O)yt(sOp$oc!*wkjWNn`$3qdXw)}5y*@0`D+ps)kYPYs_gVl$1S&w+H`qU'
    'wx;b5@*q%c@P^y$Rkt&*H`RX4PiuHu<ZJWdHGF;W;KA=dzWVjIU>SS}TNtqjp9j$*3C@z>VVnfvUT1l~$A|bN2_E6Y0_LId89u;<A0NE@_'
    'P19AWgC9za@~APKjhEnXW2(=h7Xb;kArR11pFmRlK}p=srs^ugS-p~jalC5eH(GZ93MBTywHdcwG2*z1q}B0U%r3!6ATt^H;*4bd88gce)'
    'M#!9&Q%Tp3OJe`s?lE^<w>azCOzyuAe<zJX2fsWb<ru_UzH4hx4x=KYaE`t)D)7IzI~^y!_>tU%y9CE&QX3dZ&U(uueC9)9A8WZS$t>Ql#'
    '&dPV+L;H|cxbROwo^Iy(;^{P^?luYP@v{r^$sfb>4t^y_>R{6#l=n9D5qwYqL$*>ymjbr!5|gH{z<=2POtihd8P2`}<;(`eP^<wbB=R^2R'
    'kr8c_&@Mvy>EWgS#?w<oUT<9ikHwfqgP-}zL>l9#R@b78Xp3j2ccN%!AE;MmQT@|-wwa<~kfNwGYnM3E|Ho)1;!Uw<p<EK|Ji$DDUbYBE7'
    'mcb4Flb3l1ePH5O(4zt@RG9^B+I9-~2O6}&3;3$bED7o!X0tr#F}<NaeXD~GP}=CG%eOFgr-Lh1^g4B@wX@*m4mm4mCVO=g&6CCSbsCi?i'
    '#TfI6POzOnYI)75W=U^$P6aS)9zHQPs%u+1^<xYGQCxO(ZT%N9NSFYOzI}z=s*{(zTW9Z&;In_A3y*2JF;;29V`t@vuj`>c=4*fyH-s$ZS'
    'V~&g6vkn_y@ZivE8cd_qtIq0IY?^X_fc|*5kEX0h)J9WNCDpXFUKS0yP?t>vhn>yxO4J1`Rdp^1b(LaY|eYYxdv)OfM+4&LR*HS&nEV!Ct'
    'qmy3q0S2Lb$-LxT!sfV}6Y_+O)P81kQp%d4iTn#gn%xR?62jjHwABq$ZU5_mLPcUx<G6(cic`KDvG&>cTqF6lFMo3(Y3cTtQ|L*LYT(*gC'
    'ixh}Fc2w^ufY#9>f_^#Jctzgs1ct9XrKaeXQ={w2=z${@RqJW^*Zd!yOw4iCD{2%}@de#Fb#CL!F?U$b!2SNcF$Bru0d<D<WVNe=G@aX!+'
    'KofKu{TAjEb=9RV4Z35ZhQM&D$g_YL0|W!Lrg6ESg{86x<+A{~&Ow0V_gPizG76h80XeX#GGNJN*mv9M(=bMX4_vC%-dk2i6cx*?r~oK8f'
    'c=SjC*8ucZu!Q11-^j2Ty{&IOA^2W!rzpLn(nIVa><Kg@PuisbrTU`4p@SpBGqAQ0<brORaZcBU}B*^0}5lGx^D!6j3r|36N9w@jpdI+14'
    '!@T2)v*S{tBAI3T4$MVU}w1_hy(YSbTUvd@vrD#w_xdxxRqaxniD&?tsU2Q-Szq;IKLNx@=JbBjXOZO)y#sMQ>Q=-5~X@&J9;6*s}osVD5'
    'L}a5f^iu?%oMg%YSGV0L>|M?xalOtBjv3%&{F0LJ$9<XEupVaT<%@^rj@2;3~+8fE33$OBsv?pO3LsG?|tQxB)J`Qq&1qsLFae)=pVlF;+'
    '3<E&(?rnM)r$2f^81>+jb+Ff-WT_r(Z*ScB$0OHrIJ8RTsu$WIKi>Hh@e4R$o^a|_(dL0L+r(lJkXe9uoLxO1Zo_F!CDm3ji6k(vj_f;0D'
    'bsLp19d7L78imu4BsOT(IfD&hm!AY+QxT|-vkwUC`F!yd3@e#Up`$`?VGA_*#SZ>#3YG7Ds^eQ!*8Y0{3e;730n|iAsc&GlncqsFC)kWIP'
    '!2*Qbjx`Y-GG3o1@sNf=nb%~Q8QJI42WwK(vsfb*ZF~9dJ`>R?)dNB9Rb(r;_T^>zH{yi<|(Yt+0!wMq6|lx;6}K)s4ieW-EL2hLHSx1Mw'
    '=XDbJ>MX3jjnyf8n4VL1P{}QSF=Q5eeo^cjJ1)ms#ED4bbfCCvI9|O)QPMAKlEX0Re2}J@z)CL$j!^lVAs{3J?U=tONv7XxW1moeZDW1wQ'
    'mA>5+aoQy(&Xo<R!)hfnykZH-)df8V0CUGd}LqGBT-Z6YqU_s}+MxY_B=WqP4Yq!NlN6yF=L#?u^(P+-u@gw1%EJbX%mbrJwRWXC7myLGm'
    'abTq~SIWc3lqp#w@pbZbxqIN6k%nAbZJZz38!)9#SFWIG8VOMUm*PRl@65{7fbt<&4&^lNKz_IA#fG~*`@af^?k}1}9)#h@Ey=E6+T!mmZ'
    '=bKwl;4migg>J)mxeO6QFc{Fl58m|^h)5Kn8r_IS?-fW*P)_ykwng)wfrf?{^zFINABZ|}i17jk3r!o$!w4n-(9^bG*G;u9^gbk=6n58DO'
    '4fFo<t@=hXKA(B^tCEs3Rer>_lr6FC$0y7na`8Kfb^fWs2C^48bsMXFK(T_1yi}P29vk5hf4+Y29Dun5~ucjwK%_rxmk??S%B8uAqo4^Dy'
    '9K4*z9oVrA+N)F<(p~;;8Au)4wQWFNtuGLo_A|A+1*-fj!3t%#@+s47^@L8Wd`+i(sFFZ{KZpp*N5*uNZ1xf&-VX!Q#8ry2f>6mJH7c7yg'
    'nU^*0r`#v9x(=<<0zq>(=c!^UU?Fdw;`DX2hQps#lJ_z6#gy!ioWY6A?r1;?!17%Rih)AG@hcKT_A+Tdwyd6-ovy>qA>_9jD>w8<l@R^S8'
    'uVeibfFfSwk;z(|R0j<G1(9IR;P@sh>(QO3(4%`%Q-LeX|Uuad9$dZAQArH0%(*XTz3`j_T<q3@G;lVI;;X^sQ4~p&jCXx^iD&dG`^Wc!t'
    'j{$gSsPvE_Nqp##I(JADfyp43xME*FN#X=QM30|LX&!Onv5w-{%Q>zAcNR+#R&}!WUlK@I6b=J$V_c51YCw5{Ri2??qwQ*-+#W6m*a9%i)'
    'fEZLD+GFtQ@BFo!L$F-&W5J6AufX{x){8HgZ~W9$lQso1HfiII_!cLnp9N@a=B%z7Lf3F3R=KdPWuyM(1hWsZ-M{U_`wv`k}#S(>=8-CM5'
    'D!r4ifr#;4Pq5Aaf<VRp7S=<eYa-LLvZ_gU*EiUsL$)eO^bRL}Ry@R^9<?n010i@`*MgbZ5KRuHy-@h+R4-7+LJ`xHJ<39;RTahDNjkaiW'
    '`J^O5~n8F|Zkex_>Fh0%wQzK72bWF->V0v4WV!PRCV``k!aT4eZ2e=(Mz!H8}^l;A41X<nw%o<sq4kT6qPs9Qi8UfnPOLJ$}=KFoaGoq`|'
    '1O`)aeeG0ykKz;7SuY|fBGr>#4miQWXM~VTX)<nf{w$KQCqiDEy;*Ud{3e*g=7mLc$i47`aMxj*0*h`ax>IToI5vIu4tYJey009|4eDpY+'
    'oWIP*j1s5Gr33tJH%(r<Wo-1jK5vN6K7^`)R-ix-EuhskF4MkG=OG28_v=ih1~Gi(3FCCzmmH)EKN|65CpdB#?2urHWHSna4F!Hq5tEI^d'
    '4O7_V6B}18gy0y9%76;${P?KA>CGo4V?)>7{DX+$l0t=={#7&|F2={qfG?uR?>`BYj~mddj*E|4Op_m3j<ACDBMI-l8-pB185^{75I%gI)'
    '#AzDhd@*T%qg_*YtT!pReijb$ourV3JS^O@m;vfny-kj$#V_8Sw>|tWjvpZMV4HDR(i5ogi_KukVP$Tc+>vwj&~M9f_MUVYef)f`p>&m#c'
    'z}SBc_4yGAUg#+#LI7~rCh%rPW2#Um5(!<o{;+_>k6!iP+5KKeul+Hh=hND2I}s|sLZ<lQB?uY-NS;u_=b?4o0sg0P9v6QzL2+0f6^9LnI'
    'CXDb>N=04>~00=u?!YEmJQ<YorUb?8Qik_p^R>H8<GM-uz6!{*kCqJBFI;}$3h+W^xk{F<9x`MYsPDWX!m}^P1+Y(l9)ACw50LpLzZswn1'
    'MOi)r42)?X=xy}ii$0S~28L09Z0v~ni4CKJfXZ$t@4ewX;yM)SoQgn9Thx733wzbZCsNkpn0$g(t(SgsQGE~{7R?m-rNw|UM{g|MWTC+Kr'
    '16AJ=R^|Y3&2Z4!@NX#H2IdaY^mGU1^^W$j;4%xSxqUWwFA<D&XYlVn7<p-%qu+iQ0jwkc#u+GD5AEVK60-=vJtCH1ptln_#}zKar9Q29L'
    '7)Wi*XbcyjMGWPwfgiN$_?YOf`@^PYY)w?1baJ9evM(|5yfZJ%uRm%&-Dc#^m({b5*UtsyYp#^@^;kUec=^e+R^3p1h=+h+_9}%mJym-;q'
    'eOJV!$DLwFk@2`GFhshKtwzY&pT=M_G!=I1z9{=7KHm9GNupWpQqbhOBsejRPKMq|DjMU-J8ro>mlw_q18=Z<R#Q0oF5XbDLcRcLB>wa72'
    'Qf!b9SSlH{+XnoSh@noWKwuY@{GRXI&htSq!tTw8|c+t87!;>*bBwH{du`3voIY!E%sbpb^jadcKl-?~DoK&o7B;C&Lw^^?MBFN8-Ax({-'
    'vpa*il?lU!ULQMCu|{-choH5%!Uor?{2W8j^zrR^eD0gt!Vk~g!a_UNLv7480jf+}jfOKWm$5EE8Q4Xh+BJ@2F#=hVoB4%E8r)kVt9f#*G'
    '5G?Oz3np;mnM1A?I_h#_ub4`hX=_vN2y$0l&}`)<McInIj{kM(>S|Da;DrA%rdBZG3UN6^i*W|g{p1Xd*2sbUKh7fodoa3Ny!yz(Q}N|kq'
    'wTadi?M%Ca=uucG!&MmT7VCbX0rJ6t;lP-w#{7i^s8NN=)V_Z(*-5gR4n@XI>H{F4(9#N3Y;oQzrVN(I&<5RnSc)Z-bp`<@xmc;5*X;_Mq'
    'N^mdcUaUxE~Q8=t<6zK1`^xa{lZvqAo<?e{zm@DWhrO@#F(EPoQJJ&AZ2e83Xwt*h$*CpOAYz%61Q2B5@od{F(t08SRM$&2l{x`HwrDOO5'
    'I@<TqGB<dAR9W!~h8OQ74DcaqxhipF_3!Y!Y;$01<2yk|j4E}vMkycZ95S_s@Sn=!{COSPcuTJold0`M%*_A3g1#<y5Qriw!g_AbBgaa0K'
    'b$%>^ZW*;xd>x<eh=#!Qn!8P317Mo>$!^lclh<i?8to<wf)|F2PS&Qtq4}hSy?(koQc?3r6hxMzD}eiK>DYZG=$$7Xz+vX{3dqpoJWn~~L'
    'g5EsWK1xc&;d^sCT$0?G}-6^JRT{4K)Pgi&;-*eO;w-@bF7_V{E6j?mv2CRGR<LC(3-VhjpqRE(d<~@&ZlnQ_#wEjf(vj`m!N~!6;N<7gU'
    'x|Gr~(PR`kTDtDwvBfd;x--GmoeMI;1OX8;!DPW&twu0&b7oj#sP;M)Q$v>PK19q6#P;lJ0Uc+85sIrs3B%6J?%KTejpeBDI*p1VFi+fw6'
    'FQB;02)beX9QOavFMQCZ$o1Q2O(LiCDH!9Jq=46HvwK0Wh56`bOjZL0d#OZLzUQVdH0ZeM{0%}|kSC<J$U=E7K(8L4-|K;rYmo(LF(;$k3'
    'E52Y^mAIen+BWJ;S?<(2Wcdb_977G)mJXO>Ntfa&7@+EG;rcCU~<l*TPLwWilo1pCms2tm=bv(qYK#AH)qMK|+XtX-_6%)F>n|Mek+_^IQ'
    'ga(d1q9M+NZ%Z~=6m2JF>ilV!$8MHwD*I2wFp0-Es2;}j`zpZNGn<w5L!6#cYH6!sW{Xr*j+tEEm!xa31IQQ;Xtf>aG_qLQgrkNgK3X>w8'
    'klT(c9n-TMbc<Ua3}J1=1~DDYmAwQ#MJ~g3Cxcd7EOQ+dd?P@n<_8IxHAy-M7ZIu&LVkH$}s{W;}~F^I9X_AEP9={={D~o_&+5`X*db)qq'
    'lOEY8Y~q8|8=y_6S{=(p3JXwl;)n|J+v;=^V?%a<#M_RVw1Q25c-g>QM8h7%{U|a4Aj7edY2BlCY||wRszP?j;j#6R_#pdtP6typ-3-eA#'
    'Wv6y<?2j>~yUF1EWUsx@H2Ws1~m)IxSMkN~#>)kK~IXLILA0RdMY{Wwy=6{n~|==Fdo+=7crf%JU|O0&8sDTm?JaC(tr)M7&rp5w{&Lp02'
    'I>BPfltSQ;$xAj+5T2hf`=sc}5tE;@E#Fms8g7wXwP)G5kwpOLJ)H~EKCd$BM8S#n<444v}LE`}*4MGS68a>_x2+fC}nVviXjd%8xGk5|_'
    '3VI%mNxE&S_nJ9zoGd2vU@rkCXY&b;A}K=rXl8|GB;jXy+4rIe#DvOO7Eds@O~st(T0_r6znUH{DI<N5Lvm%S4b~IGnj^Jae-a?5OgynuY'
    'a*d1>7g6je%GUTH{(+s!>3|=Xc}mvhbG*Osr8!;Mka9HfKCaWJRCWZ;e}9LBF-XZ5aZ%zM6J3$mTE`zsLdgQ@>l{kCUzo~*M!<A`|j{Cvb'
    'XE&LW7xPOAT#Zma{^57zc@{YXCTqMnYRrhAxKrW-PLSeDN$dTghzv1bB(@NV|TQ&T^;q@D(zuRVRNgCp-I!%x~XMeKeqb$px~=Nwkv?`b|'
    '7`JS*gKn)IqXAH1sJg>l88+3NBfD~{mr35IrdL*nDwf7%T?DTlq-+5l?-i-VFN4VItbH;jRJi;|4j1XStZHE3?usa`uoVF>YXDY47wDO%o'
    'y_oxPB3#(}(ujQyr&bB(j5!q@!TmZAaHCuZ+;+jhmNkgR?Vz_58(U2+%r$|lvg3TJ%xUzQu=ztQ(Mj+itBOC?lsc`{nize7geiKd4=CQGm'
    'O#u$-a%g}$+uth0xQP*H&S)hL^>fsspr|(PdNo~~`_vQQxN7(@vCZ9D$-vkIKZ2=jm}_E;rc+e?(@|fbn3>;zTzA+pOgF6>3{ufa1&T#kv'
    '&RxEJODpo)V(q8w~2Tt*T#*3ZH~a_d4B@FGpg=}f8lB^z6yTps+#JBR2TU61nL!gWaYVcdIe)u7}Mv-@+|n?jvx>%tC1XU$S$H<1}r54qJ'
    'kv#m5@D9L0JZe?q0R63HttuHFJn0A|^GX9S}zWxU>0DXjn0mV|FcTPctxtz_LZvKl3HL6{YiY{vW+$V>GY_Za|FtiewrLR-Cgdw5g8vAV*'
    '@bhDXH1r|n-_O>Tw>a7NK&yTB{S%bpE+S{27VgxP>=K5a-7<9r8FV-JP|H<uau!0(KZds4>$$vLS2#F4_GyyTkk>8@(>_voy6a|j1D8)#!'
    ';#RfV*)=GtkSm42CVMr!U%5P278M{nO1G0?99m$Fs3FhZqj_y5;{YJd8#*I)C|K9XECcHW2khZ#@B!f^EEyT1L0yxl62FP8)N%}c~W;%G1'
    'z!NZ|<|3eu^znqoxDN{*(?|G}c}J!+ARITqrd8cxwe+y<U<_eRg8gyeQX4*(7Jl&TKobwkW~k21%Vgj9^~d6Cv-@x~rOgL3`*k6?j+9#2B'
    'bvYb^yAC_Nq_$K@2`^J^{+p^e3kz8^4p(YVfX~x70sh3Tx`c8xxFt_zFe9_G_HZaEn$nKQd5lSkHjTFkDQ&8poDBo$)YC+d64tA>GkB(d2'
    'j<HM2p`#V|+?4?Q$TTd^Vwk@ySH<gj?B=gz7jQ>>Xjmz;1c~KqkXUc|bA=ZMI0nBZqq3Q<h}>R7j`RG*jR{=Eb}ta!Smh(FKLk=~0K(!=2'
    '4-rbk|432tDxdN@DY^ssW_NfffEg%{N}2k)4wW5$n43I*9SC4S){6MjX6M-K6Ljw>!rg9B0$Kb?qRy$wgL?;tbwX@I}DQn%@8F)_yh%6?E'
    '0X?!vZ@d&JVxx7i7<Q^B+5Z^5Qtz!A?X5e@&n+X<kQhPKN<5O?5jpHc?2n|_|u##7aX(Pq>gOVmLo*;9;C^%JY&^V{RyL{<yYep_%+0rB|'
    'SxB(RDlc(`xdLyv`mqTHC!jWfyOx;Jr6vh+`sz5R!?qp2^*G+X{T$8*l6VU{e^FE~mNHlQu*+X8!EQkg+U3)tS}vh8FiF1#S&35UJ5ac7u'
    'Eg3vQxO_qNT4q<!%KU}=N>jc7{w!7ixvsvIb4m;(IV6O{vFBHLf{kB6Yl(Ci8?zRRHd4}l1sK|eeMuue~eSp{`u)l4zBFA<~j*hBd`TGJ@'
    'DdfAX7D*&JtrOi+aCUky9y4VzX1J9Ce{DTMlhH05!Q7gz0V`gMk~rSn_f1MS{NGe$t%EiYItpE5;_+(>b;y5U?A+0T6@Ez{}j3YDml;lQ~'
    'IMk^yj>Nrtv07Nkb>Xz59lEzEMQU==u6+q50mjx-tw+>*B6_63cH{K#gjF+h2j967*3|1r5uZjzP0&On&)g#*0tJ>|D_;tA-L6zUU=P=?('
    '#wyAJS?e1bA?GjfMk8Tr;Syxd3NF2wBY;ragNJcEN<OBKsjzKWaisv!Wgh<WiWobZNcX^x)xZk~kZ>Ip+h^=AS2-WgflY}=3%htWR#mY3c'
    'f~io~9)&7yxfI9jCgaBB7vRU~)+^ho*0xf!r66bBktaz5F%T9&UQi>bDFz1Z!Q=${BBMAd4<m4=?o<{tr!Bf;XO&{-2!iWhiJ@kptC!r@f'
    'D%Bw%g#K0&h1O8CqK_B<SHS?<(Of}XM)@jOQJH))z;g{_VWy5j0+x|A>c+GADng4hour4nIxB}fk-!w$he5o;vk@;Ip6BHa*f38|Ca7bpf'
    'mBZQb=7}H8w0X!(1WBU1A-YOICpl=9Hm8l)5u~I}3h<C5HZ2SnZ8z$F*ALs47uLAtYY@pHy8aGz}V6wsfh8>Vox5wD`rD1S;W!H<dHGn8i'
    'd{%pe?x#uigfGfFp08;L;J_7<Ywp5lcATDl^{{4`qUC!`v@^CSM*5y{xsoWaI=q3e9I&#Cn_wBFm+*S5-xdc5uT7-C*g^Hb`7PahtILZVc'
    '`CSzSqB9)&k;t`rx$p}*%j5m^Rt1!}r-=Z_tfn3E&*kQd8*}dMlOA{)@QKbu&Ix-VcVoLeqL2hKBSOp)-{#3+6m8!VKnh8%Wf%2oM8aXK>'
    '#s)Ho*(o>S4pSRFDjhV)f@rQ=5C?Li#99U^cmb?(8Y(74x0<%$M04n3@WjR`&b<*mzIO(Ph2<F60&~3SLGw#l>qawZq`yoA=ZzD=zXvbfY'
    'Q=-d4?oA&7|fY22x}AR<Kr3NqGRP}ibu)XwAz~12=;736F0GiuYy08T(mEDwgi6$QBVedBz!rIi#)#VcFYpWlRpjn+4&mG>Q(^muyzkP)?'
    'E<;Vju6X33kgrP9uHtM?4E&s(!P(o&L7jU90B3To9!E;J!cu|M=Ak3r7H*GWe@5TlixOCfV-@=*$A<8Mr_lD<`TRE!?b8*T`^xuw>d-c#8'
    'haZE=;`ttTgsa;ieQ|CE_T`N<5b)h)urDEwp(vjYy8;MD~(lpNmUMy+IX9)fC=&0`437!5!o8Ar8<i^PHgoXx3gDNNeinExQ;5!@5=xWD+'
    '{WjCeA@G>2GgWde|QYQZ@dKD{Ue8906OHL__vJ6JvJ)a5U7IaZnYHZxlVdX=>r8)w_kT$g?_-+sJ>4GEG3y3qp@FFdikR10pjMm%{)@i&5'
    '4@oHd_1L9Qhi^S2|Gpc(%mq?+&eM7QSeF@6JcA-IJ`smemz`>{9tSU)I=BJLMruZ}sNnxU7<In`_^-vPEL$|jYV?ui&14KrA7L(ZNNouQ)'
    'AAT~ww8QHLRswDj)4)!^4(sa3TF{-yMWf<q?|}xaRpEU%EEtX$ckz_2B&Up^Lu$wx{8G_B_gt|sN^OXTn1s2rS@c5ZTuoUT;?`Vh{rhbeA'
    '#d#h2me(tIyvC2H3sZFf;|e=i}3tg8-X3Q8qjh?3M)iL=KjbX{-lPpL>~+^WhWICUGK7q6dfPxiAwxVIDTwEgtAjzUH)+=nx4H962X;myI'
    '{V2-WYDl8wA+s0f*Xnv3H$?4x;k7BYNbOYhsXZz)A(bR4vMmCBJq%9YS+iy^a*>2(WUPDAJD1~!msBw9Eb=!0>fz~-(ju^my;VajHh>$0@'
    '=(>4A|;$=jg|51`R1Br$OBX*J9Cj*<ykcaYm#FIwg41@>Cd6E}+bK*gM6x_GVmK^#P_?FM4*k}^Pys@SSQ-togu#DqIzbKO6qIdH#`8}$E'
    'adn-{goncN{Bx>3?O>LEVn%uNyy%C`*pB4N2yX>0yb9O52zt1L<Hd5BH-Lv*bUgbnkH+IF4PHteW5d#rV~6IlGe1C27h@q|sh-hVN>&^kX'
    'FpEJwsNGR+WLVg8=~YO5?j~?ppexUEq4Uw<3S0)@eV^d#HOLDN6kMoc<;sTv7~`9g%6AY2_i+lFg=(GO~w&%bBNDYj&cy+(Np?0lOc<^N%'
    '<~}917F8au|!TE6SaHq3tb>StAG159Co8P8G#4hF4(ic<TdnyJPC3icG6&pSw&1Oz0ap`g${`sMFv;?O*=-9c~2h=iei?|HShu`~QZ&K=b'
    '{nCJEB=i8wGsX4JnFSf(7n0U#<NNEgQD+mEaZO)g?^yDZ9RfBH{3N5uPx>li2QTsXzyPknwjQGBl#MUf<Cf9h=$6SVi5T8ncTd_iWyxlhB'
    '_hgG8E_oH%A87&y*48oB`F$6*(cuOAuhQu|3gaI+58di7U40((NF#^0Gi{TKQTr@ZYCsz4zM<361c{GzwORi>?^cNWo=9Fur!T#0ccn>m2'
    'dm4;q_KlP;;=VT$VZyDyJlRE8Y3OcX+nL5w96^xY7V6@Yfiac_Mp!3yfl1=JuZF&~FT|0g3wh1X1uXJbVr6DOi+Ka%jGSVZgi85MN_QZLp'
    ')}y+_z>Q4b7>@5M&&J|#&(Y#wj5bi-p(~OHg=?O9nXD|&UD_rU5~e@iRGCcVgh-N`E3->G6#x7rWSnS3aI1ULYLv(eWX~<=9+v4#=ThAx)'
    'Z;uG<RMOr8IJyJ!!0AH^_Zb;6#Gu&7t{1U2_&_lw+j3%37Ncz+HNcr;`VgoO`1G2(}*j1kA-Q5fs=n6nrlW=M)fMIb@-_4vR!#7=;JUYr4'
    'L(QE$mIx^)>NDoMNLt9)F_$X=6pG(7|iuX9*!xt*CVgs+M#ij&G+g^64fC%3mH;4)rRbgd?QCV48=be<i;1$=j<3BxtaN34{D$IDX5Ou_d'
    '}RpSkNc;r35=+PBH2Ph@H!6HNj*4_=<#IU8Ixzs(Sihe{A_euVq>#ka@n$1ow2%^Z#hs)=DBiLm^2LTKr?Irb8$!+hM_Nn)g1Oi_ag!fDG'
    'jEvMc7PcED=e*ABX4th0O(O{*nA?abg8-v9tr)Qa7_Srbj?>WPlQ-#{eAB_hzZpHjx8U2$JLn}lhrS}Yp}RW>iAz3DYp-XMJ6Da0wXp(o>'
    'tfZ6i<%|)iw8~pYndf<aT&Wn2A%bhONiwDA-a0Vj{~9qqGGF~@auZ`^*VOgQ?#1wf`x~)pP<BZiC(U*&2i)1c-L|GG4IoL{#g-jX3AsH@^'
    '${XQF3$t4?<yZeD4DE_o#sgn#tQ9!zJPjCOh<oBPDT(XUNTAQO3j7++Ulk-t0YjWL`?#`AVDY;+@*sE2C!lO7xcNss=^5QjhyL_<QN!gN8'
    'iBSD^7Dckf-=((hKFO5r6oS67(ug=By1eM<b;-l-%yW@~P2{o%m$+#ZS9Z@B_XZi|Y|UDqD1{mY=R6oV2xe9`vk`ZK)B$-8*!KSmc%4eor'
    'Ri;j;Rpt>X9?-j(P{_R*kLS8)f6W1n<-Vf6qINpbkln-$Cq#7AUT#o518f$b_mLZ~@)e(I!*(xmFN56;D>iA0;SoIAmUT=Cn4(9=$;vHO$'
    '+Cfzox7MBXC@cufJPZ!+92vtkt|Q9|b61QGq{PQw1n;e^mk&8|30dPrv0N|ag+OE<AKW~8$3^W&Zu&D<Ae-xtKXu{X{Tte+-uTutwy)(ni'
    ')?sl-sr+UZ<{uf#LdlZHfTbs_o~UH!Q!+rd)4d%Rz>A)6sc8CRVDd(jQi*4ZI$+B43Qw-wcTHSQJF{PfAf-RH>2SRvHP|)c^#?AP=sF2kS'
    '~_AxeMv#7@N57Xd3fKq9ncx8QblP(<>G;P9M4vK6#Cr#eVaJX|ll;X?8Lj^jPTy<BLMZIExlZ3d85E{CbX8__(<{W{1#@G#bX~%&lvVFnV'
    '8ix9-r&LHgj{?Pw5pXQ^NcHP;%s5SaKMMM!~po+26A0Aij<no>UV@;vv~@uMdm-HqvZ1+X!gNhKQINIraw`3Wb3mrEWrm0w6A^B?OvY%cl'
    'WhX9VAytuKo(RP!YJ)X!W9qiG6x2Vos5T(GL6q!Lks)F*`{La_xTlsN;*YqZey=F6&WvTh`fhe3#jV%w$fRtI{?{g*g4%8+2%=h&-)A(2W'
    '!>ZRLH16*WUC=ueApAQr_$)F9YUtz&x{tmS^W5C8SgV#3QS`eTm^&h}V$cAE4H1{?FX<8cW8klO_tjJzI$N!>2*;h7VMZI7@0+bQeg%d51'
    '(DLZPP`HP?IbGEyVKU6N=y!ndE=bpz%urr^%1OOfWZ%;tgEW9FFe7`KWcK!(eup`BKm>bXl7#Dxq5n^fQE4f`J17uPyVmzJTx=qsM1cg_~'
    'UX%EKt*JH3UiGReH_%*>F8)h+(?E1yLWx@ocAWviw40Me?zq1+XS%R?%f|VE*K2lygMJnu(T<1lJ?sAY@`t_O!Mkv9Rm8d*ZX~`Qe%f!{c'
    '(`CZhLJS^SFr<owfp@a*|PXEWNJ*8-Xw@>E`k%S882QQi$Nu%`PHZZ`2OP4Tz3($usN>j~e90H-@~Xa!gj$WKpQf9_9D(Qi&={l1PE`y?>'
    'GJ*7(wyrrt$<oQzey(&OG0#2oQkW+?idFCj{-DlSgUN8{;uf0u#mB1Xi^nl1z7P0`@3@^=;Nsp%~O6oKX{a@<(?Y8ao{?$#6_Z*@ek01OW'
    'P)h>@6aWAK2ms1tc3lB}?2PFI0040e000#L003}ra&%#0Y-L|#Xk}w-Ut?@(E^v9BR!fiDHW0q+SFpTDO0;UWXoA)N4{dh~q{w5@q`hnx1'
    'TE1vvy!Nglpiqmzjua|WcjgeQ5|e@IKz2;Geb)0FDqF*5<wc_)LIfFZC5#>4Uh_5x0Q6VBz7eX{5c5(;Up1Dp&AQpjU=jRJC{>RBUQKBI3'
    'mol6~@Y8zY=y;srj(|Vs$gDYvESW!swc`umUF1AKc+VzecSKRmmv2`~Bn3?{44ow>N~5`0myBKVHXCRLTYE8uhi4i2`1m&LRSz?i|}c`Q-'
    'xKd6c_sEvgO;CY~>_;indOj0YfeAme9*vXcCXg15$KlhB*4tyF<g`0dlj4`iWaRT4^G;uYyA3m4r3;emObo@}J+j8_qCHd2%c`rR9hG}Qp'
    'VDibf29!xnm<89y!Ml@YLm&RKWB*TTeU>NPZ(xS9pRgOyeeCMQ1(oE04$inefC}a6b>qi#inECwiLPL&4<5+K1I-0pq4TSK_N{FMf$_o|!'
    'X|@36E+wKVNuxu?b7h~o;IgY9bQAcA?dG+zR_P}ANz;GSom9%YtW<?dPm~}c5CoWW&zt*S2+GBa{1rr2V3;QyU*<0i4&j}_rk(&fNT=C{e'
    'aL<d6_h}!tQojB#2}PHH}?PoFL~jsvo8d{@q8d>*-&TsPiEQGvT=8~Gf63JVN{FqjB`-Pc{)nvqAa=S1rmC7HF$c3B}TIeg=TKoN`|GF8T'
    'qwS&;r<JGob6@ZB|zuD*ivRP#DljCXzib^V|WFxb#u$gDN&m<b%N+T>ylG5o?(Q4p;-nVAjbYq*~-btp{i_><)YgkOb6Zuupwk99ZNQzy*'
    'MrAj=yn18DyMtUy<l8{gVI;M@xPE2gr?tuwoWum=|NO#yXHfsKW88I%83I=9;vDjZt3fX3sieNr-|T1x9!-=A}6^54CFgU%jxi8NoyZD36'
    'fvKs|X4V^jvED@o?>~0{@h0|sSkrNg)^xI=Q!KK&&nrp$=(qK8qV<Cn_#HB109@xnVgfJdP&<VLUdS1zztMYJ=o>wU-4$;e((j})hq~EZ3'
    'E}LRi3-g!{n)3B^{EX_e`-czMCu%0ffr`lxJ7ybU91?-NA?z0%xt#4`CQRDoII=+((4hT-&t(|eM3qo_%IzkY7_l+LKMb(@NkSejh4loYB'
    'X{3AK|6Ac<p1i?dvv2&j)LbP9zHB|Y#Pakx%AuE2f_jVbDV?mnUF^@NanhgO%iY74AQSl(8%J>Eq;hSit$n4=V;m0?Zh>p1HbJI^d(y;#e'
    'NkqAu>@_dczyhg#EFp;eEw?D<AvH2?urv)<49Kr%@nI$I+g)!dh9<SvY$-Ei~+=Nx0L)Y~W9!wOOB(xz^QrJ}%?}q6_8XU^Z1@7QvHaDd5'
    'rA=rKX`qBHv!FTyILhhm_!Ln&nR1pRatupj)9+d{UE-1<L+0b~VellM`tXN*Qj#k1Oclcuu;-TU~!U1`oCXSL+~X-4)yc%nhKlUv8e^xHm'
    '`$BD<ucAEDLro6yhTW8M3&17Z_^8^MQRAXL00)UgSvEgDrX*j&j4g+)q?<gJ+ynP<Q_>*r8K1$G~m+@cF@%&}2Q80m#c=S|xg$4(2@8b~H'
    '_#vR~I*Q<I2pD6Ob9~QmPG`{pJfC(J+RyD)xx~MA(lq)TP)h>@6aWAK2ms1tc3o;vS+n~K004a*000yK003}xVr*$+VRUJ4ZeL?)Wn*hDa'
    'Cx0sZFAc;68`RAfm7xxlBQ%!@%hr!%8Z+&xy-a_rp@*4#^Z7z60#7J1WS;%lwSY)Jqv&&D7)9(=|e)0z+$m4&pr!JCX<(2k=`=Sbh|EO(}'
    ';{!DwpY=shXvtZsbO$yb-L`vb<r<R%%w&YMqN>s#(FCt-wE+lCwKeW3s5{lgZ>r7L}?S_ED?yXj7|#RhXK~HFF={W7ti?))1Krt@}6o{;?'
    '57wUN0vI?BX`rKD{jOWp7?6$uHAnO1q*NL89)`22|BcQ2c5zjppXkT72FU&&gejjH!S$hc-%H?)iBR}0$Kh+-?FX3)<H*$JE2W5OobaZcx'
    '(^lMX96uiu^?g}TEi=9Z@hQn4do6NqRK+~oUjL0M*y^<uHlcGt<3lU7s;gXHuTCQa-oBh1nPs1?o<$J%$Y}Q%9mpigdIIjh4b0-1_p%tB>'
    'CXb5jg^cZaC`7eQ)i!QZ&syQNXG7iQ4a_ijc3!t-;OrB#lvhn#i^R%WeW+Uz_N(QFm8$U_F_+rdD+r&D6t4xOl<e0@#kCgM<T?9>=bEf7>'
    'RQzpPd;qL<53FVXJ#KLn6;@u3fLVdzx8{VAoBH4l_&#IrYb`+tR`)<nLV4BNP;m0FAmi+5xg>4FwYgw0y}MVR%@)eJqsj56NHdmJHHW4(4'
    '8)1$UQRE|7C;+=Y}(?Tp+V`o05k%ZJzJF!#lZFk)tD<#haR^6dJnA<8Ryx`#BS-EMR2!@s%CMELSjns>(*}nl7=|T#NIwZuAM*&^?!JQSH'
    'g7Wrcm;|M2$Z>*U9mm*2jIDHrVGf-V1g^!lIg$M2q=9=(0{AsM|tjiR&DqpvUDy~3!|G+4w=%4vA?;q9BheMsJ1e)rvF^8SbKzj<pGPEr9'
    '?Ymp^491)u!G3!!oHVMxVxbjXUcgxAq`|rPf`|@AOyUXur%~UrE*(=KoX`dxXL)r|GlT@`##q`Jm7%T)ACuVZsY>9kOZP~cs2710Slb9+6'
    'BY6nA3<~9YCNgR8gc+Hvf;($Owk!#oWqF5LfT<XdtSx1unL>OSJa)n6b~JG{H9`^%*NADz{sgoeOzi<8ms+r&c;1TF6i~smEpJP8UpghsM'
    '$_=o9lBJ3_!Uf)OWh=D10yx!M$`#1@>WlWt?p<O4P!bXS58Gc@7m9r9EoVB8_kUYsbukTA2j<)1k$7n1v++P8+?*v7Psagg&rL7zE-fPJ)'
    'p7pbjVqw4U{aaIoG_d`QB*~vy8T0;RE(OKeJ0j{s&gEiI7kRBtZQJbpZ~SyiAM~AYTo$WpcAYNCMk^i&Z?m6;yDnkoo%j%tl!7xCvu2fXq'
    '<P4?tI~KSB!WFed>;1z6H}8H8RS++zyfc{2j5K+K*+#s$ZV@X$+GW?bZEkdw$OBu5}TF{H<~Yyn;gG~>f7Ack%Wyl%M6|Hx&s>=6wD8cfJ'
    '3D@>*_!k${?`f)d=ZGn9PJQ0emTe39i-8po6A)igd-*c}PpPwv)>$`lhQ0xp-$TBc`&FKj{x&hyz`mzf@LCqnDuj~aoKZ`yyfenlMTI4yZ'
    '@rdM!T?MA2t+JZ(<*JU)&+2QZud4}WUk7MdV)D60U<H-B7d4mxL5j<<Cyc6(EK%p#7MRY#%4(br@Cff@d!EU(s~ZGdY2K277|(Oyd|z--R'
    'Mx<mxs&NC3n*4aX`ZT@C>jv5hAA_V&Dmx4krRwl0YjwX$p9y6%UaZ$9FZ$6oH+0U90WVjaR9qzBYFOn(E*Wz(y5^WYZP<Hh2>eLFwnGnZJ'
    '|D&56sgqc$R9W&2DfB26JeYBK)46_HTC>2JU3R%-C`ceFfyJIy~vV*bk@(%9s(KLb8LGskw^TR{Aw>H!q<{f(5NcC`HCY@q_PG?tS(>o~u'
    'EVlM{@*?PE3zW?Sh`z{uCng^I0uNzvxX*;%lQ8J-$h<&t8itx(Ne%xrnSq56Gsv0R!LyJRclU6L!j-Mx6RT*kXE0-7~*cvH}X!cNHKU7@n'
    'T6HYVjytQf?@DxbF+=v#~<uc0<94oVtd423AY~^ua7tyv>NTaG@DowD<hY3h)bDY89wB#7xbyIugL-udx<PYx*T%L{+PF2o^)`V+{a&4g^'
    'MwnJx9y3b3EwA8Kcme-{*b-@8y+c3`+~R$$?uhKVE-$BGVn&|fot&5h@}&U+*k({8U!|&N8zHha(B2-+F6pU7scN#S+5aRk3Pq$vZx5#or'
    '3>jZSY~Y-CL(D=RYQZxZ3{$Ua1t1~5lxMvr3c}__{3tCNkKw$C=vypfaB5f(5uP4N+k<^m+>u;ZBI{=yTv4age!VH;t6|0E7?o8vPTmAob'
    '6`0x(OD?JHRvo=jY`~ur$NaTTT>(aLAgMj`kIsxs|hF<+7h>T}Kn=o)|$BmqZN<B7pFx1vZDYzG<xs`?Vz3V2iOx&C44RJUxpSU&aVZ--j'
    'SAkMU-zge-V^8ixn;%DMOf0XLh4qp6+Ix>)Lb4ueIonCHUoCkIQvSe^f6ytCOI9oOv;Ze)~|DYRdn$Nf?ty!v+@gw4jh#z?uqDPS_ACk_6'
    'HpxF38QJ`3}HG^eJSdyyYc5~f9rP(XV9$^`0#RF@SPJTSSzWSCe40F0>7b_ZGv-f7qj+y?YZi1h9J-iJ4Ai@_(*9e5A66KVw_gK<$BnT@6'
    '#S{j)Mryj#BTMK1TUtKQKcEAgoGioe^N7{o0aK~EDdi_9Wo>I=%!R459I_;_c(|1}Tl3iKvzVEHio2nWFQ1v6!m+;HM{a(o6UYrV0gw=bq'
    'Lu^B1#Ch=o3xMm_6hqDWvVeb-SLZxBNhztC)R-~fF2M3<(#@tM$|zXN+QtmG2XD8*Eg;!bR5Y^qF}d7_vFN<k7f>$tN#0+AABZiXPAJk#b'
    ';-q3j%!;Zp4`8$QQIc{air{=R!-<>4qYpmcl3;#)E>7Q*%Rsz*SOJ?HxNJHz3Xk;Vi&;XP)Cj0`WJ^HVBdMgQE+sZ;6{3dws!zF5mo0O+O'
    'y5F>S<%hcI_*V&BaE8Abr}-;Fay8l<{Gczco67}`$lAY1;tTrz&AWQN{gM#o0!uQ$ku`A9&nuIPl<(0xqNx(_jr&7IO1dAIU+mUSQEbv$k'
    '|$0>cVb@v!?1Hs9_K_A($-y>QB&HCx^+Tmi#Buav-$K4{~g3-NEINTN32*H}5OD5Neq06<G5m_xa%@EqBQM6bNABc+%6Kr!J2p?RKnAg#0'
    'cS};qc`G+J>Hy3yM|KYy5A%9>doa<|Ha5E6i9E%;m3<W)5*O<#)!2@Rb;16GU7E1ksFs@6JclV~=-Gkz0O1|*j;?w%qo#?Nib1Co$8z9AC'
    'e{sMTyN&n*vst2`O{}-UIGe3Ak2zm^KHOjbx+>?B&#5D*DzOR-gB(Eo;QjV39M7y^%Aig%bYv6#%P$fGW3{*;X<*DDWge6>@p5qfo4_EUk'
    'FTmUCHawS8W5LcU^DSh({tn$lkZZ6`$XJvaQNZC)~(FP!%9cQkQ0K-0T+I5r&N<n;ZBar*`K;n(gd!TtyxtBVPiFw_`nmAd@-0+tImHv%~'
    '7p{Rpl4nIHnE4=LEgLRqR3orN^jEJe{ZS5p0z1jrD);{FOT9cu+fLU~0Y9`*YkSoE@C_R^(~?3iRG71<Y^bqFdldnNLQhc*?1*}{$I2cq6'
    'cs<8h^ZdbZ3l3zbwtZsh`s^lY(CT8i2)xva5I8G^UY;l%lT8n~+e|#V-jUb2Ud9PMv^+|3+x-v(vs@YEw=D>_*@>rV=R0xF3bIbx0S<yN|'
    'EFP0>3<Bc+p8S~1uZin;JSL2K05q{MDoUg9aOsY&X1&*2ao2Yrmc-_U+<!%hPL$Z*z|rAZtLbVum*_$en*H6hlUEaQX$^7Ad9lvWEuNUJk'
    'p&#i&E=Z%MdZ|=D&2Re%@)zoF9<|r)`VeqE%cJN>2^Q+G2Pzt`V+f>KQx$cV3*8_He4iYo*6=1v|VFJy{8jln=fOq-a^LIL#)L<sQWi=Av'
    '|zMeMi@3xxF1Td!U{F4^T@10u%rg000080Lo-`UDRCBET#?s08}FY02u%P00000000000Du7i0000mGGA?BbZBL5VRUI@VQgP*Z)9a`E_7'
    'vhP)h*<6aW+e000O8%4Bw3D<Ma6JO%&&Zw>$e7ytkO0000000000fC1eO001yFUukZ0bYX5|WnX7yZe?;|bZ>GlaCuNm0Rj{N6aWAK2ms1'
    'tc3oG|AKly@003!O000aC0000000000004jiPZa<FFg0IuZ)|pDaxQRrP)h*<6aW+e000O8%4Bw3rgE4!ktP5Ds&N1S6aWAK0000000000'
    'fB{uB003iXWn*h!W@TY>X<}(?X>@rmaCuNm0Rj{N6aWAK2ms1tc3lB}?2PFI0040e000#L0000000000004ji7+U}UaBp&SVPb4$Ut?%xV'
    '{2byY-uiVc~DCM0u%rg000080Lo-`U20HSv-=AG0DT<*02BZK00000000000Du8BU;qGcbz*F3V_|e@Z*E^>Xk}w-E^v8JO9ci10000600'
    'sb#0RRADYybcN00'
)
DIGEST = '8da3a890982d9beeace9de037490bfbc2828d336bcd98671ce9bc27fed68b840'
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
    launched = _budget_clock()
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
            raw = args.instance.read_bytes()
            data = json.loads(raw, parse_float=_StockFraction)
            if data.get("metadata", {}).get("policy_coordinates") == "independent quote for each remaining physical stock":
                return _price_run(args.instance, args.output, args.time_limit, launched, None, root, raw, data)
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

"""Budget and incumbent bookkeeping for the standalone generators."""
import argparse as _budget_argparse
import hashlib as _budget_hashlib
import json as _budget_json
import math as _budget_math
import os as _budget_os
from pathlib import Path as _BudgetPath
import tempfile as _budget_tempfile
from time import monotonic as _budget_clock


class _ConstructiveBudget:
    clock = staticmethod(_budget_clock)

    def __init__(self, limit, input_sha, output, started=None):
        self.started = self.clock() if started is None else started
        absolute = float(_budget_os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf"))
        if not 0 < limit <= 3600 or _budget_math.isnan(absolute):
            raise ValueError("Expected a positive per-instance budget no larger than 3600 seconds")
        self.deadline = min(self.started + limit, absolute)
        self.supervised = _budget_os.environ.get("BENCHMARK_STRICT_REFERENCE_RUN") == "1"
        self.limit = limit
        self.seed = int(input_sha[:16], 16)
        self.input_sha = input_sha
        self.output = output
        self.trials = 0
        self.improvements = 0
        self.last_duration = 0.
        self.last_completed = None
        self.incumbent = None
        self.optimal = False
        self.last_checkpoint = self.started
        self.checkpoint_seconds = 0.
        self.finalization_seconds = 0.
        self.work = {}
        self.interrupted_candidate = None
        self.search_returned = None

    def remaining(self):
        return max(0., self.deadline - self.clock())

    def admit(self, anticipated=0.):
        return self.remaining() > anticipated + max(.025, self.checkpoint_seconds * 1.2)

    def active(self, anticipated=0.):
        return self.remaining() > (0 if self.supervised else anticipated + max(.025, self.checkpoint_seconds * 1.2))

    def evaluated(self, began, family=None):
        now = self.clock()
        self.trials += 1
        self.last_duration = now - began
        self.last_completed = now - self.started
        if family:
            self.work[family] = self.work.get(family, 0) + 1

    def cutoff(self, began, family):
        now = self.clock()
        self.interrupted_candidate = dict(family=family, started_elapsed_seconds=began - self.started,
                                          interrupted_elapsed_seconds=now - self.started,
                                          elapsed_seconds=now - began)

    def finish_search(self):
        self.search_returned = self.clock() - self.started

    def accept(self, incumbent, optimal=False, *, force=False):
        if not incumbent["validation"]["passed"]:
            raise ValueError("Rejected incumbent from original feasibility checker")
        self.incumbent = incumbent
        self.optimal = optimal
        self.improvements += 1
        if force or self.clock() - self.last_checkpoint >= 30:
            self.save("global_optimality_proven" if optimal else "search_in_progress")

    def save(self, reason, original_checker=None):
        began = self.clock()
        incumbent = self.incumbent
        if original_checker is not None:
            result = original_checker()
            if not result["passed"]:
                raise ValueError(("Original feasibility checker rejected the incumbent", result))
            incumbent["validation"] = result
        status = "optimal" if self.optimal else "feasible_not_proven_optimal"
        bound = incumbent.get("best_bound", incumbent.get("bound"))
        stats = dict(
            solved_status=status, scope="full_model", end_reason=reason,
            elapsed_seconds=began - self.started, nominal_limit_seconds=self.limit,
            effective_limit_seconds=max(0., self.deadline - self.started),
            search_returned_elapsed_seconds=self.search_returned,
            remaining_budget_seconds=max(0., self.deadline - began),
            last_distinct_candidate_completed_elapsed_seconds=self.last_completed,
            last_distinct_candidate_duration_seconds=self.last_duration if self.trials else None,
            distinct_candidates=self.trials, accepted_feasible_updates=self.improvements,
            candidate_families=self.work.copy(), best_bound=bound,
            interrupted_candidate=self.interrupted_candidate,
            last_search_abort_elapsed_seconds=(None if self.interrupted_candidate is None
                                               else self.interrupted_candidate["interrupted_elapsed_seconds"]),
        )
        incumbent.update(status="certified_global_value_and_policy_gap", solved_status=status, scope="full_model", best_bound=bound,
                         input_sha256=self.input_sha, configured_time_limit_seconds=self.limit,
                         elapsed_seconds_current_entry=began - self.started, optimization_search=stats)
        incumbent.setdefault("solver_metadata", {})["budget_search"] = stats
        if self.output is not None:
            self.output.parent.mkdir(parents=True, exist_ok=True)
            tmp = None
            try:
                with _budget_tempfile.NamedTemporaryFile(
                    dir=self.output.parent, delete=False, mode="w", encoding="utf-8"
                ) as fp:
                    tmp = _BudgetPath(fp.name)
                    fp.write(_budget_json.dumps(incumbent, ensure_ascii=False, separators=(",", ":"), allow_nan=False))
                    fp.flush()
                    _budget_os.fsync(fp.fileno())
                _budget_os.replace(tmp, self.output)
            finally:
                if tmp is not None:
                    tmp.unlink(missing_ok=True)
        self.last_checkpoint = self.clock()
        self.checkpoint_seconds = max(self.checkpoint_seconds, self.last_checkpoint - began)
        print(_budget_json.dumps({"event": "incumbent", "objective": incumbent.get("objective", incumbent.get("objective_value")),
                                  **stats}, separators=(",", ":")), flush=True)



def _price_array(archive, action, ticks):
    import base64
    import zlib

    deltas = ticks.copy()
    deltas[1:] -= ticks[:-1]
    payload = base64.b64encode(zlib.compress(deltas.astype("<i8", copy=False).tobytes(), 7)).decode("ascii")
    return dict(action, price_ticks=payload,
                initial_price_fraction=archive.solver.pair(archive.r * int(ticks[-1]) / archive.public.PRICE_SCALE))


def _price_enclosure(archive, lower, upper):
    solver = archive.solver
    r = archive.r
    lo, hi = solver.lower_ticks(lower), solver.upper_ticks(upper)
    normal = archive.shape / (archive.alpha * archive.rate)
    return dict(objective_lower_bound=solver.display(lo), objective_upper_bound=solver.display(hi),
                policy_absolute_optimality_gap_upper=solver.display(hi-lo), relative_gap_target="0.00001",
                reported_relative_gap_target_met=lo > 0 and (hi-lo)*100000 <= lo,
                optimal_initial_price_interval=[
                    solver.down(r*max(1,solver.transcendental_box(r*normal/upper,"ln")[0])),
                    solver.up(r*solver.transcendental_box(r*normal/lower,"ln")[1])],
                bound_profile=archive.public.TIGHT_GAMMA_PROFILE)


def _price_bundle(root, data):
    import importlib.util
    from types import SimpleNamespace

    root = str(root)
    _budget_os.environ.setdefault("NUMEXPR_NUM_THREADS", "1")
    sys.path.insert(0, root)
    try:
        def load(name, filename):
            spec = importlib.util.spec_from_file_location(name, Path(root)/filename)
            module = importlib.util.module_from_spec(spec)
            spec.loader.exec_module(module)
            return module
        solver = load("_stock_source_solver", "05_solver.py")
        public = load("publication_check", "publication_check.py")
        sys.modules["publication_check"] = public
        original = load("_stock_source_verifier", "check_feasibility.py")
        a,b,w = (solver.vector(data,key,data["K"]) for key in ("a_0","b_0","w_0"))
        alpha,r = solver.number(data["alpha"]),solver.number(data["F"]["r"])
        first = next(i for i in range(data["K"]) if w[i] > 0)
        if data["F"]["family"] != "exponential" or any(w[i] and (a[i],b[i]) != (a[first],b[first]) for i in range(data["K"])):
            raise ValueError("Expected the published common Gamma prior")
        solver.check_derived(data,a,b,w,r)
        return SimpleNamespace(solver=solver,public=public,check=original,shape=a[first],rate=b[first],alpha=alpha,r=r)
    finally:
        sys.path.remove(root)


def _price_check(archive, data, proposal):
    rows, limits = [], []
    archive.check.check_stock(proposal, data["x_0"], archive.alpha, archive.r, archive.shape, archive.rate, rows, limits)
    return dict(passed=True, original_check=rows, scope=limits,
                objective_recomputed=float(archive.check.bound(proposal["certificates"]["objective_lower_bound"])),
                objective_semantics="certified Bayesian policy revenue lower bound")


def _price_prefix(prices, normalized):
    import numpy as np

    logs = -np.log1p(np.exp(prices)/normalized)
    cumulative = np.empty(len(prices)+1)
    cumulative[0] = 0
    np.cumsum(logs, out=cumulative[1:])
    value = np.empty(len(prices)+1)
    values = np.exp(cumulative)
    value[0] = 0
    np.cumsum(prices/values[:-1], out=value[1:])
    value *= values
    return value, logs, cumulative


def _price_block_proposal(window, start_value, normalized, scale, deadline):
    import math
    import numpy as np

    answer = np.empty(len(window), dtype=np.int64)
    log_rate = math.log(normalized)-1
    value = float(start_value)
    for j, current in enumerate(window):
        if (j & 1023) == 0 and _budget_clock()>=deadline:
            raise TimeoutError
        x = max(1.e-10, current/scale-1)
        for _ in range(7):
            correction=(x+math.log(value+x)-log_rate)/(1+1/(value+x))
            x=max(1.e-10,x-correction)
            if abs(correction)<1.e-13:
                break
        quote = min(64*scale,max(scale,round(scale*(1+x))))
        answer[j] = quote
        p = quote/scale
        value=(p+value)/(1+math.exp(p)/normalized)
    return answer


def _price_difference(prices, delta, state, start, stop, normalized):
    import numpy as np

    value, logs, cumulative = state
    p=prices[start:stop]
    # Conditional first-sale difference, expanded so the common large
    # revenue and almost-cancelling first-order term need no subtraction.
    hazard=np.exp(p)/normalized
    fail=hazard/(1+hazard)
    newlogs=-np.log1p(hazard*np.exp(delta))
    prefix=np.empty(len(newlogs)+1);prefix[0]=0
    np.cumsum(newlogs,out=prefix[1:])
    marginal=(p+value[start:stop])*fail
    advantage=(1-marginal)*delta-marginal*(np.expm1(delta)-delta)
    weight=np.exp(prefix[-1]-prefix[:-1]+cumulative[-1]-cumulative[stop])
    return float(np.dot(weight,advantage))


def _price_repeat(table, prices, start, stop):
    import hashlib

    h = hashlib.blake2b(digest_size=16)
    h.update(start.to_bytes(8,"little"))
    h.update(stop.to_bytes(8,"little"))
    h.update(memoryview(prices).cast("B"))
    bits = int.from_bytes(h.digest(),"little")
    indices = [(bits>>shift) & ((len(table)<<3)-1) for shift in (0,32,64,96)]
    repeated = all(table[j>>3] & (1<<(j&7)) for j in indices)
    for j in indices:
        table[j>>3] |= 1<<(j&7)
    return repeated


def search_prices(data, incumbent, budget, archive):
    import math
    import numpy as np

    scale = archive.public.PRICE_SCALE
    n=data["x_0"]
    ticks=archive.public.decode_stock(incumbent["actions"],n)
    prices=ticks.astype(float)/scale
    normalized=float(archive.shape/(archive.rate*archive.alpha))
    spread=1/math.sqrt(float(archive.shape))
    rate_nodes=(normalized*(1-spread),normalized*(1+spread))
    # A two-node matching-mean-and-variance integration guides proposal
    # ranking. The reported bounds always use the rigorous full Gamma law.
    profiles=[_price_prefix(prices,r) for r in rate_nodes]
    nominal=_price_prefix(prices,normalized)[0]
    rng=np.random.default_rng(budget.seed)
    # Four hashed coordinates prevent revisits using bounded memory.
    seen=bytearray(1<<22)
    attempt=0
    selected_since_save=True
    pending=None
    recache_seconds=.5

    def verify_and_save():
        nonlocal selected_since_save
        lower,upper=archive.public.stock_bounds(ticks,archive.alpha,archive.r,archive.shape,archive.rate,
                                                profile=archive.public.TIGHT_GAMMA_PROFILE)
        bounds=_price_enclosure(archive,lower,upper)
        if archive.check.bound(bounds["objective_lower_bound"]) < archive.check.bound(
            budget.incumbent["certificates"]["objective_lower_bound"]):
            return
        result=dict(incumbent,actions=_price_array(archive,incumbent["actions"],ticks),
                    certificates=bounds,best_bound=float(archive.check.bound(bounds["objective_upper_bound"])),
                    objective_value=float(archive.check.bound(bounds["objective_lower_bound"])),
                    algorithm="Deadline-limited all-stock price refinement using the source first-sale recursion "
                              "and independently enclosed full-prior Bayesian values.")
        result["validation"]=_price_check(archive,data,result)
        budget.accept(result,force=True)
        selected_since_save=False

    # The finer full-prior enclosure is exported after the search cutoff or
    # at intermediate checkpoints, after the checked legacy policy is saved.
    while budget.active(.003):
        if selected_since_save and budget.clock()-budget.last_checkpoint>=30 and budget.admit(4*budget.finalization_seconds):
            verify_and_save()
        attempt+=1;began=budget.clock()
        if attempt == 1 and budget.remaining()>2:
            start,stop=0,n
            family="whole_inventory_bellman_proposal"
        elif attempt%3==0 and budget.remaining()>.05:
            width=min(n,int(rng.choice((64,256,1024,4096,16384,65536))))
            start=int(rng.integers(n-width+1));stop=start+width
            family="contiguous_inventory_bellman_refinement"
        else:
            width=min(n,int(rng.choice((1,3,7,19,31,129,257,1025))))
            start=int(rng.integers(n-width+1));stop=start+width
            family="local_integer_price_perturbation"
        original=ticks[start:stop]
        try:
            if family == "local_integer_price_perturbation":
                amount=int(rng.choice((1,1,2,3,5,13,29,59,127,257)))
                direction=int(rng.choice((-1,1)))
                proposed=np.clip(original+amount*direction,scale,64*scale)
            else:
                factor=1 if attempt==1 else math.exp(float(rng.normal())*rng.choice((1.e-9,1.e-8,2.e-7)))
                proposed=_price_block_proposal(original,nominal[start],normalized*factor,scale,budget.deadline)
        except TimeoutError:
            budget.cutoff(began,family)
            break
        if np.array_equal(proposed,original):
            continue
        if _price_repeat(seen,proposed,start,stop):
            continue
        delta=(proposed-original)/scale
        difference=math.fsum(_price_difference(prices,delta,state,start,stop,rr)
                             for state,rr in zip(profiles,rate_nodes))/2
        if budget.clock()>=budget.deadline:
            budget.cutoff(began,family)
            break
        budget.evaluated(began,family)
        if difference>1.e-12:
            if budget.remaining()<2*recache_seconds:
                if pending is None or difference>pending[0]:
                    pending=(difference,start,stop,proposed.copy())
                continue
            rebuild=budget.clock()
            ticks[start:stop]=proposed
            prices[start:stop]=proposed/scale
            profiles=[_price_prefix(prices,r) for r in rate_nodes]
            nominal=_price_prefix(prices,normalized)[0]
            recache_seconds=max(recache_seconds,budget.clock()-rebuild)
            selected_since_save=True
    budget.finish_search()
    if pending is not None:
        _,start,stop,proposed=pending
        ticks[start:stop]=proposed
        selected_since_save=True
    if selected_since_save:
        verify_and_save()

from fractions import Fraction as _StockFraction


def _price_run(instance, output, limit, started, warm, root, raw=None, data=None):
    raw = raw if raw is not None else instance.read_bytes()
    data = data if data is not None else json.loads(raw, parse_float=_StockFraction)
    if data.get("metadata", {}).get("policy_coordinates") != "independent quote for each remaining physical stock":
        raise ValueError("Expected a published stock-indexed large instance")
    input_sha = _budget_hashlib.sha256(raw).hexdigest()
    budget = _ConstructiveBudget(limit, input_sha, output, started)
    archive = _price_bundle(root,data)
    if warm is not None and warm.is_file():
        incumbent = _budget_json.loads(warm.read_bytes())
        if incumbent.get("input_sha256",input_sha)!=input_sha:
            raise ValueError("Starting quote table does not match the frozen input")
        if incumbent["instance_id"] != data["instance_id"]:
            raise ValueError("Starting quote table has a different instance identity")
    else:
        incumbent = archive.solver.stock_solution(data["instance_id"],data["x_0"],archive.alpha,
                                                  archive.shape,archive.rate,archive.r,occupancy=False,
                                                  limit=budget.remaining())
    began = budget.clock()
    incumbent["validation"] = _price_check(archive,data,incumbent)
    incumbent["objective_value"] = incumbent["validation"]["objective_recomputed"]
    incumbent["best_bound"] = float(archive.check.bound(incumbent["certificates"]["objective_upper_bound"]))
    budget.incumbent = incumbent
    budget.save("search_in_progress")
    budget.finalization_seconds = budget.clock()-began
    search_prices(data,incumbent,budget,archive)
    budget.save("time_limit")
    return 0


def _price_published(argv):
    started = _budget_clock()
    parser = argparse.ArgumentParser()
    parser.add_argument("--published-instance", required=True,type=Path)
    parser.add_argument("--output",required=True,type=Path)
    parser.add_argument("--incumbent",type=Path)
    parser.add_argument("--time-limit",type=float,default=3600.)
    args = parser.parse_args(argv)
    warm = args.incumbent or args.published_instance.with_name("solution.json")
    if args.output.resolve() in (args.published_instance.resolve(),warm.resolve()):
        parser.error("Output must be separate from the frozen input and initial policy")
    with tempfile.TemporaryDirectory(prefix="benchmark-") as temporary:
        root = Path(temporary).resolve()
        runtime(root)
        return _price_run(args.published_instance,args.output,args.time_limit,started,warm,root)


if __name__=="__main__" and "--published-instance" in sys.argv:
    raise SystemExit(_price_published(sys.argv[1:]))

if __name__=="__main__":
    main()
