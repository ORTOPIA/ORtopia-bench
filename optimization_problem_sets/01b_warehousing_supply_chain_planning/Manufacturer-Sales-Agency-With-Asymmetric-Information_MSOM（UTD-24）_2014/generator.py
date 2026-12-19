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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}', '--time-limit', '{time_limit}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '{seed}'], 'seed': 20261119, 'remove': ['metadata.witness']}
ARCHIVE = (
    'P)h>@6aWAK2mk;8AzXCijov5?006@z000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*z0TH9{hND_V5SM<|Zib=zEW`Wrl3gDe=kO0{kV'
    '<vB5?4ih(*lUtav744Pg8qF^^@VIonoF_)g4iVcQeAcG)TN!|GV3Z{>#R(b+NG@)S;_a4q*J^}v&VGBcWI@nR2LC`s%^Cxef(6V?Ml@1D^'
    'Y*mt+=eXZnqebmZjX}LN#T&U9>!XRFh=EF>>cO+)pNn;+Yn*ezAKio_QW`3R!ZMmOO4+k#UyETDNJY8OC?7m@YVLuqS(Y$$0(5OWAO?lx@'
    '|ODJ?@Q+CBKXGjCq({hPEDtD5I{uF~g+9pr0@^dV`KNLGB!E~6y+uum{8pL`d8IG-l+iMOSwIorh9Y`T89JWsH{PG?Cn`OXYHPeiRBb}@b'
    '|^>%;1bH612606mxNmBBqo<1I|6l@$POB`<ZxZhpxgV*=hNh?-`o<Tk9R`2YnBH4(XYf<K$75iOrK6>6K(IjaKVfVB%>=s7m{mw0=#Hvc~'
    'uY<|{6_&8On&TA;=H<KZf2gXx6Z22^cZa=-le=#tg!?gQWn#4YIf-&(vt*KJ{;YTELSJ~ZC5?Dc)5l;^H2Qr3A*{tKktZKXriXS;FJ=w{l'
    'VnXx*`)z21{AYBjkuU3yv_p@(Nlo3kA+YS{|KTE^*m=yD;FiNn5<b-Y?a8;lHI*|+k<%eb8Ud}Yu7Xw2d9YG&%a(=&o0<|tys=8p|HMUY0'
    'J&hnXD?I=p9p8!Sk-<ESZL2p0Tvf-Pl^`wAL8#A(`Enckr#W72Gb^@{FL#X?QEURbhtoj@5GORcwLh%>{$PSnr_BI%pE28+$_oOY-E1)l#'
    '#xKLKWMv81ST%u+PXSOou_VOE>g&<8DKBmi5K@l#rMkPN`6p)`6WemCN%8%*EYz0w*>YQAc%piekk3WZx)mF!xGD5^#(>{-jY<|_<*3e~8'
    'Lx^ig-Xg3&w8%1r+_Sjr$oR+q@2s!J0-E>+-5P>+zh!C0OuzbU7<vHnBJ3+CRar`}-9w9-of5h<*Go~77Yq_P}MZF>t<gJj<rGIQ?-hm7i'
    'p=HamA{Dhgs?j;*AbFf=bt=l<NKG<}SXT?p+!~~<Oe(@gM&JIzt`P&vKXT$>s2m@SL(_Y*m-|L1cjhvNs9|ZV51bJ&<jbYV1h2C#R(MQ+a'
    'i<vel6A_Uf*?e0r;nj_(~th%92ee(E%l+KRv(xFSU8P@_UoO)Xv{?!qxT+Pq`yh>Y0|vjyv|-DE*MH+n|ZJg*x>WTZe&eTq>BB{TS>TiBI'
    'h>nbvVQsl-0qRB4K#@WOr)Ptz0e%$Ta~75|A%Sv(iN$%YfN}x8RsJb4yz1+zB<Y&tT7r{p5@ic`luK$%_O$C7vuFU+sJT-ABZtca{#PcB#'
    '4H<RaBR*14reZ=+-4o_XqIVOTia_?YiWgdeATHtz>rKkoVcwU_<z^`&FpUJLKQSg`sV%K$`j$R=7aO$FOVga@mXnWtk1PmIjP;G@Zu4@1T'
    '#vP+S>RZ_$C2)VM=)|%F{u%Sni1-D#~S-D%SG7yB7x%UW&MVfXrjP<)E@|v#2LRnf9^~ePl2A^S{TST2EZLy5zt?G9Qc!mMdotbako%jqd'
    'A8WZOdA{ONKPMng$GXF*Wepbbat4drgIY+&2xf4eMQ3+43<dHsPgn+0Lh_|Ol+1Yv*nad%Ia4DhgkJG`t|%JnK$93I+Z>93#cM6})&>t*J'
    'K=eLXysSrpLf$WU}GX5Tc4ZY?m;+7c6TNk4nxeNA7>t3B`m>_5#fzi_Qt0jxYmP`{zOV2c!$A3ct%L#9%*LNaFh$oHpp0YTNqX87CZhIOl'
    'MV!wAZEr7J{^bMH+=Uw%CqDWU!JY6WwRdA{ZB<&e=(eiU2N@O|EmffoM>BWh_gH!U)&~%O@ZV79*f~k#7RWP`t!x0OBE;2f^DjTKpg=GzK'
    '8yv?_fx6z@-dGd`)4indI(R}LxL*hrla5nQW+^-a|0C6WOrx0!fzh%{2CM<G=9)`;#v=|&{eXCDY%#sT73A~@xIDQcm8{&qy?+xv4zkf=z'
    'K-8Q;R93_i~U*-*1xlVS^(K^}3oArF!#GBbVZl>$_d3Jy92mWV1rK(~b_kcg-OA~@j#t@r~!HegqudAE`Bk$20={~Dbrt=F|4UWN$+FaBM'
    'kB9J`dzAJ0qf37G7HP<<G^H~wrIUg$%~FAL_4Ev~<j>$4ZS!Xm^<?_|gAde>?@bT`$GU_bfot+pScw!ic#Y~78hTXAM13qe_~43?h=_vrr'
    'J8uLVE_JPEC$too{*V>Jb?^$SR}4dJoH7<#O}3?dHjV^?kBq-qElUUH~{;&Dk{pihTSL#6+r+X7Ru8$cU;eYeDk)ati}%{AB56<^b3Gs7{'
    'j1|VkCI61TC8UEunguN)c<J_5BN*@FUPuA<fUf)FeHz_nM;(P958w*(DSsYwUN;zR%p8ulAWg;%S{xAk>BNd4EoQkd678585^5CU-TaEiX'
    '-F*@JN6f=@5;m!I6X0&L)l57H!@MyD%0kL%I><VO;I-GS-KZRDuap2#_?urb)OGoHs>>B?4TK2GK{2bs-Xb={|X+|bT^RCN1qYx~W#PQL8'
    'a=iz$BWC0o7`Q*NGHFLTU26-l~w%w5EyCTljxm(9X{h3|qScWYm3`XsqaUT=}Y>p8E#Y|15V@w$hM!GE*rOX~Z^Nsd*3Wh4duK0J?N>HF-'
    'ICd4C;Ir$0vMFl+D_6oSB{k5<vwZEJcDj&6mA<+e?bpf;s;$<rK1D^+088_pQ#09YeWr$RfUw7NyM_tMF~w~r8%hXly6D1PT5nzA_}Z20Q'
    'E)IYh~~<$;b5@W?swDtIkPVJ-Xt`&m0g{1rh_is7dCSSmy5q{;@PP0bwzzI>IqH$M(=BCdt7#r(aHOM(vW9Hqpb7nsI5fqe0y>1&~FW^9-'
    'E=&&zeg6x~mqZmD6`^gf+`y_w%dHV;XSZS%rKXyLb&9KAP$7>6C%~Z<`!x+=hcbYcWY5LZ0s{L8U|wVFnkV*7Z0ki%rX~RLwqE09-hk|Bd'
    'sF>DGeg`Uo_C5VF3iLpqs%IR86>9k#^jNN$g<OGK==FOS3x!!o56rX}=&(g;^R*s3Wjqym$iC~8a}OS$HYP2Fwh$7ZLaV#DMqoWcUr+lHg'
    'cs@(uYf;JkZva!Mm52hnW#p-JCv~Qyx0{G<#-Y_J3t5_~t?$6WHa0EtQC={igX;)0IW&~f!rqJ@thrhnlK_SsKd=H3w$Wy*BUQf<XUuC%L'
    'C8)Z;A&frTrhAzxJ!GGB*f#g2jaLec6lOg}X*bkBJkj{&)OkT3xR4#ylXc%SryP*Jffbr!$U<rYra*C1XH+knEnH*D2j>fm?Y_hzBhf{gE'
    'c<rVLrd9q?M!A!=paKI!_Ouj2IAB<!uPaK45(w^`vBIFPUL&ktRa6v(7;TB3~h?-uV;gx%yx}DRr&U+Z;prhO&0*!P*etA;3*{pM<#lNUY'
    'pWT$4xcD=iU(8o)P70z2Y}`fiSnBTY_9xeUqQs2))?{HO_6H%~USNra7ZCx_*bH185_h`G=XyP$?P2gsE4VippPdSX09aI=K4rP;)muDDj'
    '8PitK|)OQ;2rW+Sw{d7(lh4qHfI?;(@y(?2E4F1(kyEtQPOa<HLIuZAvU-*ZW()6+~pv$$JG2;nMw)ajKPu;C4A>j~-+7(UEHEt;&jby+i'
    'Y5nxej7U>|xR0ce7vVl7L-lk}oLWYV3iWD$fa9;Pw9%r>ml%}fjiMqiOe7^NL{pmy<V5ua`1?S6LtzaQOZge;|&C1SLAk{jhYc^`ikKAW`'
    '>HNN`crI{Qh?Oq2yT<aS_tjJgc#}8V=GEA*UG+V_ou*QHD|nfkI5WQ-$j`!)w5N@(T>?)8GaSR=bW{$6cOpG2T5OM@dUqsVfY9MijdYrpv'
    'ZjjKY}Zn23zf^LFJR;C5~wnLNknqGe?c7)Tv5sewFd1iT}=p}EFi{b=fc7EAP52$Z+(Z`AHj8)Z6lt{AP#Gk`xnTwYzyY#f_~zP?A!hB@!'
    'dDL%I@1R_vd{Z<8~fi?H@$K={Oe7_IuND>S@AvZDQB8DbnAmhhu_PK=-496VZVb@NW7%3om7;%Y#?@oxQlHUxx;X+s0l>6#z^jO9M{CMXR'
    'szbwXDQFvLJla!Fer{{6$dgZZ=h?QokmcnoL)Du5?1g<%!pc+y<51rYe{H+u(2jfO+PF3!%tIQVXyqcUw}b91Qw_;|gRyLvRjUE?@c8E8H'
    'b#c_fSkrj1X>CXsGH!rU)u@rKKG#?+czb_gjvX=9i*!YNl3Bq2r$8tLA_1pL~+y(Of5}D9MN|Bwm0hzePGd5kDc~-YG8rhNq_8{=(sOs-^'
    'hlIxRqGcy&stqHlxg`?8-$3+#??8M_b;IyyME?U&O9KQH000080000XT+;Q?QQidr0Iv)H02lxO05CLPX>N0LVQyn(UuR`*WpZJ3Z*nehd'
    '97DVZ{s!)zUNmE>4B0%%a)UDc9m6uz4TNRi(+qSK+w|2Vk1!sN!iH;`R^T)vTSFwMGrL)J*b&)9-R4xIX^%D28u{kLJxRRmh?i47A$C7HC'
    'Cts4CyLjYao?;f|3-SvQiD*U`PvUU}Pt4O;ksW)k9$iEgE7a>NjEyjY-bW&(A8|wTNu%My`o$`%YW(6<^QBXQ4M}*TDY$Z_}y$b9*GGg(|'
    'x?z?nk!&xz@wkZ5rfP^H!K?5u<e{lp~$k#u3Pg0*NwD%NXR0Pi)la%dTbWd+-^9eaqgGlIWe-8EoD19@=~RQz(EPaiH$ApBR8J1-OSsBN^'
    'p*u{Ra5pBL*9NueI+dN%tS-RNyg~w%HHJz}L_d1ID`D7zr^l`j6fYuka4JajOxrH)+p*78FMr&?mQvyC)Mj!c-W{*oojoc{FaJPY_&?PTn'
    'D}|MvqM4b#?m%v8OEYwodF<&&Cr5b50nNtr(Jx+phA5a_EECyj-hx1h7YbX^48nGrW>i#_R6rS(3Z)9@(NL7mQ8%82tW(o;J$Sg+xAsR5a'
    'qEn<&u_6+r`w~ij0Okxu<r%^GYe+WTZzy=F)@AqPc~k?4Gq`?ioDRCW<8??%?fsuP+vVXn-&=Lm=iQ6`T;E83N2mt(QG?ynChf~qc1x~A8'
    '7V)8rt6VqO35E$<d=#wioH&73sZ*1_OHQL*u=8?kW_;!WzquX5+&f+sGWE6fT+<y5|orQ9N`ZJ#Yj!1qM&EKRSge@YKQ&)WX}Y1l*KwdVn'
    '`OcWkZ@MGbBfyf0i0Ej|_8Kr0ZbFc{rhDxsf0ToKXtx_gqX56RqOBVmC`wISX$iIio?rrUy6^j|C@*(or_#fJpbN@M)q)6gDdM!wdrlZ~A'
    'F?Ti;D#$^8Pb0?aH+vgrQs4axrr&#>!Qp|$-%*-M?a|kxR=>09GuUJ-|&^Dkz3k#6}?Elqr^&w5uPa|z<waEiJCV%>ymkN~e3;EJCq|yLn'
    '%n)*WKUjmj3#5D&r7Uhe!<VvkJ%#xpec*gY@m|dDP~!1|vnIb=CO6kCWofd)TXM}-Y=zfLc8S+3c75-q0g0fHpzse>QWlg@VwqeA)svN#U'
    '%TH2m6&>{ss^HCm=IPWj6)2fRfhwMMJ@6;21mdL>XP+c_R;7tJHcS-m^zP@J6lEFVQ)rvZ$r9|C&7{RPsCjuD0qo6->`IfB<*Y9M0S3~<_'
    '_24uh=!aIYHn4h#Q=^VjqvhcBf(pwNIt<;uz59D8bUl=^pJTVny9Df05a8^-A4nWbe(x_?XQ+P^iOJNEMB_6Mep)-N_fd!K5qu)xGH`z7>'
    '5U%94w5J)-k@H&`sZc_}qzt`%~33Sb%@2dS~BUAw=l=ZbmMz<I*Z4KXzK&;++AY;siet~gZ_1^?Y+63lWmo3syjjo?Wd%ex0}k)aaWF~R&'
    ')PA+6uOH<!@DBo6x!ofOQgLY0uPX6w|fcJMN40w-6l}2JPoW^(Q(H6;yTz$?1&gc9lJK>&yiNsY&%Qd(&4qsz`8+wl?fbf)&C|xdBDI@7}'
    'b?I+c*O%`0;W~})0`mOo{zq1$4OBRm2^J-xIvfVbM|>{2PM1iW7AcBM144dBj>YkXQvrAwN%ZwNj$rE7{9_jU9v!wgu&QeE8=YM)(@z)a^'
    '3yCDy}LQ&LyKJ=xdUKQ4sCCIS{bs^pmAUE&?ocXM1xDxpI7r0Lt5>2TnQCE#2550MdJk99A`)r|BqYcPqfS*m!C*ZB5H76;@Mz?jt@B?pL'
    '23a@c0WPiqKGr%{9r*FW*SsjFLDF^ac)cH}S#tMt6g6w&QAEc#lqH-mCBfOeOJT>*W>|eevqA$OJAT#|DW@JU!l1r;vCs?5Io_Y;7ABHHe'
    'b0pDo~r9EZ<tQghLq*0KK|!E52zQxSby)0hZDs;o+OT4Hmdetd@ZIPPQ%oaZ^^+))kZ?(pd-=j<O)O9KQH000080000XT&vFRVcH4+0OlD'
    '001N;C05COQb8l>RWpXZXd6gO4ZreEaJzv4?K1i}9`O=-ij8g^3WIBr$ota{{U0@NU1TE1vH<GAOlpUw&zwbFDb+eN$)<9y3hdlQy{p!`L'
    'w~s8<L~)i!xhOf2l@^6~;)?7ABYMY4#kM?pJtygoDcH-Ecw$<}G9(9~cSMP;RI;hbwOW(1DFB|bobWQuW!)%V$FE+!y4WaL04BZ5#hQqsl'
    '1h`0@M-}WPelQT9N<^`df{G~+Ez@}ynWxX8qu_`|EXo!J_GOEqTGNqnsgY}Az>-}OZDT$#m5iVH*f!$ES47;-;lLz%FKTZRu=?5Vna%)$z'
    'v>Px)G(&+z(cYiJF6eAaB97NZ%?YmGAu_OS`3))(Z@lHLH2Dm`^5_lvz_;H>xCGy<8r+qQD;Ca^<by!S^3yv+4&EJQ}ob@g|oNznfA#G@N'
    'dV>d6m+&>(C-UQ<=iAT+BTLiZM@T;%@?pEC!oa+dPiTUjB#8Ex%Zj=FNffMWexD_98(G!t81YhSTLx5Zg2u6Jzt!;c0O@A#wJ8C+bXIjd`'
    'OBTJ3$Wvzg?C`H{;>eoEqgc;K;%s9)?OP#IogTT05PuhnLT!m?P2+bz&Wk9hHO9{rbOZUkw%7eIX%e#PVq#`8|CGow=3%wNn4m+9in&q5U'
    ';Mg2i3?BF{n7Zeh?wJy-G>}?sOHi93FkHX)g1e3*=U{$ybs((F$l)qA-|5xdeDB@2!Q!4Rvsd%h6aU5XhC3&GSAqy4BfwrEwAgc!$%2W}d'
    '7>j}MD!pUx!RlPr4>8M&BnX?OEM=Qw%t%lg@#Wv1Mq4M)S1fYVEt@!^}=RcUyU5=ocYgX4UP#R%0Woks1&#t;80@SAd^UIz%y|?2V?8A<P'
    'fEo=CMxv{nThKi0cOh{$<y5RwVmb2eXUUNei3U!(+5cO1(_b!<S=ZC|}|)Cjg2o0pa7I<KqwWq(?J>?S2&<f>{+Uf|x7F8+$*P`HR_px|o'
    'eP9;3OjSlGnxop|a9oNUdd_3E9lXVON4wj4r?sBHu0F?a?61kQn3GcF{!r7T722Unw@az6J7Hpxai!}Yn499W){b(3wmsUzu*XI@Ve;@t-'
    'D(}3n*$=gy3#YqZLFUrPP_mV&Y-3##M8MqEfh*8IKQi*`@$I5^DvYaj9QEgKHX=Z^zFk8kQT9<LG!Xj(qnT?$Z9_h?sEC7N|I(q_q@-#yL'
    'Py(bK|4xY~N&{7cmeDt&We{2)>41lw$hiq}OA$1X%izs?WnQfjg3DY^lI8c#>_l*Na%LxnXE0k)%vOq(Tkik#Log0EaMD~(0nKcAxlKB}M'
    'KIb0_TK^>5T_We^Bf_-buP~!H6K&L&jauX%|QZuM<DL(Z)ZEoJS=xf5xJdVF?CO8JArb?ZkdDX`YdRccBmO^1B3JofnjkC-gtlN9OhJKT~'
    'jj^lmO$RkinD=d6|V3mfvxZ7+{hBbXfcbF^Kp!O_`!E`%fW*QgDR$I5Eo5o?}2N74NO|bY>;PQ<5xN^5(!ezYYMC31pmT<kX$B5906_2`!'
    'w{LYdVd6E-s@HX+~Yov6tgAn7h9*AV74T8tA6q8dF9`$LFfO#Rv(u4HYi5Vn+d<1j$$Cf5mcVsWSWR%HY2vvp0i%uRfG3mz@!UJxptpD%L'
    'A7Bt7gmn`S-8Pz<DCQEVH%wbI#LJGExF%3b<to`|mz21#1s+>Qfn`erFo;leth}n#2>DoUhb1T`POgY0ilDMn$K)L=8Pf=l~DF*uLolaar'
    'pZ?s%#7<njHvVn=Z!yR_(6mb`p$jsAaM7kQ<6TgZbGl_!;yWyns~Ii{GH{q@JOtE|C*6jLZ@79UlMYB(McYH8_yVG#IUg?1RAX!1v`y9)$'
    'F!9QieJnB6gk4QAAa==G7273Ng(8{Y$tD4Pg+|1K*RP(bH34thN8*aHlsc1sCTp=bV75=5<<$~JBM&M@~yKidMDI2Yud1?#lXBe@nIqAi@'
    'J-?z6pUW(5D04YmDX9jwP@d18crbLOm4bg_@6hhJmd|RsW6af8?s`9g~xsW{QBma%cwop0}<Br<=CkH!-XX9K$5#F{x+weLn5WCf%XFua`'
    'AWq7v%OB5JogS0408hy&Ez9a{q=`5YM)I_*5nrya7^{|tO~?xkP7R2GG(>w)pjUhosedl&o+?=Ukkb!=CVFf8&76m5OtH!TLKG92Fquorm'
    ')Co}U_Epx~m;0q!4a5fV<C$shHw6(j00XVJ{Pm{%ubL*(k%O^NPgCnr4HptAlO=0$AI&s6e)kTrCbD9~NY|fqzXkWe$`wW>Bai89T;dt%8'
    'zbfJzQ`O(Ufv0H!k`*=yEx$K!XE5TH9ME&DJy7Sgxot2yBhY%L_bx5F?90nN&t=6EtJU`%7k&%5JsF?xq8>7y)bE0;1=N_AxcjpewZ9F3z'
    'BT0>$|}^WpB+b)l51Wkw|-$AH7dZtUk73PK6UTz^=^E3P=kyG^HyHPfa&=Uk?WvkQ%Boeu2~+XTxqcZwP+sg7dVz`um+6r-t`~XAO8L6-3'
    '|Twhd+P0{y_iy`03s6pMR$}Z~yV>-EZ&S{_3?^(-URYXliG6Z#5X}LjYm9PdODCK+GfvYGC-}-QAABcaT1128A11l8PIyx17G7Q!Ig0A1h'
    '8<W%r~zm!Z(MK*_Yh=J_z>1rr}a!luiqe-ExQX>$<$s^{On2zw!OB-Ktp&Ya+($iJT5Luzot1uV}jH2AV4nSPdVcb&6p`3nc3PtgillcPk'
    'KgXbXuIwT@5QVQFA-=_MW>IZK%4?Sx;I<Ot!cCxK=Y^&hqfPRP5ajNqp_FX9hZ*%bmlNj(~@9r+4NaPXf7e;2ln2O2{&=_#;%F6h5e``?V'
    'T^V5gaFxt^=Gr9YeMasBn>fv*u|#1Woh5o$;I-+{g9N<J*uY9rYoc#oV5==={xQgo1ETIC0VK(&oxj?wSU{4(yDR9h3n)0CSg+b0Ys>*>J'
    'NsxlKh=_YnD_f(o({b}d3me;8K}ryq(|y1I$(l$y8Y^b2rYsNP9qdA%!;@x{Z;VI3~Cj&%Qp7!I`Zzil&)EN4{Zzv$WiZP8QI&*dHi!c$9'
    'vV;HQrr9#*WrPyYwQ;Ep&iw4g!sD8^A6os3Nb8PvKxrYYu*r!NO@Jh)nLbmwI?#<h#0Ia=%L2OV{{XZGp>De>Ce*LF|T@Wf^4-=6g}p#=R'
    'G!-z9jt3qAWo1EWNid{Pa6@uX}tB%A;L97+_Kvg6L0f)#>545y6OKeqD#9I6wC#FjQ(8CRtF8(fR~Quf9m_|Ao!x%aT-EhcQ(43btA*y(3'
    '<ebl_hyCc*$$aHE5m*CB0)YtP9Zi22>lZ1?`bti@g?zIsbk}KY*fm5N~(e3b9-+9`r_-37Bn!#*l%ci?3Hyluh$)Gry-tc1PY>#2t!o#*h'
    '2%W&si()!U&#?*{#b)y&$Bs4Cl+|%CW@rkY&?II#hW`|QUoh9v=tMq+kuT?z1~L9lK}%L}-#e2#u8v+11h-y`&$~MjIB6k6Ax~tA{O7}qX'
    'Rb9jKb4q6*4tw!DW&f{dNA;&GJ{}Fyhd++@&dwYvRN4uXH8N0j^HK)casMYqfCBd&`E~^nxPWr-rz#uWjV@6X_9!9VmMO@X~=~2#eV@%O9'
    'KQH000080000XT-G{n5oZhl0IVGV02lxO0Ap`%b98cHX>N31c42I3WMOn^Z*DGdd97LNkJ~m9|DL}>m-|4;ru^D&(Rx<_a+~xJAZdfU<bZ'
    '?W2((1mto2$_@?#hKzuyc=y}X-V54fUPOXP4koab+-*RNlH$YWk|_>)&oQpl`MnQ}z#6jE$O&QeE-E&kNGsFcI<*vZO_RXge&MYSvH$`M&'
    'v$V%i}hr<Y$PAQAHj<}q>e*OAYB8$w4c_cDmVo05L=GDxVz$_J;X6`e*zOv6uZc8Q=Z{BxIA!+mayDIYLxe{4RW(0KL9NDW^F;5)H?`t8s'
    'TkL73w%+oU1OJJ{$&1P<_Djix;?BQVTJ!f(7Scr`y|83Lx^R-pu4x!4UYX$_cqD0Y<T4a_#kX7%O6sy4yxYTvWy&J1$dgtgOH;Qxm)t#gj'
    'zEQL?K=llJ#wBLP#ooY9(BkkmZE8R>?8urz#X1PX`yP#i8qi7SFSEMTnE8?p*Nk~28LoN;@UT(!-K4EgZXSWqvU<FnZr*J=dp6;-2b`Vxv'
    'FLERCSqhH=AT-VuaYQy{S8&jYcnv<muDy@wAuwUMg^HOks}9V;2-d;l)}cr83Y~!l9c+59w_HWVeB&r0?I7CtLy{cffCzh`Cm^NCapWx0A'
    '4lnC&8#MsCb1X7~9Vq%7OS%-Qqv(wtLOQd6v8Xzdwwl=Mg=3Q<rodZ5Px-3P1BE)duQ^Rqc}3CBF{ij*ss^01U5;xH1yKfM-yGbZ=E3J**'
    'Qmg`v)h+$rUxAw>PWW64ELHXwRCVDf|Cg0oNgZ(|i110|~Y6)71i;RifS`y9|9H#DJd^~tJD##}4URL&%1xG*9R5|!zGq)IJlTv`zt3^9x'
    ')vyzdz8*kZ{8YOB!{}kU@TSPXX!L?cCJ_)#ftfd5XbP1)BN)tQrD|Eg<5H_`3<Dz<UVZ&)<N@m|QJwq5AfnqNn=1I<>{`o%07vK(tK@=KQ'
    '{K-4Etbd+pbNM3kKVNO=iaDM21LO0FrH6Ag^e5uM1Hwr$jy3IFN!jDa%YtJc!Wj_O*wV<BYOt@-eV^@IC5?2o^jld*kIvv)@>B&v-yjWGV'
    'VKuCp~xEiIjKSq~4p^GWCP+OiS-}wv^*`8ofS5pO-A(a(Dj2bx+7l#DSZRWn)mAmRn{pkL=O_9$EsPD!!EMP`NuR0nyqpx~XP?+YGh_>*u'
    'PpfEmcFrZyb76v^3@>_}nXI&D(Ds+g>J9AIIYWCfIpA{UYC-C*!f;!*|IMrcd{0hXdkTCiAYPP%G^2@F($Eq231ZMIqwk(YH9svTQg|A>j'
    '&R=9~7L0;Zu$4{}?a#gvW4&iPs$OtJQ6frK<sfc87UVI|!3j)l9u$QwDc?`9hyetnasA^p@$lG7ve*E{B4|n0;KmPW&w;#jbK7aY}>FcNP'
    '?)^W$eE8+V`*&m@%|~1WspSp^1xUcHx*@gZ1yHi|T#3jjN>FH>+3j~hmuK|=qu`))PZhnN*)-bNl2#BJ7&{alnxYd^$RRK<sLlkd-RiW~4'
    'tFw17SkxO(<u_tC;Ypg^)hV37>96NGuQQ6#|tj8fdY@PlU{;<aktByYqXEa4N`OzCt8K5{+P))?2T)s4XDfSP?tk$P&5{(N)&lmvU8CnR^'
    'zdNN+dQl&RD%-=?Qi#asa!-&k=rY!jR$sPHi~aw{|XZ6w7#+*V%?kcUx5S$nt8CRLo)7M!8)L1VYdAHR)|&hRGH8=RXi{<j%)PtS3E6-kB'
    'X8?e<V(qa73>q1aY(Km}f#F`!P;1LDQpc_cfsgfvRYF04cvb9{rsO76oMS%Q}|b+J`n%nw4Vi7Zt+d*ouftH=`Ft5<oU$^yzIOGe3CJvmZ'
    'O6F^uQ<cIFueYIGn>7tJ^4uuwoGZ0WnY5<(}M3<C>0(c<`8D^a2=xhm;4XECaM5RT^tza62M7#t+-8trJZ=}8T$)j#_lFmJ?pR@yyL^C&a'
    'kdhY_(&yB3Z_BD1`E$J1osMFzqM)ywn?6{^Sq+vss)bbr;JlI1kio-9u<Ff%Yxi_X-Zv8fQ_cY1tgkex&#4B^hGA>Jq1k|c4i+;D0g><s('
    't9Xt@Py#8<wg|vWX8zSAteJCI=l9x0>sGcqE`MkEjCb9ENYA(%lU^nq221Nh&iY+(k4X~TOMA`Ldik72=_ytAGkJnZ&6fanNSJ?8+VUEBw'
    'TFJfCI?O@g4W=bnkVQy8@&E00x7~se%DE>2n4jXY!29zMAsifsc`UKO1NIaqR8^nT@(Rug?PjbA=oX92#j@F5x(jzQ}bua(?;-i!81=d-1'
    'uyy4d^<iUy|$LFJIbly)75xNs~ZgOS_H&~dM3Pv4pi9COwYF7m&tiEj%hu87|HsSQeSpERc3-smPn<3A7gi=wDmfIoIjpe6g7OCA;5Ts%N'
    'JLl2QG!Uh9LKw&yW;Fx2*cvx$7+t(|bZ3BpLkn+5pD~nV_=g<ZPFvP|w2(DoJ_x1?R1DAz^CPE=FN)4N82N|_#-Ju`fwCT0&quRRKZf6I='
    'sIGK%@orjTsJ%Uipi=>!{3X)+jugu6`emH)Y_Gorf5_hfQ(__MfZfcywY3Ji(fNWvb@>Xuf@%Orr%kPcs)agt0qgl&Tk@KFj?lVZ9=j*nM'
    'dWix?INb`2>gBTWi(o#7h^_tPaW8X=N^$YLu?TDcz$i6@?V{Ipd#=hWxBIgAbr!~0OS-mU|48gGf`C<SLHe1GK?;RtH9RU6)hOBT*13Gka'
    'LdCo_$-40LZxh{2Gw5jt}6ca4Ulp6?GCOEjexlooS9+wHFRB0(cgWF){GF00I@L0>QHT*g6%QkB(O6glhDl_j<tKgOs+Q*Ysx(k$yvd+Y;'
    'Ww!u3<*G)Ztb&L;OYi(T7|ot7^e%p{)^q(dXng|7pr)+u`#sl7$H@KWPg;9;=Nzq>_)v+078-<qX(8-`v63f~lU9yh@ShRPvD1g)@4>)Sn'
    'DbdKnFmNxtfVs}pV5cG&IT@U?<jnv3}&}<*PajAa>n}@mzg5r$WSH4{}wOy(1*#`?^?RI}w)pnIuwlOe3y{2pQubU^^MYiu_B)ZVEhK2(n'
    '{J|mmA%68EG40QQ0xd+zuSMQwKRfNTX70ht6E)W_u93BoOaUgcPxch5k8B!g`v!Z{y_`LL<<O|*3}x!%pCKK6xNC*kvht$g+G#+q+g!5l('
    'wc&P_x9yE5Yyfq>N4G}fF|ID2_VOto-a@c6u{lsnL5n)u1Z<7$3zheQ&c(yJ<wvKA?t%E-Iaeuujp(||EL~O>^;DFzDO`vr?ZnyZVw}M1H'
    'E|@o;O&jKwJp@(`_TE?&!5|TmLg%-m1+dr*((+45A5;4}cj1VjwXBZ}j(cy68yT=s)49Kz!`lyc<A|fqpk=(RM$L1^|C&2D)41-sNoqSq9'
    'Ow21FG9YAkIa7B#;(!V_Qw6ethA7c$0c%?nAv!}?d6HK!oh3b${AM92IifJg;IWQi)KgQkA@;#C0Bw0E9im+sozPqNG=Id*OsJXb$@9bD6'
    'pt#R!xf*Sfk=+UbMIQcMq!`5$`CI2<V=}(vY_oe5jD6M1O_QVwvX{b|fyMs=1BZwIVIKkDGjm~G6OifJ<6LA7&y8knvJjE`|s@B9u2(c9E'
    '7y*i{_VQ*vO~b`3G<P-{*r^ckdbDq?Gu#te59o)YPVwOexN?-8*l!d&=t}*zq(WKgqn`!{bcUeB>?gw`3ZpniG01m$N#)zyt0!~Eg}1y7z'
    '-497d{&vfm0J)ouRi0ObiEr^PFNg=%#ORn_Z!zD6me^SpJ%8|VzG((msY7FHTMz!(<+DnQ0@2Em;=bI3ShChW5YMs1`Ipm(E!j}ktbl`IN'
    'Y2o{El*?>WvNL{%xIJ&`3L2;I+4VPT&mh_q^r<5&>wP2y}b=@C4>XYhdEQWnDHj-?{2diY+6ydD@E27cc!1T27ipuk>Ji!~V}{^gUyDCfd'
    '8l>_%6lYhJ@%*Gii26+FdLSn<JUM3Q{>6joeW=jFK_G=hNv>p)LT;BSbZ^z_vb+RzOlRv_F$Z-O{B%%LlH$un(C$}{miZ$&zez0_<J5p;9'
    '^uj4DeyxinPRxM)MX$PDbSDip7pS$El@QYM|_o@M@tK=tyD#}Tg+HK-GD{bRL6Do9K3l>mJ0AzzU^57Q+VtB8>5~0>k7zP0eLyX!mggmFC'
    '_tk#@P)h>@6aWAK2mk;8AzbM($|mUq0040e000#L003}ra&%#0Y-L|#Xk}w-Ut?@(E^v9BR!fiDHW0q+SFpTDO0;THqz@S2q3v#g6iu>d('
    'q6U;f|h8Tu_P)a<p+%Y@0}qfS$=F=R0o?J&TwAe%#c$0^GX(LB1j{g+DKxg?J7sK0aBsswvtYk#IA&aKPQ18oFrl?RAYgykwi6Z=W<GEr0'
    'P~1M}%3n!dN-%SHi9;H6OO0t!{>OE!-+v7+sSVR=`C1gL^#a*Qj-&Dj7xhzkm4Yx4U=z?JZ#>zJK-R`!{hEm2yG4Mt$jIqJY<?vxvZ_JI4'
    '-Bez^d5)^eY1MAf0e#PbC<{L})E@c@L5Wc-X!R+2wa@Xi=*5_;RUl`1d_zkdAio-CBCN<zs?ydoWC;i3m1JTkA-lZ|wp@hXDNMv5{)zk7p'
    '`rW)W^W#XmMqbZkWybYYeh^DLO(s(O^WVlcl45OV_T9nqS%26qw@13+sn(6sxSvcMbWh`H5y=Ebfna>|DG~`$`j`dchqnQiUKnO3agg7dz'
    'yin1fW(!d6QX-m?G&*EFSN53;uDkkPH-VqnZeA;Em2QHcH2p{2Nu{jIN>#Y@ObH?aL4Y~;yt)5{pj^GkUqNIAhIzv2W&Xn85Z)PV>Ism8b'
    'eetGhwRr-K?#(~hJkxS3_>Y%a}O}^k{7-@`$F&=&j)gr4Rx0PXqH_q8+VU8la$gHMztu<I0uECr=wIZ%94v-AfY!mgQquGVl<mjXy*2<WL'
    'S!skzYCmEr5M81G=u>W_8t};{PKHg#n#pBH8mY&mAC%OCPm9sA9`RJ{Zi=1wc3$v5`sOfHiOoW}O{Eszn~udVnUw?#PD#NkB~o`_#9^fko'
    '~BTmYB}vb>=(fc6i-3UpPu^{veV&aJS&Vk&#wI<r3tdtfo&6j0X`*jPB%G5K$$bGK`u!l88wXgt2!CnZy=rL>Oq{W*sw|IN4Gp|dAlBF$H'
    'F7g&>{>{fwOLubxENkphH`&&qK;k4O9<b(wc{r1#Oa4EKc=34NLG+55@ScoAJaVZOh2X=A-A&iF+bVhECo>#KwsyrT~msJXiL-g{cbji65'
    '=~pbC%cfY>!mRT_Q@(i}Kco8M{^0}miJFOVpkgw_PT58nheRN62>TUBu4j9g36nNCj%?5cG-$uza~Xy<Q6-d~a{CD;Mr;i64+HFBl90!1V'
    'LgNB$lbS2(2g7<`M-Mf4&7*$qu?cohYt%Kn?^EXF8w<8fpCET9OqzsA>>gElDTeWlf>INgY@eXG_tsJiyvZ-Vtf?%Ia+pgJ8=!@z;8PPea'
    'RL|v0nsCh)h(K-ttB?VSj3BcwaH!%E!KP#(^Dz^$)SrX%vXlade=quvV6I7S5i|3k|zz67KXc8~9UbZPq7cu61>pk1M%==t8+Tm`zofMey'
    'WU3V1X&dQ1?#>dfKAi?GV*u^8y=SPB_ELqDAb><543u8^%Gcm5Ay09gUr<bBlZ8KV(W@vJuAr0Hxy4?aF{SDJIkSuHt#nvnw#o@mhR<j%1'
    '%{kD(gY2tCRo##D+DK9YB)|rcOGnpB~Jb?iR)tJ|70B{mEHeBo{4Tsm+ae$8C9mNBJch4gjfAX!tM+v(0GX4uXp1-U$3MMcTPo65T(BR<h'
    'Lmc87KL*sjjv_c40>&8S9N#mX(^+%`&&R!m_H(yWF7dCOG>!fSP)h>@6aWAK2mk;8AzVFGYNC-8003S(000yK003}xVr*$+VRUJ4ZeL?)W'
    'n*hDaCx;`ZExGglYj3|!Kg1t%9Jd**IuD`gL4wQ=Rfj<)b0JRf<REx%3@5B3YU`Y6#4G=o7p9~q-ZBCa0YCN`!G8@I}g8^rF*^J$6e|aYw'
    '5)4Qf?*wq=mDI(1JhlB1)XS%;Qxob7z(1PUNWFd=nRiTsjMx7wB0;g&g*Jy`y-u&GN$eq_XsAm1i4g3o=POcTC3zJeGq%Wt(RUsZ`bSP<<'
    '`rX1j_Ld31ENlq+YkmWx|2PE`@53mFpCz)@MUE8;BWM}KnU;O8zb*45<UwIpg${_r}^<)X;)2hVpR#RK$s`pG3PDVRHt`h4faarLILH7qf'
    't9l7-k2uxTT7^1<edg*71y$t2OT<nTyp2)y)2QOW)T;v|F5{ATJ82UrvI839B^xQ>;4dzjt7U4ch;-y}C`{4S1(4Y=#gHjka)rNrlVJ;z}'
    'z4S1hW|Z=>XEbGK&p22x+ZEegVJ2&t`7?T2qDNT5_;B^%g4<=DAGR0rz7W^>PPSH%=^|Uk>5XuA#cJ>i*1_~FSHi_wNyHmvH4v9kqNHEVj'
    '#uUchp}R*dj6zA8k^cBbiQ<m!z7EA%J7f<M$2&iP)LO>w<Z<4Jazu+_w{s0a2qKlm+pj)f2jMxvUG%SMoyG2%|gQ)S$O4O--(q&yZu^GPv'
    'TT6a6?qIknoYmThAY=Z4wvU@A*e<PU`hp0APp(glC>H9gJtw$$yMSGm?m2L}Hxd{!v;l4q~}mz--gZh|K+}?Q0bm;YOxAFOTj5s9_POyKJ'
    'X|BHqX_k*mUp)L7@uF3;xi_JM5aW^4DPyNzy6bu&8wwZK?xF3Q1<8Mw%@5bh<9@9S}^JX(-4s&de!X{d)R<s#m|BbfoO^`p%J`yP6R`9#7'
    '#a%_!R2v=w*gqf=aoeCO0b+uT+B7(?P;T)%`+!>Gf!MP7(I!*XWNJX*7+-8d1V7A%BN`cb=PSm+uXNgo%A_to&zd^$;jSDq2WWG4_YzMkb'
    'U>R$R)w?U!ps!#ANkuw`Yjujuk#G|@LU`wG1_z;u#Y-j9?J&xt^hSDVuq+<7l3Fn0$5a1#ZuS1yPY2`n2&R%}chrJoCqJIz*Yon}B%KB2-'
    '*j@?Z+^kYr1~_bv&fPII^Zxs+iI62;4k%qu7>FZy31e26)_dxqzBaSoRM*0+Tc6BS6>HXy8};V5h$Rj718r((ZGW|U;_z!pjt<emJwZgjC'
    'sQ%Td3SvXTDaQ8y?VKj3x%Y$UJMTxs-`xRtR{#oOWIZubb`gBHeq4Ld667Nsd@D-PcYH4?`u34>;M4=e}pZe3?WyZZPtnb0_q-uv|z<_$}'
    'O3;$eiqFVo#nOVeF)(~ya);cwZhcq=z=Vg!6~I{f8%qxTwypu0BFy*IYpMQhxe9IX=LX7gKFth1#UH<rH_dQ7xjzWpQ0J%~L>=3*4=<|1w'
    'S=pUSOXA^6KfZZ*2n>j(3n|KfN{BkD7C#OT_8dg@^WtHWS@D%|W7~Pi_Jf^umInv?pFU4s1Q-@rLtydhUJ!nmEAGl|307YnWMu$w@=;)w<'
    'vwJ`P1V92tJzg)s;r#mX<?!v*yQ{ZXe_r?<v$8G38-I~rvlGr<_y1Nz#ZEmFhSd8H*H>@P-%Nlf;C26qlAXMuc;UI^=*i<ds|e9@IdR-$-'
    'i}436%1h`Igams`0s<IaqiJvd3ppJ^1!oPl79>_LiJya<=|(B&|^KA#-fwD{<DM4a=$s8B!#TPiHZW?i2bI#M`WlE-@>78lXaLvp~PSA9v'
    '+>Lm~tn2qwjVbsFw;{3YAeF*5Jz?qK_J*(kx|Dw))=vN$nAxVyIYb?!+}>cLNvko$WzMkX}|3Kk8<U2O?31I8Vo)Ds+U~JO<{O`GeMo1=^'
    'n9w&&fVl_~y9)Zu&TW~G{ifLBSTb~#8sr*I_3qkjKiQ`ZF4kRetX>o8J@+kVuKPP||GY2VnLiO!HF%m?a??MAB=#1|@L333@C`bz{Xpf>D'
    'Z2hT|wxT`o<7(5PKgtV<YISsIEnr-5g#<~<!0v8XO(>j>ClM%!Slh%h5r3JOLfGGvEkTr_PN$`Zo88anB`yxcx4|N#EE^FFh27GTiT(e5P'
    'OK3h+K;GmSovlJ0g>9a&i6}uzQI1yG4z2|9-OD7~N>?9j1==dbcy;md`s(uP;&pg=asJ!Y%QqL{+lzO<hyQbR{omoQZ{EK=e-r+C{=p?l7'
    '!)4^?AfPjcg$!U{C<cSb^6oK?SWR$tSK?qoT581UxH38nf&D@*`37ckZ-884I0DEAqxrJvw*b8ACSuUfxFvoyXJ6ndyfCL#o0}g%^~(2(w'
    '9ZZC`pqt#Op1Fw!vFl57@bd3}?yOXgciwtCdC8IM)Dsi>k?LCf@-`DR^G~BV1~pDZ$o&;Cn#oa{$z*&?#*%m2&B2w?PukWn$$(aMR>Hv)e'
    '-_tA}a?OtZ<D;Is+ml3S&uW_%{nGx5`if2=fTTB`O;h`*uS9DHIbF~r4#@zo1al6>TZXElfA$c8Nlv1qk47;Tz^8QicC!xl9<^EjnE)bOS'
    '%-b%ZfJqPzfO&dOJ){-Im8dAjb3oSiNGzTX{TDEjKKlH0<%l)BkWSCtdh@^@&5j4ov#YnTbWZ+sS>VZbvMb3hfF#9lmw4K__7sC5TZuFb3'
    'v*j#d)KQWQh(U*UMe8fWKlB!inNUMo_GqxFbv+8^BsCpz^u{RU%&GzP5k-vy;--0{Y5rnFJK|Cd<<9U*dLK2y*b9wwq98g>`}1I~yD0CTG'
    '?#4d<ZuhTVj@!-xF-Wud<>~MZAt@GV_|C?w{CN}7o+D~6A&ZqnSi%G1^1MaO0$&o_Wq<p8262x6Rk6Ge<q-|41G2kJP5KULU0*uBwLvz)?'
    '(=g=Sur`2kxm@ZzL2_yIh6ANI*zAa`0S1afacJga$o0+Nae}T<?S6C4UPDH>Umj!KXf%R`uw8LY~D<H6tvE``QFf`<j^E%_50lIXGRZ3QE'
    'lBRGesw^SzHZw)p^?dCP7@M(rgIqwf{^GQi1;^pYpwk$LO)Pft!ueD;rF8Kza<sFOs!=gZ1bb_G?^EMk=p`_cm~6V|!s^64mVPtxJOn$#K'
    'Q19*}oUOYGz%S=J@<!HW|+N6qVo2_te?NAj{3)GV{JsxX!ijEFUj}e^5S7VyUovgCP?z+!WNIwiu2GA|zMd2MFh5&vkE+j(>9hPCZaBLx)'
    'ZOBF-m%8fNaUP<^I2#$I2tG=<mC0$^+C6e2PaYL+pB%VTdeY~*=!8bdl-((b07GG1RE9j_pAR43UtV2@FVEk-4qv^0|MB(JyYuS{M>stSF'
    'Utr4;tSjo6nziILn=>1Nv|>OqnSXKISL$8;2Izk?>ol(lh=nn?qjm`6UVzn7YPM)vGsYJAoBZulk9J=-hW`atN5O#^U5XA;Szb4$2$0IqZ'
    '=9iI6}}#cPoTVXnszlp(QPv*XP&2|3*a5-<`kt-|MSa;pNr8fl;{Ej5OeckN)?!O#&a@oWHst0^^^|J%nC{k60g_^4JL*pUQ5X#>0pY2^k'
    'M@hXIh3r)Lh?&^*7-bN%vh2>6%LCrs$`4rp+*{Zf{w*YVA|NrUaKrePk33mGTfB#bssvD#o9Fva8XtYec&^Z<X)Nv7GOZo&GTc=pU-gG^c'
    'Xd&WwGBn#FtM(Qckp6LzBXQ~ugk2v6UVJ0K?drB6b?(?6Czs&4F&kD@wpjYFX-dBXDMn+Lmw#Lk!iASuUHP?c|gq|rhB3RMaF@Uf}#bXVM'
    'yJjX?dnz}t<1UJW@#qW=`D`5%%{IMW2kh@rP`6Hn54DZ%dsha$uu%=PQJLd40oRDA*H8;{az-8aMkutDLT4$Cm38rVN{r~*2WU|)14q{as'
    'W@ooQ{T>$){&wcL%WGcSt(h<<v!gN<#ViF-2bCHh<TDBA6&-KP2kX9b)?gg;(iDWu^>bKc~spcv@VcH1dm@QRJ#9|G3oj<1vLyR#m8Nh43'
    '8}ln!5ukW}5o}GJ`>!n&?3EUFDRC0_hl)tA@^dx;D5Y#h|j8#@~h*2apo6LjVXBHxgJ)0uo6B%M5v~I&`_QNOqJRIWf@NVpn7(W;02qu5m'
    '#)9!`dgz&{&3rJ=MT)=u7!h5^V!oXrmCEQzr(NglK2-7H!vY^-h}KfUVtiT=Djs#0PK?o@&(EHlxAZgz-vRw-4jK*uW#i9E}SQ-3J))xz@'
    ')a<dFXt%9PjRs(NP^otW3c)!IsJvRlQ)ErbeS4>Mrj8u;46V3pD%I|;jPxJ+W2JB?nW%YE{q%#Cg#e>IWMnJ**QTlWW*(JtS!RK8D>>;MJ'
    'U|J>!q=}}w{;En4yzMAZpyh4Hfg1a?`j>d?Rci*-H@=<umK-;cQb7k05Zlp!R~V>KyD~v@UW`g-*fIIVsCA=zphxerw9Hq_`+N&+5a|k$Y'
    '%)Np(&N!jlx)|LF!k?fKswd$VB&<>^oLyW)^fM>+7^9zN*!Q<m$D}6Ln<e*Bhh1qn;25{?d*z71*upnZ!|asBc?vC(4bZ^Y<CfU61UEW@R'
    'QyYKJV5tb#!r|POda($3_=!`?Rw@&!`iX#TvL-uv_$|kKd$0y+*-!R$i6yMVTMyR9EyCDmQ|L=b)O;9x7S8UC-lHg6VWH9*$<S&WX^GEla'
    '&7;ry2~?Q7WuBTVEwgz@Q9j^<Ui+0t!C%?K$)qio{T>4LM5vxFOamZxqgdzH-yeQa8$=G-(IWRY;jP$epYud@!a6Qm2xvNo-#@qbt`9Ma8'
    '|APIwVPB`7>UiU)!=AuH>;u@yum%}W^s+Z}@?;cY2h`#k^)1K7}h-R0|go)5Y{Ya6}AFk#7GDh?$y!M+Tj=qE0DRGF+0~Twj7RX@4K{^oV'
    '_8#38>-?|RL7ULY(qwU>$CpOPS*WVJif?u#raFw4cQK-F3O4aJyot7=eX(F4amX-RRL=nw4@~Y>H$E}H%F%&iO?qrxLT}RHCUjGWBs+h4&'
    '0;}sa+rF2JtS3K=JeQmk>Tx<s5zOEy+HR@I{^Jwq<Ngn@8C@1d0^YvE-UsXqoDVucW~R&AYN54dy`(39a?n@Q-`#uK1IzcfZFt070X_SB)'
    'f~&);(NcA2BPkVBc^^N+!`(kveNV4HvtdcZuKpfwgvM{6Y+1GB7~Vx8IWMK<fOyo_RgRaJAcXTz33_fOEp;rl<p654O+%+~V}KhTGr&>W;'
    '?R;z^`kYI`k;Y0tEojFU?>!n92fl)g?&38S>7$nSjh^b1-&U&D=hA?=*nsi!GVw30o0p5+}6CUd={y-qpOc9~Bt&~TnSvGku$&9Z|5P5MS'
    'Wc$$<IWuAR24AFk6M9xR$KND%2bo2B|m(~*9N1g1~gF77%CLJW=)r>b~ciq(TbgeZ_CFxOiD^JE}@Lj&_QDU|uYmjTZvL{Oimz<QDB0+gy'
    '7noHDV#6rV$j~F;YXP%Nm8aFN5O`y?lDPtwsxmWeTGG_d0#g8P-dfUGoAzhol*OGs*!LA>8HMr~zUDZf!kg2ehu@m4Iw0GC%3gxO{JnqDU'
    '9&qN-A)CG2C}%jGeLBIev}SXof`$e7lIPoy4e)%&ID1^a@q!q;4Zigko^`>um`lmDTyg9L=|JUmRtESGnpg4g3*dW_#-Nh;kR{#ftFkRGF'
    '5zTqWo6U8^?gCDfgP{D=$~Kn`9K78)QrSWA65c>T~s~*&GDL{-o;D$eAm|;%>0eZnijONu4%kQqC;A(>{8J+ZX`a?)*Fwp0^#G_V4_YEhp'
    'u1y7&A(#_#*QQoUp~(bPDutXJA!y}o35N6_V^<Qg}n0p^XON`JTO2gPr_n|hh`@+Jq_9XS<#b!)3)OVtWN4FeXdf5Kv_`WDNT@W#hpagv+'
    '50`_=VSHQ5qBGUK912p*qCf09N8#?O@7I#eJ*i5zS4rSTFR2}|i*<su&JCtPwKIXpnd33CquP!BHARwWqa2sVO)&(W~)4_e<d6%Q$Pbx!P'
    'j)Om`7Sg!1e5xX0mn5v>Ln1E610p&e{8?8Vbm}E2<z;?p#(?y;%=nY~%#im-bh{vQg50iJc&2PYDpgK4kDgve*EIC^GcoepeyQzrSH0g;<'
    '2LEdUtPw~<qE~IUb|bmUVUKgWWPiU{>4)KY85q1AQyV|lWH^N%i+u&zaMTLjkUYVKN~^;2i+;JGxN(@jp=+L%7gyq4nOK$@oUY?Oe*`uKB'
    '_6MWTawb%9TA1Oud?y+HIcLGAY)vplgwG^TOI!S@Y1F@0%fmN-$+hT>)t*u<12fH0?ny8)&j4*|R`nIpv=Lg~oyCjRZBtRzf*DKwK0x>B7'
    '7W92VO;d>9$~FK9%MYbiZDrXZHIa$!V?ItT9gPl7y?VKZj>#&t#QtSfh1-x^nPweSS56@U5uGRsqCl~y|TT~(G-x>K&-SFyHzko1uNh}S2'
    '}ROamj1ET6;)xk?X=JJ3Dw&YPKo(%=<PE!eFKd!n>lw`eP$a=$A$7(##?Uq0r3e|YQ0P56uccACj#Xsmi#=g+v{MKDURRq=-7XzTw0+@#d'
    '1|4+nB4u0CvRB@$oTm@9@A<?p73+7xltzB^#>j)dhkz5xRt~rwup{C+Y{V~`8(QYy<(5$5C0)Pk+_Lm?QIdcT7B@4^|E%S^VvV%TIF~rRd'
    '2XoDnta(qDT=xESM*<Hv08)b8|Ov&|3@?u#8Ro0vsh>3EzphL;X(0Fr>gpm1oQHONe|eX=uc3;09IGhtG63E>q(6l*vO{HMgscNXy;b*9)'
    'wxkxK~;MtL<gl^)F)hDMcIVcS;^D9Ue?9*Qu(urT=`io`dAxm@pJa=VGFxR!3LpkJjrtNwKDPk>Xt9@6l>nTt_JBs+jUQ*W~PfbQJB%#$!'
    'jIhc^nUhove1=>GsvO9KQH000080000XTqiajYA^r*05bpp01yBG0CHt<b!l>CZDnqBb1rmvbStPV$;i*sP0Pv5E3vgT(6iJt;N{9K$W1K'
    'Cu(dVRGX`;slQRn{K|Dh<J!4)j08mQ-0u%rg000080000XTy*4(-Y5+K0K+5z02u%P00000000000Du7i0000mGGA?BbZBL5VRUI@VQgP*'
    'Z)9a`E_7vhP)h*<6aW+e000O8001Fe()H0%-UR>vuM7YH7ytkO0000000000fB|0(001yFUukZ0bYX5|WnX7yZe?;|bZ>GlaCuNm0Rj{N6'
    'aWAK2mk;8AzZ7@?qS*r008D0000aC0000000000004jia}xjnFg0IuZ)|pDaxQRrP)h*<6aW+e000O8001Fe);ewxXAA%UtQ`OV7ytkO00'
    '00000000fB|<N003ieZgX^UVQFr3Uv^<^X=Gt^X>V>WaCuNm0Rj{N6aWAK2mk;8AzbM($|mUq0040e000#L0000000000004ji6e|D#aBp'
    '&SVPb4$Ut?%xV{2byY-uiVc~DCM0u%rg000080000XTs>84qLCB;0A4x(02BZK00000000000Du87FaQ8>bz*F3V_|e@Z*E^>Xk}w-E^v8'
    'JO928D02BZK00;m803lo_HXdp)0000p0000G00000000000001h0rNxv0CHt<b!l>CZDnqBb1rmvbWlqL1^@s600#gE0MG#d08vE%0000'
)
DIGEST = 'bb3fad4453746592f49da44a830aca59a6ff514481d748edc41d9b36091ebf1f'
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
    import time
    started=time.monotonic()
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
            submitted=json.loads(args.solution.read_bytes())
            if isinstance(submitted,dict) and submitted.get("schema_version")=="benchmark.template.v1":
                submitted=submitted.get("decisions")
            proof=submitted.get("optimality_certificate") if isinstance(submitted,dict) else None
            if isinstance(proof,dict) and proof.get("benchmark_objective")=="minimize_maximum_absolute_commission_implementation_error":
                if (proof!=_menu_exact_certificate(args.instance.read_bytes(),submitted)
                        or submitted.get("solved_status")!="optimal"
                        or submitted.get("objective_value")!=proof["objective_lower_bound"]
                        or submitted.get("best_bound")!=proof["objective_lower_bound"]
                        or submitted.get("objective_value_exact")!=proof["objective_lower_bound_exact"]):
                    raise ValueError("Fixed-band optimum certificate does not match the exact lower-bound derivation")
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
            if "report_tariff_bands" in json.loads(args.instance.read_bytes()):
                _menu_certify(root,args.instance,target,target,started,args.time_limit)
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

def _menu_exact_certificate(raw, candidate):
    from fractions import Fraction

    data = json.loads(raw, parse_float=Fraction)
    n = data["report_tariff_bands"]
    margin = Fraction(data["wholesale_price"]) - Fraction(data["c"])
    k = Fraction(data["k"])
    market_variance = Fraction(data["market_variance"])
    noise_variance = Fraction(data["signal_noise_variance"])
    if type(n) is not int or n < 1 or min(margin, k, market_variance, noise_variance) <= 0:
        raise ValueError("Invalid fixed-band reference inputs")
    digest = hashlib.sha256(raw).hexdigest()
    continuum = candidate["continuous_certificate"]
    if candidate["input_sha256"] != digest or continuum["input_sha256"] != digest:
        raise ValueError("Certificate belongs to different instance bytes")
    if candidate["instance_id"] != data["metadata"]["instance_id"] or candidate["instance_id"] != continuum["instance_id"]:
        raise ValueError("Certificate belongs to a different instance identifier")
    posted = candidate["actions"]
    if (posted["bands"] != n or posted["inactive_commission"] != 0 or posted["rent_constant"] != 0
            or posted["type_coordinate"] != "positive_part_raw_marginal_commission_over_margin"
            or posted["rent_rule"] != "integral_of_posted_commission"
            or posted["salary_rule"] != "source_envelope"):
        raise ValueError("Expected the published band assignment and wage envelope")
    den = posted["denominator"]
    if type(den) is not int or den <= 0:
        raise ValueError("Expected an exact positive quote scale")
    if posted["format"] == "affine_scaled_numerators":
        first, step = posted["first"], posted["step"]
        if type(first) is not int or type(step) is not int or 2*n*first != den or (n>1 and n*step != den):
            raise ValueError("Menu does not attain the worst-case error lower bound")
    elif posted["format"] == "scaled_numerators":
        values = posted["values"]
        if len(values)!=n or any(type(v) is not int or 2*n*v!=(2*i+1)*den for i,v in enumerate(values)):
            raise ValueError("Menu does not attain the worst-case error lower bound")
    else:
        raise ValueError("Unknown fixed-band action encoding")
    width = margin/n
    error = width/2
    loss = k*error*error/2
    if Fraction(candidate["global_regret_bound"]) != loss:
        raise ValueError("Separate continuum profit regret bound is inconsistent")
    return {
        "scope": "full_model", "benchmark_objective": "minimize_maximum_absolute_commission_implementation_error",
        "objective_lower_bound": float(error), "objective_lower_bound_exact": str(error),
        "objective_at_returned_menu_exact": str(error), "terminal_bound_equality_proven": True,
        "commission_margin_exact": str(margin), "fixed_report_bands": n, "fixed_band_width_exact": str(width),
        "partition_coordinate": "positive_part_raw_marginal_commission_over_margin",
        "breakpoints_are_input_defined": True, "normalized_lp_max_error_exact": "1/2",
        "posterior_signal_slope_exact": str(market_variance/(market_variance+noise_variance)),
        "continuum_profit_regret_bound_exact": str(loss),
        "continuum_profit_regret_is_separate_from_finite_minimax_objective": True,
        "method": "The continuous positive marginal rate spans the open wholesale margin interval. "
                  "In each fixed band its endpoint limits differ by the band width, so any constant quote "
                  "has supremum error at least half the width. The checked midpoint menu attains this "
                  "bound in every band. Its monotone rates and common integral rent implement truthful "
                  "reporting and participation for every real type, with the exact source salary envelope.",
    }


def _menu_certify(root, instance, candidate_path, output, started, limit):
    import time

    raw = instance.read_bytes()
    candidate = json.loads(candidate_path.read_bytes())
    proof = _menu_exact_certificate(raw, candidate)
    absolute = float(os.environ.get("BENCHMARK_INSTANCE_DEADLINE_MONOTONIC", "inf"))
    deadline = min(absolute, started+limit)
    if deadline <= time.monotonic():
        raise TimeoutError("No time remains for the original all-type menu verification")
    report_path = root/"strict_menu_check.json"
    checked_process(root, "portable_check_cli.py",
                    ["--instance-file",instance.resolve(),"--solution",candidate_path.resolve(),"--output",report_path],
                    timeout=deadline-time.monotonic())
    report = json.loads(report_path.read_bytes())
    if (not report.get("passed") or report.get("finite_menu_bands") != proof["fixed_report_bands"]
            or report.get("all_rates_checked") is not True or not report.get("all_20_input_fields_checked")):
        raise ValueError("Original independent continuum and menu checker did not complete")
    elapsed = time.monotonic()-started
    value = proof["objective_lower_bound"]
    candidate.update(solved_status="optimal", scope="full_model", objective_value=value, best_bound=value,
                     objective_value_exact=proof["objective_lower_bound_exact"], mip_gap=0,
                     optimality_certificate=proof,
                     validation={**report,"objective_recomputed":value,"global_optimality_proven":True},
                     configured_time_limit_seconds=limit,elapsed_seconds_current_entry=elapsed)
    candidate["solver_metadata"] = dict(candidate.get("solver_metadata",{}),global_optimality_proven=True,
                                        proof_scope="Full fixed-band benchmark minimax commission error with all-type wage, incentive and participation constraints",
                                        exact_value_representation=proof["objective_lower_bound_exact"],
                                        search_last_stage_return_monotonic=time.monotonic())
    output = output.resolve()
    output.parent.mkdir(parents=True,exist_ok=True)
    with tempfile.NamedTemporaryFile(mode="w",encoding="utf8",dir=output.parent,delete=False) as handle:
        staged = Path(handle.name)
        json.dump(candidate,handle,separators=(",",":"),allow_nan=False)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    try:
        staged.replace(output)
    finally:
        staged.unlink(missing_ok=True)
    print(json.dumps(dict(solved_status="optimal",objective_value=value,best_bound=value,
                          objective_exact=proof["objective_lower_bound_exact"],scope="full_model",
                          continuum_profit_regret_bound=proof["continuum_profit_regret_bound_exact"],
                          elapsed_seconds=elapsed)),flush=True)


def _menu_published(argv):
    import time

    started=time.monotonic()
    parser=argparse.ArgumentParser(description="Verify the exact fixed-band benchmark optimum on a published input.")
    parser.add_argument("--published-instance",type=Path,required=True)
    parser.add_argument("--incumbent",type=Path)
    parser.add_argument("--output",type=Path,required=True)
    parser.add_argument("--time-limit",type=float,default=3600.)
    args=parser.parse_args(argv)
    incumbent=args.incumbent or args.published_instance.with_name("solution.json")
    if not 0 < args.time_limit <= 3600:
        parser.error("Time limit must be in (0, 3600]")
    if args.output.resolve() in (args.published_instance.resolve(),incumbent.resolve()):
        parser.error("Use an independent result path")
    with tempfile.TemporaryDirectory(prefix="benchmark-menu-") as directory:
        root=Path(directory).resolve()
        runtime(root)
        _menu_certify(root,args.published_instance,incumbent,args.output,started,args.time_limit)


if __name__=="__main__" and "--published-instance" in sys.argv:
    raise SystemExit(_menu_published(sys.argv[1:]))


if __name__=="__main__":
    main()
