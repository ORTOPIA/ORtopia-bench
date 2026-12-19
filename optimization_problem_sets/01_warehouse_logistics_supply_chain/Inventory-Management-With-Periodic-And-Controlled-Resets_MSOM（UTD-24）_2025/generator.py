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

CONFIG = {'solve': ['--instance', '{instance}', '--output', '{output}'], 'generate': ['--output-dir', '{output_dir}', '--seed', '{seed}'], 'seed': 20264019, 'remove': []}
ARCHIVE = (
    'P)h>@6aWAK2mk;8AzY5CXGHP{0077o000>P001yDUu|J@Xk~3-bZKK@Y+r3}WMynFbY*y*SZi+^xfT7cU%>)`E7hZcWUu4Ifj?xMF1kS48oT{a'
    'G?NI_3?;FiA;%;~j}_*>_gr#ba$@%Z1PDCjecyZTp^{9eRUwp1b8hX48z<9T)T5-bqU7l#--r`0Y{A_&!vFSItj-QU7u;;5x?f23<+KsH5Y8NN'
    'gXg*4XVR8AKdy}6k9L%-1a6*MgY~HWBAzPlq*f3sq)Of=WNo!N{i#lVm*isYJ}0&+mM3*TufLuWsn+gTCmUWA{HyX8Cao%-%Z(CQJ-SGj6|0tN'
    'Rwikt-6T24rMjdK`=y$Goh8ZWB7xoP@@bMdj)SScn5^U`AKZQ}cu5z`baa_64Ld9qGfOo}gvxr;iIJPFn}+|s#3QKRoNnrHYY^+eWBldB!JTaE'
    ';@Z0f-6wUqs4won@gN#qT!iauZCI_6jd+?z-pZRAak*A9#C5rNMc|eMyn%~*L=$qgm?5a?D^hR0l-GW7@BVACcfmV#fto$B$5(DH=5*E2RWwA?'
    '4nNkfNi0aB3KE~^QMx=q?oiKsa9_SF83)O$dQd>>N-I(-(H~A9b-|^w5zDya5#uUjx)cTl+zFP6wN#QW+IsZ&tzghxRJpG%la@Jr+H)t&%sOo_'
    'Dy%emm5YK&#eNMY*j2n>dd)rw!GvQxk0X|dqTHVTRytYmoIU7Vrbp7vepWk-jW$R27p|a>hKTK@+p-5?q|RjOJ^Z6q&geWB8T&<8;cN}h%|GPs'
    '?&@m(E}mcC+%9&Dh?U!;l_{C{_!BFk&$73(*<ukh3MLb&wB(^Eb-JZ^II?hz;Cv<y(7igcu^Lq8pY`%`90h+UbiMi)#fU_aQz^3K43g<AvyM<k'
    'Z5Ve@aX%l&BcDHfci}b<$;m?c;k_6opGVZ6y}e&xFG`;LthnWKPnr{Ih!<qc*$MSlbI|n0DETt_voL~<VRzgXloz@})=@HFT1KTsGEh-EbzD7$'
    'HW|BtkgAFm?m`F|MEp{vqPq`8mH~SmL*1Pe*?Inb^lS`oDY;t#F~gkpmyccvx<HyU+m*k()q7S{s9o?BGG%4bEw_RaPm&&h6jcJQ(FeE}tgocv'
    '=(A7&Htw@DW=50-ZAFFjA?$TiE_>(QykCr2Avhdg=at<;d*c<I&D%4jyW{hCX9a(Rw`*yT5&D>+F9&fWhRq;(q#1vxSE6mYtF)rZ^vpMzMMwk-'
    '<KS69vN2V0@^(6#P2Np?*2xMwR+vI$l6q5i6G(C*=THj!vOr4L-Yg_2JFbf-L?;#8mkyVQZUo6D$<nrtJRho{BE%Jx2Wc<yn{XUyMUK%axkY0f'
    'N+5=G`H>-a=#8}u4f>%hfpYS|K175>C^`N;7+q@XQH<S29tPO;8?spS1q@d0|CA3D;5T73^{mVVo7_$rRW>MDYhnka86Ed~doD>EGADVhsCFMk'
    'LCOh$07eJB5lUBpWTll78xO?+lqfnvM1R{y4sb&jKti06tBSI3aHtFasWK~0bBI)=!rD7RnEi`r(XN_+D#?j%)?uOeR*|ucv$!VEpkkp20KaAx'
    'psQ}C6oB5fEz-CVLTfyT&z3@_1x<-#G;JyTM~k66M9;8eOe@<3N3GU0y02%0yKRcRsAXHe3vFE*Dr7cXVw8Z%0sP{g7H4ugMDwI><EMk!y{Bj4'
    'z~kf3YT!~7ux@COf<~QMk0Kus-75G7R;x@<4{~O=+PF2U)r7E?v|&<B5P;3gnn+WRy=%Y?wxNX?yFQZFpnBN%CMsVjUZ9GB7c8c6QzYP^w*W^u'
    'SgSArY6pD<K!fTI#&_IEjs@N#3-vE)i0GQ>u7M!TDn#d@s=worrtEI{kUc37is!Du-4OUz;LCRAy<1l*Z5RcG`gAu8Fv+#rc$&$L(fhO5+jaKT'
    'bZIC>S03LS8WWR(oKq-GMI8aOt&C{L-Jf?(g_NOaw9u=9!fOC`i=~3304oU2&UYdsKZS|eU-htu+t@Jf#GO3J89(_H$pTFilnkcgtUbEAvGHS<'
    'R&=f`sv^MD4vJU8?FIHjfUr9@S<I*S<EfGqVp}5ko(tN+njk@7PLEzI?dxG>1~yxQ*_rl%rX24g>5lJV=xWMxSx9HQRb+`Zg&jdj^3Bl*{D%cn'
    'a<tVD+p`80$Tl44)Oe!B2?o#WO$)%HVx`aJ4-M2W-rR)&3bFLe2ZaJ_!OkLrh&)y><jaGk=(Ff)W<qj&!KEGY;CRTUKS}l2K@MU6QSm~iwjqef'
    'zONbp&oxgZid>_=CACP)rD^eWqFRMO-UX6)_N3}wP~lDY?0M5ZsKR>=uPXl-xITM8J$u?*F2al9hw}$Rz>=0QSY8bLL&Z=|8~F0%O&}Km2eHn0'
    'mdR!SkW|c<Fe;QQ4J4iwIunG7A8g25KUdfqu-e3L*<w!IJ^C(5<vT8Ok6f=1zd$G2r{*|ls#Hb3HwqhRLC>Ibxo_U6<EW)(4N~-40+7A(!uAb_'
    'SB%A!VvXlvWQL$f6r|0A6*(FV>iY*r1C{^JyWZP==<%I`=xC5Hif0mjF|ev*kb@rs5IHJd23K+b!9d))uw#I#m7#ZoR)}s-{Iwr^o^~%t5GFrD'
    '1UnnU@hp63_cpd6m^c_r;9l5`rHI4CgwBvf!_xBOfNyzJB3^`|z3|J(IG~w!=*n(OH9HIy(A8#pMj`sV6V0gz<;E}l>e6u8Uc_R8x=v{|wxBih'
    '9HOTvK6iu;eh$E>#S5H?(l6J?A#jCd1~n9w#}K^h=8;>@$L|R!!vJF-@c`?dqZ<+W&4@kNyT>f#z4G(iBG1(|Ye?MgTb@1n5HD_N=s(0)bIiTP'
    'QffA<t=4N`IT{=`RMrFtD8Q@SenZXQGZ2bCz6#p_PWY5VJBk{!Px4Xhr3K6SQGWcjM~18G+3e~jyx^_Qt6(VK09f6&=;!o1j1uf!h(|O~=*)Jh'
    'Mm=Jux<HYnrH5*lk()rI+Wj$;ekEbCrdusRb$t^Y8@A<!C<r?+9-fme#&iSzY_AXk_rE3n8&FFF1QY-O00;m803lrL;@K-o1pol63;+Na0000m'
    'G+$|Mb97;DV`X1wWo~71VRUbDE^v8`R!fiDHW0r1R}jd7QdX8M+xrAupg`jymm+9-a}9zKX`8iPOH%P}7yI8kLrSvzNKhRlaX9nM@Z-#os;Db%'
    '3D?`2Ya>U>kN+`M+5Kx?imDiGbXAaz=9yJhX-GS{Yz2fHvh+GNx4T?@>omT=a5NfyAfHOBl{93lzDr_vk_gE~u1Xn^jMqF<_LZoT<droM;TDjx'
    'swpA1QV^kx8^ojEK7IZC`yXG)g1n6gJk%6C&*>9c1=EP65rH>NlPL`&62R~_A~TRolbMsi|AUvzk~t06kq0THP)*@b=70hi@S*eM))@gtdgnzG'
    '5IB>;6Tn>h;9SxB<iVNTLm(3`dQ8&E(NhjoOXtX;-cKf=cGs&#9&J8z@_Ss%G)ZTdUeQB3y>)62sP>ply_<JnTgVM5_+GM%8yS?m0Fs3?YFkD`'
    'm)nRKDMk3?F!xc*xnnpYTV50#`1SfuMQsRTkj0|qn@v*cHU=$GoIdsO^_#gM%ODMVxsU}|fHqkzg9)s38BD`<KYfsDyR&W@wk<tQWDSI-BT~zf'
    '=RGW%<8Hg3yQ7z#1f`vKl3qAbrLv0W>?P`dtpkLNn1goeG-Yn&aXqj^PyyEBY*(pF2CIQ*@8Z^5I~Z^mUgN?s^$|aVXp9oTDlt$fQUvJ3@S@IT'
    '07bWz=myQgc5lcS&<9He!aCp^7a*3ZDlOU-{G~G|NkV4f)s4WleI$ZxDh+R_zSU$6SZ!c8WQ9J~S2yX*-$Up?7=pA8hFj=J9-07Ck0H`_RMHnp'
    'fO~hUG)#gMO(@P8Zprj|Dx9It9qKW_KJ=dVefV@zaULw@HAEl+KU$4bWa|R`)}e=&S?6~P7>BHccW36Ex}65N^kfmkG(FYd50nP=>023_%;@O?'
    'hCutDTF!r9iQ)GNedAV=km;~N#Kv-M%|Y2+;5!|o;jvHr0)1kF&k_Fv`CMjs1IfloRmw4fy54UpI3u`q2SvSmH7etIn^+|02M9_u8Js3K546Lk'
    'NI?o|cJX<huV9lFecjp00uYp3Qv_``dmgp4jV{|$1s_`TT54$3(?{s9P!g7xnPf_U$ahq_m8H}Wu4dRzL5`ner>1)lL3^bgYp7v$&<#U`z-|k2'
    '_Z^sKtm(8H)XSLe#u~?UJ8BDJa6ZsyJYI0_+1KPVCbrMmHCVn(TGM`C5znHu&yfL|XAvRasAw&Pi$GW3+VL_tM4s6&d_O-PyZRCl!EGb|syb-5'
    'Ch8hWcRU`?E>#9?1-gp~_J;0~691~VO(9GB#mxlaKrQA%Fy77wbUdyaTQ_zrl%^2kYb_UeA%Rm+J~v8BvG_|j@}~%HYg=1|2jmq~(8s3OBDfD?'
    'm^L;jTr6LAk&6Fxp8%(0cMOj@hOCmhJEsj&)n0aDWo2Q4K}Uk+$PDuC)ze~Pzf1;ls7b`RRE>*0{09&mEX=szBO+gvv8>t;*3v~&HpRDNJQ$7y'
    '5$3xL+8E)$JZqD_nUD>A!yw+-n@4$?OvO7r(G=X`E#s%RlrxU{hO}`@JYGl68WuiVtpvNqJA~H5z9-InjLJzH>N^cDz<v-bp8L}Yw8D<6c^Cg`'
    'wuTbvV)$PRX)lIXeXl5XHYUrgf-`1I*9(e0Z!0z1@qELuyRz@;DZ$u<NpQ@Rgt)LFTpHv3o`zvuLHh{k0n)p}UeLyF#t+!G4S}q>3<zyw(G*a{'
    '5L$#vc$*TCRSUQ{1E1A_mAqUmIozWz$proQpdqCL`Zojt6%RBphOsf`s9+51pRtw=-wa0o0Z>Z=1QY-O00;m803lpOxvuY<8~^~~SO5SF0000m'
    'HD7aYY<6XGE^v9RJZW>=NOs@-E3ix@1SpWAyx!TAEVybiYbCp>-Pzii<U<%13L=^!ED(Tjh@>a}?|D}r07zT2iK=V@eY}4C?ta~kY+sdi>m~JL'
    'mDG)TlkxkfrYzoU>vHdH>txerWzl$2buR^8(s=jWCTmsQmSt|*RCSqlo0e<$NxRb(kDK((n>YXU@oztRk$3MegEv3^<s&`b1W=KxtygsW2UYvW'
    ';P#CNf7#Y+PnCjquP9qDD?C3d+R$s-I`r<P5&qRl)+p~kle|+O>$<G{>BnQGHmyp%r0~=cu!c5>d6LT@(|~#>gupS-<0ammw|pI7z^N$IBY=HT'
    '-gB1}ZPuOyY^~a^1~SRK0BiMleqvc8b8Ee__Ktt&@G?Mu^rMWv%?jXBya7hGfTiCE7GvmtDGP4w{pqJ4|KjN$-qgGD8qK85PHmois7o`XXz1-#'
    '(<G0|&J8DI>W8!WzRud+UbWeV2i3g+`X*1B#`|-bs+@b_aB++n#j)S0d>eXc(k2e)v2gJOOw=UC`qlJlx(@nn+U2NGyBxJTVk?nCZgd<s`eE2+'
    'lT^tDnLlj#nC$n-ur(Eqnr^xg)VLeBs>iMBQLAd$sB)VCgM?~#-VF+!rq2gmuFDwx50Q6c34UI1{-&P0tXAF=wGKUib{D~0QluV3fw87N97yV$'
    'j3jKM1kvZ|I`s0aX#+$eSA{JPyx&BE;J2{(sjI5|#Ci|E&tPl3c2}3(;|^Y)<~PA~K(S|_*h)y21l|?~Pte|&(bpsLJrh1)*i`CsLGUfS{!Jx0'
    '*uzcPw2im#n$~+zsK%+<)G7g5JidZNsoDcodvwBf{mNHTh>VEZSM5oRgvS89JUI+WlsY7;%L9ysJV8pqo28Y;U_B7Yx_lS{z_M4u&_qvrL~oh!'
    'Y4A<T|AD8KwB_DX9^6Pq0+JQy>A%kk-(Vl0L@!A<y1iTcn^)+^pTV#xJ91Sv8QE<_3cz`7=>a2#B;PCWUJ;F#dNc1pluAR7NcB0ZWcr~caWH`J'
    'po-0IpVVj}eQmq|UmjR&XXL%L?_#pZEr;IQpf|DppXr0Ps|OU#l!0K2D=hu)H4vY%<qEs6ZDC4<ODud13>G=)A$Wuup`p2a=(0SG!4K_x@IqLO'
    'e#a@rR*r~iVI)#6`>dymrd4QyG1Tc*KGqp&5mwkKsJu~qAYk_%+g*cAd7w4;-&M-&N8SrL01>dWP;@5<_34r-l%AVj*_O@fBZg&#9_V&NPVS2T'
    'UteS3=EGws%@^=of@**=)d7g*xU`Q&_L70d0=VVhg^B4-Xz*Kzo*Z#9!w11dHr(4@&?7j@kqiLYK8RX|Sk+1Ks4(W#x^rz?1;CS=z*4*_p&jxJ'
    '?GnOuq^wQq*0S@s92+*Hr~`4Lo(pwsRgwB2$-fP~cO=Qb551e;xuU$K@DYWB`t;$zFh{gsJdH7x54$W^(BuOM6e`eB2i!cXaR)o&MUtjEfFAxG'
    'y?JCQHVCymW62rNKr1tFi`eFu<1H|QSQ7FC6*v(E;k;t59D^?deNMpoLPrZ`bzEEeAa4deHZc9PCYfKYoNoK%=zsR+Xme3#gY{4azha26<!96K'
    'IPizrey`FD=72-4drW*bou2!2-|S$irkZ|_GeeEJ#XZH996;8^f58(@F@-69mMMZ%KVvbtJ}63quQ>o2`n4WuFpou2RVdZkh0I_MS5kRKn+?Tu'
    'KLMkcCCx#p%HKomS!YQu=K3GJ?<us{m3i8DFX)jW2;e5Tjw~y%2^)y9a2<n!|DeD_w+I-;A0-e}r>s!iAUs$QP!tmkP4^2C`#d?Rn)m_>D78lV'
    '?!mF5eQ@emP`1WKPzerl2GV$?F#*4XT>~qndo40e4#N|0SS};%f{M2_cqS;tZf`UvT5GfrfjPpR(?7?3?fL?=i)n<h9D=$Tz36G(-ssC9?%H;+'
    '?sUaWCf*_`)~iqJ)si*n5PF}q#Oz5->{tVVc~EWQKxAqFs9y_br^RM(C27^JR~h=&y@Wk8nZlqeQ^*3)jS)B7bko%^Z0m|aVJZuCh%G0_^(c2S'
    'Kqph^vej_IvbMOuSo{NN%~*WM3Zh8+eb`w;z%h{B;q1XH>{h)d>tJj_hWKT@7N4*L$G!xSf}B2(9)KrBu6l=zodfb@4nPF}+;Dm=MO`$r>`VYg'
    '^b+0h5p1aW2e3h029^aaK;(%+@_<?^hXYgFJ3{r0g=OYrcZ{^5DJk`*vGuc(z>Ptxdu_(y;21v7YxyepcJ`*JR!giFz}7oyA+>PaoDz{X6bL#Y'
    'l$VW)H>XVwwn1cvC`gngC&NpbYtO$S_L2gLZ7dI}c7x@%PBxA;;>hIZx^sx)lOYdD|3b0WL1@kJz!lg8lxniHBfJ>DIlBa_!j#&g+y&X4yU3UZ'
    'lsD7=LxjYi{;`1W5J1w@nR2LBu(pONJ(L}+VV(74(W-i*D%2i!L~|ZwHV`-N9yuL^Zhdp335O1xo<lP!gXe(Y!C;~c0w&2r-bLCSnVD^~qe?l@'
    '0|$VN2J7fdikPJh<1bT822+}KdP^RXswq$gm;@Utc#I2S#q>T-+E_OgK6BR?Vv??j@1a~z@FEoANQ{Y=_(6gBr0gen@J?fAh<g!)l1yuyX3Yk8'
    '30Rf!Hmd<746j-MLh^U1KWR!_bv48(je^!_U07DZ4o!*nF$>8pGxH*-T2(4RRCrp%Ez_0WzVz}IR?bJ}QPf!Y%;;#%37MS(AraXyqVWR>d$tE}'
    '`=a*f@U{u4Xo@)uNn|On-Kh&|pbZ1niUCQwG;2{`UqXo1N}zNPFB8lCQ0}X)MIB24GN;j!#{}G6hshfnwW^V|X+Onc^5hjQr+AH@)xckCXvXoA'
    ';|2+laftL;BDF!B4v4W+p`dmYs=M*>9)o2LUCwyjG}~?g5-mYSl_ybtY$U<^*b|mHh!)Z&8U$l|S>l}57?q9v4bI^z@@TOz7b^~H0%tIao1W2&'
    'Kodmq^o_MbFV514_4^QxCcp<AY&G*s*HOd3M#5+ukRF60HiSu`|1+Tz2SnVXtlDf321Q|V4tgaIjsF4@Fpy+#i1xZhtt@;;R%Ic+0SQg&tie4q'
    'y-2X*w#h@T1`;Pi-jA?*a*uzohH1v)2NAk<g=CU29ykMNAXrC|%~5DY5MnF4dWB+$axP%&g{g+L-5#neym16~2Ln8v335PJvlQ^=TnWvwaiUoa'
    '!qE3-V|k^xS8^8I`h3p94xuF}JF`G_xOl~EwEf1-g%*zN!MdVZTlAgIHo85I;8@xrD30+g70<1s(LR6bk3ja$qT$BVNAw2-_L8IdsRdV=+V!qp'
    '35$j2jZ{D`+h?EIllHN?5W5ndG!x1bqZ2_(o;PKE;u!+aW{`guu2S_F=4TONR|Q9na7*p;sI*ZzZ=v?Y{Jd7bVs;vnPZ!1q`j1)d;BbLggUpYK'
    'OFLrlXAVt&08;){A`I^(D|3<nvmF_XRnxJ0=sS94A)7dfO+^|9%jkhkL>O*SAB3Le00tT}t$nM${pvzYL=8pX$#Rkj)twQL*j*yfV1{~`*vFYe'
    '_kU4&zK12rM%8V$%{G{cV=3?Np+ihtyg-lxk{ajg1w<guiWmltDG1@PuCGtiO__K5qJg^A^iNY5tj7O3{O>dVM+(&KW1J?<&n>jGo~{RQak}xt'
    'DNY_$Oi5l)7>t%btGdLv8c8$g!p0kjz=N?=H!&MHh2f)P>jr&+w=r-NCex}|=oRbG5_<M!=PP}+7{tN|2S!hJ`XCZ>P5|0XKa%M&2T~T^_g>NE'
    'Ion=xTDZc*a1b}4!SZg<6tWC0re7q`)VaRPv1aHULv+eSxad9smAB^_sL)yfExIA)KVE1-?tr9rDyP)@2UONeJsm6bLRo_`5ZCbZJDat<iRg~~'
    'ebc&cvart(ew(1BYB7$(<)Xw@#|#ROgTjHeGZv2XL3*_l_e0=LS3asyfHCuGM}x)0v2i1~q``<FM6F!@MC;QnZrEZtRqaj<=x;8vB<c(L0fWf~'
    's>v;Ic5hT%b}guZn^}Kdn64vmcZ<L#Qg&sHNa!ft$+6oN7Kn1Uujoh>6Y^yHOXogKuUs--NqWT$B@ubjVNC7-chZo@HfHl|MTd!daY^8iQWgYM'
    'Vk1$9sM5d=V_In%+hl?4^4}uq_$<IJCUmFN`3Ns3{nC<kBP=h4F7P+iWPsNCF+^)@$Ux@KyuAh#8{*pmodN2Oj&j)Qb5#H8050@KfLgLap?&${'
    '`Z$*xqrA09c4QJKf9)%WB%UDH+9&O1H*|GK^dqKQklygCQPI%Q-GSMe9y4s1Vaudr-VBU4mUiUtZc*x|Jt2m&-aFSnx|Q-WfND}QW9re&0gz7C'
    'KqJ$-N7l0>8;ql66`h<sY7b)eX=7%`R~(5GTHt<l)?yBe&@c&&k9wizCE&|Ajo8)-ED`Vuvl&gd1qhj<^qVB##ff|6mYNuh78+=>*?Ff-<te5?'
    'lB~v*Kep5a@hp+pb)t!N^JDO$^th5NfvHzHI9Q+EBOYXld6}U4CnInT=GOMT520m@f7nZY>)igHPoRyQrWMt34n{VTe>tL+{^3jTwS)|r>%oTg'
    'L!AH>FYT?qK4H^Ko9r)bu$r{VS9V!7Mke8rHLcGq7`hzb2&Y&%Tp0kv32b&{h5-?7==1Shf2IdGGYecs)Xt_G3X!vQ$1*kCb)yl^O{BkpN3d@G'
    'PFO5H#`kGWCVWG$zcI%rc~CPc6=TVVG^1DzHx*<M%Io%<L6oyZnC;RKmV+_S+4w~k>50kB%b~&0d!QU54(qfR^*6n)pxI1=ayt?tuD#d8flZe)'
    'Rlomz=)GO?v8q1ssBdOms|E`meG*J(hfvXR<RZyW5M|4*8G8t@5XmDNqN$T(qZ2{j4xsz=Wg5^C!(Y=~cFwmL<G-#Sm=e<s)4WXX*Yq@}YNR&^'
    '6CPyxRRh0uc}CP)ffHQYb8$q16}V8R3}<JGmQIoMTwdTHa|3zzsOGqrE8cy`HO5AWF&M~{%2;$Z?p@HYW2Y(g@7{&p?}7^`Ntd}<EgRB}v8qeT'
    '_0Z8QKE}jk&oC%;yyoibE8g|WiCHyJS^MzJ0pjW%VUJJ0TeB8jSq!edx1l==L}4WQwB>^%0(Qb#6CjvCxlwrF-83UEj$2g;#Eg49<Q_S2^+{Md'
    'gJ!_!QfEHC+egCWb?A*sTRc?@b48ZkxK@;o1N6qQP{zeBn72bP&Q$usqqS!s>$cd5_14ZY(Mz(9OZjw8ooLVzgG~6UEm_Q24;}GYlL@>wsqu8s'
    'itX&#^a({|vF$0Fn{4CzFnjh_LzTh-Y~Az%ban&)9c3SMJSGEzAn|vYE0H!RchCfXoSvea7+Levh2B~%pdqgXbOFG!xvE=_)e6@GHdl2kD)wan'
    'yFHX7QZcXgniz#TdC2mNCS#-s(dArFvIS9zbw7;3wdm*=yeab+<rm2w;%a@~;F59HrwRIJ6j-O6)L-<?J;?tLH)x}P*8s2q2=^WxJLA*rx=_xW'
    '^5(D;Z<wPkOOr47%5e-fG}7HV0DVTl$TFs2cnA&{)N!L!%Il0Y$@0^Dn|DAfcl#HJ*X0;x{bFQfsxLRh845o06c@*Bhn$~Ej&W+GYFa*gf>liR'
    'qG%Vtk7uY=)~sAZcPLgkLW#1o<L<)}3(@uhe!V!U*(psors=Y%o5gK!M7>o%HU|bXEfscVW_YKHkKj1tXM0s(T|<g%vj4ZTLGVORm^EV^j7e@V'
    '`HH_6lN8fuFiLHm(K47t>>2G5o`{bd9D^*yo{sijhEl7?E>CJYNN>)5S&+0j8hWEFI|{>PpyhVU03{`V$l6_2#Lm?5jGQ~dMNnw`SmT&Xa##gL'
    'P*JX*(&|uWj&x#v>oPpeO9Bul59N!Bdn`FFd0~4Q#Kvrn$!-9KK|~NtxS)|Bn+vuSq>0Wt3F==(OnQn8=+)mj81U~KqQU1-%xNFZPCoAAxPW29'
    'm|D;oAo#`PoVCH|Z=8&Yg;AAxwmHRgVy6OUuaEFdzi-Lh=yR8t0HsrbT9oj7%aihIjz4y)Fli^RTX330LNv~$BzS9azsKvX98W)%ux4&ck5}CD'
    'G=vbMO}eX_0J^^@vw6vvmo|BqDz<>^C-i6w@7^54z*;^AumQ=a8&3%wz=n!RZai{=)L2_`Z2%UoEo?Srg@l{l^X)Bj$2D7Ii*zBkxk8=XDZ9oX'
    '1rCN5S57WySJv5Q7{U8jycJ<|Rg+J)e>J&nq|Zqz<vpB$gL!_y%TF-kCV2swUwA+7l&6DtnO=rKJ#G8(269IyiGU4%!rdC29Nxb=cP)aw$ZBdc'
    'adcFTr2<bh{vT6x#`gE3OCD7M5F$j3_oRI{pND4<>}@?sn)a?KGpweqr5}$#x5a)wRr<2ne-tKD2l82UEnOC#>VxiN_zd-Z=R)jcGWpr?DaS+{'
    'i6M9<P9|z5n9kG2+a>vSp3{Y0+$sYQJQu#R4N+-z!rR_OB>~XjQg^-q^5V^IQ@iboP47Z@t<p|TmE8k-;+V_h*q@mFyh*Uocgr~pNvhBZm+txQ'
    '<3t<M$(ruKaN%(|5njpVMY{3@73pL>yvjM@CKFjE%2JG*V`Tcx9(a+C%bzA(!n-tF)-I*+S?7}WN#);%T>A{r8Bq$jK>RxRSBGAuKxbRtO~U3f'
    'F={ngOYcqGInT9ut_)PkzWQ{v{E4oXW4;(k^7J8+Wf<1sb!)eFc^5&^T}1bFdqy9v`g0I*jrSZyl4yPAwH_w3o`Vn3QiCCs?`}qLup!JACM$Dw'
    'I|-lfB497)qLb>was-1JVNk$pR$LTVWTZd?$0Fo$z~CqeN$*i~^R>?hOzinrwyS97o!mxNfL2bJ>JVRKO|$}>*H`WxJrPE{qj#6yVYSF;5rNY9'
    'GymvbnX?x^2wtFfF;x}a`>a7es98vt(T+2`$TsQ{n(J+-)Dd>Reyb%TDNeqByvCZq9r!mO7zPmIe5C{9^;c>1^A1D^^zjMo)C2y|32C|q-t=6T'
    'xHNPBR`xcG<v}YY#4IA59}tTXy}FTgQ;G@UsHhf+T!9Evlw>S{4&S|##S6P8f+2%59Ifn6k?#wze|!r<unfHa@qFKxj#LH#-amP|704u4ndGlH'
    'MI3pXCv8y{81ti4JqgcXN=+pF7fC}J$BPzc*%qyck&NDu0dn$PWsf_E@~p%hMiN8Y5+u=q+lQeaW)6s;-(IJc_^wQ}g6TkzgC|h@Whltc)4+-|'
    'VZC;x32hB>B+qH~D+0DM6k3ZZrD8gxHoi1;PN<ZJzFRqQ9J?{PJB@)1p7-UbNuTkZlO1om4ImBHL1YQnxDjnT%u?BINX=FQrW~~OaQ!??y!DF;'
    '*c;wQ_aP|~{ue$+&mmbiwsGO6i^!lw)}}@BJC2)~<s4LN7RhgTNF#?$p<#)B2#*no)EKH(3;7MLaGIx3tAzZ9VCT`+hfmQ{SVTogM8f|9^QjWE'
    '5W^tJe+=8uZlE^&oEk1dyzoc<sD>vQtg@!9Nje^-k8)AMkTQ6DXdBmS;A1hjl;bxCj8L2S<6NLY702iiT>fPJo>&9V_zSPX8{;+KA1Zu1faiYy'
    'j8EWwS8||_wl_gZu<Hz}Ht1Q+OYOV}M<?s+L&b&9_(Wq|`<fQBLlq3I`^!jIUq}gPXpy;x?i6DDoz!VaXA45Srx@yxJR)QNVvW5ELHiyR9cKWC'
    '&3=Rh3s@AKd`Vc*?&TpgN{GS_^CD4%c_M{a`1nN&-NZHhIq(cASU{*@tVBA85|KRUy9~~mIwm$Ah)}78z$e}OUjOuB|J_w|nE6DW8DesUG@5Cs'
    'SDIKeM@ZQe^#gd+tzC%p3Bi3b(MKY$GmR+q&Mnf5!q|b6i9}{*MizULfK6OcV8FdQ^e&n#+%sf6_9Wh4;Tv_MS9J3u%=yZbpdB{Ji|QR-yEucQ'
    '(tLS;k5BjTkdclV-i%a>6RvCyaGGDCpPTlCK!)U*Sww0_HVHy&4qec(plm*>$vVREAjIa2gXWkyUr0me3ndMTP=Ufjv49B9`zDQU#JkZxa`ej='
    'qYHe&1HDHBAtc8VJdpbhk#vWmVwE#GXA~^~oI47_bO3OH&E%M1B^g1@^>w<lVm^zo{5=dSPZV@Ug2D`o27+Mv!hDJ*+O2MH->%=oa6}+cvqiGm'
    'bkG@Z15i6?HNRO0{9{1y)l8_5-p<Z<hSI}M)dD4oaGWqZ(xBJZZ$n%vP*o6I9wIX1to-bFbrV2O+k%(pkr`=s7x6{XH4GHugPk)v7O0hT+H-9J'
    'Nl4nViimo5*vgbM$1HfdrO5}6v7K{t52Y+dif2`xshVB>!Z<k7kZcafTa(Vj*UY%-xsPFB?1F>Sw#He}HBC8M85-?xTWUQFnoPL^%BHY~#4H+4'
    'us`!5iDZ@`_FeU^yHJ-jk_M&-?`ePqx)lWkw>yA1zX|2mCfWfLt$-!aUSM*Uy_@tdwY3ng4-NyBCCB<!sFn_5)P$`nTb>;q?H6Mcav9A@ikmbD'
    '@iF{$hHA++N@wh4(gW0W^V`=NLwB#sW_$R1G)~G#%sKkC@7}p3pY!a2a}CkCgb`JdDT&-L2gMkpK?r#Ko4Gal`d9^i#VF$MxSYF~%Q-I+BBtbk'
    'DA6T{W%tPJI9Jh)OGJVlMb!TGp;pP0TT6)#YI4Un3?;WfxZF9;E4V%X89KA%2QH`s0H949M+BKzJjR^B&e+ExrRZHR5jSND;m-MMh2m^1$)veH'
    '=EaO$Jbd?#D}3bR0(S(!P&K~Qs6|^ooLcaKLHJ#OD|%`@Nt#WTO#*!zjiN{%6O8Q)ZFFDZ#)}_kM=s(FlT!k=hd1Y<iEPbHLbD+kVPaD_9)!+D'
    '991x}#;X|FW9Quo44`6KK$G}L>YqpfYlUcn)R;4kygX~$T+LxJSyI4S;<2DbWBc2;q4PyAXBnBa9;VqbWB1;h-^h&tT9-`Dtl2m-DaTJD;ZtaL'
    '+ae+tO)%b+u--v?4>C?v2X7@8Cdz{@8t!pLXV?+i{isOuEgWvQM64iz$q2)e*cX|iPkGXHMft4f;(N)i|CMU|z-flx?um8w-Jj0qn$^=#r*hKB'
    '>gI(`oTNVA1=?YTReI77_H6_W-0*d;5w`Woss^nRL9YrQdn`0=p=ab_+O^yHKTiY9P&Z{)ZwALrQGNkDX6hGtnWR293K^ex3uP^=^5s>3?lKyD'
    'Ff$k$n!z{uLQ)*_CB8xJ0_587?Q;k81=GQo``iZK{CuDLbyHS9y`(nZ^Xm<00~V(DnIRqHOBp?G#K_CuEfal8XM(2kDNU=f@ypHBhPe0*Phl)l'
    'O@NZ4r0;t=UI>p4RA9Y-{OKcKA^UfAk|#Uo&~A`~-hV*^^#}Z>7bpW2kpKXk;Vu!LHTc#MgN*HdOgUY;tp$dIHW<-r0Z{q8RR0oAPf&XUUiR2S'
    'LiEnDAW@u%o@p|0QlnY^x|uq=T`}Hu!%sO}p6@{WSjnOJVR}IUp@qeaR4(oImCyKvSdAZG+a|dBu{&rX9(^wlagh|fVh!oLOQ40$ku&JKH~=k_'
    'KmG55Ho`LeFf7h6j!7Kj7>!^YPj4mHix%<C{{m1;0|XQR000O8001Fefan%H=>z}(aSQ+e6#xJLaBp&SVPb4$Ut?%xV{2byY-uiVd7V~EkJ~m7'
    'zUx=8yhuv4YEraCYJi8fy9H7-$)ZVn*)9lLqHV^KsF0K&F!sN9hLmLav29TuY;rimd3`fOO6kulS*(d5jc{rsiIKLe9MJ|yg|6F5I$09C5(fU9'
    '1cGpqh^0`C1-3>K)wG?<DW#FBTWuT>X4wj3<*;7~yQ<WD*nYOU8P>IMt7u_#O<Gt16X_4`@t|L$)`hBM6y5*+;iup3-to7$gpv6E)wgech@+^K'
    '3(_^}OD7Wryf&Rh1U}t4c6jp31-P@8`)nhs4h<%rFR<aK7I=&YAao?-XN0nn{E32h#%Pn!+peutfl>JN<A?WTp=4DON?zg>=_m^qJpkd6d7YkY'
    'r0a}V5o|V6lnMIX8;ms70KX~|FO?omxisT#;0#7IT|Jk^TM;C~g}PuE?Yz>Wv|d$?O8I>6q)pOH&p*q;@m45f`AX|G3vtYR{&=Aw$D(npw<;aY'
    'T&M;@cwr^PQCa1MivBcPfO3}-(UhdoA>+BS&s=cb)%Usy{KR(iT3M@f6a1v<Kk7~@WnEUP!lh?Q5D^Fh%(>^y{VxRN>P7wvA}cV=6HYJl7Y2v$'
    '&R|ndfE=XL?881}zlI7*pj0*t+#6yLN}-#3fPt61@YUHDg5P*Pkh5&4v;0T1>}uJ#d)%3%l(sOcMR~?KDC9gHrE*c0T=W77y}21Yy}=Tr*@Qwf'
    'w{IoGQp}9}(kW;G?2{SLb@eu@s}2?aA6Y02=p+-#o|k#<07+c>sP#b=TPE_sV2&;T!oi4*Oace2fnzZ1>=05d@}SlOG#PeBJ_JYtYBJcTzAX+c'
    'atGi7z)X<k4V3}3e*jjXtIDl!Z60uLh5Z#%+2huk{ZZHhi}|L2x~9O!!nuyge=D84T?-Wsty@6j@zp*lnNlsKb*%5tIW+lizWW}XJ?Ro@zLLAZ'
    'njB@f3Y;1`bN)#pLWSAiLZS<&%^o5rENJMrr*?u%u>~~Of^Ve3a*oGB42g(KStvZPlM@JGJdB_-a%=Rwk~LT5@gTjdQcxVCmoKGD&TUA)V)0xy'
    '#i|x&oe!Gw&FlCX)fe{<AFxl<OpF5+lOcA>Ho`b00(nE&uQ+l&+rvzlw8?Q~gD#*!`vsrNFtmv(q4bp7PcSiJV~BqkU=NdoJYEay8AM0!zIB3j'
    '<QU2S)uVUlMzb6RFF`zfSm@X^k`Z(1*Rc<T1N`SW2jdGNk7AI_bt{`B-o_cEUzebf#hqKci9L$(QQ+rj+12gDHJ}5(?F{rKTPVeT5ilV#QB``&'
    '8_|UQsj1<8#e6Ft`^p&yb_mu##7?JCAWp~8fwsb0S<+cJdpa*P?50V$)5C1wPocG0pOm@Q)nz`e<N~4#<>FvARbdvvlVd61(b(uQLG-FKhZirx'
    'Dx=3@ptEBsWb_REbQZ85{E@ptwvOESKZF5f1!$A^QLkr=Mo7i8+I*9yvjsi)_`qFh&LL;D<oszy4nTOKLAR4T$Hw&AK9;A6$H{h{_Y9`Iz+78r'
    'F2>DdW(@NL1{_plUatYbN!ZwMv7a;?UT4PvI)Zl;4+!2pk6`@Cw+0_2=+evhFX(vwveqb=z(_oKs=PvjgSQWHh->^9Q1?2D;A{vOW0Z4z&u~s>'
    '(Gff!_ZHgE-A=j0zjo3z`WsM70|XQR000O8001FeH7Hq;?EwG)Jp=#%6aWAKaCKsAX=7n@X>V>{V`yb#Yc6nkos&I}+b|4<cLV+pgqBD^qOQdO'
    'S=yp=hipY*C^CIfD@%ett~HAO_fmEeJH4B#A&3(4;mcPfW9;Jv^$$>x%6T+7V-LYwqbKkYG{$TOqg6&I$+&087n2}Ff3`U85{xQekUl8H!V5+U'
    '#wZzMZDYpZV}|d^yS5pkA0be%HD|c~^M$VWFse>ejVY}^P3!lJV;GFZwrQIl2hdeCH!fx6G<KD|hvaR^#=H3{p4tZJ{51J;PnRdGJQb%;CZf(h'
    'PF#RW(BH1tta>8W(lZQ>vs!)+6Yvh$(l41qHD&FSt;yPtqjEhZex*Jn{z6@{BG>l74j&ka&5_T{uB*zrPRJ^?b81Aso6%Eu>qv%aC&YfmZw@;g'
    'Za!?W58enFkytOtiBdCeVD>iiPI<KSUy3g|lzgqau}gg0x|oX1<iq;HG8V_L2JJzskW0jFfgMk=pjgw*0M6&_TS${;$GCWU)E<#I4t}$sQo^1+'
    '!DnStH5_B~k?!nt!M8`22B4n{k;J}eq<vUQvOjB)d6c$Fd_c$1Y2VXo99hZ3;XRw@i3~wCz7jak@^Rh?X}#+C68G5e;+S08AvTGjL0XdKGiH8k'
    'Pyp>>_3QtPc-1>SNw7$(o{FyTG!$#6tpQi?BBgEq0#Hi>1QY-O00;m803lpy@rkb9A^-qxZU6uh0001XWpZg|d0%sHY;|;LZ*DGdd8IvTbK}O5'
    '-}hI*N;v=}kSi%`C#PL(l~cE>bFN~iY+q6p9t#B$APEZuC_F@J75(??*Sr8wTIW=?OJXq7)6>(_ujv`)yM0x+UQ%!NN!?^`a(@1`smeF&y4rc`'
    'I$5=ORW_cyx|ISiX}nvmvrpP>kuOz^zro|1H*fy=>8BsP$h!?LCvSfI;S+tmn!t-RTYGhO-{o}{tg1525nSl)vZhHk+2rPp2Y>n6E34Mi@3|EJ'
    '>LhP6@9#;`WuNN0ssq(ffljb~QUniJMZl^4+Q)q+FTA|;f~KuQ_|k^n?IiU4Pse?>YO~Z!N-sOYKs7Y4StUhM`x61zc6A8@Vo=g^S(RnBfd&uK'
    'N9YyFGAjg!vfC}Q8tBl&&_PfteT=+IY3*HjzPIa|)>~$F7cMH?P9c&&nS$>kF-nLANdRL`Jt{fbdt&#GZL&?)BMAWzG*;CPxGD>Pj$KlOKvAZy'
    'ixJE;A*0?BK54#cttq#WW@x(BD4wNPEq?`Qf*by=tJ=HE9zz*oUTSn^d7JH;U}E~S`-C=FS&hMT2L12yrpe0<JX|2`i37kL{T$veq;m_(%xRhx'
    'Bg6nMZM%Jet@5UwyhfE?b(+;8D|Lk^qDS39=pc=MW{6u@<Lx%{4s`{iOzJv$#KxO;>j5>f-yVT;o4ml18L+xFn46aflpFG_{U<`=dH$3?FZ>sX'
    '12V_}&8@|+hWk~d=eak(eKDdt)eXES_3b$XYOgZjdMISjU)9e8#4OfC;nhPH=))Dpk@`&tLGPzf;<eY6`F)qgybOYUlGlxpABsQ*Jw3k}Ulmk!'
    '$Yi(-a7;NZEfAIe2~3u+V0yj3{QTn&AiYU$4ORkFCf0{8Su|L(0^SL>c?mD`GzM|sv`N_pZFQHGN@Vp3<A2Z9xo44>*fY1%Dke!|RAd3_CxLay'
    'fp_tFR_$RG__YsWsa#blEaS-U+V%8L{sdJUD26QA*>oV35#Fq*k~H87p+|Z%UPD<M-Ks}5j;KGd;cC-=JXJB#Ki*c=UF6Im4r^5;P2>Foh+hA-'
    'O0$B|!@<UJUgm8a2TfM2LoZF*#9D1wIJ<)>P>KQH&;2_emK^*)aVxf$gPQFnRfUhqfHMR*=!`28HVVdvNcx3_YQj>OlOiuOTnmVB4vPU)cOQcz'
    'VPI)f#^T6W954IzSIItE<?Z8WEA^7v>W3bLO|si1qs{3JwdHRo2*3b7cvrYI@@7?apiz}RD!@VkL5gar91M2VjiViRj4^!nThu37)Y78vw*X#G'
    'iWBtNQ=|RJz({^^rF(xtVhweQRw>r2Xk@at8T7gJ+GJT|qBi<?-2+B*8>M?_FYQ)U1NxgJ)IEwF-P>Y(2JQ(7FhH|Z3eckaF9Qthg=__j7K90j'
    '0hjSc2AyU*7;1my?mNe5MCxX{JrJ5-v&!rbx=0Q<?1iH_lNJnVJxT@LRat3o{;&<yB_yPUYl7_SYH8b>+yF~qP@~okwfKnEpZ`Nu?yDvzQxA)i'
    'WnQ=|$8LzaL5~i`qrT6lSBv@O0#-(fD?`Wvcr<!-fFuPwu0S)3rUyiEuM-7qmh6F((;xs?h|*+aF?Ks11QJ!MAzc*+V$~~y$_^!Jny=Sc-FW29'
    'j4aVz21^&13t*?-x%VP`x8)L)%XXL4D13vSta1eA9X?;1XAwx`G=<*v<h0(PHUhf~m4pbLg-@eKKmslFzI_d%SyOXtvM`0jzfc@pYIp!JxHeCV'
    'KK+urEH1K#tN=6njaFKAG1jv**6+Me-3o*V6269+%F7fdsOr0AjkiJmL?acvvrX2Z%edP?y#~o#Ze|9PHrsoVt1z4;I5L~=`U5lX5*Zo(IZ$o}'
    'q)b8&7an#A%6Rblu+2dvE{E-`w#yLY$=BX;P)Ej*xFlAigO8qOt8<hab9BcSI0UW<9v&F3APVO>a5R;X0gt1vlX8;<S71<qi`V1Yw^SFVSogvc'
    'NR*Yz*rmk*ZBn=RelEJ*G(~KjRpL^FTh6j$i;I4K8~ic!uD+QdpZy{9-q~!1xF2cesLf#BXn@GUM{Sp!o;@DXtlOvPy&S!%_p42#Uxze0dT$kB'
    '`odmQhcy#F_bo1DU82#`@y44U7XWs?q0Tm%9cdzAC>xN^P{WMabo1QfiEgz5%cH6rWAH0teeN}Nsj!6Mt+pA>ni94ltk+|JY!pK4sh3VBr<ToP'
    'R7E635s)t}G_e|o9=%ZAPS}db%C@Q>F)*}MF4d~2nyjzpdV`&RMsGvGQn84~RguL>8-U3U`X*7)2M{#LYD-=Z_L0CWR-j~3Z(k&(-;m(|N(ykz'
    'Fc{V5WtVXH3z#WKn?f0TZ3QERH82ynKW7D)1psm1)vGO99UTP=uo1g)2?xFubg=oU0^p#=BBPjzuT~V*0c$Xy1Us|@&%I;l{rJPDiQ$Ny!w%$j'
    '(M&!)Q=QiE?+*0Ng?A;Zc@KK{g_=@};mx67A&4kE&;vu#p2DQAU<M-(42w)VpWFph0=Fp*Okb8R08b6YJ&(J`#i3zU>dtV%cvJ_cGc<D+A?_XE'
    '4uFueow}#_b0{*<zw34xN?KeSkAn*94*V%}46%QCu+Y$RJAYgZfp1Yh5VFdUKli{And)vQK>FS6e%>zNjVc^L5_tI{;^hhu1THpZbK~4bb7&xF'
    'd<~32OI62dtY?syX5h|3-)2Q7gpqJv#@Tdz&Mc;zth&0+h=e`XaQM%iFj(^{HsvAbJz@xFlcSpgie_J_U?^G@Y;LGtawU{z4#3YiH+cz+E0P>U'
    'c!+V3NRMU~$M6DqGLHLk!X8W7)Ed<ErkZDueI?hjT4yzfUx$1uOE3U_e`yl#GO{LKBR>A2yySJ{$bg{&hH4)O@W|?6@}lC4`eJQRS>z8e2vtYG'
    'P93yrUhCqev5)kDSX<0x#IQiMgIY*o38yuoaI@$jV6}Yx7(<Kf0NxmBqGUC?MZqr|zmtkUG5%G8&H@JXNygT2BWjUluq!Qg?8CeTCji8TtXi%P'
    'gP~msE&n8t+jPra-lAXY1ak$AD@(8<H=)%!>5m&JG|;;Pmo1_F1{xzpjh6VIplF2?&;>y657*%uH0^duuz^Xl^*UeWP~O<#Xskkl42@-A%jJN5'
    'p+=r|L@TD*)M_<AQ`hF*5&tKlzo@*dC_s|~F-dF?97}U?Fhj%az{IEtFPV|0d8g(Btu6W<YV0%$y?Gqclz{*pxu*{@LJRFBaDEE*O<gsvMWw>>'
    'dj3Q2$=6Kg-ym=J1P#6`sJAf1u_`n~d?DNke+(rC$=NmWEi_c)!yp#%4Z?`oK8kJY3+g7Xz*doRt&!rkir0A!0Le@P5TMq5##NbUQ26;3xJ22Q'
    's0X!Wg8Uj-Gr`^%Z=$-cL{HB{xN8}uCT>iNYyOnO++OL85B$Te4b80s$*yKSSGzkbJ^-&@@QX5BVL>Kq=!>jqP}V0xIl_R7ccMs%!^?$uk&$7i'
    'TVix!rWBSb@7m_&3Y_;r2P7e->F2(*2)%s3$HKk??#*{#fIMV75(Wu)(<$2DI=+WXkg0DlP-2llp4eDma-on(m02$F2I<#OPHl0PZCw=&iZ@VL'
    'Ao=U$5ZC<C@yF-h4y+Yjm&#^4(Cns)(4h^zOO&@^Z)1+4jmx}Dz<yzl=B8ap_J|Jp5hjz+E%?lJkFb{81Ow1VGzd|q)KIlG4-PgYo;w!LIwCLy'
    'C?vc;BVWMx3q---`jA%zEDhdC)V>gHh`<CGp{?~F-~&Dh_i}d<5)D~zDD+@_?t23^m?Bx-HBfbrAWBqlmZMC{4?Hw25uDv^m@6c&tIsLGjSR5L'
    'YE=Cp*#Pkfe}nG;T?-#5Ig734zP2nSAQtCkTvvy<s?&_Z`pT4rMWE}7CoMR-09RGf?Z760rgQ%<KFTQkufzX7<9{G_^If-#(YPT&YZnrAxs<jP'
    '1eg$`I*@9oe()h)KE}x=iz)a5>JF8`=d7;$#n7_B`opaRE{$l)arU9lf6%70?Cw=-4A;ZdJ%XbsXt3x8jK%sETN|X*W?^C{J1ZQe5V2ZDo@vI@'
    'M&j*3i#E-%C}x=TY)eE4=1f7}V7?4XV!M0L=%CDsVn@+rZEs<*<kVQDD(%MEs-<iPAc1R=5%Ess1yJ=Ny`?x(NJ>}=x89lVhR4|SPg<IQr}o*l'
    'vCz*#c0V9OpYwfSxRiTv^%Sqc2o)djPQK>-V}To5eLfwZ{ZZYdSZI`kXguHc<>W3Y08jMIT`o4D_Y|6QWM*{$hUnD`m1rFi`cVIB!JpUi`G<v)'
    '`@QZ^ZaEH<X2&rfOh-%9U$t+M;}Bg0HFN?$;369FfPhkYO7atXH=gQ9oWOAL1#^gLJam=>QELgd?h>>blhHcjy}AQKP&BxZfRE?ZAdTNGxQ3Gi'
    '#4D1~>e=1>_TS)KaYsV{JX0eO6f?SBVx$IO!vf<o+0+@(oVFZMdT<C+oEK@*>j1625#L=aH|R^L7}FJ_tHqVGr)69c3TqDMu%TcjEdq-%jcDve'
    'BF24e3y2fNIWgz1I7D~HDglpj*#vrRP8FpllK~7ZI~52n7(h_yO-}HG)C|Ywk*4|tBPqC}4K+;!%Mo@GNk0cB<miM*nxR%lPmF~HtSDC8vW#P?'
    'hVF*7d`Ep5pJ=pfKpM7L{AZ?jtlSF#U{AyA0MrPD?0rC7`iw?|k@-qpl0Bq$b)S5ChIamU;7ki*yc`p?{m8`JZyy@~R4Ce^=>o<FNEr0VINJ@&'
    'N3z=x|KCPK8ZTKz#07DNzQPxhiJA#v>~@MpePzJ1#RWJZ2?zy8F+V$IsEp1vL&5pU8z@Gtqzq5iPO3A_o|bFxcqT7sxN`->QfXi4Jt&bB;x~z7'
    'lQ`%?BW%t+_Q_xt!H~pYRp^!3v5jT#o%fxzbyRgNOc8HZEVOxKZAI<e?OT+F5}P-1@kfyv_>y5;`*K?l1_@z1MRhb*=VZ{IGgu_puOO*d6vgS2'
    '&W_ZFPOMHfFt`XJTDD&ZB`<owFYKO;l}3?yPrLErU@h#e219l$xZgNfnAtEj7_`}`ky$Y-TGCQ(DEosFPi|yG#V2@2cz#q57?Tm?UI@bYYRphu'
    'eI*wKX}Oo^kfE&akjQHDT7b&8XbH`nIrSR{qM$&7U`=r&q>**2Vo;)B)t-qasUzv_xv*M}su!IZ+Ey)yTqPw|;5MS?;3IvH7_URp!l%McgYr=#'
    'VFc@#V^xanB^^%$xr;ZrOu=IuiH!M*Ar&FaO81FDt#Trej>!$l$4kE7ff;?Q+d5RX$>S^b!|}=2XP2@@?lFxVai)BHdLy#6fle_-xq?xVG<*nE'
    ';$qL8$J)y}OYUg@s0ogaM@EpJj-eGedG`M0J*A^^3k^U@R7l-e%d^RyNt4HbCG+QDM<QPXluAe38`N1*=eWIMZ403EgG#df>1-pS)PwTAxpeAp'
    'Y#fs71Ebk-g42~Hkzo+v+Hk-$_}uptvvphHrm&=4sqIF<mt?rYcf3~{l8^-H#X95?N#<;NiW1U&8mX9<n<5j3#75SnP}oyWC{0E;S!^x@7Gl82'
    'vSl^})O36iJ=LzTvrJFgNI&+Pl7nFh8tkqs8g!>={rNiDtribsAtH(<NoSo|0cQ3am<D|+zCZ@uewj6vzq`ZaUU7Nt=r)zRfkjHsqfFwVL#u!S'
    'PWUy{*dd&dnw>@v>)44p*2EBADDSemn(BQ|CV?C3u^VcMz_|2Ut3>CK_NV6dpAG<J0k<lx)EbPQRkiOz@j>bkcQ^o_=ZR}4>SU|FI8#QWSeHVK'
    'SV_udQLXNJLhpCpr{i92mA8kA7_tR_*IQ!XXtxC5xcjxu3(ly)6uwLiLxeQNmORi$*-VQ!9o&kkm54f+%~cl5u3A-EGJ|2GF^J66t0#$Wy^Uoj'
    '4XstNN6H-dXt7~`r-h^mb?1b^IG>7hyn1rJC))NHBc+`P!pIWTBGg=0`(?XU{V7w{PR|;~b;j~YOe<0Z<0@bT6wD|{9st&#sz>wyD1>{P0Nsae'
    'Z2}||WjL9RLfyp41XCg}hB+tvdikP)qU369PiI@WXDk!Yp#nmIDjAhK12im^g(x5<eU-}`A>r|ga{2m%(Sq}rTAljSxsm<4wivU>NKqd?s>8z1'
    '+CX+jN;p`3^cwMQxCPB_%SgEqbB?egOj6_DkZ`uK0q;VxmH+t1(7V2zn7u)r0<8v#OOiM3dOH_d6j?Z<*{Fz<YFTQ4+L0OB%;wAtl`N`#!xQ;H'
    'TK2PVbhV(=9i-9&Q0WNdrM%{Mz|Mcdwef%@vReHF7SUsyuP}r?MZu;L#8f6mP6j_h(x^dmcT<GwL}PuJ;Sgaj{{u#Zx!eACs$X4Wl$;{5pERDa'
    'tN)$JGDPmxGP6AHEZHq(dW?nP%p=1^_0Ytok%T&!yH0eW;GSqJ9DAZMdKYB839+CNJ4UJi4?*coup62++S1osU|jZ$K`hO9iq_~DkSNpr&<PMf'
    'l#m5XDrUul#$mOCsq(t&x+@A_USh>d)rxDn<1x)d2>Ch_TDPVQe0)9ufFn_q1rUS2rd_&5VQ}3?Rc+s)0npotDwAENVnf<BlNcw3{F`iKl{ul#'
    'LBo)sl3#097QJ!K=@2$^tV*W}zbyKt`?Q1hV$?7!?%iEMMk=V3a}oycLhl=A{mX<*%?_3$mIRt@PtAQg-bJ)FOr?VK?&dRPt>Ctq(_VYKc)o@u'
    'eTK*7X=8|K<nq~Ktc}JE`#@QtBR0&4CQQSq>OjpEt_H>onaFbvAeqoOV)R?UUL#l;$Pg}_)`^%P>L3#as;IsyaKtOOh}6Phy`{-Bz8rv1R`_CJ'
    'ox*V!l>ZA@yo4m4D76nsp&8ltzc`yxZwQUa>bb9wh<VseY@fVB#RS8_5Y4HMUkj}Nc}y9H-bqD9^dfUQo$@HKNB^a;IvFsoP&WeHeyOB(-z|Mb'
    ';rK5r870(Xy%t?bkCNPx^rL;~d9Z1FqsgDuU?Jde>?qf7WUHQEMrRJe^1)3NniI#-0vE;KC*aWd>X6`2xXN)(ss*fa{U4!f(_56fizlEZ9!myi'
    'DW@PUL9ojfva!<Pr1=yz1ieFRRG_Gp3Cq$POeS1jVZ~3BSe2LiuJypD2`LXCt?;ZDyZ%*KwaAOsdC=wr=jmg;H<sf?XPa+0iAWCb-dK61$4h!d'
    'I~xx+->|hk4nFP}awo@Y`OE_yo4qmK6g=P4^SwThNt;YP9zqZ91lM5@w^#ktfkqB>;pSA9l(81CoaietoflG(OxCc`p;ltDn%(($ilRC`s?70z'
    'c;`WfbZl3e{cwGLq`h3scltb73Ks0+0MHlaFgpoq3Mq`AB2da9<|371;AE1m@ysbE|5NShy699!;|mLi59Q-EEH@^CqD2$uL&B@MekWfR19A6o'
    'at}f(8elM=4|LcU5se8^ky0uU?;t=c8fuO#*H>0$FWr$3I|&WtfYcO4xsGX_kklqM{l?-rO#;rP#U(;XnP!MD%Ked6qg0k@jcsbVbYWVc{-XoQ'
    'gJdXqR3YUwr%F#>Aa2y^N4S`*jGrhTz;|iuTyInF@Q}J|Q{ZX0SPrieI6g!Q?#QMqk~*gM>X?dwLs@2aZlL55LWSP8ieIhQ3`H^xF>suhu{Ed?'
    ')|U$w4M|D9yU{s%E?C}w$Gk;Kh$Jwy-M~l8tkpp^<78PqWU)iap1kOFU<@irPsF@88XxXi;TAq=R<N0XJ(>e}bb{;ofCN%qW=R=4V-4Y-n!KJQ'
    'bb0!DR8q`+;F+v!sQMx#4npoQg|95f??o4TrinQWqApcnC4dWcmoZOZKf>K6kFcMvYRPyjGh^{38LaG<SnkNnj+l;op^K_O^CzAec{$@={tUL<'
    'uj<D)5>*#D%E{yhp$*^b{RKUx{6-GK8AYYQe#yY?FrJH!iMxN%?wU1x1;-)4pzsyG`dgh%)g2Wo+|PGpP*G73*H3Bt6BxtFkUk;m^%^n>EZ5fB'
    '862}1`ob^De05~QCH~y6ozYwH`xRg9VSI184`!^^D}b#%?A{TUKJZs|yBD&ezhqC^Z0U`ht^a>+1Q}M;5Mnx_#p7DINVutj%1|3`s&1GvhL-KH'
    'KICbJqA+RO1bUzoABp5SQYtoj9{OYk-RhJ%mjJ43y3DnAw}Y+ormdZ8`RItqFVIR(i2P5fQ!Xr-tL{SMu1UFSMI2a{F`b>A{h|+*7BJWy=VW$l'
    'iK_g0lL_rN-Zm-L(}GUb;OTMz!Gqz;7Qu_(KjMW|<z9qxwF5U5{3WSStYCIGtJJ(*cjc<BszP7sSZ8Us;w+w9kY{ns<#8OG>FXcQCNp*Oqr^S;'
    'p=JKxviEtWMCjRqu4&-H<K>z73nFqNZ+;uVixkRv>p@?AbH-K9<dz=^_;7V}eO_&WH?45_-5Hl~@)Vb~mr{r~4`KdzuuJyAZOCu$0XicpP9i#d'
    '=;xXHleoGJjB1@Nq&0Yn*7sU}-)pFHsU>Hz-#HgA-hGVtHW<E0ZsT6dc=;iMq7Ts>KJ^kM%HVzy@f+_xiewM+o<m)@k#Rry7+oqbgz|^00UWFd'
    'qlLk$D`TuiGS43(m|iM_&ySY_7(5Xg1-uW0izWscDNw-a)HKZTgu#)wOV3ecpD-Pq)H+kALf43!oCdPOuM}1|W2!H~4``w};Jmn)OTrCt4>Kd)'
    '>hdA|fUku|%Lo=ta2_0I@V&xF55P2=NCa=9HrKL!bQ|yr3SgOq0o@034lO5xCLxwmJ6zNeHhz1pI3p<^gW&iU-%RX|zXHb4fEecs<?t+Cq|q;1'
    'U?EtKcX*l&KPdJ|0$3enQ7#>w!_YS~fwhFMwd6r5CB!Tv93K#i5xuw)n<z#5Fe>-6gzs=D!xT9gOQ6BG@5CPA^U?%EI%ha)vEM~OAi%!91}3<i'
    'c>nT(AdrSsb~W*S@2OhAll)31M0-Zq^BSD|vMSL<My|S(IfEfJk+h#B4XrqJ$sP#|BtkT&iDdNp6TqBu$nwn={0+k~hXKdX$r$43iQR^wAI>ch'
    '6SuyE=VeDan!|7;pBRj2L4KM}3_BCn3!9rz*5Hg31&w}Az~-7l3lXK9ondW%zrs|Rhx(W{W1TBn=sqtraWI0%_bR9h#HJ+2wGk=2gyEbBSN!3e'
    'm*pW$^+6(xv?}TG#!}FD=W9^zVS2;c=r*K<g#U&2(S1nLjb&W8>LL<ok&$VU3e*h@HlA{}R@D^AXLv{>YnnnmCF)CfjEJR%P}Q=K&(JWZ{uZhw'
    'A)g`0d6f0xU33?gQ5h1E@V|+<D^q#+=#U4Sunmos*zosM&m!0h-}6Pio<#idm}9l}=wzWfK7(uD>{7^Sl|&`LSxl|%k1<1oUL2zhsQk0Vdzu>f'
    'j-T)-bECE9`@<fe4xqW;-{UvXzVlY?N@eRcED~&b4zE_IS@lD0J;;onE#4mXTzHS)sE@aSqQ&`PKj};NhrwEXphZAk3(qaP#}KXZ1ngeQ8xFTs'
    'k%r1pk4V@*7-4TiP`W3Jj^_Y}#eReZvsJZ!3`}Z58XiKu2$A_=T*QhnPNWbsA3rFjJF`W90ds~FEWy;!QX-u~iEtjYy_}4RIwm&fN*f3q)C-*U'
    '>B;uni|BA35P8lKlMAHLxq^D3h;?o;DT|_oyRcy;Z9}9_2<nrGK45vZ^MYJ&-QskT89Puik?_p9=0%4Su!_wJ4A?Gl&}8O5$BD<5H1`+yM9t_C'
    ')%=?`Zq}U{0?JC>?9pzHv(*C&?5B*gYRD(h*Kq8sB42S@WQ*yK8D3naE@R&$xNSo%)WMm&1YHkCQk#RC>$wd`=5OEGC7+9Y`7$jx(U@byRsk+$'
    'zufza_uegjy~S@L>)_GED;Hu#pxw$vllPu1rVU+5dvP^6FO?coB${o&m~?igCSOG(+f{V+q|-)rub{f#zIs8u`QL-v2!fb)rX=)+DzZp&mADC5'
    '(e9=8g2h9UL(u*Ly5f=8$heWfIVa-Bs|utrG8t~ke-&}M=L@Zt>aZ3@K2?L)hO^rjS!>vWqqEjkF<`&;gKH9Sn7kLAf@|f4MX2bqp^O865eWfq'
    '#KwajNKo?Hhj*gvd@w<bO?>J)Ford8tdc{-96Vco`!3DM(?2~SpjASNGGviSzGES<ijebX2xNyh0yH4r0^mu8nnv(xy~N8C!guE-FsX(i3?U6*'
    '_TfEFBAQ>=IwNIEU%Rqv@JbTgza35%pS+e8jfbiSm*&dI$hL)Ly6iCap?VgJ+y9WibMj@tGm2EhXnJLUrF4Hia6`mrN72%jiXS6coWEBkA8>)g'
    'H2hxIiBz3`sgkd+(PE!Cq_K=p)8S-f^gkOxr_MP6)z~O;_Unw<N&I1rHQk~HF*-XMvy}`>+ibwP000c7|9kxDhYT2@eET*vN$cD5h+e#h4%Jt>'
    'uZAfuD9pvyKBo#jMWJE+&il@~8iVdUMd6MYQK+lOs`YwGS3vUpWE29SXWG)jOF(Et1=^Uq$!MnxnME}EELp8OJYUde!FGOgbG?B7rdNvzf6PT9'
    '19QK9du`wF37VgdN?Nc0fDA39ZYEQpgDNt%#kOjIw$SXb&G-_ftPKsB!maJtsDR_;WMM;d`3ZOld>aP*(V#~6>$@*aH)H(v9fm0}J;GWDYVl>q'
    'ym4-mf(a^$Q|=6z(}~9c37#Ij2@2M7TLH&{6W(B68){E8H_V1e8Oja`czMYh786UvucAZ5<FcvIlBgvq_uGW6Y2Uv~sH)niuMcFu46UaaT^--e'
    'kXC_JY^#6$K)4jYUVe!1m52~5#mBF&@!OWJ-2h#Np&({Tno1spyk*3{ifHMKoQxk{<U=>a@Fq6fQfTAzrCjLu7>R;wOsPh+m#j_le61oRUpYF`'
    '?ENps80!~0<PQdem9NY=49?{Djl0op8}fLmD3a}Yu>>XMseitfQ{3d9B+CY*+mp#H*J5#su~CZt_@V6I%Ki<T7NH($gn@Ax%_Ov}1bV?{z(fbY'
    '!5CFHZ_*DU&|PQp8$+}2>P?41^S{v>ycV`P#L03AYCp1a-MQf`Nz*uy7J)yVDznTFiRU8xwV_ajwNgvHpJ=ZWA^y$wRoCvj_SM$V1OwLsgntzR'
    '%L3(0kZBzaQn2v456au3TiI?n`5!l*i6t=C0XMvg9N0$hLeKSr@c+)2y(WBHE&p^9=Dn1{Zu@<K`Q|EWs(#!kpXIZ3rXr$v)4H|I=l@W7z>0X^'
    'R_cK?1ID4V_rOy%{g8v&1cyG5FTnfr4)_xq(%X!$a#=i!$!Q&_K|_f0Rn<>*Ac<y*BDN9JyPRMD{Evy5WATWaKsA9!t-Jf(1h;`Saef8LcmcE$'
    'RA5A3^pBU<<Ax1h29&S!taeN<oaDZT5{+SD%VaYU$@So$C-Emy<jZd^8A%*JT=}j*e8J)D(OE5pNvJRtF0(Z5@TLztUGd)lsNM*NBRz1{aPaoH'
    '%J!`n{P;78($EsCq1l8Bz5mW0<=gjVnjPi)cQwq-E^G6Z6#SHd>O<d&p6O>@pog0QDhkPwee%EKU@<YmI<ta@CFCjx`Gud=WERJmJs!uD`_n>2'
    'N=&WkrR>`>>mZ$2hR9FQ9KQ4?Xy~_R(r&kxt4cyo{RR!l+@veoi1$20k40*kl#z&!oGz=1te+9!rn3XkEDQYqRVq({9G86IU~i@<E#eAfe2zaj'
    '!{f!|Xg`io;>WRX|6tG0k4>BHJ{@!1V?%u~dGmizO928D02BZK00;m803lqCs%J#<2mk=c6aWAj00000000000001h0RR9105CFNZDDk1Wo=<}'
    'X=7n*Uu|z>Wo#~VWq43a0Rj{N6aWAK2mk;8AzbX@*(*u~0065D000;O0000000000004jiDG2}oFf?CjZgX^DZewL%XJu|>a$$6DaxQRrP)h*<'
    '6aW+e000O8001FeMY*o;n;ZZD;#dFx3;+NC0000000000fB~rv001yGUvqD4c4cxdaCuNm0Rj{N6aWAK2mk;8AzXmy7Ch+$0040e000#L00000'
    '00000004jiZYux)aBp&SVPb4$Ut?%xV{2byY-uiVc~DCM0u%rg000080000XTs0_Jk?jEh06hc%02BZK00000000000Du9CFaQ8>bz*F3V_|e@'
    'Z*E^>Xk}w-E^v8JO928D02BZK00;m803lpy@rkb9A^-qxZU6uh00000000000001h0jV+o0Cr_^X=Zs}b8l>QbZKvHE^v8JO9ci10000600sbz'
    '0RRBERR91000'
)
DIGEST = '43a828e054d4c0d0029d3bdd8f7e96d99c7fa146b378642697672b988d92146b'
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
