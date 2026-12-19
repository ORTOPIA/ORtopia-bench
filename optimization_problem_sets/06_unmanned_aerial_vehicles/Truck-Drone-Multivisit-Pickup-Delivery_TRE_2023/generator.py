import random, math


def _input_template(index):
    """Return a new copy of the model inputs for this draw."""
    import base64
    import json
    import lzma
    return json.loads(lzma.decompress(base64.b85decode(_INPUTS[index])))


def generate(seed, scale="large"):
    r = random.Random(int(seed))
    d=_input_template(1)
    z=d["instance_data"]
    pairs, n = {"small":(2,9),"medium":(3,19),"large":(6,48)}[scale]
    spec=d["vehicle_and_drone_specifications"]["truck"]
    spec["c_T"]["value"]*=r.uniform(.8,1.2)
    spec["c_0"]["value"]*=r.uniform(.75,1.25)
    for attempt in range(256):
        Q = r.uniform(2.6,3.5)*n/pairs
        cs=[]
        for i in range(n):
            ground=r.random()<.27
            c=dict(id=i+1,x_coordinate=r.uniform(5.5,14.5),y_coordinate=r.uniform(5.5,14.5),
                   truck_only=ground,d_i=0.,p_i=0.)
            if ground:
                c.update(d_i_truck_only=r.uniform(3.2,5.5))
            else:
                c.update(d_i=r.uniform(.3,2.8),p_i=r.uniform(.3,2.8))
            cs.append(c)
        weights=[c.get("d_i_truck_only",c["d_i"]) for c in cs]
        loads=[0.]*pairs
        for w in sorted((max(x,c["p_i"]) for x,c in zip(weights,cs)),reverse=True):
            loads[loads.index(min(loads))]+=w
        if max(loads)<=Q<sum(weights) and 1<=sum(c["truck_only"] for c in cs)<=n-2*pairs:
            z.update(instance_name=f"cooperative-{n}-{pairs}",customers=cs,num_vehicle_pairs=pairs)
            spec["Q"]["value"]=Q
            return d, {}
    raise RuntimeError("Unable to draw a packable fleet")

# Input parameters only, stored as LZMA-compressed UTF-8 JSON.
_INPUTS = {
    1: (
        b"{Wp48S^xk9=GL@E0stWa761SMbT8$j;24<+s9gX(h>8be`|FS|()|QpFzCwI^6JO~8CnYRhZtm__N7!>AEU32Jjalp7YToO61+uY"
        b"&konA1ZP^4Z?Ne{P##1{iFtpOjKuCR0cmjNyaUKMk~v8PR6byU6&WB>D)>a6>74&$0~2L&YF=OLMywQdunK9jLaXdRk_NgX+yv&@"
        b"nvV@o049QGCa29tJIb(blE5Y>LW|bc$T;}Z=Y<6Z#A~TymMKcULcFL+xQ3k9C?u__;Ai>*xUvqodJIM<K$_v@84BG&SI;H1p+*jH"
        b"!c=+MO?y}gN9h%%eSHor2+b1cr9N`(wty5+R7--_F>K@<lB8_z)Ne=JpN1~Qt(WL%P$rpRQj>}YU9K%pupX^U5|?l}E~l+7({cDK"
        b"jL4r{%mH&EgpzpfiO`QqfBSfByxTfJ+`1%dK<NqL0scV5u&#h?0E?%@VOjSb^XRgr7g4tPCIib^-3X0&gTS;4aaka_<0=dNs<@d~"
        b"NHTJ4O?2?@N6YqKZq6A3F49LMpk`7mMarL*`F1Xeuc|g#f@GJpWd24P^(qy`VS4;}rM89@U^G<31qoxc{h9fD#I$)R#>CmYsuOfT"
        b"uq$89HVL6oY3E@+E0(hi!cT09wqA;xQ-W^|N_bn5ZiS0|_GB{d75e5;Jv>?c<DC@f&`iD%P}>Fxx%cBxmfWEJm60usXqTBM$jsU#"
        b"{Q?+{j~X*7e<=DCye)kUU#MY-OdF%Y;@^y__G_gxuEalPBQU}9NRKqz|5pfT!D)NWPFm|sbi^LvO6F54M5mpMC*IU}EiDjN$4jkP"
        b"3Zk?JL(y}MEQo1(sx&LxRzMP16D{+(hENd7@j;ClVM^^N_!07yj>kL_vwMm2p)>-9a?*x=t|G(yk|gm{bx8?Mk0k=(C>HwdE6+co"
        b"bc<yZ9v{6X0d!>Vm(Z&RVd7iwK)<m~slBaN$J)G!b5ENZ5vEc*0?Lwg;i~fhPt35{uJt##0$gabZ(vjw)39(Odo#A_8tIv)4e2*)"
        b"6B4tWVt&O-{D0cEj5d{b*HOtZ)oB`V*()Pw8R2&j?*U!+BJd+AFtVDB=c{yi1Q=5L<;DPMaVK`XTv3eUvsBss{C9!A4w!y3iA)lx"
        b"h_+=D)Z3%-O5a*c9oD^vDq0~&Qre2*+lynPa!DftJ#e8ZjNtA7&s8&1QgW!jTV}rTR=*eSGO2u#2ZhBv7^78^m^&$LA+#6%i@l3V"
        b"Xmxb!h(XP2v)gTl<!15ldmj>?rXGKe%JYPtfos!AjBY!ON1QG8-b07-bk^3=-5+Nq8O^N#CH2&DlnYdBdxC|)B?+pe$eQNDVV?+="
        b"^&O+1he#^p)6WyiN9y-9utj3>C(*m62r=Z=E5m-(k{VOooh$I2g;*%Uec3jDdVNOvQ7r;0ef|vjOdBVG$Ay=dT}mC%L+bsdAr}Y6"
        b"`I(=ws)%arb`xp-p~}0%!%tp;3p_K;${;$$hU%X3bkH|ylA&^4$?)&LOB~ZYzza;d(2<ZFm@t<Vn`vx~mN*tbD?mDJP_etQ$@`&?"
        b"nGd4k4ZMChg%i7*!@zagw)u}xz`U+znz1!Qvo`%EfG~-I!M(#<gqc1W^+T#?1KjnfX=FDS*(OGq`5t2k=e(J;b62y(4U7WYJU0pB"
        b"LLO9;$`SY?whWM84>u`UJ3ESm)mAqN_)O9E`&`=L*prcNyHT9y!c7nO#_WMYA*MH*E=Ou8(3GH&oamHB>k#~YaNU;4tVz<Zr95xP"
        b"1b6>!`C*i`_k>y~l33&wsR{E@Z3>V|$?_>+FlEp(7Qx2V>Y|KYz`92JzXMvy<W`odz6hLgGujMGHkxT4<76sNH5^eunD*n{+W6-5"
        b"xynjs!h^7qb|}~8G)NgE{oA+Rk0t|d-rV4DDl=c-6;@AeR3XL0s)6ImJp1j}`DLocsnu{{kG3EB(^DA1F<i5tA8n%zmhQrJ=z!Dq"
        b"o*?yPN4c4(o*^zvBP-o4B8$+aqc<?Y4pw}AZd97Whj|}Tz`tEP;8`QXDwe8+UO`axUw>}RNsQ2AjdbFxrT1B)yFm!I&>aB+lZx1~"
        b"+SWQT7dvTG2HA)P2r7^!mdrxzB6L%)j_XP_qdh2Umq}BqxSn~ugiJenjAAIb16AD*U|tG2qVcW_)8ijq6!)g-oPULC4)P!A<O2+7"
        b"V>1nP7L?g$mMFb;T*wvRXhPUL-Yljp`fvv7qv^O4ZX-<brOUGq*tn80DFJ<&23G-zXY4l2M9J58kY@|BgY;V)aR@k1=J;Z8TwMvu"
        b"T(`sdiCcuF*Kj6QkGf0+&-kw^<)y&i6{7N2z1Tcs;2VB;MB*?)=adST14f$!#Yw7f(-N@naldCBCF9hkZdzxZG~_LpPMHeFf)bIK"
        b"sc&q!A+?P*Sycau7aGn0=>Wl<!%XQ`LD&Ed+nltAJ7#G=$Z;}=N}1EeNSIwmW3gUJPG*5k5&%$4$UZR&$_|P|4M_b918gksf79jw"
        b"$;M3pAX!-ozFjIXCchHf!|FP`CAOCj>?iwLMf>bTgOq;7++Sc4(uA;3OCf{z$?XN(k&a5jH_L^C>RurpXvX47Kp=6%FBaay_d0&O"
        b"d^2N`eO2--I}r|<q&docpVPUOG#X%PDn7-L(o?8n7%|qAkI{L-fd7xiyHW>uL(~+pEhGoA#1in=P{}0XE7Ax-&(!y?l<5bp{nuy|"
        b"SKR=PEAEQfwBqWM9Mr+laR&uR$XOTD(UhATj`--r{8Kh_jq$xdB>vxNhu;p;b5A<|-;q_!9gXf{pxhnsImL|i;DXEl<h}-?Lnh_j"
        b"2;LO<1vSoBMWDH-*b4bF;k4NI{7u{H4G5fHC<%V`{c~%8IDVx$eLwOi0o)MOgh9R0EnHcau2%Rv_}Ulq(w+_p+O{hcixw9M2EcL3"
        b"-CVgl4Y0EM811CCnWpgkCqeK`moliyJcF_+0NbPqr%O_s@YBv%g!HeFj#x6k3^qZ#I0dpJt%<ejPOCC)9DNv)nXZ?5kq`a^siqKW"
        b"skvS5_z(doI>+|5A3`5CN#A?1#^5bj$|DF$U91PvFmEme&IfCj*Qlo&R<9k`a1DEMX%&f4UvK|(jFU%pMHfg2Z+%=A4<-aO(&}N<"
        b"EK!TIq{lYRYYTaz{Ni3I6xzoZh(ChU*JF)M6u#Cz?k?*;hR2Zo*qI?u(UdXE#@Jxl;s(_GZr)1Fy!LwQX;Dd#ZPm_Yn{UxUsLCV7"
        b"X)&c@ZiHxt@z3Lr3^%9XKf3&nlsYH?B=8PXkD=+T00G1knlS(XO6xe8vBYQl0ssI200dcD"
    ),
}


PROBLEM = "P0041"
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
