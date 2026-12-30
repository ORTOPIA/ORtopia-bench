"""Reoptimize routes and the satellite assignment, starting from a customer partition."""
import numpy as np,itertools,functools,base64,json,sys,io,hashlib
from pathlib import Path
def optimize(root,groups):
 d=json.loads(root.read_bytes())
 path=root.with_name(d['data_file'])
 assert hashlib.sha256(path.read_bytes()).hexdigest()==d['array_sha256']
 with np.load(path,allow_pickle=False)as a:
  C=a['distance'].astype('i8');Q=a['demand'].astype('i8')
 n=len(Q);price=C[n:n+3,n+3]
 assert sorted(i for r in groups for i in r)==list(range(n))
 # Keep the best permutation for each base, including the one-customer convention.
 @functools.lru_cache(None)
 def travel(r):
  if np.count_nonzero(Q[list(r)].sum(0)>41)>1:return ()
  if len(r)==1:return tuple((int(C[n+s,r[0]]),s,r)for s in range(3))
  top=[(10**13,s,())for s in range(3)]
  for t in itertools.permutations(r):
   if t[0]>=t[-1]:continue
   mids=sum(int(C[i,j])for i,j in zip(t,t[1:]))
   for s in range(3):
    val=mids+int(C[n+s,t[0]]+C[n+s,t[-1]])
    if val<top[s][0]:top[s]=(val,s,t)
  return tuple(top)
 def solve(order):
  states={(0,0,0):(0,[])}
  for r in order:
   nxt={}
   for rem,(cost,seq)in states.items():
    for fee,s,t in travel(r):
     a=list(rem);a[s]=(a[s]+1)%3;key=tuple(a)
     z=cost+fee+(int(price[s])if rem[s]==0 else 0)
     if key not in nxt or z<nxt[key][0]:nxt[key]=(z,seq+[(s,t)])
   states=nxt
  return min(states.values())
 z,best=solve(groups)
 for q in range(2):
  # Reassign customers of nearby tours exactly at their currently chosen depots.
  moved=False
  for i in range(len(best)):
   s,r=best[i]
   other=sorted((min(C[x,y]for x in r for y in t),u)for u,(b,t)in enumerate(best) if u>i)
   for _,u in other[:3]:
    b,t=best[u]
    cur=travel(tuple(sorted(r)))[s][0]+travel(tuple(sorted(t)))[b][0]
    pool=tuple(sorted(r+t));want=cur;pair=None
    for size in range(max(1,len(pool)-5),min(5,len(pool)-1)+1):
     for first in itertools.combinations(pool,size):
      if s==b and pool[0]not in first:continue
      rest=tuple(h for h in pool if h not in first)
      if not travel(first) or not travel(rest):continue
      f=travel(first)[s];h=travel(rest)[b]
      if f[0]+h[0]<want:want=f[0]+h[0];pair=(f[2],h[2])
    if pair is not None:
     r,t=pair;best[i]=(s,r);best[u]=(b,t);moved=True
  if not moved:break
  z,best=solve([tuple(sorted(r))for s,r in best])
 return best

def encode(M):
    singles=[];starts=[];ends=[];arcs=[]
    for s,g in M:
        if len(g)==1:singles.append([s,g[0]])
        else:
            starts.append([s,g[0]]);ends.append([s,g[-1]])
            arcs.extend([s,i,j] for i,j in zip(g,g[1:]))
    pats=[p for p in itertools.product(range(4),repeat=3)if 0<sum(p)<=3]
    trunks=np.zeros(len(pats),np.int64)
    for s in range(3):
        q,r=divmod(sum(t==s for t,g in M),3)
        for a,k in ((3,q),(r,int(r!=0))):
            if k:trunks[pats.index(tuple((s==i)*a for i in range(3)))]+=k
    buf=io.BytesIO()
    def arr(L,k=2):return np.array(L,dtype=np.int32).reshape((-1,k)).T.copy()
    np.savez_compressed(buf,singletons=arr(singles),arcs=arr(arcs,3),starts=arr(starts),
                         ends=arr(ends),trunks=trunks,integrality_error=np.zeros(1))
    return {'npz_base64':base64.b64encode(buf.getvalue()).decode('ascii')}

SEED_GROUPS=((36, 163, 221, 255, 281), (60, 317, 322, 349, 385), (79, 343, 389, 479, 519), (298, 357, 434, 536), (39, 377, 474, 520, 541), (67, 115, 209, 394, 546), (43, 98, 230, 398, 571), (96, 101, 335, 414, 581), (238, 329, 341, 402, 615), (27, 198, 456, 513, 617), (200, 297, 507, 601, 635), (44, 65, 139, 517, 668), (63, 180, 222, 674), (208, 306, 656, 669, 691), (71, 524, 598, 706, 716), (183, 319, 323, 373, 773), (330, 574, 579, 658, 791), (51, 149, 365, 515, 801), (38, 304, 372, 374, 814), (195, 251, 570, 611, 819), (29, 184, 266, 746, 825), (168, 451, 542, 798, 832), (0, 178, 259, 313, 369), (31, 75, 191, 231, 403), (122, 416, 640, 645), (134, 256, 283, 610, 649), (294, 460, 603, 652), (57, 146, 262, 440, 662), (5, 291, 314, 364, 679), (413, 427, 563, 701), (155, 376, 454, 689, 702), (6, 395, 404, 687, 705), (32, 285, 588, 692, 728), (99, 501, 602, 654, 732), (166, 470, 616, 682, 739), (3, 345, 557, 725, 782), (11, 245, 311, 582, 803), (267, 483, 490, 621, 804), (7, 132, 164, 276, 308), (74, 307, 455, 622, 655), (18, 171, 302, 647, 704), (1, 212, 625, 694, 764), (204, 286, 418, 775, 844), (86, 370, 711, 753), (170, 215, 228, 537), (213, 516, 614, 632, 749), (84, 229, 268, 763, 779), (117, 328, 407, 509, 805), (572, 703, 780, 817, 823), (217, 270, 295, 426, 718), (87, 337, 503, 511, 583), (8, 47, 280, 591), (145, 253, 383, 559, 720), (126, 431, 433, 590, 760), (16, 21, 348, 561, 826), (34, 102, 494, 587, 835), (2, 300, 473, 539, 646), (22, 303, 518, 577, 678), (80, 234, 355, 527, 815), (33, 42, 214, 371), (35, 152, 162, 508, 639), (147, 193, 576, 643), (462, 523, 693, 696), (358, 624, 727, 729), (220, 333, 653, 738, 766), (534, 680, 731, 735, 785), (110, 309, 471, 600, 651), (88, 106, 521, 555, 569), (201, 258, 432, 748, 857), (225, 269, 273, 443, 594), (58, 109, 173, 530, 650), (128, 130, 160, 347, 673), (52, 53, 284, 538, 568), (131, 157, 194, 380, 642), (420, 436, 467, 540, 681), (241, 493, 504, 606, 684), (68, 375, 502, 564, 721), (37, 111, 350, 663, 722), (56, 107, 320, 551, 734), (113, 315, 430, 522, 772), (78, 240, 532, 736, 783), (135, 543, 554, 627, 829), (14, 232, 450, 709, 831), (118, 289, 310, 468, 834), (24, 150, 254, 331, 851), (103, 316, 447, 695, 840), (378, 412, 712, 797, 809), (143, 438, 485, 737, 821), (121, 336, 533, 565, 644), (72, 324, 396, 489), (108, 125, 423, 666, 802), (203, 236, 250, 771, 838), (69, 97, 575, 742, 799), (93, 137, 260, 439, 584), (83, 235, 340, 549, 677), (386, 446, 480, 675, 686), (41, 165, 265, 567, 786), (239, 382, 410, 767, 811), (199, 275, 531, 849), (105, 116, 196, 264, 599), (261, 305, 379, 506, 776), (61, 172, 190, 279, 810), (246, 257, 342, 770, 790), (179, 237, 352, 778, 812), (156, 552, 759, 795, 837), (76, 449, 741, 747, 765), (9, 94, 206, 361), (26, 40, 136, 226, 425), (73, 282, 359, 367, 482), (248, 548, 607, 637), (167, 247, 421, 620, 638), (318, 472, 476, 578, 660), (85, 185, 334, 608, 667), (326, 495, 636, 700), (274, 448, 618, 665, 707), (112, 133, 211, 573, 710), (30, 66, 346, 409, 733), (181, 399, 592, 659, 740), (338, 465, 491, 585, 793), (77, 188, 299, 478, 800), (444, 469, 505, 794, 816), (210, 271, 481, 768, 820), (104, 464, 744, 751, 830), (151, 174, 609, 761, 847), (544, 824, 855), (123, 366, 629, 630, 818), (153, 216, 244, 743), (129, 138, 159, 384), (90, 332, 408, 475), (20, 339, 441, 596), (12, 13, 424, 670, 672), (233, 461, 676, 726), (176, 442, 512, 619, 754), (453, 550, 788, 792), (48, 154, 392, 529, 796), (186, 192, 628, 708, 808), (127, 526, 717, 806, 828), (141, 144, 224, 435, 856), (70, 81, 422, 535, 859), (59, 62, 353, 406), (54, 457, 553, 562), (19, 477, 714, 762, 833), (187, 755, 836, 839), (28, 91, 202, 351, 354), (45, 142, 227, 417), (277, 388, 405, 486), (263, 312, 360, 525), (219, 272, 381, 488, 547), (23, 292, 362, 499, 558), (120, 124, 278, 604), (17, 89, 428, 545, 631), (55, 148, 197, 634), (175, 205, 243, 648), (158, 189, 419, 664), (25, 119, 169, 657, 699), (114, 140, 288, 487, 713), (182, 356, 400, 683, 724), (10, 484, 498, 719, 730), (586, 597, 661, 745), (50, 463, 466, 671, 750), (218, 445, 589, 605, 757), (15, 496, 623, 685, 758), (242, 327, 387, 566, 777), (161, 296, 459, 756, 784), (437, 556, 774, 787, 789), (391, 492, 580, 807), (100, 325, 528, 688, 813), (401, 411, 429, 752, 841), (177, 415, 452, 641, 842), (223, 252, 301, 500, 843), (390, 769, 781, 850, 852), (82, 393, 827, 853, 854), (92, 458, 497, 514, 858), (46, 64, 321, 612, 698), (4, 595, 613, 633, 690), (49, 95, 287, 626, 697), (510, 715, 723, 822), (290, 344, 397, 845), (207, 249, 293, 363, 846), (368, 560, 593, 848))

if __name__=='__main__':
 sol=optimize(Path(sys.argv[1]),SEED_GROUPS)
 with open(sys.argv[2],'x')as fp:json.dump(encode(sol),fp)
