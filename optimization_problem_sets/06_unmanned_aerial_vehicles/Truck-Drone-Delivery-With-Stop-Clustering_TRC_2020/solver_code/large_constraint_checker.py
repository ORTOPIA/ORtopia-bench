
"""Check all JOCR-R constraints, including lifted MTZ pairs, from sparse values."""
import math,re

def check(data,result,spec=None,tolerance=1e-5):
    sol=result['solution']
    if sol['all_unlisted_original_variables']!=0:raise ValueError('Explicit zero default required')
    values=sol['nonzero_original_variables'];par=data['parameters'];loc=data['locations'];n=len(loc);K=par['K'];G=par['G']
    coords=[(float(v['A_l']),float(v['B_l'])) for v in loc]
    F=par['F_l']
    if len(F)!=n or len(set(coords))!=n or any(not math.isfinite(float(f)) or f<0 for f in F):raise ValueError('Complete finite nonnegative range and unique coordinates required')
    x={};y={};u={};g=0.
    for name,value in values.items():
        if isinstance(value,bool) or not math.isfinite(float(value)):raise ValueError('Nonfinite variable '+name)
        value=float(value)
        if name=='g':g=value;continue
        match=re.fullmatch(r'(x|y|u)\[([0-9,]+)\]',name)
        if not match:raise ValueError('Unknown variable '+name)
        fam=match[1];ids=tuple(map(int,match[2].split(',')))
        if fam=='u':
            if len(ids)!=1 or ids[0]<1 or ids[0]>=n:raise ValueError('Unknown order variable')
            u[ids[0]]=value
        else:
            if len(ids)!=2 or not all(0<=i<n for i in ids):raise ValueError('Unknown arc variable')
            if value not in (0.,1.):raise ValueError('Constructive binary variable must be exactly0/1')
            if fam=='y' and ids[0]==ids[1] and value:raise ValueError('Truck self-loop excluded')
            (x if fam=='x' else y)[ids]=value
    if g<0 or g>G or g!=round(g):raise ValueError('7 drone integer domain')
    for i in range(1,n):
        if i not in u or u[i]<1 or u[i]>K-1 or u[i]!=round(u[i]):raise ValueError('12 complete order domains required')
    peak={}
    def test(label,amount):
        amount=float(amount)
        if not math.isfinite(amount):raise ValueError('Nonfinite model residual '+label)
        peak[label]=max(peak.get(label,0.),amount,0.)
        if amount>tolerance:raise ValueError(label+' violation '+str(amount))
    selected={i for i in range(n) if x.get((i,i),0.)==1.};test('2',len(selected)-K);test('5',1-x.get((0,0),0.))
    rows=[0]*n;cols=[0]*n;out=[0]*n;inc=[0]*n;drone=truck=0.
    for (i,j),value in x.items():
        if value:
            test('3',1-x.get((j,j),0.));rows[i]+=1;cols[j]+=1;distance=math.dist(coords[i],coords[j]);test('8',distance-F[i]);drone+=distance
    for i in range(n):test('4',abs(rows[i]-1));test('6',cols[i]-g-1)
    active_y={(i,j) for (i,j),value in y.items() if value}
    for i,j in active_y:
        out[i]+=1;inc[j]+=1;truck+=abs(coords[i][0]-coords[j][0])+abs(coords[i][1]-coords[j][1])
    for i in range(n):test('9',abs(out[i]-x.get((i,i),0.)));test('10',abs(inc[i]-x.get((i,i),0.)))
    # Any pair with y_ij=y_ji=0 is implied by the checked bounded u domains:
    # u_i-u_j <= (K-1)-1=K-2. Evaluate all remaining ordered pairs explicitly.
    relevant={(i,j) for i,j in active_y if i and j}|{(j,i) for i,j in active_y if i and j}
    for i,j in relevant:test('11',u[i]-u[j]+(K-1)*y.get((i,j),0.)+(K-3)*y.get((j,i),0.)-(K-2))
    objective=par['C_D1']*g+2*par['C_D2']*drone+par['C_T']*truck
    test('objective',abs(objective-float(result['objective_value'])))
    return {'passed':True,'complete_for_current_tex':True,'certificate_type':'all_sparse_rows_and_zero_row_domain_proof',
            'row_family_max_violations':peak,'objective_recomputed':objective,'locations_checked':n,
            'mtz_ordered_pairs_explicitly_checked':len(relevant),'mtz_ordered_pairs_certified_by_domain':(n-1)*(n-2)-len(relevant),
            'inactive_MTZ_proof':'For every ordered nondepot pair with both y zero, u_i-u_j<=max(u)-min(u)<=K-2, certified by checking each integer u in[1,K-1]. Every other ordered pair evaluated with exact (K-1,K-3,K-2) coefficients.',
            'inactive_assignment_range_proof':'Every unlisted x/y is exactly0. Inactive activation0<=x_jj uses verified binary domain; inactive range0<=F_i uses every verified nonnegative F_i. Every assignment, cluster count and truck degree computed over all nonzero entries.',
            'all_variable_domains_checked':True,'optimality_claim':False}
