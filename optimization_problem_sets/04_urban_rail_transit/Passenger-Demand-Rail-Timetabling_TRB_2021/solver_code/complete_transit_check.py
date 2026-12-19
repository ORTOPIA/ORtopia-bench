"""Independent complete-event replay of candidate passenger decisions and timetable."""
import math,heapq
from fractions import Fraction

def exact_ceil_product(n,ratio):
    q=Fraction(str(ratio))*int(n)
    return -(-q.numerator//q.denominator)
def exact_floor_product(n,ratio):
    q=Fraction(str(ratio))*int(n)
    return q.numerator//q.denominator

def validate_data(d):
    def integer(v):return isinstance(v,(int,float)) and math.isfinite(v) and v==int(v)
    lines=d['lines'];T=d['intervals']
    if not integer(T) or T<1:raise ValueError('Positive integer horizon required')
    if not all(math.isfinite(float(d[k])) and float(d[k])>=0 for k in ['tau','epsilon','mu']) or d['tau']<=0:raise ValueError('Invalid objective/time parameters')
    if not d['scenarios'] or abs(sum(s['probability'] for s in d['scenarios'])-1)>1e-10:raise ValueError('Scenario probabilities must sum to one')
    for l,line in enumerate(lines):
        n=len(line['offset'])
        if n!=len(line['dwell']) or n<1:raise ValueError('Invalid visits')
        if not all(math.isfinite(float(v)) for v in line['offset']+line['dwell']):raise ValueError('Nonfinite visit times')
        if any(v<0 for v in line['dwell']) or any(line['offset'][i]-line['dwell'][i]<line['offset'][i-1] for i in range(1,n)):raise ValueError('Visits must preserve train event chronology')
        if not all(integer(line[k]) for k in ['capacity','min_services','max_services','min_headway','max_headway']):raise ValueError('Integer timetable/capacity data required')
        if not 0<line['min_services']<=line['max_services'] or not 0<line['min_headway']<=line['max_headway'] or line['capacity']<0:raise ValueError('Invalid timetable bounds')
        if not math.isfinite(float(line['service_cost'])) or line['service_cost']<0:raise ValueError('Invalid service cost')
        for s in d['scenarios']:
            if not math.isfinite(s['probability']) or s['probability']<0:raise ValueError('Invalid scenario probability')
            if len(s['arrivals'][l])!=n or len(s['alighting'][l])!=n:raise ValueError('Missing visit demand')
            for series in s['arrivals'][l]:
                if len(series)!=T or any(not integer(p) or p<0 for p in series):raise ValueError('Invalid arrival counts')
            if any(not math.isfinite(a) or not 0<=a<=1 for a in s['alighting'][l]):raise ValueError('Invalid alighting ratio')
            if s['alighting'][l][-1]!=1 or any(s['arrivals'][l][-1]):raise ValueError('Terminal alighting/arrivals violate model data domain')
    fractions={}
    for tr in d['transfers']:
        l,i,j,h=tr['from_line'],tr['from_station'],tr['to_line'],tr['to_station']
        if not (0<=l<len(lines) and 0<=j<len(lines) and 0<=i<len(lines[l]['offset']) and 0<=h<len(lines[j]['offset'])):raise ValueError('Invalid transfer endpoints')
        if not math.isfinite(tr['ratio']) or not 0<=tr['ratio']<=1 or not math.isfinite(tr['walk']) or tr['walk']<0:raise ValueError('Invalid transfer ratio/walk')
        fractions[l,i]=fractions.get((l,i),Fraction(0))+Fraction(str(tr['ratio']))
    if any(r>1 for r in fractions.values()):raise ValueError('Outgoing transfer fractions exceed one')

def check_solution(d,r,tol=1e-5):
    issues=[];event_checks=0;scenario_reports=[]
    def require(ok,label):
        if not ok:raise ValueError(label)
    def equal(actual,expected,label):
        require(isinstance(actual,(int,float)) and math.isfinite(actual) and abs(actual-expected)<=tol,label)
    def count(value,label):
        require(isinstance(value,(int,float)) and math.isfinite(value) and value>=0 and value==int(value),label)
        return int(value)
    try:
        validate_data(d);plans=r['departure_indices'];lines=d['lines'];T=d['intervals'];require(len(plans)==len(lines),'all line timetables')
        for l,(line,plan) in enumerate(zip(lines,plans)):
            require(line['min_services']<=len(plan)<=line['max_services'],'service count bounds')
            for t in plan:require(count(t,'integer departure domain')>=1 and t<=T,'departure horizon')
            gaps=[plan[0]]+[b-a for a,b in zip(plan,plan[1:])]
            require(all(line['min_headway']<=g<=line['max_headway'] for g in gaps),'first departure/interdeparture headway')
        supplied=r['scenarios'];require(len(supplied)==len(d['scenarios']),'all demand scenarios')
        expected_wait=0.
        for s,rec in zip(d['scenarios'],supplied):
            require(rec['scenario']==s['id'],'scenario identity');equal(rec['probability'],s['probability'],'scenario probability')
            records={};expected_keys=set();events=[];serial=0
            for row in rec['events']:
                key=(row['event'],row['line'],row['train'],row['station']);require(key not in records,'duplicate passenger decision');records[key]=row
            q=[[0]*len(line['offset']) for line in lines];on={};external=exited=in_transit=boardings=peak=0;waiting=0.;final_sample=0
            def push(t,priority,kind,args):
                nonlocal serial
                serial+=1;heapq.heappush(events,(t,priority,serial,kind,args))
            for l,line in enumerate(lines):
                for i,off in enumerate(line['offset']):
                    for tt,p in enumerate(s['arrivals'][l][i],1):
                        if p:push(tt+off,1,'external',(l,i,p))
                        push(tt+off,4,'sample',(l,i,tt))
                for k,t in enumerate(plans[l]):
                    on[l,k]=0
                    for i,off in enumerate(line['offset']):
                        push(t+off-line['dwell'][i],0,'alight',(l,k,i));push(t+off,3,'board',(l,k,i))
                        expected_keys.update([('alight',l,k,i),('board',l,k,i)])
            require(set(records)==expected_keys,'complete active passenger variables, no inactive extras')
            while events:
                t,_,_,kind,args=heapq.heappop(events);event_checks+=1
                if kind=='external':
                    l,i,n=args;q[l][i]+=n;external+=n
                elif kind=='transfer':
                    l,i,n=args;q[l][i]+=n;in_transit-=n
                elif kind in ['alight','board']:
                    l,k,i=args;row=records[kind,l,k,i];equal(row['time'],t,'event time and transfer convention');cap=lines[l]['capacity']
                    if kind=='alight':
                        equal(row['before'],on[l,k],'prealighting load');al=count(row['alight'],'integer alighting')
                        require(al==exact_ceil_product(on[l,k],s['alighting'][l][i]) and al<=on[l,k],'exact rounded alighting equation')
                        on[l,k]-=al;transfers=0
                        for tr in d['transfers']:
                            if tr['from_line']==l and tr['from_station']==i:
                                n=exact_floor_product(al,tr['ratio']);transfers+=n;in_transit+=n
                                push(t+tr['walk'],2,'transfer',(tr['to_line'],tr['to_station'],n))
                        equal(row['transfer'],transfers,'exact rounded transfer equations');exited+=al-transfers;equal(row['after'],on[l,k],'postalighting load')
                    else:
                        equal(row['queue_before'],q[l][i],'preboarding queue');b=count(row['board'],'integer boarding')
                        require(b<=q[l][i] and b<=cap-on[l,k],'available passengers and train capacity')
                        q[l][i]-=b;on[l,k]+=b;boardings+=b;peak=max(peak,on[l,k])
                        equal(row['queue_after'],q[l][i],'queue update');equal(row['onboard'],on[l,k],'onboard load update')
                    require(0<=on[l,k]<=cap,'load capacity domain')
                else:
                    l,i,tt=args
                    if tt<T:waiting+=d['tau']*q[l][i]
                    else:final_sample+=q[l][i]
                require(all(v>=0 for qs in q for v in qs) and in_transit>=0,'queue and transfer domains')
                require(external==exited+sum(map(sum,q))+sum(on.values())+in_transit,'conservation at every event')
            eventual=sum(map(sum,q));late=eventual-final_sample;require(late>=0,'late-transfer boundary completion');require(sum(on.values())==0 and in_transit==0,'all terminal alighting and transfer arrivals processed')
            pwt=.5*d['tau']*external+waiting+d['epsilon']*(final_sample+late)
            for key,value in [('external_passengers',external),('exited_passengers',exited),('remaining_waiting',eventual),('late_transfer_waiting',late),('onboard_at_end',0),('boardings_including_transfers',boardings),('penalized_waiting_minutes',pwt),('peak_train_load',peak)]:equal(rec[key],value,key)
            require(rec['final_queues']==q,'every final queue value');expected_wait+=s['probability']*pwt
            scenario_reports.append({'scenario':s['id'],'passed':True,'passenger_decisions':len(records),'external_passengers':external})
        cost=sum(len(plan)*line['service_cost'] for plan,line in zip(plans,lines));obj=cost+d['mu']*expected_wait
        equal(r['service_cost'],cost,'service objective');equal(r['expected_penalized_waiting_minutes'],expected_wait,'expected waiting objective');equal(r['objective_value'],obj,'total objective')
        return {'passed':True,'all_tex_groups_checked':True,'event_checks':event_checks,'scenarios':scenario_reports,'objective_recomputed':obj,'integer_rounding':'exact rational arithmetic from decimal input fractions','tolerance':tol}
    except (KeyError,ValueError,TypeError,IndexError,OverflowError) as exc:
        return {'passed':False,'all_tex_groups_checked':False,'event_checks':event_checks,'issues':[str(exc)]}
