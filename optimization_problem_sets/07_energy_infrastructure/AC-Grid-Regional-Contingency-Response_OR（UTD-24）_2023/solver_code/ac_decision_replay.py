"""Select a native solution pool vector that passes the original AC equations."""
from array import array
import json
import math
import hashlib


class OriginalPositions:
    """Store native positions in the original equation evaluator's deterministic order."""
    def __init__(self,data,coordinates,angles,project):
        import gzip
        import tempfile
        self.iis_names=tempfile.TemporaryFile()
        with gzip.GzipFile(fileobj=self.iis_names,mode='wb',compresslevel=1) as names:
            for expected,(key,var) in enumerate(coordinates.items()):
                if expected!=var.index:raise ValueError('Native variable creation order changed')
                names.write(key.encode('ascii')+b'\n')
        self.positions=array('i')
        self.angles=[(co.index,si.index,reference) for _,co,si,reference in angles]
        self.segment_sums=array('i')
        angle_ids={json.dumps(label,separators=(',',':'),ensure_ascii=True):-i-1 for i,(label,*_) in enumerate(angles)}
        digest=hashlib.sha256()
        positions=self.positions
        angle_count=len(self.angles)
        sums=self.segment_sums
        class Record:
            def __getitem__(self,key):
                digest.update(key.encode('ascii')+b'\n')
                var=coordinates.get(key)
                if var is not None:
                    positions.append(var.index)
                elif key in angle_ids:
                    positions.append(angle_ids[key])
                else:
                    label=json.loads(key);family=label[-2]
                    if family not in ('sigma_bus_P+','sigma_bus_P-','sigma_bus_Q+','sigma_bus_Q-','sigma_line_S','sigma_transformer_S'):
                        raise KeyError(key)
                    positions.append(-1-angle_count-len(sums)//3)
                    for part in (1,2,3):
                        field=label[:-2]+[family+'_segment',label[-1],part]
                        sums.append(coordinates[json.dumps(field,separators=(',',':'),ensure_ascii=True)].index)
                return 0.
        project(data,dict(variables=Record(),objective_value=0.))
        self.signature=digest.digest()
        coordinates.clear()
        angles.clear()

    def iis_bound_labels(self,model):
        import gzip
        self.iis_names.seek(0)
        out=[]
        with gzip.GzipFile(fileobj=self.iis_names,mode='rb') as names:
            for var,name in zip(model.getVars(),names):
                if var.IISLB or var.IISUB:
                    out.append(dict(variable=name.decode('ascii').rstrip('\n'),lower=bool(var.IISLB),upper=bool(var.IISUB)))
        return out

    def release_materialized(self,data):
        # Per-outage materialized coefficients are only needed again during physical replay.
        # The native model already owns every numerical coefficient used during optimization.
        import pickle,tempfile
        self.network=tempfile.TemporaryFile()
        pickle.dump(data.pop('derived'),self.network,protocol=pickle.HIGHEST_PROTOCOL)
        data.get('metadata',{}).pop('generation_validation',None)
    def restore_materialized(self,data):
        if hasattr(self,'network') and 'derived' not in data:
            import pickle
            self.network.seek(0)
            data['derived']=pickle.load(self.network)
            self.network.close()

    def reader(self,amounts):
        digest=hashlib.sha256()
        locations=self.positions
        angles=self.angles
        sums=self.segment_sums
        class Values:
            count=0
            def __getitem__(self,key):
                digest.update(key.encode('ascii')+b'\n')
                index=locations[self.count];self.count+=1
                if index>=0:return amounts[index]
                offset=-index-1
                if offset>=len(angles):
                    i=3*(offset-len(angles))
                    return amounts[sums[i]]+amounts[sums[i+1]]+amounts[sums[i+2]]
                co,si,reference=angles[offset]
                return 0. if reference else math.atan2(amounts[si],amounts[co])
        values=Values()
        def verify():
            if values.count!=len(locations) or digest.digest()!=self.signature:
                raise ValueError('Native-to-original projection changed lookup order')
        return values,verify


def compact_decisions(data,witness):
    values={}
    def put(label,value):
        if value!=0:values[json.dumps(label,separators=(',',':'),ensure_ascii=True)]=float(value)
    for k in [None,*data['derived']['sets']['K']]:
        label=['base'] if k is None else ['contingency',k]
        state=witness['base'] if k is None else witness['contingencies'][k]
        if k is not None:put(label+['Delta'],state['Delta'])
        put(label+['c_sigma'],state['c_sigma'])
        for family,original in [('b','b_CS'),('v','v'),('theta','theta'),('p','p'),('q','q')]:
            for key,v in state[family].items():put(label+[original,key],v)
        for node,families in state['bus_slacks'].items():
            for kind,cell in families.items():
                name='sigma_bus_'+kind
                put(label+[name,node],cell['aggregate'])
                for i,x in enumerate(cell['segments'],1):put(label+[name+'_segment',node,i],x)
        for kind in ('line','transformer'):
            for key,flow in state['flow'][kind].items():
                for side,x in flow.items():put(label+[kind+'_'+side,key],x)
            for key,cell in state['branch_slacks'][kind].items():
                name='sigma_'+kind+'_S';put(label+[name,key],cell['aggregate'])
                for i,x in enumerate(cell['segments'],1):put(label+[name+'_segment',key,i],x)
    for g,cost in witness['cost'].items():
        put(['base','c',g],cost['c'])
        for i,x in enumerate(cost['weights'],1):put(['base','t',g,i],x)
    return values


def audited_pool(data,model,coordinates,angles,project,check,checkpoint=None):
    from ac_penalty_math import assemble_witness
    enc='original_ac_values_default_zero_v1'
    if isinstance(coordinates,OriginalPositions):coordinates.restore_materialized(data)
    failures=[]
    for number in range(model.SolCount if checkpoint is None else 1):
        if checkpoint is not None:
            amounts,obj=checkpoint
        else:
            model.Params.SolutionNumber=number
            amounts=array('d',model.getAttr('X' if number==0 else 'PoolNX'))
            obj=float(model.ObjVal if number==0 else model.PoolNObjVal)
        angular={json.dumps(label,separators=(',',':'),ensure_ascii=True):0. if fixed else
                 math.atan2(amounts[si.index],amounts[co.index]) for label,co,si,fixed in angles}
        class NativeValues:
            def __getitem__(self,key):
                var=coordinates.get(key)
                return amounts[var.index] if var is not None else angular[key]
        compact={}
        if isinstance(coordinates,OriginalPositions):
            values,verify=coordinates.reader(amounts)
            witness=project(data,dict(variables=values,objective_value=obj),compact)
            verify()
        else:
            witness=project(data,dict(variables=NativeValues(),objective_value=obj),compact)
        audit=check(data,witness,tolerance=1e-6,enforce_generation_provenance=False)
        error=abs(audit['original_objective']-obj)
        if audit['passed'] and error<=1e-7:
            return compact,obj,audit,dict(pool_index=number,native_objective=obj,dependent_fields_recomputed=False)
        failures.append(dict(pool_index=number,raw_replay_passed=audit['passed'],raw_objective_difference=error))
        def physical(s):
            return {k:s[k] for k in ('v','theta','b','p','q','Delta')}
        core=dict(base=physical(witness['base']),contingencies={k:physical(s) for k,s in witness['contingencies'].items()})
        del witness,compact,amounts,angular
        try:
            corrected=assemble_witness(data,core)
        except ValueError:
            continue
        candidate=dict(variables=compact_decisions(data,corrected),objective_value=corrected['objective'],decision_encoding=enc)
        del corrected
        replay=project(data,candidate)
        audit=check(data,replay,tolerance=1e-6,enforce_generation_provenance=False)
        if audit['passed'] and abs(audit['original_objective']-candidate['objective_value'])<=1e-7:
            return candidate['variables'],candidate['objective_value'],audit,dict(pool_index=number,native_objective=obj,
                dependent_fields_recomputed=True,physical_controls='Native bus voltage, phase, shunt, generator P/Q and common outage response retained.',
                recomputed_fields='Exact AC terminal flows, balance and rating slacks, piecewise cost weights, penalties and original objective.',attempts=failures)
    raise ValueError('No native solution pool vector passed the original-model checks: '+str(failures))

class CurrentNativeIncumbent:
    """Immediately spool each improving incumbent from this optimize call in native order."""
    def __init__(self):
        self.file=None
        self.objective=float('inf')
        self.count=0
        self.bound=None
    def capture(self,native):
        from gurobipy import GRB
        import tempfile
        value=float(native.cbGet(GRB.Callback.MIPSOL_OBJ))
        if not math.isfinite(value) or value>=self.objective:return
        variables=native.getVars()
        fd=tempfile.TemporaryFile()
        try:
            for start in range(0,len(variables),32768):
                array('d',native.cbGetSolution(variables[start:start+32768])).tofile(fd)
            fd.flush()
        except BaseException:
            fd.close()
            raise
        if self.file is not None:self.file.close()
        self.file=fd;self.objective=value;self.count+=1;self.length=len(variables)
        b=float(native.cbGet(GRB.Callback.MIPSOL_OBJBND))
        self.bound=b if math.isfinite(b) and abs(b)<1e90 else None
    def read(self):
        values=array('d')
        self.file.seek(0);values.fromfile(self.file,self.length)
        return values,self.objective
