import numpy as np
import json

def save(path,doc):
    tmp=path.with_suffix(path.suffix+'.pending')
    tmp.write_text(json.dumps(doc,ensure_ascii=False,indent=2,allow_nan=False),encoding='utf8')
    tmp.replace(path)

def csc_model(env,A,cost,sense,rhs,types,ub=None,maximize=False,qobj=None,lb=None):
    import gurobipy as gp
    mat=A.tocsc();mat.sum_duplicates();mat.eliminate_zeros();mat.sort_indices()
    opt={} if ub is None else {'ub':np.asarray(ub,dtype=float)}
    if lb is not None:opt['lb']=np.asarray(lb,dtype=float)
    if qobj is not None:opt['qobj_coo']=qobj
    model=gp.loadModel(env=env,numvars=A.shape[1],numconstrs=A.shape[0],modelsense=-1 if maximize else 1,
        obj=np.asarray(cost,dtype=float),vtype=np.asarray(types,dtype='S1'),sense=np.asarray(sense,dtype='S1'),rhs=np.asarray(rhs,dtype=float),
        constr_csc=(mat.data.astype(float,copy=False),mat.indices.astype('int32',copy=False),mat.indptr.astype('int32',copy=False)),**opt)
    # Count the assembled matrix without converting the whole CSC into another sparse format.
    count=np.zeros(mat.shape[0],dtype='int32')
    for begin in range(0,mat.nnz,500_000):
        np.add.at(count,mat.indices[begin:begin+500_000],1)
    model._assembled_row_counts=dict(linear_rows=int(mat.shape[0]),variables=int(mat.shape[1]),nonzeros=int(mat.nnz),
        empty_rows=int(np.count_nonzero(count==0)),single_variable_rows=int(np.count_nonzero(count==1)),
        rows_with_multiple_variables=int(np.count_nonzero(count>=2)))
    return model

