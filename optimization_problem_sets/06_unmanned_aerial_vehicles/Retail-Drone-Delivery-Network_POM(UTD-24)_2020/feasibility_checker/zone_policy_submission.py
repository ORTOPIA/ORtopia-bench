"""Check the three original circular-service policies and their uniquely defined zone times."""
import math

import numpy as np


def check_policy(data, candidate, model):
    from classic import ProtocolError

    def scalar(value):
        if type(value) not in (int,float) or not math.isfinite(value):
            raise ProtocolError('Every original service policy and the stated profit must be finite numbers.', category='format_error')
        return value

    policy=candidate.get('solution')
    if type(policy) is not dict or set(policy)!={'n','omega','beta'}:
        raise ProtocolError('The original service policy requires n, omega and beta.',category='format_error')
    n,speed,width=(scalar(policy[name]) for name in ('n','omega','beta'))
    if min(n,speed,width)<0 or n*width>math.pi+1e-7:
        return dict(passed=False,violations=['Nonnegative centre scale, speed, arc width or original coverage bound'])
    # Verify any stated profit independently. The operating profit equals
    # zero on the original zero-service boundary.
    A,B,_,_,index=model.promise_constants(data)
    inactive=min(n,speed,width)==0
    times=np.zeros_like(index) if inactive else index*(width/(speed*data['M']))
    expected=-data['k']*n*n
    if not inactive:
        expected+=n*(A*math.sqrt(width*speed)-B*math.sqrt(speed**5*width**3))
    objective=scalar(candidate['objective']) if 'objective' in candidate else expected
    if 'objective_value' in candidate:
        stated=scalar(candidate['objective_value'])
        if 'objective' in candidate and stated!=objective:
            raise ProtocolError('Conflicting objective values.', category='format_error')
        objective=stated
    # Keep every explicitly supplied service coordinate. The source solver's
    # full native output may include the original map of promised times.
    explicit=candidate.get('promised_times')
    if 'promised_times' in candidate:
        if type(explicit) is not dict or len(explicit)!=len(index):
            raise ProtocolError('Expected one stated time for every delivery zone.',category='format_error')
        try:
            times=np.fromiter((scalar(explicit[str(i)]) for i in range(1,len(index)+1)),dtype=float,count=len(index))
        except KeyError as exc:
            raise ProtocolError('Missing delivery zone in the stated times.',category='format_error') from exc
    if 'zone_time_primal' in candidate:
        try:
            point=candidate['zone_time_primal'];coordinates=model.promise_unpack(point,len(index)+3)
        except (TypeError,ValueError,model.zlib.error) as exc:
            raise ProtocolError('Invalid explicit zone vector.',category='format_error') from exc
        if np.max(np.abs(coordinates[:3]-[n,speed,width]))>1e-7 or (explicit is not None and np.max(np.abs(coordinates[3:]-times))>1e-7):
            return dict(passed=False,violations=['Conflicting named and packed service decisions'])
    else:
        point=model.promise_pack(np.r_[n,speed,width,times])
    result=model.check_promises(data,dict(zone_time_primal=point,objective=objective))
    reconstructed=explicit is None and 'zone_time_primal' not in candidate
    result['auxiliary_reconstruction']=reconstructed
    result['reconstructed_zone_times']=len(index) if reconstructed else 0
    return result
