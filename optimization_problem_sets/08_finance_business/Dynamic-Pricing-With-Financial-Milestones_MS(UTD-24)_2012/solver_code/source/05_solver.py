"""Compute and export a feasible pricing policy and a bound over all nonanticipating policies."""
import argparse
import json
from pathlib import Path
from fractions import Fraction
from hashlib import sha256
from terminal_hjb import propose, verify
from poisson_enclosure import solve
from fluid_bound import propose_and_verify

from tempfile import TemporaryDirectory

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument('--instance',type=Path,required=True)
    parser.add_argument('--output',type=Path,required=True)
    args=parser.parse_args();d=json.loads(args.instance.read_bytes())
    args.output.parent.mkdir(parents=True,exist_ok=True)
    with TemporaryDirectory() as work:
        folder=Path(work)
        if (len(d['beta_1'])==1 and d['zeta'][-1]>d['C']*d['p_bar'] and d['F']=={'family':'uniform'}):
            artifact=folder/'proposal.json'
            propose(args.instance,artifact,512,6)
            cert=verify(args.instance,artifact)
            lo,hi=cert['optimal_value_lower'],cert['optimal_value_upper']
        else:
            artifact=folder/'policy.npz'
            cert=solve(args.instance,artifact,32,16)
            fluid=propose_and_verify(json.loads(args.instance.read_bytes(),parse_float=Fraction))
            fluid.update(instance_id=d['metadata']['instance_id'],input_sha256=sha256(args.instance.read_bytes()).hexdigest())
            dual=folder/'dual.json'
            dual.write_text(json.dumps(fluid,indent=2),encoding='utf8')
            from check_policy_forward import check
            forward=check(args.instance,artifact,dual)
            lo,hi=cert['lower'],str(min(Fraction(cert['upper']),Fraction(fluid['proven_upper'])))
            lo=str(max(Fraction(lo),Fraction(forward['policy_lower'])))
            cert={**cert,'additional_fluid_dual':fluid,'independent_forward_policy_check':forward}
        from publication_check import pack
        embedded=pack(artifact.read_bytes(),'hjb-polynomial-json' if artifact.suffix=='.json' else 'feedback-npz')
        result={'instance_id':d['metadata']['instance_id'],'status':'certified_global_interval',
                'objective':{'lower':lo,'upper':hi},'absolute_gap_upper':str(Fraction(hi)-Fraction(lo)),
                'policy':embedded,'certificate':cert}
    args.output.write_text(json.dumps(result,indent=2),encoding='utf8')

if __name__=='__main__':main()
