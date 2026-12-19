"""Read complete original truck and drone variable names, irrespective of JSON order."""
import base64
import itertools
import math
import zlib

import numpy as np


def coordinate_names(data):
    trucks,customers,drones,air,nodes=(data[k] for k in ('K_v','Z','K_d','Z_d','V'))
    yield from (f'x[{k},{i},{j}]' for k in trucks for i,j in data['A'])
    for field,axes in (('y',(trucks,drones)),('h',(trucks,customers)),('u',(customers,air)),
                       ('z',(customers,air)),('omega',(trucks,customers)),('a',(nodes,)),('phi',(customers,))):
        for indices in itertools.product(*axes):
            yield field+'['+','.join(map(str,indices))+']'


def named_plan(data,submission):
    choices=[field for field in ('decision_values','variables') if field in submission]
    if len(choices)>1 or 'truck_drone_primal' in submission:
        raise ValueError('Ambiguous truck decision representation')
    if choices and not submission.keys()<={choices[0],'objective','objective_value','status'}:
        raise ValueError('Unrecognized fields alongside named truck variables')
    named=submission[choices[0]] if choices else submission
    if not isinstance(named,dict):
        raise ValueError('Expected a mapping keyed by original variable names')
    trucks,customers,drones,air,nodes=(len(data[k]) for k in ('K_v','Z','K_d','Z_d','V'))
    arcs=len(data['A']);nx=trucks*arcs
    size=nx+trucks*drones+2*trucks*customers+2*customers*air+nodes+customers
    extra=0 if choices else sum(field in submission for field in ('objective','objective_value'))
    if len(named)!=size+extra:
        raise ValueError('Submission must contain every truck, drone, flow, load and time coordinate')
    # Use the full physical key domain to recognize vehicle-last exports.
    # The official vehicle-first convention has priority for existing callers.
    def vehicle_last(label):
        family, body = label[:-1].split('[', 1)
        axes = body.split(',')
        if family in ('x', 'y', 'h', 'omega'):
            axes = axes[1:] + axes[:1]
        return family + '[' + ','.join(axes) + ']'
    def original(label):
        return label
    key = original
    if not all(label in named for label in coordinate_names(data)):
        if not all(vehicle_last(label) in named for label in coordinate_names(data)):
            raise ValueError('Missing truck coordinates in both supported index orders')
        key = vehicle_last
    def numbers():
        for label in coordinate_names(data):
            name = key(label)
            if name not in named:
                raise ValueError('Missing original truck coordinate '+name)
            value=named[name]
            if type(value) not in (int,float) or not math.isfinite(value):
                raise ValueError('Expected a finite numeric value for '+name)
            yield value
    values=np.fromiter(numbers(),dtype='<f8',count=size)
    travel=np.array([data['t_v'][str(i)][str(j)] for i,j in data['A']])
    objective=float(values[:nx].reshape(trucks,arcs).sum(axis=0)@travel+values[-customers:].sum())
    for field in ('objective','objective_value'):
        if field in submission:
            v=submission[field]
            if type(v) not in (int,float) or not math.isfinite(v) or abs(objective-v)>1e-5:
                raise ValueError('Reported objective disagrees with submitted truck routes and stop durations')
    return dict(truck_drone_primal=base64.b64encode(zlib.compress(values.tobytes())).decode(),objective=objective)
