"""Read only authenticated bytes from the published I015 shards."""
from pathlib import Path
from hashlib import sha256, sha1
from zipfile import ZipFile
from io import BytesIO
from fractions import Fraction
import os, json, numpy as np

HERE=Path(__file__).resolve().parent
TASK=json.loads((HERE.parent/'tasks.json').read_bytes())['P0082-real']
S=Path(os.environ.get('I015_SOURCE',TASK['source']))
INPUT='6f7d56219da0e175b4daff674c637bbc5581137c76f8c044f1da95b160724b23'
ARCHIVE='c8f9441bed64bafaa4a8db42fff579ff734a2f0fded16d3782bd0bad589b3921'
BLOBS={'instance.json': '1879d430f7a92ae26424d978ad06fbc822cdd064', 'observations.zip.part0001': 'e9ef5f1b2f24ebe1210fb3d8b0dba367dc9937a5', 'observations.zip.part0002': 'ea640847e1cefde8030b490cae71707d8ca93f24', 'observations.zip.parts.json': '4946f5205e93dc48db860f08fd8b78c052ff2114'}

def check(ok,msg="Input invariant violated"):
    if not ok: raise ValueError(msg)
def open_data():
    def auth(name):
        data=(S/name).read_bytes()
        check(sha1(f'blob {len(data)}'.encode()+b'\0'+data).hexdigest()==BLOBS[name],name)
        return data
    inst=auth('instance.json')
    check(sha256(inst).hexdigest()==INPUT)
    header=json.loads(inst)
    spec=json.loads(auth('observations.zip.parts.json'))
    archive=BytesIO()
    for part in spec['parts']:
        blk=auth(part['name'])
        check(sha256(blk).hexdigest()==part['sha256'] and len(blk)==part['size'])
        archive.write(blk)
    check(sha256(archive.getbuffer()).hexdigest()==spec['sha256']==ARCHIVE and archive.tell()==spec['size'])
    check(Fraction(header['scenario_probability'])*len(header['days'])==1)
    return header,ZipFile(archive),spec
def opening(header,archive):
    rows={}
    for key in sorted(header['days']):
        r=np.loadtxt(BytesIO(archive.read(key+'/opening.tsv')),skiprows=1,dtype=np.int64)
        u=np.loadtxt(BytesIO(archive.read(key+'/opening-docks.tsv')),skiprows=1,dtype=np.int64)
        check(np.array_equal(r[:,0],u[:,0]) and np.all(np.diff(r[:,0])>0) and r[0,0]>0)
        check(len(r)==header['days'][key]['opening_stations'])
        check(np.all(r[:,1:3].sum(axis=0)==header['days'][key]['opening_docked_by_type']))
        rows[key]=np.column_stack([r,np.minimum(u[:,1],r[:,3]-r[:,1]-r[:,2])])
    stations=np.array(sorted(set.intersection(*(set(r[:,0]) for r in rows.values()))),np.int64)
    lookup={key:np.searchsorted(r[:,0],stations) for key,r in rows.items()}
    limits=np.minimum.reduce([r[lookup[key]][:,[1,2,4]] for key,r in rows.items()])
    check(limits.min()>=0)
    return rows,stations,lookup,limits
def events(archive,key,header):
    with ZipFile(BytesIO(archive.read(key+'/events.zip'))) as pack:
        f,s,a,l=(np.frombuffer(pack.read(k),dt) for k,dt in (('flags','u1'),('site_index','<u2'),('active_docks','<u2'),('prior_record_distance','<u4')))
    check(len(f)==len(s)==len(a)==header['days'][key]['events'])
    check(s.max()<=header['days'][key]['opening_stations'] and not ((s==0)&(f&4!=0)).any())
    check(not (f[0]&32))
    return f,s,a,l
