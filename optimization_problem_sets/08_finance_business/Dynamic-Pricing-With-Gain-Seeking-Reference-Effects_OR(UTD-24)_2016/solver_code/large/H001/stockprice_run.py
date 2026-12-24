from fractions import Fraction as F

import hashlib

import json

import math

import os

from pathlib import Path

import random

import shutil

import signal

import socket

import sys

import time

from zipfile import ZipFile,ZipInfo,ZIP_DEFLATED

import io

import numpy as np



def npz(path,arrays):
    tmp=path.with_suffix('.pending')
    with ZipFile(tmp,'w') as z:
        for name,a in arrays.items():
            b=io.BytesIO();np.lib.format.write_array(b,np.asarray(a),version=(1,0),allow_pickle=False)
            info=ZipInfo(name+'.npy',(1980,1,1,0,0,0));info.create_system=0;info.external_attr=0o600<<16;info.compress_type=ZIP_DEFLATED
            z.writestr(info,b.getvalue())
    os.replace(tmp,path)

def outward(q,s):
    x=float(q)
    if (F(x)-q)*s<0:return math.nextafter(x,math.inf if s>0 else -math.inf)
    return x

