from pathlib import Path
import csv, json, hashlib, zipfile
d=Path(__file__).resolve().parent
def jwrite(name,value):
    (d/name).write_text(json.dumps(value,sort_keys=True,indent=2,allow_nan=False)+'\n')
def loadstate():
    p=d/'upstream/data'
    def table(path):
        with (p/path).open(encoding='utf-8-sig') as f:return list(csv.DictReader(f))
    county=table('opt_model_data/pr_svi_TX_allnorm.csv')
    pops=[r for r in table('county_pops.csv') if r['STNAME']=='TX'][1:]
    grant=next(r for r in table('state_samhsa_grant.csv') if r['State']=='TX')
    times=list(csv.reader((p/'tuples/yearly_tuples_TX.csv').open()))
    init=[int(float(t)) for t in times[18]];population=int(table('pops.csv')[18]['TX']);init[0]=population-sum(init[1:])
    scale=100 if float(times[20][5])<10000 else 1000
    counties=[]
    for a,b in zip(county,pops,strict=True):
        assert int(a['FIPS'])==int(b['fips'])
        counties.append([int(a['FIPS']),a['COUNTY'],int(float(a['n'])),int(b['POPESTIMATE2017']),a['pres_r_norm'],a['RPL_THEMES']])
    assert len(counties)==254 and len({c[0] for c in counties})==254 and min(init)>=0
    return dict(state='TX',county_fields=['FIPS','name','facilities','county_2017_population','normalized_prescribing','social_vulnerability'],counties=counties,quarterly_budget=grant['Quarterly_Budget'],additional_target=int(grant['add']),facility_target=sum(v[2] for v in counties)+int(grant['add']),quarters=9,base_state_counts=init,state_population=population,state_scale=scale,delta='0.25',cost_per_patient=448,min_per_facility=5000,upper_per_facility=10000,budget_unit=100000,state_fixed_rates={'alpha':'0.15','gamma':'0.00744','delta':'0.1','sigma':'0.9'},weights={'death':10,'oud':9,'prescribing':'0.001','SVI':'0.009','population':'0.001','over_target':9 if scale==1000 else 10})
