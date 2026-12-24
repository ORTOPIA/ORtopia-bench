def balance(d, a):
    q=a['decisions'];w=q['variables'];x={k:{tuple(y['indices']):y['value']for y in a}for k,a in w.items()}
    val=q['objective_value']
    for k,m,g in [('sigma_P','active','p'),('sigma_Q','reactive','q')]:
     for row in w[k]:
      i,t=row['indices']
      z=sum(x[g+'_generator'][(j,t)]for j in d['online']['generators'][t] if d['connections']['generator_bus'][j]==i)-d['loads'][i][m]
      if k=='sigma_Q':z+=x['b'][(i,t)]*x['v'][(i,t)]**2
      for e in d['online']['lines'][t]:
       for side in ('origin','destination'):
        if d['connections']['line_'+side][e]==i:z-=x[g+'_'+side][(e,t)]
      c=d['costs']['imbalance'][i][m]['encoding']['root']['args']
      assert c[0]['args'][0]==0
      wt=1 if t=='0'else 1/len(d['sets']['K'])
      val+=wt*c[1]['args'][0]*(z*z-row['value']**2)
      assert abs(z-row['value'])<1e-7
      row['value']=z
    q['objective_value']=val
    return a
