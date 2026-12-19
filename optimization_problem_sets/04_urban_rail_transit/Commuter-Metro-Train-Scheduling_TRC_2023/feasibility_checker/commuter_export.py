"""Translate submitted commuter timetables while checking redundant decision fields."""
def normalize_timetable(data, submission):
    import numpy as np
    import commuter_phase_plan as phase
    actions = submission.get("decisions", submission)
    if not isinstance(actions, dict) or "trains" not in actions:
        return submission
    rows = actions["trains"]
    model = data["completed_model"]
    durations = model["durations"]
    nsec = len(durations)
    objective = submission.get("objective_value", actions.get("objective"))
    def require(condition, message):
        if not condition:
            raise ValueError(message)
    def pick(record, *names):
        fields = [record[name] for name in names if name in record]
        require(fields and all(v == fields[0] for v in fields), "missing or conflicting " + "/".join(names))
        return fields[0]
    require(actions["objective"] == objective, "conflicting timetable objectives")
    base = min(row["direction"] for row in rows)
    require(base in (0, 1) and {row["direction"] - base for row in rows} == set(range(len(model["directions"]))), "invalid direction index")
    trains = []
    by_id = {}
    for row in rows:
        direction = row["direction"] - base
        train_id = row["train_id"]
        key = (direction, train_id)
        require(key not in by_id, f"duplicate train {key}")
        departure = pick(row, "departure", "departure_time")
        arrival = pick(row, "arrival", "arrival_time")
        through = pick(row, "through", "is_through")
        require(through in (0,1), f"invalid service type at {key}")
        sections = row["sections"]
        require(len(sections) == nsec, f"incomplete sections at {key}")
        times = [s["t"] for s in sections] + [arrival]
        require(times[0] == departure, f"conflicting departure at {key}")
        profiles = []
        for j,s in enumerate(sections):
            require(pick(s, "section", "section_id") == j + base, f"train {key} uses section {pick(s, 'section', 'section_id')} at position {j}; the registered instance requires {j + base}")
            if "t_exit" in s:
                require(s["t_exit"] == times[j+1], f"conflicting exit time at {key}, {j}")
            vin,vc,vo = pick(s,"v_entry","v_in"),s["v_cruise"],pick(s,"v_exit","v_out")
            if "iota" in s or "speed_flags" in s:
                flags = [int(vin<=vc),int(vin==vc),int(vin>=vc),int(vc<=vo),int(vc==vo),int(vc>=vo)]
                require(pick(s,"iota","speed_flags")==flags, f"speed indicators at {key}, section {j}")
            profiles.append(dict(section=j, duration=durations[j], length=model["lengths"][j], v_in=vin,v_cru=vc,v_out=vo,
                                 acceleration=pick(s,"a","acceleration"), deceleration=pick(s,"b","d","braking_acceleration"),t_bc=s["t_bc"],t_ec=s["t_ec"]))
        service = "through" if through else "common"
        require(row.get("type",service) == service, f"conflicting service type at {key}")
        train = dict(direction=direction,id=train_id,type=service,times=times,speed_profiles=profiles)
        trains.append(train)
        by_id[key]=(row,train)
    sorted_trains=sorted(trains,key=lambda x:(x["direction"],x["times"][0],x["id"]))
    id_groups={}
    for di,tid in by_id:
        id_groups.setdefault(tid,[]).append(di)
    links=[]
    for link in actions["consecutive_order_links"]:
        pred=pick(link,"from_train_id","predecessor")
        succ=pick(link,"to_train_id","successor")
        if "direction" in link:
            di=link["direction"]-base
        else:
            intersection=set(id_groups[pred]) & set(id_groups[succ])
            require(len(intersection)==1,"ambiguous link direction")
            di=intersection.pop()
        require(link.get("x",1)==1 and (di,pred) in by_id and (di,succ) in by_id,"invalid selected train link")
        links.append((di,pred,succ))
    expected_links=set()
    for di,counts in enumerate(model["directions"]):
        group=[x for x in sorted_trains if x["direction"]==di]
        require(len(group)==sum(counts.values()), f"wrong train count in direction {di}")
        for j,train in enumerate(group):
            row=by_id[di,train["id"]][0]
            if j+1<len(group):
                expected_links.add((di,train["id"],group[j+1]["id"]))
            downstream=sum(x["type"]=="through" for x in group[j+1:j+3])
            if "B" in row or "subsequent_through_count" in row:
                require(pick(row,"B","subsequent_through_count")==downstream,f"successor type count at train {train['id']}")
            for sec in row["sections"]:
                for flag in sec.get("lambda",[]):
                    other=by_id[di,flag["other_train_id"]][1]
                    require(flag["value"]==int(train["times"][0]<other["times"][0]),f"reported order at train {train['id']}")
            for check in row.get("safety_checks",[]):
                other=by_id[di,check["other_train_id"]][1]
                s=check["following_section"]-base
                k=check["check_section"]-base
                end=train["times"][k+1]
                a=int(end>=other["times"][s])
                b=int(end<=other["times"][s+1])
                z=a*b*int(train["times"][0]<other["times"][0])
                require((a,b,z)==(check["m"],check["n"],check["zeta"]),f"submitted safety indicators at train {train['id']}, section {s}")
    require(len(links)==len(set(links)) and set(links)==expected_links,"submitted direct successors disagree with timetable")
    if data.get("commuter_calendar_encoding")!="independent_train_phase_switches_v1":
        return dict(trains=trains,consecutive_order_links=links,objective=objective)
    offsets=np.r_[0,np.cumsum(durations)]
    ts=np.asarray([tr["times"] for tr in sorted_trains])
    require(np.max(abs(ts-ts[:,0,None]-offsets))<=1e-6,"submitted section times differ from exact running times")
    def column(name):
        return np.asarray([[s[name] for s in tr["speed_profiles"]] for tr in sorted_trains])
    vi,vo=column("v_in"),column("v_out")
    require(np.max(abs(vi[:,1:]-vo[:,:-1]))<=1e-6,"submitted speed discontinuity between sections")
    z=dict(origin_departure=ts[:,0],through=[int(tr["type"]=="through") for tr in sorted_trains],
           acceleration_seconds=column("t_bc")-ts[:,:-1],braking_seconds=ts[:,1:]-column("t_ec"),
           station_speed=np.column_stack((vi,vo[:,-1])),cruise_speed=column("v_cru"),
           acceleration=column("acceleration"),deceleration=column("deceleration"))
    return dict(objective_value=objective,decision_values=dict(encoding="three_phase_train_calendar_v1",**{k:phase.pack(v) for k,v in z.items()}))
