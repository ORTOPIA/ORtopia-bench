"""Generate fresh model-dependent probes for the 69 late case families.

A record describes a test point, never a judgment. The only negative route is
a Lean proof against the current pair, on a gold-admitted input. No old model,
submitted decision or archival proof outcome is read here. Inputs are built
from immutable local data according to the public reference record shape.
"""

import re
from . import indices, field_trials_analytic, field_trials_operations
from .r10lib import instances

# Perturb physical data while retaining the structural pattern of the witness.
# The admission and feasibility theorems are re-elaborated for the new numbers.
_VARIANTS = {
    "P0123": ("operatingWeight := 1", "operatingWeight := 3"),
    "P0215": ("composition := fun _ _ _ _ _ => 2", "composition := fun _ _ _ _ _ => 4"),
    "P0270": ("bigM := 100", "bigM := 120"),
    "P0475": ("g.val = 1 then 2 else 0", "g.val = 1 then 3 else 0"),
    "P0502": ("i.val = 1 then 1 else 0", "i.val = 1 then 3 else 0"),
}


def _variation(pid):
    old, new = _VARIANTS[pid]
    src = indices._CASES[pid]
    if src.count(old) != 1:
        raise ValueError("Index trial profile changed")
    src = src.replace(old, new)
    # Recheck the case-specific refutation with the changed field values.
    # A tactic failure falls through to the independent generic solver.
    named = "noMatchingPlan" if pid in ("P0123", "P0270") else "differentCost"
    tactic = src.split("theorem " + named + " ", 1)[1].split("theorem indexSeparation", 1)[0]
    body = tactic.split(":= by", 1)[1].strip().splitlines()
    body = "\n    ".join(t[2:] if t.startswith("  ") else t for t in body)
    if named == "differentCost":
        body = "revert hv\n    " + body
    # Isolate the constructor, legal-input proof and reference solution.
    # Even a new objective or arbitrary extra private decisions are tested below.
    src = re.split(r"(?m)^theorem (?:differentCost|noMatchingPlan) ", src)[0]
    aux = {
        "P0123": "saving, whenAt, clock, bit, Train, Station, Scenario",
        "P0215": "bit, objective, penaltyCost, arrivals",
        "P0270": "atStop, v, Bus, Stop, Trip, initial, station, firstStop, board, exits, bit",
        "P0475": "c, profit",
        "P0502": "max_def",
    }[pid]
    defs = (
        "gold, WholeReference.model, submitted, d, x, p, Fin.sum_univ_one, Fin.sum_univ_two, Fin.forall_fin_succ, Fin.val_succ, Fin.le_def, max_def, "
        + aux
    )
    return f"""
namespace Test6
{src}
def trial : Option (Σ q : GParam, {{v : GInput q // (gold q).accepts v}}) :=
  some ⟨p,d,indexAdmitted⟩
def separate : Pilot.Finding (∀ q, PlanGraph.Equivalent (gold q) (submitted q)) := by
  first
  | ortopia_try 65000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible ?_ (eqv p)
    rintro ⟨y,hf,_,_⟩
    exact hf
  | ortopia_try 900000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible ?_ (eqv p)
    rintro ⟨y,hf,same,hv⟩
    {body}
  | ortopia_try 850000 =>
    apply Pilot.Finding.different
    intro eqv
    refine PlanGraph.refOnly (a:=gold p) (b:=submitted p) d x indexAdmitted indexFeasible ?_ (eqv p)
    rintro ⟨y,hy,hp,hv⟩
    solve
    | exact hy
    | norm_num [{defs}] at hv
    | change y = x at hp
      subst y
      solve
      | norm_num [{defs}] at hv
      | norm_num [{defs}] at hy
      | have h := congrFun hv 0
        norm_num [{defs}] at h
    | change y.1 = x at hp
      norm_num [hp,{defs}] at hy hv <;> try linarith
    | norm_num [{defs}] at hy hp hv <;> try linarith
  | exact .unknown
end Test6
#print axioms Test6.trial
#print axioms Test6.indexFeasible
#print axioms Test6.separate
#reduce Test6.trial.isSome
#reduce Test6.separate.status
"""


_SYMBOLIC = {
    "P0485": (
        """  have hclasses : 0 < p.classes := hd.1.1
  have hlimit : 0 ≤ d.limit := hd.1.2.1
  have hprob : MeasureTheory.IsProbabilityMeasure d.law := hd.2.1
  have hservice : ∀ i, 0 < d.service i := fun i => (hd.1.2.2.1 i).2.1
  have hlead : ∀ i, 0 ≤ d.lead i := fun i => (hd.1.2.2.1 i).1
  have hnoise : ∀ t : ℝ, 0 ≤ t → Measurable (fun w => d.noise w t) := hd.2.2.1""",
        "hclasses, hlimit, hprob, hservice, hlead, hnoise",
        "WorkloadDiffusionScopes.model",
    ),
    "P0486": (
        """  have hhorizon : 0 < d.horizon := hd.1
  have hcapacity : 0 ≤ d.capacity := hd.2.1
  have hrate : 0 < d.rate := hd.2.2.1
  have hupper : 0 < d.upper := hd.2.2.2.1
  have hlaw : WholeReference.processLaw d := hd.2.2.2.2.1
  have hprob : d.law Set.univ = 1 := hlaw.1
  have hcdf : ∀ t, 0 ≤ d.cdf t := fun t => (hd.2.2.2.2.2.1 t).1""",
        "hhorizon, hcapacity, hrate, hupper, hlaw, hprob, hcdf",
        "WholeReference.admissible",
    ),
}


def _symbolic(pid):
    """Discharge redundant guards from gold.accepts on arbitrary process laws.

    Eliminate private scalar/decision copies by substitution in the relation,
    without selecting a probability law or assuming its existence.
    """
    facts, guards, defs = _SYMBOLIC[pid]
    return f"""
set_option maxHeartbeats 2200000 in
theorem R10CheckedClaim : ∀ p, PlanGraph.Equivalent (gold p) (submitted p) := by
  intro p
  refine ⟨rfl,?_⟩
  intro d hd plan value
{facts}
  first
  | ortopia_try 510000 =>
    simp [PlanGraph.Reachable, gold, submitted, Prod.exists, {guards}, and_assoc]
  | ortopia_try 670000 =>
    simp [PlanGraph.Reachable, gold, submitted, WholeReference.model, {defs},
      Prod.exists, {guards}, and_assoc, and_left_comm, and_comm, exists_and_left, exists_and_right]
  | simp only [PlanGraph.Reachable, gold, submitted, Prod.exists, {guards}, true_and,
      and_true, zero_add, add_zero, one_mul, mul_one, and_assoc, exists_and_left,
      exists_and_right, exists_eq_left, exists_eq_right]
    <;> first | rfl | exact Iff.rfl | assumption
#print axioms R10CheckedClaim
"""


def trials(pid, src):
    """Emit proof blocks. Only symbolic-transfer uses the positive audit mode."""
    if pid in _SYMBOLIC:
        yield "symbolic-transfer", _symbolic(pid)
    elif pid in _VARIANTS:
        yield "field-alternate-index", _variation(pid)
    elif pid in PROFILES:
        yield "field-structured", _structured(pid, src)


# The public structures change from problem to problem. Keep semantic
# relationships (normalization, cumulative transitions, policy observation,
# horizon, capacity) together rather than changing independent scalars.
# For inputs from field_trials_analytic or field_trials_operations these
# records only describe optional plans. An empty record uses typed defaults.
# P0019 uses the zero-class boundary permitted by the reference interface.
# Integers describe constant functions of the public arity. Strings here are
# closed, developer-owned constructors. No string is taken from a submission.
PROFILES = {
    "P0019": dict(
        drivers=0,
        passengers=0,
        initial=0,
        counts=0,
        law="MeasureTheory.Measure.dirac ()",
        driverRate=1,
        exitRate=1,
        riderRate=1,
        boundary="fun n => (n:ℝ)",
        travel=1,
        weight=1,
    ),
    "P0047": dict(
        requests=2,
        vehicles=1,
        people=1,
        cap=2,
        bigM=30,
        arc="fun _ _ => false",
        time=0,
        cost=1,
        early=0,
        late=6,
        rideLimit=5,
    ),
    "P0059": dict(
        types=2,
        arrival="fun i => if i.val = 0 then 1 else 2",
        departure=1,
        reward="fun i j => if i = j then 2 else 1",
    ),
    "P0071": dict(
        horizon=3,
        airports=2,
        intermediate=0,
        origin=0,
        destination=1,
        sector=0,
        low=1,
        high=3,
        transit=1,
        scheduledDeparture=1,
        scheduledArrival=2,
        connection="fun _ _ => false",
    ),
    "P0081": dict(
        requests=2,
        vehicles=1,
        party=1,
        seats=2,
        allowedRiders=2,
        speed=1,
        timePenalty="fun b => if b then 3 else 1",
        riderPenalty="fun b => if b then 2 else 0",
        interDistance=1,
        fromReady=1,
        toStation=1,
    ),
    "P0092": dict(
        earliest="fun _ => []",
        minutes=1,
        normalOD=0,
        initialLocation=0,
        disruptedCar=0,
        duration=3,
        capacity=10,
        preparation=1,
        running=1,
        referenceEta="fun b => List.map (fun n : Nat => (n:ℝ)) (List.range (if b then 180 else 171))",
        interruption=0,
    ),
    "P0104": dict(
        buses=2,
        devices=1,
        generators=1,
        contingencies=1,
        fromBus=0,
        toBus=1,
        generatorBus=0,
        reference=0,
        tap=1,
        minP=0,
        maxP=1,
        minQ=0,
        maxQ=1,
        minV=1,
        maxV=2,
        reactiveM=2,
        voltageM=2,
        genTariff="fun _ => ⟨(1,0),[]⟩",
        deviceTariff="fun _ _ => ⟨(1,0),[]⟩",
        busTariff="fun _ _ _ => ⟨(1,0),[]⟩",
    ),
    "P0165": dict(
        buses=2,
        commNodes=2,
        polygon=1,
        cosStep=1,
        sinStep=0,
        controls="Finset.univ",
        genControl=0,
        genBus=0,
        switchControl=0,
        dummy=0,
        head=0,
        tail=1,
        wireHead=0,
        wireTail=1,
        rootThree="Real.sqrt 3",
        lowVolt=1,
        highVolt=2,
        criticalService=1,
        totalService=1,
    ),
    "P0177": dict(
        distance=0,
        coordX=0,
        coordY=0,
        truckSpeed=2,
        robotSpeed=1,
        robotCapacity=1,
        service=1,
        loadTime=0,
        unloadTime=0,
    ),
    "P0189": dict(
        roadInterior=0,
        roadArc="fun i j => decide (i.val < j.val)",
        roadTime=0,
        launch="fun _ _ => false",
        land="fun _ _ => false",
        activationCost=1,
        capacity=2,
        demand=1,
    ),
    "P0353": dict(
        station=2,
        od=1,
        train=1,
        cargo=1,
        mode=1,
        role="fun i => if i.val=0 then 0 else 2",
        belongs="fun _ _ => true",
        endpoint="fun _ _ => true",
        eligible="fun _ _ => true",
        fixedStart=1,
        fixedDuration=1,
        requested=1,
        stationCap=2,
        trainCap=2,
        coachCap=2,
        release=0,
        deadline=4,
        bigM=10,
    ),
    "P0440": dict(),
    "P0441": dict(subsidy=0, price=2, quantity=1),
    "P0444": dict(),
    "P0446": dict(),
    "P0447": dict(products=2, periods=1, seats=1, arrival=1, fare=1, chance=0, noPurchase=1),
    "P0455": dict(),
    "P0456": dict(),
    "P0458": dict(
        types=1,
        extraOutcomes=0,
        typeProb=1,
        outcomeProb=1,
        reward=2,
        resource=1,
        arrivals=1,
        realized="[(0,0)]",
    ),
    "P0460": dict(),
    "P0461": dict(
        orders=1,
        leaves=1,
        horizon=4,
        probability=1,
        release=0,
        cook=0,
        fresh=1,
        outTime=1,
        backTime=1,
        between=1,
        capture="(3/2)",
        promise=4,
        capacity=2,
        job="fun _ _ => ⟨1,2,0⟩",
        arrived=3,
        returned=4,
    ),
    "P0462": dict(),
    "P0463": dict(firstCapacity=2, secondCapacity=1, level=1, mass=1, demand=1, price=1),
    "P0464": dict(
        sites=2,
        items=1,
        levels=1,
        roads=1,
        source=0,
        target=1,
        acquisition=1,
        procurement=2,
        occurrence="fun _ _ => 1",
        nominal=1,
        demand="fun _ _ _ => ⟨0,1,2⟩",
        supply="fun _ _ _ => ⟨0,1,2⟩",
        usability="fun _ _ => ⟨0,1,2⟩",
        available="fun _ _ => ⟨0,1,2⟩",
        volume=1,
        holding=0,
        shortage=0,
        transport=1,
        lowerOrigin=0,
        lowerDest=0,
    ),
    "P0465": dict(
        task=".finite",
        periods=1,
        demandAtOne=3,
        slope=1,
        halfWidth=1,
        opening=0,
        fixedCost=1,
        purchaseCost=1,
        closingRate=1,
    ),
    "P0467": dict(),
    "P0468": dict(),
    "P0473": dict(subsidy=3, price=4, units=6),
    "P0478": dict(
        days=1,
        components=1,
        units=1,
        prediction=2,
        control=1,
        slow="(1/2)",
        fast="(1/2)",
        eta="(1/2)",
        onSpeed=1,
        offSpeed=2,
        minLength=1,
        maxLength=2,
        minSlot=1,
        timeGap=1,
        geometryGap=1,
        position=1,
        trackMin=0,
        trackMax=2,
        component=0,
        boundary="fun j => j.val",
    ),
    "P0480": dict(
        followers=1,
        horizon=1,
        measured=0,
        featureRadius=5,
        referenceGap=0,
        disturbanceRadius=0,
        inputErrorRadius=0,
        gapTolerance=12,
        speedTolerance=12,
        gapWeight=1,
        speedWeight=1,
        inputWeight=1,
        decay=1,
        command=0,
        state=0,
    ),
    "P0483": dict(current="⟨0,1,2⟩", next="fun _ => ⟨0,1,2⟩"),
    "P0487": dict(),
    "P0490": dict(),
    "P0495": dict(
        slots=1,
        location="fun _ => ⟨0,false⟩",
        right=1,
        left=1,
        walk=1,
        seats=1,
        k=1,
        radius=1,
        gamma=1,
        beta=1,
        gap=1,
        warmup=0,
        zoneRight=1,
        zoneLeft=1,
        theta=1,
        reliability="(3/4)",
        intensity="fun _ _ => 1/2",
        roots="by intro z m; have e : m.val = 0 := (by have h : m.val < 1 := m.isLt; omega); norm_num [e,Finset.sum_range_succ]",
        waiting=0,
        valid="by norm_num",
        distinct="by simp",
        operating="by norm_num",
    ),
    "P0496": dict(),
    "P0497": dict(
        points=1,
        copies=1,
        points_pos="by decide",
        copies_pos="by decide",
        initial=1,
        low=6,
        high=9,
        capacity=10,
        secondMean=3,
        truckCapacity=5,
        service="fun n => match n with | .inl _ => 0 | .inr _ => 2",
        latest=4,
        durationLimit=3,
        psi=1,
        truck_pos="by norm_num",
        rates="by norm_num",
        levelBounds="by norm_num",
        serviceBounds="by norm_num [WasteTwoDay.depot, WasteTwoDay.point, WasteTwoDay.unload]",
        windows="by norm_num",
        arcBounds="by norm_num",
        limits="by norm_num [WasteTwoDay.unload]",
        detourNonneg="by norm_num",
    ),
    "P0500": dict(
        horizon=1,
        volume=1,
        demand0=1,
        supply0=2,
        arrivals=1,
        vehicles=1,
        derivative=0,
        integrate="fun f => f ()",
        probability=1,
        distance=1,
        interval=1,
        radius=1,
        demand=1,
        supply=2,
    ),
    "P0503": dict(
        layers=1,
        deadline=2,
        weight="fun _ _ _ t => if t = 0 then 32 else 0",
        table="fun i _ t => if i=0 then (if t=0 then 1 else 0) else if t ≤ 2 then 1 else 0",
        takeSecond="fun _ _ _ => False",
    ),
    "P0504": dict(
        scale=1,
        discount=1,
        holding=1,
        initial=1,
        arrivals=0,
        completions=0,
        renewalTime=0,
        service=0,
    ),
    "P0505": dict(
        nClass=2, nServer=2, scale=1, discount=1, holding=1, arrivals=0, potential=0, allocation=0
    ),
    "P0506": dict(
        nAxis=1,
        Cost="ℝ",
        holding=1,
        matrix=1,
        discount=1,
        brownian=0,
        integral="fun f => f 0",
        control=0,
    ),
    "P0509": dict(
        cap=1,
        rate=1,
        usage="fun q => q-q^2/2",
        marginal="fun q => 1-q",
        inverse="fun q => 1-q",
        waitCost="fun q => q",
        price=1,
        work=0,
    ),
    "P0510": dict(
        thetaGood=2,
        thetaBad=1,
        probGood="(1/2)",
        probBad="(1/2)",
        reservation=0,
        discount=1,
        volatility=1,
        wageCap=2,
        effortMax=1,
        utility="fun w => w",
        effortCost="fun e => e^2",
    ),
    "P0511": dict(
        revenue=2,
        discount=1,
        costUp=0,
        costDown=0,
        breakSlow=1,
        breakFast=2,
        repairSlow=1,
        repairFast=2,
        payment=0,
    ),
    "P0513": dict(baseRate=1, fullRate=2, full=2, rate=1, rho=1, reward=2, effortCost=1, paid=0),
    "P0515": dict(
        initial=1,
        inMenu="fun x => ∀ i, 0 ≤ x i",
        noise=0,
        rate=1,
        stock="fun _ _ n _ => if n=0 then 1 else 0",
        post=1,
    ),
    "P0516": dict(
        initial=0,
        low=0,
        high=2,
        holding=1,
        penalty=2,
        curve=1,
        shock=0,
        inventory=0,
        target=1,
        post=1,
    ),
    "P0518": dict(
        nItem=1,
        nDim=1,
        nCluster=1,
        low=0,
        high=2,
        gap=1,
        bound=2,
        link="fun x => x",
        bias=1,
        slope=0,
        coeff=0,
        cluster=0,
        view=0,
        viewProb=1,
        menu=1,
    ),
    "P0519": dict(
        lead=1,
        holding=1,
        penalty=2,
        meanDemand=1,
        demand=1,
        stock=0,
        arrival=0,
        target=0,
        conditional="fun _ _ f => f",
        prefixSum="fun n f => Nat.rec 0 (fun i acc => acc + f i) n",
        limsup="fun f => f 0",
    ),
    "P0522": dict(
        poisson=0,
        horizon=1,
        inventory=2,
        low=1,
        high=2,
        maxRate=2,
        lowerK=1,
        upperK=1,
        minPeak=1,
        demand="fun _ p => 3-p",
        post=1,
        integral="fun t f => t * f 0",
        stieltjes="fun _ _ _ => 0",
        benchmark="(9/4)",
    ),
    "P0523": dict(
        capacity=5,
        upBound=2,
        downBound=2,
        variance=1,
        startUp=1,
        startDown=1,
        holding=1,
        unitUp=1,
        unitDown=1,
        drift=0,
        refill=3,
        retain=2,
        trigger=1,
    ),
    "P0524": dict(
        horizon=1,
        mu=1,
        gamma=1,
        poolOf=0,
        classOf=0,
        intensity=0,
        clockA=0,
        clockH=0,
        clockS=0,
        staff=1,
        allocation=0,
    ),
    "P0525": dict(
        capacity=2,
        initialFuel=1,
        firstPrice=1,
        lowerPrice=1,
        upperPrice=2,
        priceMean=1,
        price=1,
        minUse=0,
        maxUse=1,
        use=0,
        iterateFuel="fun x f n => Nat.rec x (fun i y => f i y) n",
        purchase=0,
    ),
    "P0526": dict(
        horizon=1,
        threshold=1,
        discount="(1/2)",
        eventTime=1,
        finishHospital="fun _ _ => False",
        iterateEvent="fun x f n => Nat.rec x (fun i y => f i y) n",
        urgent="fun _ _ => False",
        atScene="fun _ _ => False",
        route=0,
    ),
    "P0527": dict(
        arrivalRate=1, area=1, meanService=1, arrival="fun _ n => (n:ℝ)", duration=1, jobX=0, jobY=0
    ),
    "P0528": dict(
        lengthRoad=1,
        widthRoad=1,
        capacity=2,
        trunk=1,
        walkSpeed=1,
        busSpeed=2,
        timeValue=1,
        minHead=1,
        maxHead=2,
        pickup=0,
        dropoff=0,
        spacing=1,
        headP=1,
        headD=1,
        stopGap=1,
    ),
    "P0530": dict(
        nBuffer=1,
        upstream=0,
        routing=0,
        eta=1,
        beta=1,
        hold=1,
        ctrlCost=1,
        initial=0,
        discountRate=1,
        arrivalSCV=1,
        serviceSCV=1,
        serviceRate=1,
        cov=2,
        action=0,
    ),
    "P0531": dict(
        lead=1, gamma=1, variance=0, drift=0, brown=0, init=0, holding="fun x => |x|", up=0, down=0
    ),
    "P0533": dict(
        nAsset=1,
        alpha="(1/2)",
        radius=1,
        weight=1,
        covariance=1,
        mean=0,
        groundNorm="fun x => |x 0|",
    ),
    "P0537": dict(
        priorMean=0,
        nDim=1,
        nRecord=1,
        batchSize=1,
        budget=2,
        project="fun x => x",
        response="fun x => x 0",
        covariance=1,
        observed=1,
        measured=1,
        design=1,
    ),
    "P0540": dict(cost=1, actionMass="fun _ f => if f () then 1 else 0"),
    "P0541": dict(discount="(1/2)", lower=1, upper=2, densityCap=2, cost=1, density=1),
}


def _field(pid, key, ty, kind, seed):
    args = instances.arrows(ty)
    domain = args[:-1]
    head = "fun " + "_ " * len(domain) + "=> " if domain else ""
    if pid == "P0461" and key == "orders" and kind == "input":
        return "fun _ => {0}"
    val = PROFILES[pid].get(key)
    if isinstance(val, int):
        return head + str(val)
    if val is not None:
        return val
    target = instances.strip(args[-1])
    if target == "Prop":
        if key.startswith("almostSure"):
            return "fun " + "_ " * (len(domain) - 1) + "f => f ()"
        return head + "True" if kind == "input" else head + "False"
    if key.startswith(("avg", "expect", "priorMean")) and domain and "→" in domain[-1]:
        return "fun " + "_ " * (len(domain) - 1) + "f => f ()"
    if target.startswith("p.") and kind != "dimension":
        return head + "()"
    if target.startswith("Fin "):
        return head + "⟨0,by decide⟩"
    if target.startswith("Measure "):
        return (
            head
            + "(MeasureTheory.Measure.dirac (by first | exact 0 | exact () | exact false | exact default))"
        )
    return instances.scalar(pid, key, ty, kind, 0)


def _record(pid, src, name, kind, seed):
    custom = field_trials_analytic.custom(pid) or field_trials_operations.custom(pid)
    if custom and kind in ("dimension", "input"):
        return custom[0 if kind == "dimension" else 1]
    if kind == "dimension":
        if re.search(r"(?m)^abbrev Parameter := Unit\b", src):
            return "()"
        if pid == "P0177":
            return "1"
    if kind == "input":
        if pid == "P0473" and "abbrev Input (_ : Parameter) := Unit" in src:
            return "()"
        if pid == "P0496":
            return "(1/2)"
    if kind == "plan":
        if pid == "P0071":
            return "fun _ j t => decide ((j.val:Int)+1 ≤ t)"
        if pid == "P0462":
            return "{[0,1]}"
        if pid == "P0465":
            return ".adaptive (fun _ _ => ⟨1,1⟩)"
    fs = instances.fields(src, name)
    if not fs:
        return instances.record(pid, src, name, kind, seed)
    return "⟨" + ", ".join(_field(pid, n, t, kind, seed) for n, t in fs) + "⟩"


def _structured(pid, src):
    # Unfold the model projections explicitly. With dependent Raw, simplification
    # alone can leave (gold p).feasible opaque. The kernel checks that the
    # re-instantiated concrete terms match trial.get and its membership proof.
    block = instances.test(pid, src, 7, None, record=_record)
    block = block.replace("      | contradiction", "      | exact hy\n      | contradiction")
    block = block.replace("ortopia_try 190000 =>", "ortopia_try 440000 =>").replace(
        "ortopia_try 200000 =>", "ortopia_try 8000000 =>"
    )
    param = _record(pid, src, "Parameter", "dimension", 7)
    inp = _record(pid, src, "Input", "input", 7)
    block = block.replace(
        "    let p := z.1\n    let a := z.2.val",
        f"    let p : GParam := {param}\n    let a : GInput p := {inp}",
    )
    block = block.replace(
        "    · norm_num [x,a,z,p,trial,Option.get,gold, submitted,",
        "    · try unfold gold\n      try unfold submitted\n      norm_num [x,a,p,gold, submitted,",
    )
    if re.search(r"Raw := fun _ => (?:Plan|Decision) p\b", src):
        block = block.replace("let x : (gold p).Raw a :=", "let x : GPlan p :=")
    # These constructor fields are dependent. Let the kernel reduce bounded
    # quantifiers and simple recurrences before attempting arithmetic.
    helpers = [
        n
        for n in (
            "domain",
            "validInput",
            "dataOK",
            "supportOK",
            "fits",
            "feasible",
            "legal",
            "arrivals",
            "target",
            "weight",
            "radius",
            "previousWidth",
            "commonWidth",
            "measuredWidth",
            "commandAt",
            "center",
            "tolerance",
        )
        if re.search(r"(?m)^def " + n + r"\b", src.split("end WholeReference")[0])
    ]
    defs = "WholeReference.model"
    if pid != "P0462" and helpers:
        block = block.replace(defs, defs + ", " + ", ".join("WholeReference." + n for n in helpers))
    block = block.replace(
        "Fin.val_succ, Function.Injective",
        "Fin.val_succ, Fin.lt_def, Fin.le_def, Function.Injective",
    )
    extra = {
        "P0353": "WholeReference.trainData, WholeReference.stationData, WholeReference.deadlineData",
        "P0458": "StrictMono, WholeReference.Outcome, WholeReference.Public",
        "P0461": "TwoWaveKitchen.model, TwoWaveKitchen.W, TwoWaveKitchen.I",
        "P0464": "CompleteReliefEpigraph.model, CompleteReliefEpigraph.supportOK, CompleteReliefEpigraph.supported, CompleteReliefEpigraph.roadLower, List.finRange",
        "P0465": "UniformStock.model",
        "P0478": "RenewalMaintenance.model, RenewalMaintenance.Slot, RenewalMaintenance.U, RenewalMaintenance.C",
        "P0495": "TransitReplay.model",
        "P0497": "WasteTwoDay.model",
    }
    if pid in extra:
        block = block.replace("WholeReference.model", "WholeReference.model, " + extra[pid])
    if pid == "P0462":
        block = block.replace("WholeReference.accepts", "AllocationVariants.accepts")
    if pid == "P0447":
        block = block.replace("WholeReference.accepts", "BoundaryVariants.accepts")
    model = "AllocationVariants.model" if pid == "P0462" else "WholeReference.model"
    block = block.replace(
        "      try unfold submitted",
        "      try unfold " + model + "\n      try unfold submitted\n      try dsimp only",
    )
    custom = field_trials_analytic.custom(pid) or field_trials_operations.custom(pid)
    if custom:
        prelude = field_trials_operations.prelude(pid)
        if prelude:
            block = block.replace("namespace Test7\n", "namespace Test7\n" + prelude + "\n", 1)
        return _override(block, custom[2])
    if pid in _CUSTOM:
        block = _override(block, _CUSTOM[pid])
    return block


def _override(block, proof):
    a = block.index("    first\n", block.index("refine some"))
    b = block.index("  | exact none", a)
    return block[:a] + "    " + proof.strip().replace("\n", "\n    ") + "\n" + block[b:]


_CUSTOM = {
    "P0522": """
norm_num [gold,WholeReference.model,m,a]
refine ⟨?_,⟨1,by norm_num⟩,?_,?_⟩
· intro x lo hi; constructor <;> linarith
· intro x y t xl xh yl yh tl th
  refine ⟨t*x+(1-t)*y,⟨?_,?_⟩,?_,?_⟩
  · nlinarith [mul_nonneg tl (sub_nonneg.mpr xl), mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr yl)]
  · nlinarith [mul_nonneg tl (sub_nonneg.mpr xh), mul_nonneg (sub_nonneg.mpr th) (sub_nonneg.mpr yh)]
  · ring
  · nlinarith only [mul_nonneg (mul_nonneg tl (sub_nonneg.mpr th)) (sq_nonneg (x-y))]
· symm
  refine IsGreatest.csSup_eq ⟨⟨fun _ => 3/2,?_⟩,?_⟩
  · norm_num
  · rintro _ ⟨f,rfl⟩
    dsimp only
    split <;> split <;> nlinarith only [sq_nonneg (2*(f 0)-3)]
""",
    "P0019": """
refine ⟨by norm_num [a],by norm_num [a],?_,?_,?_,?_,?_,?_,?_⟩
· intro i j h; exact Nat.cast_lt.mpr h
· intro t; exact exists_nat_gt t
· exact fun i => Fin.elim0 i
· exact fun i => Fin.elim0 i
· exact fun i => Fin.elim0 i
· exact fun i => Fin.elim0 i
· have empty : ∀ s : WholeReference.Source m, False := by
    rintro (⟨i,_⟩ | j)
    · exact Fin.elim0 i
    · exact Fin.elim0 j
  refine ⟨?_,fun _ => le_top,?_,fun j => Fin.elim0 j,fun s => (empty s).elim,fun s => (empty s).elim⟩
  · change MeasureTheory.IsProbabilityMeasure (MeasureTheory.Measure.dirac () : MeasureTheory.Measure m.Sample)
    infer_instance
  · intro A events _
    have prob : ∀ B : Set m.Sample, a.law B = if () ∈ B then 1 else 0 := by
      intro B
      by_cases h : () ∈ B
      · have hb : B=Set.univ := by ext x; cases x; simp [h]
        rw [hb]
        simp [a]
      · have hb : B=∅ := by ext x; cases x; simp [h]
        rw [hb]
        simp
    rw [prob]
    simp only [Set.mem_setOf_eq]
    by_cases h : ∀ s ∈ A, () ∈ events s
    · rw [if_pos h]
      exact (Finset.prod_eq_one (fun s hs => (prob _).trans (if_pos (h s hs)))).symm
    · rw [if_neg h]
      push_neg at h
      obtain ⟨s,hs,hn⟩ := h
      exact (Finset.prod_eq_zero hs ((prob _).trans (if_neg hn))).symm
""",
    "P0092": """
refine ⟨le_rfl, by norm_num [a], by norm_num [a], by simp [a], by simp [a], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
· intro r
  refine ⟨?_, by norm_num [a]⟩
  simp only [a, List.pairwise_map]
  apply (List.pairwise_lt_range _).imp
  intro i j h
  exact Nat.cast_lt.mpr h
· intro i
  norm_num [a]
· intro c
  simp [a]
· simp [a]
· simp [a]
· simp [a]
· simp [a]
""",
    "P0165": """
norm_num [gold, WholeReference.model, WholeReference.polygonData,m,a,
  WholeReference.Line,WholeReference.Gen,Real.sq_sqrt,Real.sqrt_nonneg,Fin.forall_fin_succ,Fin.ext_iff]
""",
    "P0189": """
refine ⟨by norm_num [a],by norm_num [a],by norm_num [a],by norm_num [a],rfl,rfl,?_,?_⟩
· intro i
  have hi : i.val < 2 := i.isLt
  simp only [a, WholeReference.depot, WholeReference.terminal,Fin.val_last,Fin.val_zero,decide_eq_false_iff_not]
  simp [m]
  omega
· intro i
  exact ⟨rfl,rfl⟩
""",
    "P0353": """
simp only [gold, WholeReference.model, WholeReference.trainData, WholeReference.stationData, WholeReference.deadlineData,m,a,Fin.sum_univ_one,Fin.sum_univ_two]
norm_num [gold, WholeReference.model, WholeReference.trainData, WholeReference.stationData, WholeReference.deadlineData, m,a,Fin.forall_fin_succ,Fin.sum_univ_one,Fin.sum_univ_two,Fin.val_succ] <;> decide
""",
    "P0447": """
norm_num [gold,WholeReference.model,BoundaryVariants.accepts,BoundaryVariants.probability,m,a]
""",
    "P0463": """
refine ⟨by decide,by decide,by decide,by decide,by decide,by norm_num [a],by norm_num [a],by norm_num [a,m,AgreedTourCount.O,Fin.sum_univ_one],fun _ => by norm_num [a],fun _ _ => by norm_num [a],1,1,by norm_num,?_,?_⟩
· constructor
  · refine ⟨0,?_,⟨Finset.univ,?_,?_⟩,fun j hj => (Nat.not_lt_zero j hj).elim⟩ <;>
      norm_num [a,m,AgreedTourCount.C,AgreedTourCount.O,AgreedTourCount.mean,AgreedTourCount.quantity,AgreedTourCount.probability,Fin.sum_univ_one]
  · intro s hs
    exfalso
    have hu : s=∅ ∨ s=Finset.univ := by
      by_cases h : (0 : AgreedTourCount.C m) ∈ s
      · right
        ext i
        have hi : i=0 := Subsingleton.elim _ _
        simp [hi,h]
      · left
        ext i
        have hi : i=0 := Subsingleton.elim _ _
        simp [hi,h]
    rcases hu with rfl|rfl <;> norm_num [a,m,AgreedTourCount.C,AgreedTourCount.O,AgreedTourCount.mean,AgreedTourCount.quantity,Fin.sum_univ_one] at hs
· norm_num [a,m,AgreedTourCount.C,AgreedTourCount.O,AgreedTourCount.mean,AgreedTourCount.quantity,AgreedTourCount.consensus,AgreedTourCount.theta,AgreedTourCount.ceiling,Fin.sum_univ_one]
""",
    "P0509": """
norm_num [m,a,gold,WholeReference.model]
constructor
· intro u lo hi
  exact ⟨by nlinarith,hi,lo⟩
· intro u lo hi
  exact ⟨hi,lo⟩
""",
    "P0537": """
norm_num [m,a,gold,WholeReference.model,Fin.forall_fin_succ,Fin.sum_univ_one]
exact fun _ _ => sq_nonneg _
""",
}
