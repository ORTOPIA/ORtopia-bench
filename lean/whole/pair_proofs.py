"""Replay pinned graph lemmas against the live Submission, never a saved receipt."""
from pathlib import Path
import hashlib
import json
import re
import subprocess

import proof_limits
from whole import basis

SOURCES = (
    ("UnitMarginals", "UnitMarginals", ["borelUnit", "uniformMass", "borelProbabilitySquare", "integral"],
     "83cf529fc659d439f59f32c43ca3c70b120560dee1c5f54901d71737bbdc6da2"),
    ("TariffClock", "TariffClock", ["energyOk", "depotTravel", "originStation", "depotPower", "terminalLoad"],
     "774af1900770b1c2c76431b02f8f020e738a9cfc6c1bff636f00bc4cb71db2ce"),
    ("ArrivalWindow", "ArrivalWindow", ["brakingSafe", "cruiseEnd", "minHeadway", "emergencyBrake"],
     "a8fa2023b25a131b8416bc0f1843532665fa7e89e06b30dd89f4389062a4b0bf"),
    ("IdleRoute", "IdleRoute", ["dumps", "calendar", "activate", "marginal", "chosen"],
     "1ac29efaa06ba453d5dff2eb2e3090186a2b34e8750fb08c5e94d6401f91beda"),
    ("AirSlots", "AirSlots", ["inputSlots", "requestTime", "minFlight", "turnaround"],
     "372cb06ca8970b0ef623ba5fc7dda834e9c76e3666aa6fe5a071adf59bf9cb76"),
    ("Wholesale", "Wholesale", ["ProfitSharing.Input", "ProfitSharing.Result", "ProfitSharing.model"],
     "8847ffc89bc3967fc044364aea8bbaaacf02546f8f184bec606a2f1a379971d1"),
    ("RecoveryTree", "RecoveryTree", ["earliestBase", "eligible", "shortageP", "quadraticCost"],
     "1ae0172b885eeab86a07c6a66c6af43a90a9782779aa0c0eaa17613b6703293c"),
    ("GridRecords", "GridRecords", ["branchOn", "winding1", "reactance", "genOn"],
     "963bca53194321b156f73f546e53a60be7f7efc3cb2e1ff723236db7540e6b88"),
    ("IdleRate", "IdleRate", ["increasesAt", "continuousPath", "completions", "renewalTime"],
     "07611fe38078710883776af49f2c5a442c79875dceb26e4055d273380d81565f"),
    ("PickFinish", "PickFinish", ["pickerVisits", "order", "serviceM", "robotArrival"],
     "089e14f773ff0b55bc572fe4b120d913a99524f622a2491446fa6e72075d955d"),
    ("FreightBits", "FreightBits", ["SelectedFreight.Input", "SelectedFreight.Plan", "SelectedFreight.Parameter"],
     "ea8e750f25849697268df60678f26cd1f3eb7ad7ab4203f53d7884abf1c7b6ae"),
    ("Platforms", "Platforms", ["headwaySeconds", "useArc", "pastLast", "allocation"],
     "148bc2e3c69d9f67fd6703d1b6ab985db262306abe0ca6c2381e4c9eca4402b5"),
    ("PolicyStages", "PolicyStages", ["feasiblePolicy", "previousMatrix", "resourceMatrix", "measurableData"],
     "2314f1aba97812e8f4c60fdbf7c1c885afc96a0d96b18e475b614973651b182d"),
    ("ZeroPeriod", "ZeroPeriod", ["nodesOK", "dirLow", "localArc", "nodeFlow"],
     "a83a6b7b7b2a9bdd4488df531a35468ed71d5cc2499818dcb310b863126d19ec"),
    ("RedEnd", "RedEnd", ["remainingRed", "remainingGreen", "Phase", "target"],
     "d853a9cd98082953dfd5d0967df267209fac74e8fba1f812eb168dbb97298f7e"),
    ("LaunchClocks", "LaunchClocks", ["atNode", "Drone", "Interval", "fly", "Customer"],
     "f15c80e0bf3827051a340878246a964f73c2bb9a85ef636120960589dd7e0745"),
    ("ReliefEndpoints", "ReliefEndpoints", ["CompleteReliefEpigraph.model", "CompleteReliefEpigraph.Input", "CompleteReliefEpigraph.Plan"],
     "11470e947af1bde966f8b17c3bb02d0a7fda02e682bb5ca4343f282bc65fb812"),
    ("OnlineOnly", "OnlineOnly", ["onlineGen", "genBus", "onlineLine", "voltageDeviation"],
     "c0f6f6fc57d98bb782f41e5e597fe09bbfb91341c3fadaabfb4ca23793788f32"),
    ("RoadOrder", "RoadOrder", ["truckOrder", "demand", "airTime"],
     "623f92350095ab6287a6222857824b3d1a1f0839d7386afd3a1da9a6fb2fc4cf"),
    ("SubsidyFloor", "SubsidyFloor", ["netDomain", "nominal", "noise", "target", "admissible"],
     "5967c1c419edb1b34382b906c25b9135f5bb82719bc9acd30d87827ee91dfa08"),
    ("PartitionCount", "PartitionCount", ["extraPartitions", "logLoss", "screeningCost", "treatmentShare"],
     "d4b3c294186910865ceb69d965fd80738e862f1cc6850ea3c8ba4ac81ff1297f"),
    ("LostSales", "LostSales", ["PipelineInitializationScopes", "emptyDayOne", "nonnegative", "Policy"],
     "b97af5040cbb66340a2b79b2fb1987096496e6656da5fd0dc78c09b234ca2d92"),
    ("BoxChoice", "BoxChoice", ["liftError", "enclose", "projectionError", "rightPinv"],
     "3da5962b629cb4f9745b78a5294eb3853edbf7b9e39e2a34ff5d2ccb198d9aa8"),
    ("OriginWait", "OriginWait", ["trips", "Decision", "arc", "time"],
     "34dd341aa374162860967c8e4ef62ad42183869d2307b1e109ec449fdf11e263"),
    ("CraneOptions", "CraneOptions", ["shoreReady", "shoreAvailable", "powerHour", "allowed"],
     "621bf9e63cd0e8ed0f7f6ec9c52a738708e2650085988bc8b233862d253e652c"),
    ("EdgeObservation", "EdgeObservation", ["connectivity", "adjacent", "retained", "cutSize"],
     "58a5821b4192609ecca14e17616ad815f12e3cc343059af8e560f0c87bceece6"),
    ("LastDwell", "LastDwell", ["Scenario", "shared", "stops", "departure", "arrival"],
     "ed535bacfeebfa7ed90cdac9169d8b188d19769eedd99e1b0ab66841a8c11e75"),
    ("RecoveryRoutes", "RecoveryRoutes", ["copyOf", "compatible", "atBase", "horizon", "ready"],
     "474f35596f080438b28885c443bb298e6e1681c1b34ecca895d96e4effd4698d"),
    ("OtherGarage", "OtherGarage", ["charging", "isEnd", "charges", "timing"],
     "087e4bc817b4590bc3414000d3a54d985e26db0edc60599e820c6a6a64a8289b"),
    ("PickupClock", "PickupClock", ["passengerTime", "routeFlows", "pickupTime"],
     "189ad03d00bbf623fd2b57de3a03b106dbd013ca376228c002ffe9225d6f3f71"),
    ("TransferArcs", "TransferArcs", ["loadAndTime", "secondFrom", "firstTo", "symmetricBound"],
     "66917a8b75efd21e99cb01c25e3d9e9565f3aabec19913036f6f7c146bc4f89b"),
    ("DroneLegs", "DroneLegs", ["flightFlow", "airborneArrival", "throughNode", "roadTime"],
     "73e26b65d1ff2980c4ddcabaea61613ae56702b3765c7f815044a1c1052f53a6"),
    ("ChargeBound", "ChargeBound", ["soc", "chargeRate", "addedSOC", "headway", "assigned"],
     "13271ef819e83c6f5333ed4c18dcd6e1f7281062be88b7f61c98f3d43dfdf713"),
    ("DepotMix", "DepotMix", ["mayStart", "mayFinish", "directEnergy", "plugLimit", "chargeRate"],
     "81a40af24e7b076b95108cc431050b80d4d340bfb1c6f9a52d64d78c647d7e86"),
    ("OutageCost", "OutageCost", ["generatorOnline", "responseModes", "deviationCost", "deviceTariff", "penalty", "voltageM"],
     "302d7ef1bfc404d802f76424ef2ec18f19ccffef40dd8380537192b76ce1229d"),
    ("FeederArea", "FeederArea", ["lengthRoad", "widthRoad", "continuousArea", "areaIntegral", "pickup", "dropoff"],
     "21f5b1b490ddab69a6275664681c4a381a11970783f47c614a70acce471184b4"),
    ("EveryStop", "EveryStop", ["stationSegment", "periodLength", "stockPerCar", "boardAt", "leaveAt"],
     "3b5f4609a62a54147c45b1fc385707bdf6d9aee5716737ef96d2d9203327e9bc"),
    ("TripTimes", "TripTimes", ["beginTrip", "endTrip"],
     "3b625406afbf697cc88f49afcc858b2c2cdd03da22dd76925c6122f2e1cfbd75"),
    ("FleetLoops", "FleetLoops", ["willing", "professionalCapacity", "storage", "supplyCapacity", "homeDemand", "compensation"],
     "9c6dc6a1166f55e945e2e3dc5d3b1a44fd2dedde20508a470de95f1a06472443"),
    ("CargoWeights", "CargoWeights", ["minQuantity", "density", "emptyFactor", "emptyDensity", "emptyWeight"],
     "9120fcbb1e31e764c256ff13b63e3184292d59aa34bd47b70a8fb999ffeb240c"),
    ("DispatchSwap", "DispatchSwap", ["retirementIntegral", "passengerIntegral", "sparePosition", "occupancy", "continuation"],
     "b532ac7885c60469160dcbb4fb97b03dabe99ea1cc6c79cba8152feef4118624"),
    ("FlightFuel", "FlightFuel", ["reciprocalCubeCoef", "incrementalFuel", "passengerAdjustment", "maxDelay", "nonCruise"],
     "043a21ef31d3cf493f7312c8154be05a46e14dc1fd9cb32919703b5926680422"),
    ("PortSlots", "PortSlots", ["berthOk", "workload", "before", "left", "bigM"],
     "93a1bdedb3204c48b9a023eafe8c0ad9cf20402a76783e6eeb112d9c836773ce"),
    ("ReviewWindows", "ReviewWindows", ["almostSure", "limsup", "expect"],
     "000fd0532781ecfdb83e3e2ed76337e73c1acaabc56a1f6064fe568f94f99c56"),
    ("FuelPieces", "FuelPieces", ["breakMW", "breakCost", "costGraph", "high"],
     "01cb80a178fc923eb44edb909110058f865b0a4a27ddd99e19e5a0f06496fd1b"),
    ("EffortRates", "EffortRates", ["predictable", "decomposes", "impulse", "flow", "adapted"],
     "232dbd6585b00f4d7e4752600bebca3aad17c5ad3d84abce940ab507424f7aba"),
    ("DepotLabels", "DepotLabels", ["isPickup", "quantity", "travelCost", "travelTime", "durationLimit"],
     "20bc82c2ef5816726de7d94085267b3b88df7162d5935bc9ffc2152ef994d409"),
    ("CouplingMinimum", "CouplingMinimum", ["jointProbability", "jointIntegral", "finiteJointFirst", "jointMass", "borel", "infimum"],
     "2beed5dca566b7ed2981c5453528999a2c21c9e5537273ee943ea5094073e395"),
    ("PathShares", "PathShares", ["aggDeviation", "aggNominal", "euclidean", "paths"],
     "e16db2d8bcc260b50ce9660b38014a557ce20257f662000cf1c18dc25352c931"),
    ("BatteryDomain", "BatteryDomain", ["chargeEfficiency", "dischargeEfficiency", "terminalBudget", "terminalInitialHigh"],
     "a2848f4450861421ffa5e6ab4f44d123487fdd00ca3eae30051e883af692c620"),
    ("MaintenanceCuts", "MaintenanceCuts", ["maintained", "reliabilityCuts", "recourseCoef", "evaluationPeriod"],
     "f67ec78a825e002f21b6d10bbe6402809b44ce75e1940ab5980667dc334d3d4e"),
    ("HubTrips", "HubTrips", ["pathHub", "hubAllowed", "arcAllowed", "counted", "referenceOnly"],
     "aed1ae19f78b5bd5c7e17a1cc1e720cb6f84789abd61847b0e400bd58f17aa50"),
    ("AppointmentSlots", "AppointmentSlots", ["atPosition", "showups", "patientPresent", "served", "weightedService", "scheduledValue"],
     "9812cb048d2e890a34f892e472cf1535ada41336b1db2de6314fb9767d61d22e"),
    ("ParcelPairs", "ParcelPairs", ["distanceLimit", "distance", "home"],
     "d395bc130a9e8722457173780076a9c5d48ef8692a7304edeb95d0ac30c8ae22"),
    ("FlightTicks", "FlightTicks", ["scheduledDeparture", "scheduledArrival", "turnaround", "inWindow"],
     "305c018570573047d5c23e31da8c9aed079f2093747fb0190fc60b47cbb5d73f"),
    ("ChargingTime", "ChargingTime", ["timeIntegralTo", "arrivalSumTo", "rate", "start", "expect", "pre"],
     "8bffb7403f887ddeb6a82154a158741176742d695e21d85374e28d426b8b60ed"),
    ("ControlPaths", "ControlPaths", ["nAxis", "brownian", "control", "cadlag", "adapted", "discount", "matrix"],
     "b25972537310c5220a7be9e9ce44393f88238b3313db4ed2bbec2d6ff8035a99"),
    ("FuelDomain", "FuelDomain", ["lowerPrice", "upperPrice", "almostSureAt", "iterateFuel", "purchase", "nPort"],
     "ce0a8bdfcdf30f6e4a1264fb11da2c339356fb19cc65e0741d3fdfa35e24236a"),
    ("MasterRoutes", "MasterRoutes", ["allRoute", "canRemove", "routeLimit", "linkCost", "anyUse"],
     "658f93291081e7c4971d15040ac2093717409ffef816b7e98d755ededf78b52b"),
    ("SentClinic", "SentClinic", ["followingPatients", "followingStations", "appointment", "overtimeRate", "startAt"],
     "8959d7ca0b46e42462ebf7ef1665f44472c0d8ea122d61354dc4304d4940a7f9"),
    ("SalePath", "SalePath", ["BoundedPricing.Input", "BoundedPricing.model", "ℝ → ℝ"],
     "b63912f599925b6dcdaddf8e18fa929e8bd7de5abc1720eccaa6f41fe6c0da86"),
    ("Reflector", "Reflector", ["stateOf", "pushOf", "incrementMass", "routing", "upstream", "discountRate"],
     "32fda4ab313795a71e7a0977a8b21b4b0e232441a942569a80baeb21ac8b510d"),
    ("FixedDispatch", "FixedDispatch", ["shortageQuadratic", "shortageLinear", "responder", "failed", "adjustment"],
     "db4dddf937f441a2fcb6a22b095fee5b1aa8faf615ae6d0acfb23d0f3f7bac05"),
    ("ClockOrigin", "ClockOrigin", ["clockA", "clockS", "clockH", "queueOf", "poissonIndependent", "allocation"],
     "4b7f0d4a37d65d7d70ebc86dc4f0b1034bbab77066838d1ef09273dbaf6c935c"),
    ("PricingHistory", "PricingHistory", ["firstInfo", "inventory", "shock", "curve", "advance", "nPeriod"],
     "7d86fe48639a2b3baa1187ecb0e7c9266632b26a5d5a45329336f98deea7166a"),
    ("ShipmentHistory", "ShipmentHistory", ["warehouse", "disposal", "nStore", "opening", "history", "advance"],
     "d38c28cb5ea0de85bdc9bcc5d7c5cb4f493418ef30646b4b90ac1f148f7cb601"),
    ("RailLoad", "RailLoad", ["TrainKind", "maxReserve", "aboard", "compartmentCap"],
     "deab9e294eb7755972c8e0e9dff4a561367004964140339c6ecb75e41398b038"),
    ("BerthIndex", "BerthIndex", ["periodLimit", "usedDedicated", "loadingBranch", "yardRows", "cranes", "berth"],
     "769a7e62f5d4ae55aa5e518427d240b6cb92d5e921421d1bd4151d012fbd5bd5"),
    ("CloudRows", "CloudRows", ["groupUse", "firstEnd", "throughput", "dockingCost", "tailCost"],
     "8baa4c2420ce15f25a77e03e2a0e9e0a0f9253142ce94d6597398bfe058cea84"),
    ("NaturalExercise", "NaturalExercise", ["nDate", "exercise", "variance", "shortRate", "observedFiltration", "riskNeutralLaw"],
     "0cd6ff47f9e0f0dcafe17d690f54896d8f88b107a2aa2867b11f59380894524b"),
    ("EarlyBus", "EarlyBus", ["riderArrival", "boardsOn", "countRiders", "turnTime", "directionVisit"],
     "53c47ff8a49ca7426ce9f05459d86fc06c8cdf5635c111a739ebf5548d3d013e"),
    ("ObservedStock", "ObservedStock", ["depotCapacity", "customerHolding", "salePrice", "supplierHolding", "averageLimit", "hasAverageLimit"],
     "1defd462df9b40ea66662e36d3140e7a670f7b9de258678f3130b82e7008044a"),
    ("ReturnDepot", "ReturnDepot", ["finish", "customer", "fleet", "allowance", "energy", "wait"],
     "f6c83a0a09e716faaf10caef89974b619d99e9dd7f984d654deb2124b8770503"),
    ("JobSlots", "JobSlots", ["machineFinish", "assigned", "processing", "starts", "release"],
     "aac7eb63c48b17cc712c69669fe3ee3d0b808eace8008d0b4fb73f5843d56173"),
    ("TerminalFlow", "TerminalFlow", ["signedSquare", "pipePressureCoef", "resistorCoef", "nominationLo"],
     "88b3e6580aee4ffaad7d2da7830691993a578afeb43f2326a26930c367224a86"),
    ("ViaStops", "ViaStops", ["distanceAt", "countAt", "returnTime", "changeTime", "legalRoute"],
     "13abd29a31f7740b15a508ec0d8abfe74ae42dae5800fb03e3507f4fdd6bcb3b"),
    ("SlowParent", "SlowParent", ["pricingSupport", "parentCost", "bidSurplus", "genOk"],
     "311a7f4b8e847f7fbf897c58a94e73c3dd83e3e08ec872ff7a0bed78c0b23942"),
    ("Assort", "Assort", ["typical", "choiceProb", "validEnvironment", "compatible", "adversary", "contamination"],
     "250cfdfcadecd9eb8fe62c39f66b0d7f8da2775542a2ca6e99345dfbcde5155d"),
    ("StageTree", "StageTree", ["acquire", "allocate", "ancestor", "threshold", "confidence", "excess"],
     "55bd1f242da8d4e10d2d8f49fc34a6a2ec37a22c39338a5ffd547685097cc335"),
    ("MinePeriods", "MinePeriods", ["scheduleWeight", "earliest", "penaltyCost", "arrivals"],
     "fc29ed71b91be5288c510f2c13ae5236e1b00c117338107cee117698f12135b4"),
    ("UndirectedCuts", "ClusterEdge", ["insideCost", "clusterDemand", "crosses", "visitsCluster", "ceilR"],
     "d67a447663b88f1e6d157a198838906f99504da97cb842bfff44860affbdfaaa"),
    ("ClinicDispatch", "Dispatch", ["firstWeekBudget", "followingDays", "couriers", "shipPrev", "processPrev", "routeDistance"],
     "7e83ee821ba876b539c5a01952475d6e3d5c8f30d3a986355e53f13bb492c914"),
    ("ArcFlow", "ArcFlow", ["transportCap", "purchaseCap", "procurement", "activation", "foodLimit"],
     "b2d8db9bf36e2a327d2dcb0ad6897c937262e26543e362788b01b99c518cabff"),
    ("ActiveSegments", "ActiveSegments", ["breakpoint", "singleWeight", "pairRows", "squareRows", "adjacent"],
     "0576ec2829aa2e02a13311db95263622e0c22be5c5e9fad42870da5c74523216"),
    ("Unsupported449", "Unsupported449", ["FleetContinuationScopes", "stageModel", "DispatchRule", ".supplied"],
     "3dac78c8f48f063b68c5afb644b46010ad2ff39e1cc21890b44ec7ddf42bea5d"),
    ("CumulativeOrder", "CumulativeAbstract", ["cadlagNonnegativeTime", "finiteIncrementMean", "stieltjes", "brownianLaw"],
     "abdae0c7c3d4e9f97cc7be3da32c8dfcac3dfb2b6493f19c06f3326ff2777c03"),
    ("SquareExpectation", "SquareAbstract", ["densityCap", "measurablePolicy", "integrateJoint", "expectPrior"],
     "7db9f048ea818c7abed2414664ed0cbb8ffee7da0855a1dca9ea0994b5b181bf"),
    ("Prehistory531", "Prehistory531", ["cadlagNonnegativeTime", "finiteIncrementMean", "stieltjes", "brownianLaw"],
     "0b53bd32eb2a5aaf3425a45996a08e6f27e3de24b55066e10deaeeaa2ec5305d"),
    ("EventKernel", "Clocks59", ["arrival", "departure", "probability", "epoch"],
     "c1e8d85ad3c9c3fd9425ea73004869c3038378e4e0b13898db07b6cbcbb5147b"),
    ("FleetAligned", "FleetRaw", ["FleetArrivalScopes.model", ".rolling", "d.travel", "d.mass"],
     "5c30acaf9eee7255e0a541f22d656cda06af2b206f7410e954043722bf50331a"),
    ("Clocks59", "Clocks59", ["arrival", "departure", "probability", "epoch"],
     "5ad740766b92b24ffe5224f568949a8ab67de8897f0786074de67c48daec8b5d"),
    ("Tariff348", "Tariff348", ["changeAt","chargeEnd","beginTrip","chargeRate"],
     "0354990685dfa9db9212e42346efc361676366389dafcf200a79945fc6d7d5d2"),
    ("Promise512", "InitialPromise", ["priorPromise","arrivalGain","baseRate","intensity"],
     "e4e67750db79e61d467ddfc7ff6feac778ecc317fc45b3452950cd39d9b9b62a"),
    ("Simple537", "SingletonRegret", ["inDomain","priorMean","positiveSemidefinite","measured"],
     "1bd088f47c0049eda6010a3dedb1652e6876be6e7408a6179f376d67f281b897"),
)

# A matching wrapper only selects a candidate. The final theorem below
# quantifies over the actual reference and the freshly compiled submission.
EQUIVALENCES = (
    ("RelayJobs", "RelayJobs.equivalent", ["droneReady", "droneApproach", "airTotal", "courierTime", "deadhead", "horizon"],
     "6e3ec50b9d615c856f2d58ddcd9f55b137f5480677971406e8388bb22c9eec76"),
    ("Overnight", "Overnight.equivalent", ["powerRating", "uncertainty", "upperSOC", "peakDemand", "overlap", "chargerLife"],
     "d801a346f111e0a3827ffe386d65ecbaa66973353fee79327cf402fe96720118"),
    ("Commission", "Commission.equivalent", ["marketPrecision", "commission", "earningsDensity", "orderQuantile", "SignedIntegral.pos"],
     "fa21784fa4b556b2f805737077961fa3417cd20d0046617b82bd18b911e9d212"),
    ("Rebalance", "Rebalance.equivalent", ["distanceCost", "arcSum", "ceilInteger", "netOut", "tolerance", "selected"],
     "e02d559d9785fd425390a1f7828f3bfb6c2d2ca34869c1110f2c0f33d7856cc8"),
    ("Signal477", "Signal477.equivalent", ["stageOK", "redStart", "redEnd", "step"],
     "a6f52d194293b15b4041c17eaa132a1f83f96050cf660c3318aaf49f4688d1cb"),
    ("Care452", "Care452.wholeCertificate", ["CompleteCareAction.Parameter", "CompleteCareAction.Input", "CompleteCareAction.Result", "CompleteCareAction.model"],
     "203f2b32dd8642dd31debdcc215d00dbfa94070a7bfe6387212601a802c60b36"),
    ("Water489", "Water489.equivalent", ["gapLimit", "initialWater", "purchaseCost", "flushCost", "lostCost"],
     "05d5d0a53a5fd4c7167117ee053d9ab174caffa7fcae361d8447a4b07b5f8368"),
    ("Continuation449", "Continuation449.equivalent", ["FleetContinuationScopes", "stageModel", "DispatchRule", ".supplied"],
     "74ddb6f0782c36d6dade5585f1bc0b7d6688ed9141c66e056ca9a2b1f77b0430"),
    ("SurvivalIntegral", "SurvivalIntegral.both", ["forecastingCost", "probabilityHigh", "rebate", "distribution"],
     "380d384426957e9cd307a3174e2d636f838c6e1911ebcf5dde95eb2fa5c698d4"),
    ("AdaptedPolicy", "AdaptedPolicy.allPolicies", ["AdaptedBookingScopes", "printedHorizon", "probabilityLaw", "uniformDescription"],
     "547c2c4afcb17ac8d7a1e73ace7a3790cb5bb01f8d41ff8153e62e9228fd20c4"),
    ("ResourceColumns", "ResourceColumns.both", ["lastIndex", "primal", "d.use", "z.bid"],
     "88e7fd2316507f2bcf2f503efb8197ecdc8b7a373f1a686dd0eda45fdf5e3418"),
    ("MemoryProfit", "MemoryProfit.allPrices", ["ceilingPrice", "referencePrice", "partialProfit"],
     "643c42f2e565d689ad0acd823f92ff0223d7349f533dade7f8f0420963f3bac2"),
    ("Schedule75", "Schedule75.strictP0075", ["allows", "predecessor", "duration", "makespan"],
     "4a7433ded56708dde04c243e23eae169a02d5ae99c0d5c25750ca9a8f62bad7a"),
    ("Adaptive498", "AdaptivePricing.allPeriods", ["PrivateScalarPricing.Parameter",
     "PrivateScalarPricing.Input", "PrivateScalarPricing.Plan", "PrivateScalarPricing.model"],
     "a6a8e18e384c173bb7f3e3a80fe7a24a2f112b2f6596b48c5027a6490bf9a503"),
)


def _templates():
    for name, ns, fields, pin in SOURCES:
        yield name, ns + ".separation", fields, pin, False
    for name, theorem, fields, pin in EQUIVALENCES:
        yield name, theorem, fields, pin, True


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


ALIGNMENTS = {
    "AirSlots": ("AirSlots.operational", "AirSlots.refGraph", "AirSlots.candGraph",
                 ["AirSlots.decompose", "AirSlots.cost", "AirSlots.pathEq", "AirSlots.buildRange", "AirSlots.reserve", "AirSlots.balance", "AirSlots.validSequence", "AirSlots.validTiming", "AirSlots.service", "AirSlots.validTicket", "AirSlots.validDirect", "AirSlots.validConnection", "AirSlots.capEq", "AirSlots.airEq", "AirSlots.groundEq", "AirSlots.undo", "AirSlots.cleanSlot", "AirSlots.forward", "AirSlots.backward", "AirSlots.outside"]),
    "Wholesale": ("Wholesale.operational", "Wholesale.refGraph", "Wholesale.candGraph",
                 ["Wholesale.inZone", "Wholesale.regular", "Wholesale.root", "Wholesale.dProfit", "Wholesale.dWholesale", "Wholesale.gradPos", "Wholesale.increasingProfit", "Wholesale.decreasingChange", "Wholesale.atOpt", "Wholesale.moments", "Wholesale.cs", "Wholesale.boundary", "Wholesale.ratio", "Wholesale.convertRatio", "Wholesale.admissible", "Wholesale.fields"]),
    "RecoveryTree": ("RecoveryTree.operational", "RecoveryTree.refGraph", "RecoveryTree.candGraph",
                 ["RecoveryTree.finite", "RecoveryTree.inherited"]),
    "GridRecords": ("GridRecords.operational", "GridRecords.refGraph", "GridRecords.candGraph",
                 ["GridRecords.signs"]),
    "FreightBits": ("FreightBits.operational", "FreightBits.refGraph", "FreightBits.candGraph",
                 ["FreightBits.operational"]),
    "Platforms": ("Platforms.operational", "Platforms.refGraph", "Platforms.candGraph",
                 ["Platforms.conserved"]),
    "PolicyStages": ("PolicyStages.operational", "PolicyStages.refGraph", "PolicyStages.candGraph",
                 ["PolicyStages.information", "PolicyStages.initial", "PolicyStages.previous", "PolicyStages.trajectory", "PolicyStages.cost", "PolicyStages.constraints", "PolicyStages.legalData"]),
    "ReliefEndpoints": ("ReliefEndpoints.operational", "ReliefEndpoints.refGraph", "ReliefEndpoints.candGraph",
                 ["ReliefEndpoints.capacity", "ReliefEndpoints.active", "ReliefEndpoints.envelope", "ReliefEndpoints.gate", "ReliefEndpoints.includeDual", "ReliefEndpoints.positiveLevels", "ReliefEndpoints.collapse", "ReliefEndpoints.combine", "ReliefEndpoints.amount", "ReliefEndpoints.valid", "ReliefEndpoints.emptyLevels", "ReliefEndpoints.constraints", "ReliefEndpoints.outside"]),
    "OnlineOnly": ("OnlineOnly.operational", "OnlineOnly.refGraph", "OnlineOnly.candGraph",
                 ["OnlineOnly.forward", "OnlineOnly.backward", "OnlineOnly.whole"]),
    "RoadOrder": ("RoadOrder.operational", "RoadOrder.refGraph", "RoadOrder.candGraph",
                 ["RoadOrder.undo", "RoadOrder.combine", "RoadOrder.cap", "RoadOrder.forward", "RoadOrder.backward", "RoadOrder.cost"]),
    "PartitionCount": ("PartitionCount.operational", "PartitionCount.refGraph", "PartitionCount.candGraph",
                 ["PartitionCount.undo", "PartitionCount.back", "PartitionCount.logarithm", "PartitionCount.chooseBucket", "PartitionCount.partition", "PartitionCount.constraints", "PartitionCount.cost"]),
    "LostSales": ("LostSales.operational", "LostSales.refGraph", "LostSales.candGraph",
                 ["LostSales.measurable", "LostSales.fixed", "LostSales.idempotent", "LostSales.support", "LostSales.restrictPolicy", "LostSales.extendPolicy", "LostSales.netEq", "LostSales.costEq", "LostSales.nextEq", "LostSales.legalStep", "LostSales.orderSum", "LostSales.transfer", "LostSales.objective"]),
    "CraneOptions": ("CraneOptions.operational", "CraneOptions.refGraph", "CraneOptions.candGraph",
                 ["CraneOptions.canon", "CraneOptions.undo", "CraneOptions.project", "CraneOptions.weight", "CraneOptions.index", "CraneOptions.shore", "CraneOptions.approach", "CraneOptions.constraints", "CraneOptions.cost"]),
    "EdgeObservation": ("EdgeObservation.operational", "EdgeObservation.refGraph", "EdgeObservation.candGraph",
                 ["EdgeObservation.indexed", "EdgeObservation.count", "EdgeObservation.neighbors", "EdgeObservation.degree", "EdgeObservation.colors", "EdgeObservation.isolate", "EdgeObservation.edges", "EdgeObservation.cutCount", "EdgeObservation.agree", "EdgeObservation.objective"]),
    "TransferArcs": ("TransferArcs.operational", "TransferArcs.refGraph", "TransferArcs.candGraph",
                 ["TransferArcs.canon", "TransferArcs.undo", "TransferArcs.cost", "TransferArcs.byType", "TransferArcs.collect", "TransferArcs.constraints"]),
    "FleetLoops": ("FleetLoops.operational", "FleetLoops.refGraph", "FleetLoops.candGraph",
                 ["FleetLoops.retain", "FleetLoops.recover", "FleetLoops.fleet", "FleetLoops.agree", "FleetLoops.demand", "FleetLoops.nonnegative", "FleetLoops.matchPlan", "FleetLoops.canonical", "FleetLoops.unique", "FleetLoops.fee", "FleetLoops.cost"]),
    "PortSlots": ("PortSlots.operational", "PortSlots.refGraph", "PortSlots.candGraph",
                 ["PortSlots.clear", "PortSlots.block", "PortSlots.timeBlock", "PortSlots.dockTransitions", "PortSlots.timeTransitions", "PortSlots.disjointSpace", "PortSlots.disjointTime", "PortSlots.uniqueLoc", "PortSlots.order", "PortSlots.busy", "PortSlots.remaining", "PortSlots.align", "PortSlots.price"]),
    "DepotLabels": ("DepotLabels.operational", "DepotLabels.refGraph", "DepotLabels.candGraph",
                 ["DepotLabels.inv", "DepotLabels.customer", "DepotLabels.inputReset", "DepotLabels.planReset", "DepotLabels.undo", "DepotLabels.restore", "DepotLabels.capacityFromFlow", "DepotLabels.cost", "DepotLabels.incidentEq", "DepotLabels.decomp", "DepotLabels.witness"]),
    "FlightTicks": ("FlightTicks.operational", "FlightTicks.refGraph", "FlightTicks.candGraph",
                 ["FlightTicks.invert", "FlightTicks.unroll", "FlightTicks.reroll", "FlightTicks.position", "FlightTicks.globalMono", "FlightTicks.advance", "FlightTicks.globalConnection", "FlightTicks.constraints", "FlightTicks.fullChange", "FlightTicks.shiftedTime", "FlightTicks.cost"]),
    "SalePath": ("SalePath.operational", "SalePath.refGraph", "SalePath.candGraph",
                 ["SalePath.onSegment", "SalePath.path", "SalePath.income", "SalePath.written", "SalePath.step", "SalePath.unique", "SalePath.canonical", "SalePath.retain", "SalePath.unitLaw"]),
    "BerthIndex": ("BerthIndex.operational", "BerthIndex.refGraph", "BerthIndex.candGraph",
                 ["BerthIndex.inverse", "BerthIndex.roundTrip", "BerthIndex.crane", "BerthIndex.berth", "BerthIndex.balance", "BerthIndex.same", "BerthIndex.value"]),
    "CloudRows": ("CloudRows.operational", "CloudRows.refGraph", "CloudRows.candGraph",
                 ["CloudRows.retain", "CloudRows.count", "CloudRows.knownEarly", "CloudRows.usedBlock", "CloudRows.amountCost", "CloudRows.nonnegative", "CloudRows.value", "CloudRows.closed", "CloudRows.project", "CloudRows.recover"]),
    "ReturnDepot": ("ReturnDepot.operational", "ReturnDepot.refGraph", "ReturnDepot.candGraph",
                 ["ReturnDepot.retain", "ReturnDepot.closed", "ReturnDepot.ceilTest", "ReturnDepot.castCount", "ReturnDepot.castCut", "ReturnDepot.constraints", "ReturnDepot.cost"]),
    "JobSlots": ("JobSlots.operational", "JobSlots.refGraph", "JobSlots.candGraph",
                 ["JobSlots.retain", "JobSlots.flag", "JobSlots.active", "JobSlots.constraints", "JobSlots.cost"]),
    "TerminalFlow": ("TerminalFlow.operational", "TerminalFlow.refGraph", "TerminalFlow.candGraph",
                 ["TerminalFlow.retain", "TerminalFlow.closed", "TerminalFlow.unchanged", "TerminalFlow.recover", "TerminalFlow.project", "TerminalFlow.cost", "TerminalFlow.submittedCost", "TerminalFlow.pointwise"]),
    "SlowParent": ("SlowParent.operational", "SlowParent.refGraph", "SlowParent.candGraph",
                 ["SlowParent.retain", "SlowParent.closed", "SlowParent.energy", "SlowParent.cost", "SlowParent.recover", "SlowParent.project"]),
    "Assort": ("Assort.operational", "Assort.refGraph", "Assort.candGraph",
                 ["Assort.retain", "Assort.rows", "Assort.single", "Assort.constructed", "Assort.support", "Assort.evaluated", "Assort.result"]),
    "StageTree": ("StageTree.operational", "StageTree.refGraph", "StageTree.candGraph",
                 ["StageTree.retain", "StageTree.stockRoot", "StageTree.stockStep", "StageTree.ancestorLe", "StageTree.unique", "StageTree.project", "StageTree.recover", "StageTree.value"]),
    "MinePeriods": ("MinePeriods.operational", "MinePeriods.refGraph", "MinePeriods.candGraph",
                 ["MinePeriods.roundTrip", "MinePeriods.retain", "MinePeriods.constraints", "MinePeriods.cost"]),
    "UndirectedCuts": ("ClusterEdge.operational", "ClusterEdge.refGraph", "ClusterEdge.candGraph",
                 ["ClusterEdge.orient", "ClusterEdge.ceilTest", "ClusterEdge.allCuts", "ClusterEdge.capacity", "ClusterEdge.matchRows", "ClusterEdge.retain", "ClusterEdge.roundTrip", "ClusterEdge.sameCost"]),
    "ClinicDispatch": ("Dispatch.operational", "Dispatch.refGraph", "Dispatch.candGraph",
                 ["Dispatch.retain", "Dispatch.prev", "Dispatch.countVisit", "Dispatch.recover", "Dispatch.project", "Dispatch.value"]),
    "ArcFlow": ("ArcFlow.operational", "ArcFlow.refGraph", "ArcFlow.candGraph",
                ["ArcFlow.retains", "ArcFlow.cost", "ArcFlow.project", "ArcFlow.recover"]),
    "ActiveSegments": ("ActiveSegments.operational", "ActiveSegments.refGraph", "ActiveSegments.candGraph",
                       ["ActiveSegments.retains", "ActiveSegments.bounds", "ActiveSegments.toCandidate",
                        "ActiveSegments.liftPlan"]),
    "FleetAligned": ("FleetAligned.operational", "FleetAligned.refGraph", "FleetAligned.candGraph",
                     ["FleetAligned.retains", "FleetAligned.preserve", "FleetAligned.objective"]),
}


# The abstract interfaces expose uninterpreted predicates and expectations.
# Check the *unchanged* pair on genuine measures, separately from the raw
# witness. None of these goals assume the desired objective or graph equality.
SOURCE_LAWS = {
    "UnitMarginals": (
        "UnitMarginals.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → UnitMarginals.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"UnitMarginals.square", "UnitMarginals.marginals", "UnitMarginals.objective", "UnitMarginals.constraints"}),
    "IdleRate": (
        "IdleRate.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → IdleRate.Law d → ∀ y v,
          PlanGraph.Reachable (IdleRate.refGraph p) d y v ↔
          PlanGraph.Reachable (IdleRate.candGraph p) d y v""",
        {"IdleRate.stationary", "IdleRate.calculus", "IdleRate.integrate", "IdleRate.original", "IdleRate.busyDiff", "IdleRate.lipschitz", "IdleRate.idleLipschitz", "IdleRate.growth", "IdleRate.constraints", "IdleRate.objective"}),
    "RecoveryRoutes": (
        "RecoveryRoutes.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → RecoveryRoutes.Ready d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"RecoveryRoutes.path", "RecoveryRoutes.sumSet", "RecoveryRoutes.member", "RecoveryRoutes.countRow", "RecoveryRoutes.baseRow", "RecoveryRoutes.slotRow", "RecoveryRoutes.cost", "RecoveryRoutes.constraints", "RecoveryRoutes.pointwise", "RecoveryRoutes.operational"}),
    "DroneLegs": (
        "DroneLegs.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → DroneLegs.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"DroneLegs.slack", "DroneLegs.diagonal", "DroneLegs.flow", "DroneLegs.costEq", "DroneLegs.pointwise", "DroneLegs.trial", "DroneLegs.legalData"}),
    "ChargeBound": (
        "ChargeBound.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → ∀ y v,
          PlanGraph.Reachable (ChargeBound.refGraph p) d y v ↔
          PlanGraph.Reachable (ChargeBound.candGraph p) d y v""",
        {"ChargeBound.rank", "ChargeBound.lb", "ChargeBound.cap", "ChargeBound.chain", "ChargeBound.norm", "ChargeBound.pointwise", "ChargeBound.operational", "ChargeBound.strictWhenActive", "ChargeBound.overcharge"}),
    "FeederArea": (
        "FeederArea.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → FeederArea.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"FeederArea.pickup", "FeederArea.dropoff", "FeederArea.bounded", "FeederArea.combined", "FeederArea.constraints", "FeederArea.objective"}),
    "TripTimes": (
        "TripTimes.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → TripTimes.sameTime d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"TripTimes.recover", "TripTimes.balance", "TripTimes.flag", "TripTimes.cost", "TripTimes.exactModel", "TripTimes.pointwise", "TripTimes.sampleFeasible"}),
    "CargoWeights": (
        "CargoWeights.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → CargoWeights.physical d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"CargoWeights.count", "CargoWeights.halfA", "CargoWeights.halfB", "CargoWeights.pair", "CargoWeights.except", "CargoWeights.cost", "CargoWeights.constraints", "CargoWeights.pointwise"}),
    "DispatchSwap": (
        "DispatchSwap.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → DispatchSwap.Law d → ∀ y v,
          PlanGraph.Reachable (DispatchSwap.refGraph p) d y v ↔
          PlanGraph.Reachable (DispatchSwap.candGraph p) d y v""",
        {"DispatchSwap.inverse", "DispatchSwap.flag", "DispatchSwap.constraints", "DispatchSwap.cardinal", "DispatchSwap.transition", "DispatchSwap.split", "DispatchSwap.objective"}),
    "FlightFuel": (
        "FlightFuel.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → FlightFuel.Law d → ∀ y v,
          PlanGraph.Reachable (FlightFuel.refGraph p) d y v ↔
          PlanGraph.Reachable (FlightFuel.candGraph p) d y v""",
        {"FlightFuel.inverse", "FlightFuel.billed", "FlightFuel.energy", "FlightFuel.restore", "FlightFuel.forward", "FlightFuel.backward", "FlightFuel.fixed", "FlightFuel.sameCost", "FlightFuel.cost", "FlightFuel.trial"}),
    "ReviewWindows": (
        "ReviewWindows.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → ReviewWindows.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"ReviewWindows.arrivals", "ReviewWindows.available", "ReviewWindows.constraints", "ReviewWindows.window", "ReviewWindows.average", "ReviewWindows.objective", "ReviewWindows.comparison"}),
    "EffortRates": (
        "EffortRates.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → EffortRates.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"EffortRates.liability", "EffortRates.high", "EffortRates.intensities", "EffortRates.strategies", "EffortRates.incentives", "EffortRates.constraints", "EffortRates.objective"}),
    "CouplingMinimum": (
        "CouplingMinimum.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → CouplingMinimum.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"CouplingMinimum.rangeEq", "CouplingMinimum.finite", "CouplingMinimum.attain", "CouplingMinimum.constraints", "CouplingMinimum.objective"}),
    "ParcelPairs": (
        "ParcelPairs.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → ParcelPairs.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"ParcelPairs.unit", "ParcelPairs.pairs", "ParcelPairs.constraints", "ParcelPairs.billing", "ParcelPairs.objective"}),
    "ChargingTime": (
        "ChargingTime.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → ChargingTime.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"ChargingTime.integral", "ChargingTime.endpoints", "ChargingTime.duration", "ChargingTime.same", "ChargingTime.constraints", "ChargingTime.objective", "ChargingTime.allRates"}),
    "ControlPaths": (
        "ControlPaths.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
           (WholeReference.model p).accepts d → ControlPaths.Law d →
           (∀ y v, PlanGraph.Reachable (WholeReference.model p) d y v →
             PlanGraph.Reachable (submitted p) d y v) ∧
           (∀ x v, PlanGraph.Reachable (submitted p) d x v →
             ∃ y, ControlPaths.Same d x y ∧ PlanGraph.Reachable (WholeReference.model p) d y v)""",
        {"ControlPaths.finite","ControlPaths.retain","ControlPaths.recover",
         "ControlPaths.project","ControlPaths.value","ControlPaths.objective",
         "FiniteRenewal.minGap","FiniteRenewal.admissible","FiniteRenewal.third",
         "FiniteRenewal.past","FiniteRenewal.nextIncrement","FiniteRenewal.impossible","FiniteRenewal.idle"}),
    "FuelDomain": (
        "FuelDomain.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → FuelDomain.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"FuelDomain.retain", "FuelDomain.measurable", "FuelDomain.bounds", "FuelDomain.samePath", "FuelDomain.unchanged", "FuelDomain.constraints", "FuelDomain.dropLast", "FuelDomain.objective"}),
    "Reflector": (
        "Reflector.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → Reflector.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"Reflector.starts", "Reflector.monotone", "Reflector.reflected", "Reflector.baseEq", "Reflector.constraints", "Reflector.objective"}),
    "ClockOrigin": (
        "ClockOrigin.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (WholeReference.model p).accepts d → ClockOrigin.Law d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"ClockOrigin.zeroCount", "ClockOrigin.noActivity", "ClockOrigin.constraints", "ClockOrigin.objective"}),
    "ShipmentHistory": (
        "ShipmentHistory.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
           (WholeReference.model p).accepts d → ShipmentHistory.Valid d → ∀ y v,
           PlanGraph.Reachable (WholeReference.model p) d y v ↔
           PlanGraph.Reachable (submitted p) d y v""",
        {"ShipmentHistory.prefixBound","ShipmentHistory.total","ShipmentHistory.sales",
         "ShipmentHistory.constraints","ShipmentHistory.objective"}),
    "PricingHistory": (
        "PricingHistory.realSeason",
        """∀ {p : WholeReference.Parameter} [MeasurableSpace p.Omega] (d : WholeReference.Input p),
           (WholeReference.model p).accepts d → PricingHistory.Valid d →
           (∀ x : WholeReference.Plan p, (WholeReference.model p).feasible d x →
           Nonempty (PricingHistory.Season d x)) → ∀ y v,
           PlanGraph.Reachable (WholeReference.model p) d y v ↔
           PlanGraph.Reachable (submitted p) d y v""",
        {"PricingHistory.sales","PricingHistory.constraints","PricingHistory.objective",
         "PricingHistory.upper","PricingHistory.splitRevenue","PricingHistory.full"}),
    "NaturalExercise": (
        "NaturalExercise.full",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          NaturalExercise.Natural d → ∀ y v,
          PlanGraph.Reachable (WholeReference.model p) d y v ↔
          PlanGraph.Reachable (submitted p) d y v""",
        {"NaturalExercise.common", "NaturalExercise.constraints", "NaturalExercise.objective"}),
    "CumulativeOrder": (
        "PaidAmounts.allOrders",
        """∀ {p : WholeReference.Parameter} (d : WholeReference.Input p),
          (∀ g, Cumulative531.cadlag g → d.cadlagNonnegativeTime g) →
          (∀ x : WholeReference.Plan p, (WholeReference.model p).feasible d x →
             ∀ w, PaidAmounts.fromOrders (x.up w) ∧ PaidAmounts.fromOrders (x.down w)) →
          ∀ y v, PlanGraph.Reachable (WholeReference.model p) d y v ↔
                 PlanGraph.Reachable (submitted p) d y v""",
        {"Cumulative531.repaired", "Cumulative531.value", "PaidAmounts.continuityOfCounts"}),
    "SquareExpectation": (
        "BorelSquare.full",
        """∀ {p : WholeReference.Parameter} [MeasurableSpace p.Visible]
          [MeasurableSpace p.Hidden] [MeasurableSpace p.Hist] {d : WholeReference.Input p},
          (WholeReference.model p).accepts d →
          (∀ x : WholeReference.Plan p, (WholeReference.model p).feasible d x →
            Nonempty (BorelSquare.Data d x)) →
          ∀ y v, PlanGraph.Reachable (WholeReference.model p) d y v ↔
                 PlanGraph.Reachable (submitted p) d y v""",
        {"Square541.prices", "SquareProbability.business", "BorelSquare.smaller",
         "BorelSquare.regular", "BorelSquare.realize"}),
}


# Keep historical tasks separate. This extra theorem never authorizes a pass
# for the current reference. A consumer must verify the sent statement hash.
DELIVERED = {
    "MasterRoutes": ("b491788749ce06f434c599ac5cfb8cdef71b94db22052b0b9198ddced0ca57b9",
                     ("binary","domain","removeDomain","linkMask","constraints","cost","pointwise")),
    "SentClinic": ("a6ca3c8705d3f15ff2167c63a1209e01fae42fd72d78c7810d384232dc452531",
                   ("recover","project","cost","chooseMax","constraints")),
    "FixedDispatch": ("bede911a65ed2e5cc87003fb4e9e158cb3717815f36a0118557868fab3f17835",
                      ("admitted","transcribed","decode","normal","cost","pointwise")),
}


CONDITIONED = {
    "FuelPieces": "按原稿第一断点为零，末断点覆盖非负出力上限。适用任意非凸分段线性费用。",
    "AppointmentSlots": "到诊人数至少为一，按真实位置恢复时隙并规范未使用辅助坐标。",
    "HubTrips": "每条出行的起终点不同。同站时流量条件发生冲突。",
    "MaintenanceCuts": "维护设备数至少为一。空集须区分自然数截断与原稿有符号减法。",
    "PathShares": "每个时段的每个起终点对均有可用路径。正需求无路径时存在反例。"
}


def _gated(raw, name, target, positive):
    gate = "checkedEquivalence" if positive else "checkedSeparation"
    goal = "∀ p, PlanGraph.Equivalent (WholeReference.model p) (submitted p)"
    if not positive:
        goal = "¬ (" + goal + ")"
    exact = raw.decode() + f"\ntheorem {gate} : {goal} := {target}\n#print axioms {gate}\n"
    if name in ALIGNMENTS:
        theorem, ref, cand, _ = ALIGNMENTS[name]
        exact += (f"theorem checkedAlignedGraph : ∀ p, PlanGraph.Equivalent ({ref} p) ({cand} p)"
                  f" := {theorem}\n#print axioms checkedAlignedGraph\n")
    if name in SOURCE_LAWS:
        theorem, statement, _ = SOURCE_LAWS[name]
        exact += (f"theorem checkedSourceGraph : {statement} := @{theorem}\n"
                  "#print axioms checkedSourceGraph\n")
    if name in CONDITIONED:
        exact += (f"theorem checkedConditionedGraph : ∀ p, PlanGraph.Equivalent "
                  f"({name}.refGraph p) ({name}.candGraph p) := {name}.operational\n"
                  "#print axioms checkedConditionedGraph\n")
    if name in DELIVERED:
        sha, required = DELIVERED[name]
        if not all(f"#print axioms {name}.{lemma}\n" in exact for lemma in required):
            raise ValueError("missing delivered-model theorem")
        exact += (f"-- statement {sha}\n"
                  f"theorem checkedDeliveredGraph : ∀ p, PlanGraph.Equivalent "
                  f"({name}.refGraph p) ({name}.candGraph p) := {name}.operational\n"
                  "#print axioms checkedDeliveredGraph\n")
    return exact


def certified_alignment(receipt):
    return _verified_pair(receipt, ALIGNMENTS)


def certified_laws(receipt):
    return _verified_pair(receipt, SOURCE_LAWS)


# Only independently reviewed witnesses whose construction enforces the
# problem's original data/plan conditions can establish a business mismatch.
WITNESSES = {
    "ArrivalWindow": ("ArrivalWindow.separation", {"ArrivalWindow.legalData", "ArrivalWindow.early", "ArrivalWindow.submittedPlan", "ArrivalWindow.fare", "ArrivalWindow.impossible"}),
    "IdleRoute": ("IdleRoute.separation", {"IdleRoute.legalData", "IdleRoute.allowed", "IdleRoute.impossible"}),
    "RedEnd": ("RedEnd.separation", {"RedEnd.legalData", "RedEnd.submittedPlan", "RedEnd.impossible"}),
    "LaunchClocks": ("LaunchClocks.separation", {"LaunchClocks.legalData", "LaunchClocks.submittedPlan", "LaunchClocks.impossible"}),
    "OriginWait": ("OriginWait.separation", {"OriginWait.legalData", "OriginWait.witness", "OriginWait.fare", "OriginWait.impossible"}),
    "LastDwell": ("LastDwell.separation", {"LastDwell.legalData", "LastDwell.submittedPlan", "LastDwell.impossible"}),
    "OtherGarage": ("OtherGarage.separation", {"OtherGarage.legalData", "OtherGarage.submittedPlan", "OtherGarage.impossible"}),
    "PickupClock": ("PickupClock.separation", {"PickupClock.legalData", "PickupClock.submittedPlan", "PickupClock.impossible"}),
    "DepotMix": ("DepotMix.separation", {"DepotMix.legalData", "DepotMix.total", "DepotMix.countNat", "DepotMix.countR", "DepotMix.submittedPlan", "DepotMix.impossible"}),
    "OutageCost": ("OutageCost.separation", {"OutageCost.accepted", "OutageCost.inverse", "OutageCost.publicPlan", "OutageCost.submittedPlan", "OutageCost.reversal"}),
    "EveryStop": ("EveryStop.separation", {"EveryStop.legalData", "EveryStop.coversHorizon", "EveryStop.submittedPlan", "EveryStop.charge", "EveryStop.impossible"}),
    "BatteryDomain": ("BatteryDomain.separation", {"BatteryDomain.legalData", "BatteryDomain.submittedPlan",
         "BatteryDomain.unchanged", "BatteryDomain.fullDomain", "BatteryDomain.impossible"}),
    "RailLoad": ("RailLoad.separation", {"RailLoad.legalData", "RailLoad.submittedPlan",
        "RailLoad.handlingAll", "RailLoad.impossible"}),
    "EarlyBus": ("EarlyBus.separation", {"EarlyBus.accepted", "EarlyBus.feasible",
        "EarlyBus.nonnegative", "EarlyBus.cap", "EarlyBus.links", "EarlyBus.exclusion"}),
    "ViaStops": ("ViaStops.separation", {"ViaStops.positive", "ViaStops.accepted",
        "ViaStops.feasible", "ViaStops.exclusion"}),
    "ObservedStock": ("ObservedStock.separation", {"ObservedStock.legal", "ObservedStock.sameState",
        "ObservedStock.history", "ObservedStock.permitted", "ObservedStock.excluded",
        "ObservedStock.atEveryLaw"}),
}


def certified_witness(receipt):
    return _verified_pair(receipt, WITNESSES)


def _verified_pair(receipt, registry):
    route = "live-pair-alignment" if registry is ALIGNMENTS else "live-pair-separation"
    if (receipt.get("stage") != "lean" or receipt.get("interface") not in ("default", "r20")
            or receipt.get("example_based")
            or receipt.get("variants") is not None or receipt.get("whole") != "different"
            or receipt.get("proof_route") != route):
        return False
    strict = receipt.get("strict_check") or {}
    binding = receipt.get("lean_binding") or {}
    if strict.get("status") != "different" or not re.fullmatch("[a-f0-9]{64}", str(strict.get("audit_sha256"))):
        return False
    for key in ("compiled_submission_sha256", "reference_sha256"):
        if not re.fullmatch("[a-f0-9]{64}", str(binding.get(key))) or binding[key] != strict.get(key):
            return False
    for name, namespace, _, pin in SOURCES:
        if name not in registry or strict.get("source_sha256") != pin:
            continue
        try:
            raw = (Path(__file__).with_suffix("") / (name + ".lean")).read_bytes().replace(b"\r\n", b"\n")
        except OSError:
            return False
        if digest(raw) != pin:
            return False
        exact = _gated(raw, name, namespace + ".separation", False)
        names = re.findall(r"(?m)^#print axioms ([\w.]+)$", exact)
        proof, *_, required = registry[name]
        gate = ("checkedSourceGraph" if registry is SOURCE_LAWS else
                "checkedSeparation" if registry is WITNESSES else "checkedAlignedGraph")
        return (strict.get("gate_sha256") == digest(exact.encode()) and strict.get("theorems") == names
                and {proof, "checkedSeparation", gate, *required} <= set(names))
    return False


SCOPED = {
    "DemandDomain": (("netDomain", "nominal", "noise", "target", "subsidy", "admissible"),
        "79ae1f216b28a0b8266eed3ed9d8437a78dbea923ff41309b7d4fb310e0712e2", "DemandDomain.A1",
        "原稿 A1 要求每个有效价格下实际需求几乎必然非负。在此假设下等价。未覆盖原稿另述的需求截断分支。"),
}


def scoped_graph(work, compiler):
    """Supplementary graph under an explicit manuscript law, never a strict score."""
    w = Path(work)
    ref = (w / "WholeReference.lean").read_bytes()
    for name, (fields, pin, law, condition) in SCOPED.items():
        if proof_limits.expired() or not all(k.encode() in ref for k in fields):
            continue
        phase = proof_limits.current_phase()
        try:
            raw = (Path(__file__).with_suffix("") / (name+".lean")).read_bytes().replace(b"\r\n", b"\n")
            if digest(raw) != pin:
                continue
            source = raw.decode() + f"""
theorem checkedScopedGraph : ∀ {{p : WholeReference.Parameter}} (d : WholeReference.Input p),
    (WholeReference.model p).accepts d → {law} d → ∀ y v,
    PlanGraph.Reachable (WholeReference.model p) d y v ↔
    PlanGraph.Reachable (submitted p) d y v := @{name}.full
#print axioms checkedScopedGraph
"""
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", source)
            proof_limits.mark_phase("scoped-" + name)
            with proof_limits.attempt_window(55):
                log = basis.rows.run_lean(compiler, w, ["-j1", "--stdin"], source)
                if "sorryAx" in log or "declaration uses 'sorry'" in log:
                    continue
                basis.rows.audit(log, names)
            return dict(trial=name, law=law, condition=condition, scoring=False, theorems=names,
                        source_sha256=pin, gate_sha256=digest(source.encode()), audit_sha256=digest(log.encode()),
                        reference_sha256=digest(ref), compiled_submission_sha256=digest((w/"Submission.lean").read_bytes()))
        except (OSError, RuntimeError, ValueError, subprocess.TimeoutExpired):
            continue
        finally:
            proof_limits.mark_phase(phase)
    return None


def allocation_gate(work, compiler):
    """Prove one rule works for every size. Preserve the stricter two-rule score."""
    w = Path(work)
    raw = (Path(__file__).with_suffix("") / "PartialDelivery.lean").read_bytes().replace(b"\r\n", b"\n")
    if digest(raw) != "b638f1ea7aeb93f43d200c788b964d2bad10f52465ddee204707f13c5b6c6768" or proof_limits.expired():
        return None
    goal = """theorem checkedAllocation : ∃ r : AllocationVariants.AllocationRule,
        ∀ n, PlanGraph.Equivalent (AllocationVariants.model r n) (submitted n) :=
      PartialDelivery.full
    #print axioms checkedAllocation
    """
    # Reuse the two-customer witness from the release checked by
    # verify_allocation_conventions. Reprove separation against the actual AST.
    proof_file = w / "AllocationWitness.txt"
    if not proof_file.is_file():
        return None
    route = proof_file.read_text(encoding="utf-8")
    proof, sep, _ = route.partition("theorem wholeModelsDiffer")
    if not sep or "namespace RouteCounterexample" not in proof:
        return None
    lemmas = "namespace RouteCounterexample" + proof.split("namespace RouteCounterexample", 1)[1]
    source = raw.decode() + "\n" + goal + "\n" + lemmas + """
end
end RouteCounterexample
open RouteCounterexample AllocationVariants
theorem checkedDivisible : ∀ n, PlanGraph.Equivalent (model .divisible n) (submitted n) :=
  PartialDelivery.equivalent
theorem checkedUnits : ¬ (∀ n, PlanGraph.Equivalent (model .wholeUnits n) (submitted n)) := by
  intro h
  let v := (model .divisible 2).value data plan
  have a := ((checkedDivisible 2).2 data data_legal plan v).mp ⟨plan,continuousPlan,rfl,rfl⟩
  obtain ⟨other, hf, hp, _⟩ := ((h 2).2 data data_legal plan v).mpr a
  change other = plan at hp
  exact integerPlan (hp ▸ hf)
#print axioms checkedDivisible
#print axioms checkedUnits
"""
    names = re.findall(r"(?m)^ *#print axioms ([\w.]+)$", source)
    phase = proof_limits.current_phase()
    try:
        proof_limits.mark_phase("pair-allocation")
        with proof_limits.attempt_window(65):
            log = basis.rows.run_lean(compiler, w, ["-j1", "--stdin"], source)
            if "sorryAx" in log or "declaration uses 'sorry'" in log:
                return None
            basis.rows.audit(log, names)
        return dict(rule="divisible", criterion="exists-rule-for-all-sizes", theorems=names,
                    witness_sha256=digest(route.encode()),
                    source_sha256=digest(raw), gate_sha256=digest(source.encode()), audit_sha256=digest(log.encode()),
                    binding={n: digest((w / n).read_bytes()) for n in ("Submission.lean", "AllocationVariants.lean")})
    except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
        return None
    finally:
        proof_limits.mark_phase(phase)


def _bound_templates(pid, ref, compiled):
    """Only select an additional proof for the exact frozen pair of modules.

    File hashes select the proof to try. The live Lean type check below
    decides the result, including the direction of a counterexample.
    """
    if isinstance(pid, str) and re.fullmatch(r"P[0-9]{4}", pid):
        folder = Path(__file__).with_name("strict_frozen")
        try:
            entry = json.loads((folder / "index.json").read_bytes()).get(pid)
            if (entry and entry["reference"] == digest(ref)
                    and entry["compiled"] == digest(compiled)
                    and re.fullmatch(r"[\w.]+", entry["theorem"])
                    and entry["verdict"] in ("equivalent", "different")):
                yield (pid, entry["theorem"], (), entry["proof"], entry["verdict"] == "equivalent",
                       folder / (pid + ".lean"), True)
        except (OSError, ValueError, TypeError, KeyError):
            pass
    for template in _templates():
        yield (*template, Path(__file__).with_suffix("") / (template[0] + ".lean"), False)


def attempt(pid, work, compiler, *, positive_only=False):
    """A field signature only suggests a trial. A failed lemma gives no verdict."""
    w = Path(work)
    ref = (w / "WholeReference.lean").read_bytes()
    compiled = (w / "Submission.lean").read_bytes()
    phase = proof_limits.current_phase()
    for name, target, fields, pin, positive, file, pinned in _bound_templates(pid, ref, compiled):
        if positive_only and not positive:
            continue
        if not all(k.encode() in ref for k in fields) or proof_limits.expired():
            continue
        try:
            raw = file.read_bytes().replace(b"\r\n", b"\n")
            if digest(raw) != pin:
                continue
            proof_limits.mark_phase("pair-" + name)
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", raw.decode())
            if target not in names:
                continue
            # The checker supplies the final theorem type. A theorem about a
            # component, auxiliary predicate or another plan cannot inhabit it.
            exact = _gated(raw, name, target, positive)
            names = re.findall(r"(?m)^#print axioms ([\w.]+)$", exact)
            # Pinned certificates that reduce large ground instances can take
            # longer than the default trial. Keep the shared deadline intact.
            large = any(int(n) >= 8000000 for n in
                        re.findall(r"(?m)^set_option maxHeartbeats (\d+)$", raw.decode()))
            with proof_limits.attempt_window(240 if (large or pinned) else 55):
                log = basis.rows.run_lean(compiler, w, ["-j1", "--stdin"], exact)
                if "sorryAx" in log or "declaration uses 'sorry'" in log:
                    continue
                basis.rows.audit(log, names)
            if proof_limits.expired():
                return None
            evidence = dict(status="equivalent" if positive else "different", theorems=names,
                            source_sha256=pin, gate_sha256=digest(exact.encode()),
                            audit_sha256=digest(log.encode()), reference_sha256=digest(ref),
                            compiled_submission_sha256=digest(compiled))
            if positive:
                evidence.update(route="live-pair-equivalence", criterion="PlanGraph.Equivalent",
                                scope="reference-only", log_sha256=evidence["audit_sha256"])
                return dict(problem=pid, stage="lean", criterion="lean-plan-1",
                            whole="equivalent", scope="reference-only", strict_result="correct",
                            certificate="universal-whole-equivalence", proof_route=evidence["route"],
                            strict_check=evidence, effective_check={"fixed": evidence},
                            business_status="equivalent")
            if name in DELIVERED:
                evidence["sent_statement_sha256"] = DELIVERED[name][0]
            if name in CONDITIONED:
                evidence["scope_condition"] = CONDITIONED[name]
            return dict(problem=pid, stage="lean", criterion="lean-plan-1",
                        whole="different", scope="reference-only", strict_result="not-passed",
                        certificate="refutation-of-whole-equivalence",
                        proof_route="live-pair-alignment" if name in ALIGNMENTS else "live-pair-separation",
                        strict_check=evidence, business_status="counterexample-needs-review")
        except (ValueError, OSError, RuntimeError, subprocess.TimeoutExpired):
            continue
        finally:
            proof_limits.mark_phase(phase)
    return None
