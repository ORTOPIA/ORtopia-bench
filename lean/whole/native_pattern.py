"""Match a reviewed full expression tree, then replay its transfer proof against the pinned reference."""

from collections import Counter
from hashlib import sha256
from pathlib import Path
import json
import os
import shutil
import tempfile
from . import basis, general_kernel, native_projection
from syntax import preflight

HERE = Path(__file__).resolve().parent
PROFILES = {
    "P0440": (
        "credit",
        "NativeCredit",
        (
            "highCashCharacterization",
            "lawEq",
            "span",
            "bankPoly",
            "supplierPoly",
            "cashPeak",
            "leastThreshold",
            "bankSecant",
            "repaymentRatio",
            "bankMarginal",
            "tradeDrop",
            "thresholdSwitch",
            "equalitiesInCredit",
            "positiveSwitchPrincipalGap",
            "supportingGain",
            "fundedCompetitor",
            "bankResponseExists",
        ),
        "在均匀需求下，本地数学复核证明三种融资条件恰好给出全部最优响应，并保持供应商收益。Lean 已核验积分、边际收益及高现金情形。",
    ),
    "P0025": (
        "recourse",
        "NativeRecourse",
        (
            "wholeCertificate",
            "tableComplete",
            "choicesCount",
            "indicators",
            "summedCall",
            "aggregatedFees",
            "optimumCall",
            "exactValue",
            "worstEq",
        ),
        "已证明满足预算的整数需求可通过合法单坐标步连通，因此非空且对邻居闭合的表覆盖所有需求。各地最坏账单在区间端点取得，调用表覆盖所有合法方案，逐情景最优调用与原题的最大最小费用等价。",
    ),
    "P0447": (
        "mixtures",
        "NativeMixtures",
        (
            "wholeCertificate",
            "chordIff",
            "flipTest",
            "emptyKept",
            "orderedRevenue",
            "revenueBounds",
            "supportData",
            "sortedChoices",
        ),
        "已证明任意混合销售集合能形成的严格支配，均可用单一集合或一对集合在线段上的点见证。两种筛选保留相同动作，额外收入上界由 Bellman 递推推出，所有最优并列动作和初始收入都保留。",
    ),
    "P0122": (
        "paths",
        "NativePaths",
        (
            "wholeCertificate",
            "recoverCycle",
            "lastReturns",
            "decodedSuccessor",
            "incidence",
            "arcOrder",
            "slotBudget",
            "memberLoad",
            "costsIff",
            "oncePerSlot",
        ),
        "每个启用槽的出入度唯一，所有进入客户的移动将位置加一。已证明从仓库至返回仓库的顺序由此唯一确定，反向编码也能保持边、客户分配、载量和逐次行驶费用。",
    ),
    "P0209": (
        "market",
        "NativeMarket",
        (
            "wholeCertificate",
            "zonalNodes",
            "membership",
            "slowIndex",
            "paidAtZone",
            "netEq",
            "pad",
        ),
        "已证明将报价按机组、再按分区汇总与原题逐报价计价一致。慢机组独立编号可以恢复，快机组的私有盈余占位可取零，所有出清方案、支持价格和成本双向保持。",
    ),
    "P0030": (
        "production",
        "NativeProduction",
        (
            "wholeCertificate",
            "edgeCoding",
            "nextIff",
            "previousEq",
            "powers",
            "allCuts",
            "fullTable",
        ),
        "客户组从每一对客户开始逐个扩展，覆盖全部应检的子回路。已证明相邻期、无向边编码和车辆顺序的前缀乘积分别对应原题的上一期、路线边和二次幂权重，生产、库存、缺货及运输费用一致。",
    ),
    "P0009": (
        "tree",
        "NativeTree",
        (
            "wholeCertificate",
            "telescope",
            "stages",
            "topological",
            "rootIsFirst",
            "recursiveCosts",
        ),
        "任意合法情景树都能按阶段重新编号，且根节点排第一。已证明逐节点递归成本总能构造，其根值恰等于按路径概率加权的总成本，所有库存、运输与扩充策略在两种写法间保持不变。",
    ),
    "P0004": (
        "batch",
        "NativeBatch",
        (
            "wholeCertificate",
            "roots",
            "indexedBatch",
            "customerChain",
            "enumerate",
            "uniqueOwner",
            "squareInput",
        ),
        "已证明一基订单号和回溯轮次的重编号保留每批与每条回溯链的订单。非负平方根及司机批次归属均唯一，所有完成期限、参与门槛、利用率和单位成本在两个方向一致。",
    ),
    "P0110": (
        "roads",
        "NativeRoads",
        ("differentDomain", "acceptsNative", "sourceRoad", "stations"),
        "同一物理路段去程 1 分钟、回程 2 分钟满足提交的数据约束，固定参考模型的往返时间必须来自同一个路段值。见证保留了 470 名乘客、20 个班次及镜像站序。",
    ),
    "P0092": (
        "turnaround",
        "NativeTurnaround",
        ("differentDomain", "accepted", "increasing"),
        "参考模型可给两个方向分别设置 30 秒与 60 秒的整备时间，提交用一个标量代表两个方向。已核验包含 171 和 180 班参考时刻的合法输入，无单个整备时间能同时保留这两个值。",
    ),
    "P0437": (
        "cap",
        "NativeCap",
        ("differentDomain", "acceptsCap", "changeCap"),
        "固定参考输入允许浓度上限取负值，提交要求所有上限非负。这里证实的是参考接口对数据符号的限制较宽，未发现物理上限非负时的方案反例。",
    ),
    "P0442": (
        "boundary",
        "NativeBoundary",
        ("differentDomain", "acceptsHistory", "pulseRank"),
        "两个相邻子系统对同一历史边界速度分别记录 0 和 1。即使历史控制记录满足满秩条件，固定参考输入仍接受两份读数，提交要求两者逐时相等。此反例只涉及历史测量是否必须一致。",
    ),
    "P0085": (
        "focal",
        "NativeFocal",
        ("wholeCertificate", "labels", "lineUnique", "sourceStreet", "liftProject"),
        "提交的非负平方距离条件唯一确定无人机直线航程，分坐标的路程等于卡车曼哈顿距离。去除仓库排序占位后，停靠点、无人机分配、车辆路线及费用都能双向恢复。",
    ),
    "P0084": (
        "risk",
        "NativeRisk",
        (
            "wholeCertificate",
            "arcBijection",
            "endpointsUnique",
            "groupIff",
            "defaultGroups",
            "transportSum",
            "bits",
        ),
        "三类连接均可按起终点唯一还原；逐客户扩展的子集表覆盖全部容量约束。已证明正超额评分、各车风险、可行路线记录与总风险均双向保持。",
    ),
    "P0010": (
        "idle",
        "NativeIdle",
        ("differentOnSupport", "referenceIdle", "nativeInput", "noSchedule"),
        "没有到达订单时，参考模型允许配送员沿零费用的空闲连接直接结束。提交把空闲连接列为可关闭的数据；关闭后，出发一次与空闲连接不得使用两条约束互相矛盾。",
    ),
    "P0058": (
        "installation",
        "NativeInstallation",
        (
            "differentOnSupport",
            "legalData",
            "admitsBoth",
            "observedBoth",
            "incompatible",
        ),
        "后期某中心组取消吞吐限制时，原题允许安装或不安装，两个方案记录的剩余额度均为零。提交要求剩余额度等于额度减已安装数，在同一固定额度下最多只能保留其中一个方案。",
    ),
    "P0001": (
        "clinic",
        "NativeClinic",
        (
            "wholeCertificate",
            "exactMargin",
            "neighborSum",
            "padding",
            "branches",
            "ordered",
        ),
        "所有诊疗情景下，提交的时间界由最大班时和最长总服务时长唯一确定。已证明相邻与全体预约次序、两种分支和等待费用双向对应。",
    ),
    "P0049": (
        "hardware",
        "NativeHardware",
        (
            "wholeCertificate",
            "shortest",
            "gateCounts",
            "paddedBits",
            "compressedSum",
            "transitionSum",
            "consecutive",
            "binaryRoundTrip",
        ),
        "从相邻硬件位的距离递推证明每对量子位间确有一条最短路；按端点计数与门不重叠等价。投影各层布局、门与旁观位后，所有移动量和噪声费用双向保持。",
    ),
    "P0051": (
        "pickup",
        "NativePickup",
        (
            "wholeCertificate",
            "tableExists",
            "allCuts",
            "restrictedSum",
            "noFakeBits",
            "uniqueKind",
        ),
        "从每一对客户出发，按提交的扩展规则可以得到原题的每个客户子集。剔除对角占位元后，取送货服务量、单侧载荷界、行驶时间和费用在两个方向一致。",
    ),
    "P0068": (
        "bike",
        "NativeBike",
        (
            "wholeCertificate",
            "twoCutIff",
            "subsetEnumeration",
            "floorAux",
            "denseSum",
            "minUnique",
            "depotEquiv",
            "oneDepot",
            "paddingRoundTrip",
            "paddingOffDiagonal",
            "binaryRoundTrip",
        ),
        "在单车再平衡模型中，所有双站子环约束由禁止双向同时行驶推出。子集枚举、车场标记、容量取整和最小弧费用均与原题对应，双向保持所有调度方案及其费用。",
    ),
    "P0035": (
        "ev",
        "NativeEV",
        (
            "efficiencyDomain",
            "missingPlan",
            "missingInput",
            "finiteProjection",
            "sourceAccepts",
        ),
        "基准 Lean 接口接受充电效率 0.90，当前题面和提交指定 0.85。在题面的 0.85 下，另证明任何有限的整套充电排程表都会遗漏原模型的可行功率方案。",
    ),
    "P0446": (
        "booking",
        "NativeBooking",
        (
            "differentOnSupport",
            "admitted",
            "referencePlan",
            "zeroThreshold",
            "positiveFareChoice",
        ),
        "一期、一条旅程、一个座位时，在零票价且概率为一的路径上，参考模型允许登记接受，提交的阈值规则强制拒绝。两种动作在该例的收入都为零，差异在可观察策略。",
    ),
    "P0331": (
        "fleet",
        "NativeFleet",
        (
            "domainDifference",
            "physicalEquivalent",
            "pickupColumns",
            "joinColumns",
            "columnsJoin",
            "flagDomain",
        ),
        "在车辆和包裹柜容量均非负时，三类车队、顺路指派、补给和费用已证明整模等价。原 Lean 输入接口还接受专业车辆容量 −1，提交排除了这一值。",
    ),
    "P0044": (
        "policy",
        "NativePolicies",
        (
            "wholeCertificate",
            "anyTables",
            "tableRoundTrip",
            "redundantBounds",
            "bitValue",
            "indexedMembership",
            "allTablesHaveIndices",
            "auxiliaryInputs",
        ),
        "允许行动的有限向量表与原题的集合成员谓词双向对应。Lean 证明新增的乘子界由四个激活不等式推出，并在所有可行策略上保持目标值。",
    ),
    "P0099": (
        "dnf",
        "NativeDNF",
        ("unrestrictedDifferent", "countDomainEquivalent"),
        "按特征上限为自然数的业务口径，所有可行规则、标签和目标双向等价；基准形式接口还接受上限为 −1，而提交的输入域排除了该值。",
    ),
    "P0012": (
        "surgery",
        "NativeSurgery",
        ("wholeCertificate", "lift_project", "durationDomain"),
        "Lean 证明逐时槽占用与完整服务窗口等价，并双向保持手术、恢复排班和费用。",
    ),
    "P0450": (
        "airline",
        "NativeAirline",
        (
            "enumeratedCertificate",
            "wholeCertificate",
            "inventoriesComplete",
            "offersComplete",
            "noPurchaseUnique",
            "tableRows",
            "sortedLabels",
            "lookupTransfer",
            "canonicalTables",
        ),
        "库存表和报价集合完整且各项唯一。将枚举下标换回实际库存、报价集合和时段顺序后，Lean 证明两模型对所有可行方案的收益界和目标值一致。",
    ),
}


def profile_data(pid):
    name, namespace, theorems, reason = PROFILES[pid]
    profile = json.loads((HERE / f"native_{name}_roles.json").read_bytes())
    return name, namespace, theorems, reason, profile


def render(pid, doc):
    name, _, _, _, profile = profile_data(pid)
    preflight(doc, native=True)
    fields = {s["id"]: s for s in doc["symbols"]}
    schema = sorted(
        [
            [s["meaning"], s["kind"], s["sort"], [doc["axes"][a] for a in s["axes"]]]
            for s in fields.values()
        ]
    )
    if (
        doc["sense"] != profile["sense"]
        or schema != profile["fields"]
        or sorted(doc["axes"].values()) != profile["axes"]
    ):
        raise ValueError("Different typed input, decision or axis representation")
    # The reviewed template includes every input, feasibility and objective expression.
    # Bound index names are de Bruijn levels. Multiplicity prevents added or omitted rows.
    rows = [
        [
            r["kind"],
            native_projection.canonical(
                r["expr"], doc["axes"], fields, allow_shadow=True
            ),
        ]
        for r in doc["formulas"]
    ]

    def bag(items):
        return Counter(
            json.dumps(x, ensure_ascii=False, separators=(",", ":")) for x in items
        )

    if bag(rows) != bag(profile["rows"]):
        raise ValueError("An input, feasibility or objective expression changed")
    return (HERE / f"native_{name}_transfer.lean").read_text(encoding="utf8")


def check(pid, doc, folder, lean, *, artifact_dir=None):
    if pid not in PROFILES:
        return None
    _, namespace, theorems, reason, profile = profile_data(pid)

    def digest(f):
        return sha256(f.read_bytes().replace(b"\r\n", b"\n")).hexdigest()

    reference = (
        basis.pilot.EVALUATION / pid / "Reference.lean"
        if pid == "P0099"
        else folder / "lean" / "WholeReference.lean"
    )
    if (
        digest(folder / "mathematical_model.tex") != profile["tex"]
        or digest(reference) != profile["formal"]
        or any(
            digest(reference.parent / name) != expected
            for name, expected in profile.get("dependencies", {}).items()
        )
    ):
        return None
    source = render(pid, doc)
    with tempfile.TemporaryDirectory(prefix="or-formulation-transfer-") as t:
        work = Path(t)
        core = general_kernel._core(
            lean, Path(os.getenv("RCO_WHOLE_CORE_CACHE", str(work / "core")))
        )
        for module in general_kernel.CORE:
            name = module.with_suffix(".olean").name
            shutil.copyfile(core / name, work / name)
        if pid == "P0099":
            basis.pilot.prepare_reference(pid, lean, work)
        else:
            basis.native_runner(pid, lean, folder, work)
        basis.compile_module(lean, work, HERE / "NativeTransfer.lean")
        if pid in {"P0030", "P0051", "P0084"}:
            basis.compile_module(
                basis.with_mathlib(lean), work, HERE / "NativeSubsets.lean"
            )
        output = basis.rows.run_lean(
            basis.with_mathlib(lean), work, ["--stdin"], source
        )
        basis.rows.audit(output, [namespace + "." + name for name in theorems])
    if artifact_dir:
        (artifact_dir / (pid + ".lean")).write_bytes(source.encode())
    if pid == "P0440":
        review_file = HERE / "native_credit_review.md"
        if digest(review_file) != profile["review_sha256"]:
            raise ValueError(
                "The analytical proof changed since its full-formula review"
            )
        return dict(
            whole="not-graded",
            stage="lean-local-analytic-review",
            reason=reason,
            mathematical_review=dict(
                whole="equivalent",
                method="local-analytic-proof",
                proof_file=review_file.name,
                proof_sha256=profile["review_sha256"],
                scope="uniform demand, all contracts and all three financing regimes",
            ),
            certificate=dict(
                scope="component-theorems",
                theorem=namespace + "." + theorems[0],
                support_theorems=list(theorems[1:]),
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
                reference_dependencies=profile["dependencies"],
            ),
        )
    if pid == "P0331":
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason=reason,
            certificate=dict(
                scope="input-domain",
                direction="reference-to-submission",
                business_field="专业车辆容量",
                observed="-1",
                theorem="NativeFleet.domainDifference",
                conditional_equivalence=dict(
                    assumption="车辆和柜机容量非负",
                    theorem="NativeFleet.physicalEquivalent",
                ),
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    if pid in {"P0092", "P0110", "P0437", "P0442"}:
        field, observed = {
            "P0110": ("线路去程和回程行时", "1 and 2 minutes"),
            "P0092": ("列车按方向的整备时间", "30 and 60 seconds"),
            "P0437": ("浓度上限", "-1"),
            "P0442": ("相邻子系统历史边界速度", "0 and 1"),
        }[pid]
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason=reason,
            certificate=dict(
                scope="input-domain",
                direction=(
                    "submission-to-reference"
                    if pid == "P0110"
                    else "reference-to-submission"
                ),
                theorem=namespace + ".differentDomain",
                business_field=field,
                observed=observed,
                support_theorems=list(theorems[1:]),
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    if pid == "P0010":
        return dict(
            whole="different",
            stage="lean-native-plan-witness",
            reason=reason,
            certificate=dict(
                scope="feasible-plan",
                direction="reference-to-submission",
                theorem="NativeIdle.differentOnSupport",
                business_field="无到达订单时的配送员空闲连接",
                reference_value=0,
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    if pid == "P0058":
        return dict(
            whole="different",
            stage="lean-native-plan-witness",
            reason=reason,
            certificate=dict(
                scope="feasible-plan",
                direction="reference-to-submission",
                theorem="NativeInstallation.differentOnSupport",
                business_field="后期未启用吞吐限制时的部署记录及剩余额度",
                reference_witnesses=["sol false", "sol true"],
                observable_values=[0, 0],
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    if pid == "P0446":
        return dict(
            whole="different",
            stage="lean-native-plan-witness",
            reason=reason,
            certificate=dict(
                scope="feasible-plan",
                theorem="NativeBooking.differentOnSupport",
                business_field="当前票价实现上的订票动作",
                direction="reference-to-submission",
                path_probability="1",
                fare="0",
                candidate_action="reject",
                reference_action="accept",
                positive_fare_lemma="NativeBooking.positiveFareChoice",
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
                reference_dependencies=profile["dependencies"],
            ),
        )
    if pid == "P0035":
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason=reason,
            certificate=dict(
                scope="input-domain",
                direction="reference-to-submission",
                business_field="充电效率",
                observed="9/10",
                reference_scope="formal reference permits variable efficiency; benchmark text fixes 17/20",
                theorem="NativeEV.efficiencyDomain",
                finite_table_obstruction="NativeEV.missingPlan",
                assumption="有限排程表，四个时段，效率 17/20，基准充电功率连续取值",
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    if pid == "P0099":
        return dict(
            whole="different",
            stage="lean-native-input-witness",
            reason=reason,
            certificate=dict(
                scope="input-domain",
                direction="reference-to-submission",
                observed="-1",
                business_field="每条规则允许的特征数上限",
                theorem="NativeDNF.unrestrictedDifferent",
                conditional_equivalence={
                    "assumption": "上限为自然数",
                    "theorem": "NativeDNF.countDomainEquivalent",
                },
                proof_source_sha256=sha256(source.encode()).hexdigest(),
                reference_tex_sha256=profile["tex"],
                reference_lean_sha256=profile["formal"],
            ),
        )
    return dict(
        whole="equivalent",
        stage="lean-native-transfer",
        reason=reason,
        certificate=dict(
            scope="whole",
            theorem=namespace + "." + theorems[0],
            proof_source_sha256=sha256(source.encode()).hexdigest(),
            reference_tex_sha256=profile["tex"],
            support_theorems=list(theorems[1:]),
        ),
    )
