"""Source-level, all-feasible business pairs. Used only on evaluator-owned proofs.

The problem's meaning is fixed before considering the candidate. A proof of
a weaker theorem cannot decide the full graph. Raw graph discrepancies from
a broader domain are diagnostics until a counterexample applies on the
source domain. Do not consume a participant-supplied verdict or certificate.
"""
from functools import lru_cache
from hashlib import sha256
from pathlib import Path
import json

from . import business_proofs, interface35, model36, reform38, semantic39

EDITION = "business-pairs-4"
ROOT = Path(__file__).resolve().parents[2]
INDEX_SHA = "46475b30f7ce34f471b6f089dacc979b5e6aa6942c50558268d2c28af9ecd552"


def _bytes(path):
    return path.read_bytes().replace(b"\r\n", b"\n")


@lru_cache(maxsize=1)
def _index():
    raw = _bytes(Path(__file__).with_name("business_sources.json"))
    if sha256(raw).hexdigest() != INDEX_SHA:
        raise ValueError("business source manifest changed")
    return json.loads(raw)


def source_matches(pid):
    try:
        name, statement, model = _index()[pid]
        path = ROOT / name
        return (sha256(_bytes(path)).hexdigest() == statement
                and sha256(_bytes(path.parents[2] / "mathematical_model.tex")).hexdigest() == model)
    except (KeyError, OSError, ValueError):
        return False


# Review obligations are by problem definition, never by model or old grade.
# These are cases in which the public input or observable is not clearly
# coextensive with the statement. They must not be resolved by raw mismatch.
REVIEW = frozenset(k for k, spec in business_proofs.obligations().items() if "pair_module" not in spec)


def _unproved():
    return ("incomplete", "source-review",
            "本次提交尚无覆盖原题全部合法输入和方案的双向证明，也没有适用的业务反例。")

# The nontrivial hypotheses are part of the public audit. No proof may
# silently discard an input because the submitted model rejects it.
SOURCE_SCOPES = {
    "P0013": ("business-definition", "按储能实物存量非负解释。"),
    "P0160": ("physical-quantities", "电池下限和车载充电功率为非负物理量。"),
    "P0179": ("lossless-input-recovery", "不参与索引延误约束的标量可精确还原，保留实际延误。"),
    "P0347": ("physical-quantities", "按距离定义，自距为零，距离门槛非负。"),
    "P0500": ("formula-domain", "按题面只对正整数名次和定义良好的条件平均距离求值。"),
    "P0517": ("almost-sure-process", "定价规则逐点相同。按题面比较成交概率和期望，不把无原子抽样的零概率平局当作另一个定价决定。"),
}

# Each special route has a checked, bidirectional theorem. A generic
# 'recovery' tag, objective threshold or optimal solution map is insufficient.
SEMANTIC_GRAPHS = {
    "P0490": ("Scope39.valid", "题面初始现货和在途量为零。每个合法库存状态的订货和费用均保留。"),
    "P0527": ("Travel39.complete", "按题面假定的真实稳态行驶时间极限，逐策略恢复可行性和费用。"),
    "P0528": ("Charge39.complete", "在参考要求各成本为有限实数的定义域，检查每项积分有定义，逐设计保留费用。"),
}


def select(r, direct, reason):
    """Return a proof kind, checked route and an explanation of any condition."""
    pid = r["problem"]
    if not source_matches(pid):
        return "incomplete", "source-binding", "题面或数学模型与核对版本不符。"
    if r.get("variants") is not None and direct != "pass":
        return "incomplete", "rule-variants", "需逐个检查解释分支。"
    if direct == "fail" and r.get("proof_route") == "live-pair-alignment":
        from whole import pair_proofs
        if pair_proofs.certified_alignment(r):
            if "AirSlots.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "在请求时刻落于运行时域的条件下，按原稿真实位置处理电量、服务、基地守恒、返航余量、转乘与费用，仅消去无效充电空位。域外反例保留。"
            if "Wholesale.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿第 291–311 行式 M 及第 375–376 行端点约定直译。按公开输入要求的正标准差和非零分母等条件，批发利润、份额和阈值条件全图等价。旧 AST 字段错位的反例保留。"
            if "RecoveryTree.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "保留所有时域内历史和非预见性，利用继承关系验证恢复历史的索引、物理可行性和目标。"
            if "GridRecords.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "按原稿直译正常在线设备的控制量，离线占位读作零，事故停运出力仍为零。全域验证交流端部潮流、饱和、母线平衡和费用。"
            if "FreightBits.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "同步翻转两组放宽额及其选择指标的布尔下标。闭合路径中终点恰为后继起点，沿用全部原始计数、成本及收益。"
            if "Platforms.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅把站台序号与等待弧按同一置换双向解码，原始线路窗口参数按公开字段逐线给出。全域核对流量、约束、费用和可见量。"
            if "PolicyStages.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿从第 1 期开始决策，初始向量在第 0 期为零。保留原稿可测条件与概率一的约束，按原式直译全部阶段、成本和整数模式。旧 AST 把第 1 期误固定为零，其严格反例保留。"
            if "ReliefEndpoints.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "按原稿第 8 至 9 节直接转写最终端点评估，包含零等级情形。旧 AST 只载中间追索，旧反例不满足题面非负容量支持条件。该结论仅适用于原稿直译。"
            if "OnlineOnly.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿只在在线设备定义允许量和响应。将离线空位读作零，实际出力、电压、频降、潮流、残差与成本逐项一致。"
            if "RoadOrder.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "卡车顺序只在卡车可行驶节点上定义。规范无人机客户的空位后，卡车路线、配送数量、容量和成本双向一致。"
            if "PartitionCount.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿分区总数为正，接口参数记录额外分区数。以总数等于额外数加一作可逆参数换元，所有方案、对数损失、约束和目标保持。"
            if "LostSales.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿明确首日空库存，失销不记负库存。公开通用 SelectedModel 在空初态和非负状态的全部合法提前期及需求律上，与原稿的订单律、转移、成本和期望双向一致，允许无穷期望。保留 WholeReference 示例中的严格反例。"
            if "CraneOptions.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅规范不可用岸桥选项对应的无效坐标。有效作业、岸电时段、折扣、所有公司的替代响应及全局最优均保留。"
            if "EdgeObservation.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅消去给定边集之外的保留标记。已证边的计数、邻接度、孤点、空颜色、割约束、连通度和目标均不变。"
            if "TransferArcs.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅规范两段允许弧之外的五组坐标。按弧类型重排出弧和与费用，每条真实弧上的选择、载客、换乘、时序及有限放宽保持不变。"
            if "FleetLoops.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "按原稿的无自环网络逐车队清零未定义的对角坐标。保留全部实际弧、车辆载荷、柜内补给、履约与补偿费用。"
            if "PortSlots.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "只给原稿未定义的同船先后关系和左右关系补假值，验证所有异船决策、时间空间冲突、作业衔接和费用不变。"
            if "DepotLabels.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "对车场终点编号作可逆交换。从载荷递推与同号总需求推出单车服务量上界，进出弧记数不改变取送约束与费用。范围为公开接口共用容量和时限。"
            if "FlightTicks.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "把全部绝对时间与时窗统一平移到零基时钟。可逆变换保持航班时刻、衔接、容量与全部成本。"
            if "SalePath.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "期初库存 n+1 对应售出一件后的库存 n。已证任意非负时段路径与原点积分式等价，延续收入递推解存在且唯一，原价款和整条非负时间路径均保留。适用公开接口的有界估值分布。"
            if "BerthIndex.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿按型谱第 1 期开始查表，公开接口从 0 编号。对每个船舶型谱做可逆索引置换，保留表格全部数值、开工期、岸桥能力、共享块连续区间、偏差及费用。"
            if "CloudRows.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅为未限流或早期未定义的剩余额度补零。全部已知与未来情景、有效额度、尾部风险阈值、费用和限制均原样保留。"
            if "ReturnDepot.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "只为终点仓库未定义的等待变量补零。任意非空客户集合的向上取整容量割、车辆数、有效时窗和精确能耗全部保留。"
            if "JobSlots.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "只隐藏给定开工时刻表外的未定义位置。双向保留全部有效开工选择、计划、评价时刻、各时段容量与费用。"
            if "TerminalFlow.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "题面五项成本只使用压力、终端外流量和弧流量。在上述函数定义域内保留原始费用和全部有效坐标，仅补齐内部节点未定义的外流量。任意额外读取内部虚位的函数不在该证明范围。"
            if "SlowParent.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅给没有母块的快机组补 false。慢机组母块、全部出力、能量及备用响应、出口、两种价格和目标值均保留。"
            if "Assort.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "在公开接口给定的每个隐藏环境下，逐期证明递推表存在且每个可达历史的期望唯一，保留全部合法历史上的随机展示策略及期望遗憾。只对超时域或不相容历史的记录补零。未将结论扩大至接口外随机环境。"
            if "StageTree.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "祖先采购累计量与节点库存递推相同。只为原稿未定义的叶节点风险阈值和根节点超额补零，所有采购、分配、有效风险变量和精确费用均保留。"
            if "MinePeriods.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "原稿按生产期、发运期记录数量，公开模型按发运期、生产期记录。仅交换两维，已证明交换两次回到原方案，所有约束和费用双向保持。"
            if "ClusterEdge.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "每条无向边只计一次。已证对称矩阵与仓库优先、客户升序的边表可双向恢复，保留单客户往返、全部非空簇组合容量割、向上取整和总费用。"
            if "Dispatch.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "只清除自环以及枢纽和半径外未定义的顺序与距离刻度。双向保留全部有效弧、访问、半径内刻度、库存、流量和精确目标，已核验首周、跨日及七阶段的边界。"
            if "ArcFlow.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅将不存在的运输弧流量补零，保留全部有效弧、食品配给及评分网络。已核实激活函数、上下界、采购及运输成本，双向保留全部可行方案和目标值。"
            if "ActiveSegments.operational" in r["strict_check"]["theorems"]:
                return "decoded", "checkedAlignedGraph", "仅将两份检查清单均未涉及的作业区间标记清零。保留全部作业水平、交互记录和涉及作业的区间选择。已从相邻权重证明上下界，全部可行方案与费用双向一致。"
            return "decoded", "checkedAlignedGraph", "时期数据和策略一同平移。只补全参考策略在不可达状态的非法动作。已核验期内所有合法动作和期望总收益双向一致。"
        return _unproved()
    if direct == "fail" and r.get("proof_route") == "pilot-operator-and-real":
        from whole import pilot_numeric
        if pilot_numeric.certified(r):
            return "source", "checkedRealGraph", "按题面实数运算，所有维度的可行方案和目标双向等价。严格差异仅证明不限运算的抽象接口不等价。"
        return _unproved()
    if direct == "fail" and r.get("proof_route") == "live-pair-separation":
        from whole import pair_proofs
        if pair_proofs.certified_laws(r):
            audited = r["strict_check"]["theorems"]
            if "UnitMarginals.full" in audited:
                return "source", "checkedSourceGraph", "按题面 Borel 子集位于单位区间，或事件质量仅依赖单位方形内的部分，两个边际约束和总质量完全一致。严格尾事件、扭曲函数两段及实积分逐点一致，不要求联合分布存在密度。"
            if "IdleRate.full" in audited:
                return "source", "checkedSourceGraph", "按题意，重资源有作业时全忙，无作业时全闲。以真实时间积分、右连续计数和连续服务为前提，已证累计空闲在右邻域的斜率与原稿积分表达双向一致，包含恰在观察时刻完成的作业。旧接口的抽象增长关系缺少该约定。"
            if "RecoveryRoutes.full" in audited:
                return "source", "checkedSourceGraph", "按原稿时空网络，飞机实际可用时刻落在各情形的恢复时域内。路径衔接、空闲与未选路线、去重、基地、容量和费用全域双向一致。对照沿用给定的合法时刻副本和费用表。参考输入允许可用时刻晚于期末，故另有严格反例。"
            if "DroneLegs.full" in audited:
                return "source", "checkedSourceGraph", "题面要求有效放宽。若公共 M 不小于时域上界加每条道路和每段飞行时间，则逐弧有限放宽、两段飞行、非自环汇总流与费用双向一致。公开接口允许 M 为零，单弧未启用时可分离。"
            if "ChargeBound.full" in audited:
                return "source", "checkedSourceGraph", "按题面逐车检查电量上限。原提交等价于公开参考加该上限。旧参考仅在非空班次内检查，空班次允许电量 101。未更改严格回执。"
            if "FeederArea.full" in audited:
                return "source", "checkedSourceGraph", "在公开固定容量、有限值分支，按冻结稿 8.8 对原目标逐项记录可积性。由面积积分的线性性证明上下车时间和客流乘积相同。未评价无穷费用分支。"
            if "TripTimes.full" in audited:
                return "source", "checkedSourceGraph", "按实发题面和原稿，每班使用同一个给定班次时刻。将它映射到两个接口字段后全部接续和费用等价。若输入允许独立的开始、结束时刻则仍有反例。"
            if "CargoWeights.full" in audited:
                return "source", "checkedSourceGraph", "按题面物理货量、密度和空箱系数非负的定义，已证明配送、库存、资源和全部费用双向一致。保留负密度的抽象反例。"
            if "DispatchSwap.full" in audited:
                return "incomplete", "checkedConditionalGraph", "按题面接替时新车空载，对位置与有符号偏差作可逆换元。在实际期望与可积条件下，已证一步 Bellman 费用和接班状态等价。旧接口传入原车人数，未改写其判定。"
            if "FlightFuel.full" in audited:
                return "source", "checkedSourceGraph", "机型原巡航速度为正，按原稿只在有向候选伙伴弧上计交换。清理非候选位置并双向恢复倒数速度、延误和燃油。保留未选机型的巡航时间与全部费用。"
            if "ReviewWindows.full" in audited:
                return "source", "checkedSourceGraph", "第 1 期复核对应第 0 个数组位置，在途向量按 L−1 期取值。公开固定目标策略的路径、期望、前缀费用与上极限相同。另证一般策略下确界不大于固定策略下确界。"
            if "EffortRates.full" in audited:
                return "source", "checkedSourceGraph", "工作成本使用努力指示，期望使用相应事件强度。对所有偏离策略证明两种坐标的可测对应、支付非负、激励条件与目标。"
            if "CouplingMinimum.full" in audited:
                return "source", "checkedSourceGraph", "在题面规定的概率耦合、指标积分和有限一阶矩语义下，由固定边际耦合的紧性和费用连续性推出最小值可取，包含半径取等号的边界。"
            if "ParcelPairs.full" in audited:
                return "incomplete", "checkedConditionalGraph", "当距离对称、自距为零且距离门槛非负时，同一机器人处理的包裹对约束与费用均等价。负阈值不在此证明范围。"
            if "ChargingTime.full" in audited:
                return "source", "checkedSourceGraph", "依原稿在泊松到达率下计算收入，工作量下界按原式转录。所有有限区间的跳点集合时间测度为零，左右极限给出相同的忙时积分，目标一致。"
            if "ControlPaths.full" in audited:
                return "incomplete", "checkedConditionalGraph", "在完备滤过和连续驱动版本下证明布朗子模型等价。独立有限队列分支需另查原稿，不能据此将整题判等价。"
            if "FuelDomain.full" in audited:
                return "source", "checkedSourceGraph", "按原稿把上期余油、采购和消耗逐港递推。仅为未定义状态补零，证明域内采购、可测性、每条实际库存轨迹和期望成本全部保持。"
            if "Reflector.full" in audited:
                return "source", "checkedSourceGraph", "按题面给定的适应且连续的反射解算子，用累计缺口的上确界推出零起点、调节量单调与状态非负，保留全部控制与折现成本。"
            if "ClockOrigin.full" in audited:
                return "source", "checkedSourceGraph", "利用泊松时钟零起点、零长度积分与队列平衡证明初始队列和服务分配，几乎处处事件在同一路径上可合并，目标保持。"
            if "ShipmentHistory.full" in audited:
                return "source", "checkedSourceGraph", "按题意从初始历史、实际销量、发货和结余库存逐期递推，已证明逐期发货上限与全季总量限制可互推，全部可行策略和目标双向一致。"
            if "PricingHistory.realSeason" in audited:
                return "source", "checkedSourceGraph", "在题面实数期望口径下，由有限全季期望及价格、需求上界推出每期利润可积。历史及库存按实销更新，全部策略和累计遗憾双向保持。"
            if "NaturalExercise.full" in audited:
                return "source", "checkedSourceGraph", "股价、方差和短率的历史生成自然滤过。证明可测事件不能区分相同观测历史，因此行权决策及目标双向一致。"
            if "PaidAmounts.allOrders" in audited:
                return "source", "checkedSourceGraph", "按原题将累计操作量解释为截至当时的有限测度，保留零时刻原子。从测度连续性推出右连续和左极限。所有真实累计操作及目标双向一致，未假设任意抽象谓词都正确。"
            if "BorelSquare.full" in audited:
                return "source", "checkedSourceGraph", "按题面概率先验、Borel 联合转移核、可测的历史更新和真实积分解释算子。由有界成本推出有限期续值可积，证明全部可行方案和全时域目标双向一致。"
        if pair_proofs.certified_witness(r):
            audited = r["strict_check"]["theorems"]
            if "ArrivalWindow.impossible" in audited:
                return "counterexample", "ArrivalWindow.impossible", "按题面各时刻均在给定范围内。时限 10、单段用时 4，早发可完成。原稿只限制进入、加速结束、开始制动三个时刻，允许 8、9、10，进而允许终到 12。公开接口中任何方案的终到值均不超过 10。"
            if "IdleRoute.impossible" in audited:
                return "counterexample", "IdleRoute.impossible", "题面规定出发与到达总数相等，原稿第 4.3 节额外固定二者必须为 1。空服务日允许车辆不出发，期后车场相容，无需清运。原稿即使补上其他辅助量也无法保留零次出发。"
            if "RedEnd.impossible" in audited:
                return "counterexample", "RedEnd.impossible", "原稿第 37 行把红灯约束的放宽项写成减 M 乘 b，题面是减 M 乘一减 b。即使放宽额为 1000，普通车辆不换道也存在原稿允许、题面禁止的方案。"
            if "LaunchClocks.impossible" in audited:
                return "counterexample", "LaunchClocks.impossible", "按题面保留全部未激活的有限放宽，取额度 100。原稿每个位置另设时钟，允许同一客户有不同的发射时刻。只固定首段服务，公开同一时钟就同时要求航时至多 98、至少 99，无法补全。"
            if "OriginWait.impossible" in audited:
                return "counterexample", "OriginWait.impossible", "按题面逐项置零和车场到请求的等时条件，第零趟到达和充电为零，等待可正。车场等 1 分钟，再行驶 1 分钟可在第 2 分钟接客。原稿固定初始等待为零，保持接客弧与时刻时无法补全。"
            if "LastDwell.impossible" in audited:
                return "counterexample", "LastDwell.impossible", "原稿把停站界限于终点前各站。两站一列车，时域三分钟，首站停一分、行车一分，终站直接发车。按题面末站也须停一分钟，最早发车已超出时域，排除全部参考可行解。"
            if "OtherGarage.impossible" in audited:
                return "counterexample", "OtherGarage.impossible", "原稿式 18 只检查所属结束场。两车各有车场，车 0 在时刻 90 结束充电，另一结束场的时间窗和行驶时间要求不超过 81。其余变量无法补全。"
            if "PickupClock.impossible" in audited:
                return "counterexample", "PickupClock.impossible", "载客弧 1 到 2 耗时一单位。车辆到 1 时已经为 1，原提交仍允许乘客在 1 时下车。公开约束要求不早于 2，辅助记录无法补全。"
            if "DepotMix.impossible" in audited:
                return "counterexample", "DepotMix.impossible", "237 班的可行见证中，各场出回总数相等，但分车型计数不同。原模型错误地允许车型在车场互换。"
            if "OutageCost.reversal" in audited:
                return "counterexample", "OutageCost.reversal", "原稿将基准与事故的偏差费用一起平均，参考为基准项加事故均值。两种出力方案在偏差正负坐标换元后均可行，但严格优劣反转。"
            if "EveryStop.impossible" in audited:
                return "counterexample", "EveryStop.impossible", "原稿只检查上车站，遗漏其他站的整数偏移。每期长 5/2，第二站时刻 4 要求偏移 3/2，无法作整数表示。"
            if "BatteryDomain.impossible" in audited:
                return "counterexample", "BatteryDomain.impossible", "题目明定每个有序对的前缀余量非负。原式只约束下三角，允许上三角为负。仅判辅助变量域错误，费用未变。"
            if "RailLoad.impossible" in audited:
                return "counterexample", "RailLoad.impossible", "有一件货需要在 0 站装、2 站卸。原稿允许将它分配给只停 1、2 站的非货运车。若按题意逐站平衡，在车数必为负。"
            if "EarlyBus.exclusion" in audited:
                return "counterexample", "EarlyBus.exclusion", "470 位乘客到达均非负。第一趟空车相对时刻 −1 发车，绝对时刻 359，满足全部运营要求。乘积辅助量却必须同时非负且不超过 −1。"
            if "ViaStops.exclusion" in audited:
                return "counterexample", "ViaStops.exclusion", "正距离、单位速度下的合法经停路线被排除。两段所选路各需 1，未选择的直达弧需 3，不能将其用作经停时间的下界。"
            if "ObservedStock.atEveryLaw" in audited:
                return "counterexample", "ObservedStock.atEveryLaw", "相同库存历史可以来自两种不同供货历史。证明保零期望和允许零列极限时，提交可依过去到货量选择不同销量，违反同库存同动作要求。"
        pair = business_proofs.evidence(r)
        audit = r.get("strict_check", {})
        if (pair and pair.get("pair_module") and audit.get("status") == "different"
                and audit.get("source_sha256") == pair["modules"]["Business"]
                and all(audit.get(k) == r["lean_binding"][k] for k in business_proofs.BINDING)
                and "checkedSeparation" in audit.get("theorems", ())):
            return business_proofs.conclusion(pair)
    if pid in REVIEW:
        spec = business_proofs.evidence(r)
        if spec:
            kind, theorem, note = business_proofs.conclusion(spec)
            # A match on a component cannot contradict a missing task.
            if kind == "counterexample" and direct == "pass" and theorem != "Business0506.missingSchedule":
                return "incomplete", "conflict", "业务反例与整模证明冲突，需核对两者的适用范围。"
            if direct != "pass" or pid == "P0506":
                return kind, theorem, note
    if pid == "P0506" and reason != "same-input-counterexample":
        return "incomplete", "coverage", "还需要单独核验有限队列调度和相应的期望折现持有成本。"
    if direct == "pass":
        if reason == "same-input-counterexample":
            return "incomplete", "conflict", "整模证据和额外反例冲突，须检查两者的范围。"
        return "exact", "PlanGraph.Equivalent", "原接口已证明每个可行决策及目标值双向一致。"
    recovered = interface35.recovery(r)
    if recovered:
        scope = recovered[1]["scope"]
        if scope == "reversible-objective-sign":
            if "SignedColumns.rawMismatch" in recovered[1]["theorems"]:
                return "counterexample", "SignedColumns.rawMismatch", "分配分支应最大化收入，提交最小化负收入。换号后可恢复，但原目标的值和方向不一致。"
            return "incomplete", "objective-sign", "仅验证换号后的模型，未核验原目标。"
        if pid == "P0080" and scope == "lossless-decoder":
            return _unproved()
        return "decoded", scope, "在全部参考输入上，按经核验的表示转换双向恢复每个决策和精确目标值。"

    proof = model36.evidence(r) or {}
    if proof.get("certified") is True:
        scope = proof["scope"]
        if scope == "standard-real-arithmetic" and proof["theorem"] == "Real36.allModels":
            return "source", scope, "按原题实数运算及整数限制比较全部可行决策和目标值。"
        if scope == "standard-operators" and proof["theorem"] == "R15.standard36":
            return "source", scope, "按题面规定的数学算子展开后，已证完整决策与目标图一致。"
        if pid in SOURCE_SCOPES and SOURCE_SCOPES[pid][0] == scope:
            return "source", scope, SOURCE_SCOPES[pid][1]

    semantic = semantic39.classify(r) or {}
    if pid in SEMANTIC_GRAPHS:
        theorem, detail = SEMANTIC_GRAPHS[pid]
        checked = semantic.get("semantic_evidence", {})
        if checked.get("kind") == "recovery" and theorem in checked.get("theorems", ()):
            return "source", theorem, detail

    reform = reform38.classify(r) or {}
    if (reform.get("scope") == "joint-equilibria-and-payoffs"
            and "Reform38.marketGraph" in r["effective_check"]["fixed"]["reformulation_proof"]["theorems"]):
        return "counterexample", "Reform38.valid", "提交最小化常数零，参考最大化各制造商利润。均衡交易可恢复，从交易重算利润不能代替原目标。"

    if direct == "fail":
        # A negative theorem is usable only for its applicable business scope.
        if pid in REVIEW:
            return _unproved()
        if reason == "same-input-counterexample":
            return "counterexample", "source-separation", "同一输入的独立反例已分离可行性、目标或必需业务输出。"
        if reform.get("scope") == "dominated-route-removal":
            return "counterexample", "lost-route", "题面保留全部合法操作。即使最优值相同，也不能删掉非最优路线。"
        if reform.get("scope") == "optimal-freight-policies":
            return "counterexample", "policy-set", "提交允许超运的目录动作。即使先过滤目录，逐状态最优限制仍会排除非最优发运策略。"
        if ("Transfer39.valid" in semantic.get("semantic_evidence", {}).get("theorems", ())
                and pid == "P0492" and r.get("contract_status") == "separated-observable"):
            return "counterexample", "update-value", "原题要求逐轮按状态更新。修改末轮策略才可恢复，原始反例的初始价值为 1 与 0。"
    if pid in REVIEW:
        return _unproved()
    return "incomplete", "no-business-proof", "缺少同一题意下的完整双向证明或适用反例。"


def assess(r, direct, reason):
    kind, route, note = select(r, direct, reason)
    pending = bool(r.get("mathematical_rows") or r.get("unscored_components"))
    if kind == "counterexample":
        verdict = "fail"
    elif pending or kind == "incomplete":
        verdict = "undetermined"
    else:
        verdict = "pass"
    return dict(edition=EDITION, criterion="BusinessDecision.Effective",
                verdict=verdict, kind=kind, route=route, note=note,
                pending_rows=pending, certifies_manuscript=False)

