import Bound
import Fragment
open WholeReference
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
-- MAP: K=Fin 2，S=Fin 1，rail154D 给出同起点单移动段双向检查；rail154View 映射全部决策，按进入时刻加运行时间求离开时刻，最小化两车到达时刻之和。
-- ROWS: dataDomains,information,timeDomains,speedDomains,departureDefinition,pathTiming,boundarySpeeds,stageOrder,speedRelations,distanceBalance,lambdaReverse,nonmovingHeadway,originOrder,successorDomain,degreeChain,minHeadway,maxHeadway,BDefinition,BRule,speedRecords,UDefinition,checkTimes,alphaBetaDefinition,zetaDefinition,safetyChecks,totalArrival
-- CAVEAT: 采用离线完整信息、单段路径和统一标量参数；原稿未细化有效性，取双方均接受的双向检查实例，未定义记录零延拓，不补入同首段顺序同步。

def rail154Candidate :
    ModelJudge.Model (Input rail154P) (Plan rail154P) (Value rail154P) where
  Raw := fun _ => Rail154Vars
  accepts := rail154Domain
  feasible := fun d r =>
    (∀ k, rail154Run d r k) ∧
    (∀ i j, rail154Orders d r i j) ∧
    (∀ i, rail154Chain d r i) ∧
    (∀ i j, d.checkPair i j 0 0 0 = true → rail154Safety d r i j)
  observe := rail154View
  value := rail154Arrival
  sense := indexedSheet.sense

-- 两车分别在零秒、一秒进入，加速和制动各一秒，巡航时长为零。
-- 三段距离为半、一段零、半，起终速度为零，单段路径没有后继段。
-- 发车及直接后继记录为零到一，区段顺序反向，后续直通车计数为一、零。
-- 正反向检查的时间标记分别为（一，一）、（一，零），重叠顺序标记均为零。
-- 速度记录仅第一、第六项为一，最大速度为一，最强下界为负七。
theorem rail154CandidatePoint :
    PlanGraph.Reachable rail154Candidate rail154D
      (rail154View rail154D rail154Lift) 5 := by
  refine ⟨rail154Lift, ?_, rfl, ?_⟩
  · exact ⟨rail154RunOK, rail154OrdersOK, rail154ChainOK, rail154SafetyOK⟩
  · change rail154Arrival rail154D rail154Lift = 5
    norm_num [rail154Arrival, rail154D, rail154Lift,
      Fin.sum_univ_two, rail154ValZero, rail154ValOne]

-- 参考模型强制同首段的发车记录等于区段记录。
-- 对公开方案在列车零、一处实例化该等式，左侧为真，右侧为假。
theorem rail154PointExcluded :
    ¬ PlanGraph.Reachable (WholeReference.model rail154P) rail154D
      (rail154View rail154D rail154Lift) 5 := by
  rintro ⟨y, hy, hp, _⟩
  change y = rail154View rail154D rail154Lift at hp
  subst y
  have hs := (hy.1.2.2.2.2.1 0 1 rail154Ne rfl).2.1 rfl
  change true = false at hs
  cases hs

theorem strictResult :
    ¬ PlanGraph.Strict.AllFeasible (WholeReference.model rail154P)
      rail154Candidate := by
  apply PlanGraph.Strict.refuted_iff.mpr
  intro he
  exact rail154PointExcluded
    ((he.2 rail154D rail154ReferenceAccepts
      (rail154View rail154D rail154Lift) 5).mpr rail154CandidatePoint)

end
#print axioms strictResult
