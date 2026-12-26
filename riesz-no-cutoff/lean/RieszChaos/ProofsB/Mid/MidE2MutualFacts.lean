module
public import RieszChaos.ProofsB.Mid.MidE2MutualEval
public import RieszChaos.ProofsB.Mid.MidN3Final
public import RieszChaos.ProofsB.Mid.MidMutualSoftOuterFacts
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
public import RieszChaos.ProofsB.Mid.MidPhysicalData
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 800000
/-- The normalized shifted covector difference is measurable and
square-integrable when merely bounded; no quantitative estimate is
made with this crude bound. -/
theorem mid_shifted_diff_fixed {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (A U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U))
    {G R : ℝ} (hG : 0 ≤ G) (hR : 0 ≤ R)
    (hg : ∀ i j,‖g i j‖ ≤ G) (hU : ∀ i k,‖U i k‖ ≤ R) :
    let V := fun X : Config N=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) true (X i) (X j) (X k))
    Measurable V ∧ Integrable (fun X=>V X^2) μ := by
  intro V
  let W (i j k : Phase) := midShiftedEval N A g (fun i _ k=>U i k) true i j k
  have hWm := mid_shifted_eval_measurable (N:=N) A g (fun i _ k=>U i k) true hAm hgm (hUm.comp (measurable_fst.prodMk measurable_snd.snd))
  have hb (i j k : Phase) : |W i j k| ≤ 2*G*R := by
    unfold W midShiftedEval
    simp only [Bool.true_eq,if_true]
    exact ((g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j).le_opNorm _).trans
      (mul_le_mul ((norm_sub_le _ _).trans (by linarith [hg (i.1,i.2+(N:ℝ)⁻¹•A i k) j,hg i j])) (hU i k) (norm_nonneg _) (by positivity))
  exact ⟨mid_shifted_sum_measurable W hWm,(mid_shifted_sum_integrable (μ:=μ) W hWm (by positivity) hb).2⟩
/-- Fixed-scale legitimacy of the genuine outer mutual component. -/
theorem mid_E2_mutual_fixed {N : ℕ} {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {a : MidScales} (hsc : MidPhysicalScales a N) {s : ℝ} (hs : s∈Icc (0:ℝ) T) (hB1 : a.B N ≤ 1)
    (hgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>shlP T (a.h N) α χ (a.r N) f Φ s (q.1.1,v) q.2) q.1.2))
    {P : ℝ} (hP : 0 ≤ P) (hgb : ∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>shlP T (a.h N) α χ (a.r N) f Φ s (i.1,v) j) i.2‖ ≤ P) :
    let V := midPhysicalE2Part (N:=N) α T f Φ χ a s 8
    Measurable V ∧ Integrable (fun X=>V X^2) (productLaw f s N) := by
  intro V
  obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hsc
  have hB : 0<a.B N := hc.trans_le hcB
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe ⟨hs.1,by linarith [hs.2]⟩)
  let p := shlP T (a.h N) α χ (a.r N) f Φ s
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
  let U (i k : Phase) := regularisedKernel α χ (a.B N) (position i-position k)
  have hAm := mid_N2_A_measurable hframe hs hL.le hL1 hχ hc hB hν
  obtain ⟨hUm,hUb,_,_,_⟩ := mid_mutual_soft_outer_facts (d:=0) hχ hα.1 hB hB1 (by linarith)
  have hVe : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) true (X i) (X j) (X k)) := funext (mid_E2_mutual_eval α T f Φ χ a s)
  rw [hVe]
  exact mid_shifted_diff_fixed (μ:=μ) g A U hgm hAm hUm hP (by positivity : 0 ≤ a.B N^(-2+(0:ℝ))) hgb hUb
end RieszChaos.ProofsB
