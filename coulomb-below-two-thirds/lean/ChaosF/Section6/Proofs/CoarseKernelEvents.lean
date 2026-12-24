module
public import ChaosF.Section6.Proofs.CoarseChainEvent
public import ChaosF.Section6.Proofs.CoarseTupleKernels

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Simultaneous precise mean formulas for the three edge types used
by the pair, triple and quadruple chain tests. -/
structure CoarseKernelData {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : α → α → ℝ) (B M : ℝ) : Prop where
  meas : Measurable (Function.uncurry f)
  bpos : 0 ≤ B
  mpos : 0 ≤ M
  cap : ∀ x y, 0 ≤ f x y ∧ f x y ≤ B
  mean : ∀ x, ∫⁻ y, ENNReal.ofReal (f x y) ∂μ ≤ ENNReal.ofReal M

theorem coarse_J_kernel {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8) (hA : 0 ≤ A)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    CoarseKernelData μ (coarseJ F N s (A+1)) (8*(A+1)*jStar N)
      (K*coarseMassK Cf cf*(A+1)^3*charge N*scTau N*scRho N) := by
  have hmass := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
  refine ⟨coarseJ_meas s (A+1) P Bs T pad Cf cf h hpad,?_,?_,?_,?_⟩
  · unfold jStar charge scRf scRho powScale; positivity
  · unfold charge scTau scRho powScale; positivity
  · intro z z'
    exact ⟨coarseJ_nonneg _ _ _ _ _ _,coarseJ_cap s (A+1) P Bs T pad Cf cf h hpad hsmall (by positivity) z z'⟩
  · intro z
    exact coarseJ_mean s (A+1) P Bs T pad Cf cf h hpad (by positivity) μ K hK hμ z

theorem coarse_B_kernel {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    CoarseKernelData μ (coarseBcap F N s) 1
      ((32*K*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) := by
  have hmass := coarseMassK_nonneg Cf cf h.env.data.C_pos.le
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hL0 : 0 ≤ logScale N := by linarith
  refine ⟨?_,zero_le_one,?_,?_,?_⟩
  · exact measurable_const.min (coarseBC_meas s P Bs T pad Cf cf h hpad).1
  · unfold charge scTau powScale; positivity
  · intro x y
    exact ⟨le_min zero_le_one (coarseB_nonneg _ _ _ _ _),min_le_left _ _⟩
  · exact coarseBcap_mean s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ

theorem coarse_Crow_kernel {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hsmall : Cf*scTau N^2 ≤ 1/8)
    (hscale : 2*Cf*scTau N*(4*scYv N) ≤ (4*scUv N)/4)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    CoarseKernelData μ (coarseCrow F N s) 1
      (17^5*(4096*K*(32*Cf*RepulsiveChaos.spatialBallConstant^2+coarseMassK Cf cf)+1)*
        logScale N*gz 16 N*charge N*scTau N^2*gg N^3) := by
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hL,_⟩ := coarse_scale_bounds N h.two
  have hL0 : 0 ≤ logScale N := by linarith
  refine ⟨(coarseRow_meas s P Bs T pad Cf cf h hpad).2,zero_le_one,?_,?_,?_⟩
  · have hgg : 0 ≤ gg N := by unfold gg charge scTau scRf powScale; positivity
    have hq : 0 ≤ charge N := by unfold charge; positivity
    have hg : 0 ≤ gz 16 N := by unfold gz; positivity
    have hτ : 0 ≤ scTau N := by unfold scTau powScale; positivity
    positivity
  · intro x y
    unfold coarseCrow gz
    exact ⟨by positivity,min_le_left _ _⟩
  · intro x
    exact (coarse_row_moment_bounds s P Bs T pad Cf cf h hpad hsmall hscale μ K hK hμ x).2.2

theorem coarse_Slow_kernel {F : Pred} {N : ℕ} (s A : ℝ) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hA : 0 ≤ A)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (K : ℝ) (hK : 0 ≤ K)
    (hμ : μ ≤ ENNReal.ofReal K • RepulsiveChaos.markLaw F.E.f s) :
    CoarseKernelData μ (coarseSlow F N s A Cf) 1
      (16*K*coarseMassK Cf cf*((A+1)^3+(A+1)^2*(1+Cf))*scTau N*scRf N^2*logScale N^2) := by
  have hCf := h.env.data.C_pos.le
  have hmass := coarseMassK_nonneg Cf cf hCf
  refine ⟨?_,zero_le_one,?_,?_,?_⟩
  · exact measurable_const.indicator (coarseEncounter_meas s ((A+1)*scRf N) (logScale N^2) P Bs T pad Cf cf h hpad)
  · unfold scTau scRf powScale; positivity
  · intro z z'
    unfold coarseSlow
    split_ifs <;> norm_num
  · exact coarseSlow_mean s A P Bs T pad Cf cf h hpad hA μ K hK hμ
end ChaosF.Proofs
