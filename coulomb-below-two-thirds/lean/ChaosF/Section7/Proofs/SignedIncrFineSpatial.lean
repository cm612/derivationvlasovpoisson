module

public import ChaosF.Section7.Proofs.SignedIncrAbsIntegrable
public import ChaosF.Section7.Proofs.SignedIncrFineVariation
public import ChaosF.Section7.Proofs.SignedIncrFineSegment
public import ChaosF.Section7.Proofs.SignedIncrNormalizedDerivative

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory Metric S6
open scoped NNReal

/-- The actual fine force satisfies the spatial absolute moment with
no regularity assumption on the effective offset weight. Only the
on-ball smallness and first derivatives of the suffix shift are used. -/
theorem signed_incr_fine_absolute_spatial (Bs : ℕ → ℝ) :
    ∃ C C₀ C₁ : ℝ, 0<C ∧ 0<C₀ ∧ 0<C₁ ∧ ∀ {F : Pred} {N : ℕ},
      Cutoff F.E.ζ → 0 < F.E.ε N → F.E.ε N ≤ scRho N →
      IsSmoothed Bs (F.E.K N) (scRho N) F.Kt →
      ∀ (Y Q : Pos → Pos) (b : Pos → ℝ) (R B V : ℝ), 0<R → 0≤B → 0≤V →
      Measurable Y → Measurable Q → Measurable b →
      (∀ x, 0≤b x) → (∀ x, b x≤B) → (∀ x, 1<‖x‖ → b x=0) →
      (∀ x ∈ ball (0:Pos) 3, ‖Q x‖ ≤ V) →
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Y x) →
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Q x) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) →
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ R/8) → ‖Q 0‖ ≤ R/8 →
      let D := fineK F.E F.Kt N
      Integrable (fun x => b x*‖D (Y x+Q x)-D (Y x)‖) volume ∧
      (∫ x, b x*‖D (Y x+Q x)-D (Y x)‖) ≤
        V*(C*B*R^(-(3:ℝ))*(C₀+C₁*(Real.logb 2 ((2*scRho N)/(F.E.ε N))+2))) := by
  obtain ⟨C,hC,habs⟩ := signed_incr_abs_spatial
  obtain ⟨C₀,C₁,hC₀,hC₁,hvar⟩ := signed_incr_fine_derivative_mass Bs
  refine ⟨C,C₀,C₁,hC,hC₀,hC₁,?_⟩
  intro F N hζ hε hρ hsm Y Q b R B V hR hB hV hYm hQm hbm hb hbB hb₀ hVQ hY hQ hY₁ hQ₁ hQ₀
  let S := ball (0:Pos) 3
  let Q' := S.indicator Q
  let D := fineK F.E F.Kt N
  have hQ'm : Measurable Q' := hQm.indicator measurableSet_ball
  have hQ'e {x : Pos} (hx : x∈S) : Q' =ᶠ[nhds x] Q := by
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy
    exact indicator_of_mem hy _
  have hQ'd (x : Pos) (hx : x∈S) : HasFDerivAt Q' (fderiv ℝ Q x) x :=
    (hQ x hx).hasFDerivAt.congr_of_eventuallyEq (hQ'e hx)
  have hQ'V (x : Pos) : ‖Q' x‖ ≤ V := by
    by_cases hx : x∈S
    · exact (congrArg norm (indicator_of_mem hx Q)).trans_le (hVQ x hx)
    · simpa [Q',indicator_of_notMem hx] using hV
  have hz : (0:Pos) ∈ S := mem_ball_self (by norm_num)
  have hge (θ : ℝ) (hθ : θ∈Icc (0:ℝ) 1) :
      ∃ φ : Pos → Pos,
      (∀ x, Y x+θ • Q' x = Y 0-R • φ x) ∧ dist (φ 0) 0≤1/8 ∧
      ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) S (1/4:ℝ≥0) ∧
      (∀ x∈S, DifferentiableAt ℝ φ x) ∧
      (∀ x∈S, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖≤1/4) := by
    obtain ⟨ha,hc,hd,_,hn,he⟩ := signed_incr_geometry_from_normalized Y Q' R θ hR hθ hY
      (fun x hx => (hQ'd x hx).differentiableAt) hY₁
      (fun x hx => by rw [(hQ'd x hx).fderiv]; exact hQ₁ x hx)
      (by simpa only [Q',indicator_of_mem hz] using hQ₀)
    exact ⟨_,he,hc,ha,hd,hn⟩
  have heq : (fun x => b x*‖D (Y x+Q x)-D (Y x)‖) =
      fun x => b x*‖D (Y x+Q' x)-D (Y x)‖ := by
    funext x
    by_cases hx : x∈S
    · rw [show Q' x=Q x from indicator_of_mem hx Q]
    · have hl : 1<‖x‖ := by
        by_contra! hn
        exact hx (mem_ball.mpr (by rw [dist_zero_right]; linarith))
      rw [hb₀ x hl,zero_mul,zero_mul]
  have hseg (x : Pos) : D (Y x+Q' x)-D (Y x) =
      ∫ θ in Icc (0:ℝ) 1,fderiv ℝ D (Y x+θ • Q' x) (Q' x) := by
    rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le (by norm_num)]
    exact signed_incr_fine_segment hζ hε hρ hsm (Y x) (Q' x)
  have hDm : Measurable D := ((ChaosF.Proofs.pi_core_continuous hζ hε).sub hsm.smooth.continuous).measurable
  have hleft : AEStronglyMeasurable (fun x => b x*‖D (Y x+Q' x)-D (Y x)‖) volume :=
    (hbm.mul ((hDm.comp (hYm.add hQ'm)).sub (hDm.comp hYm)).norm).aestronglyMeasurable
  obtain ⟨hi,hpaid⟩ := hvar hζ hε hρ hsm
  have hInt := signed_incr_abs_segment_integrable Y Q' b (fun z => ‖fderiv ℝ D z‖) (Y 0)
    R B hR hB hYm hQ'm hbm (measurable_fderiv ℝ D).norm hi hb hbB hb₀
    (fun _ => norm_nonneg _) hge
  change Integrable (fun x => b x*‖D (Y x+Q x)-D (Y x)‖) volume ∧
    (∫ x, b x*‖D (Y x+Q x)-D (Y x)‖) ≤ _
  constructor
  · let K := closedBall (0:Pos) 1
    let Δ := fun x => D (Y x+Q x)-D (Y x)
    have hc : K ⊆ S := closedBall_subset_ball (by norm_num)
    have hYc : ContinuousOn Y K := fun x hx => (hY x (hc hx)).continuousAt.continuousWithinAt
    have hQc : ContinuousOn Q K := fun x hx => (hQ x (hc hx)).continuousAt.continuousWithinAt
    have hDc : Continuous D := (ChaosF.Proofs.pi_core_continuous hζ hε).sub hsm.smooth.continuous
    have hΔ : ContinuousOn Δ K := (hDc.comp_continuousOn (hYc.add hQc)).sub
      (hDc.comp_continuousOn hYc)
    obtain ⟨M,hM⟩ := (isCompact_closedBall (0:Pos) 1).exists_bound_of_continuousOn hΔ
    have hIm : Measurable (fun x => b x*‖Δ x‖) := hbm.mul
      ((hDm.comp (hYm.add hQm)).sub (hDm.comp hYm)).norm
    have hIK : IntegrableOn (fun x => b x*‖Δ x‖) K volume := by
      refine Measure.integrableOn_of_bounded (M := B*M) measure_closedBall_lt_top.ne
        hIm.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_closedBall] with x hx
      rw [Real.norm_of_nonneg (mul_nonneg (hb x) (norm_nonneg _))]
      exact mul_le_mul (hbB x) (hM x hx) (norm_nonneg _) hB
    refine ((integrable_indicator_iff measurableSet_closedBall).2 hIK).congr (ae_of_all _ fun x => ?_)
    by_cases hx : x∈K
    · exact indicator_of_mem hx _
    · have hl : 1<‖x‖ := lt_of_not_ge (fun hh => hx (by simpa [K,mem_closedBall,dist_zero_right] using hh))
      rw [indicator_of_notMem hx]
      change _ = b x*‖Δ x‖
      rw [hb₀ x hl,zero_mul]
  · rw [heq]
    refine (habs Y Q' D b (Y 0) R B V hR hB hV hb hbB hb₀ hQ'V hi hge hseg hleft hInt).trans ?_
    gcongr

end ChaosF.S7
