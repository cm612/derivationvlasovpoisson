module

public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Cut.NineProjection
public import RieszChaos.ProofsB.Cut.NineSoft
public import RieszChaos.ProofsB.Mid.MidIndependentBoundActual

@[expose] public section
namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.N2 MeasureTheory Set

/-- Conditions for the unshifted outer projection. The pointwise
majorant P0 does not enter the quantitative conclusion. -/
structure cut_nine_primitive (μ : Measure Phase) (p : Phase → Phase → ℝ)
    (P G : ℝ) : Prop where
  diff : ∀ x : Pos, ∀ j : Phase, Differentiable ℝ (fun v : Pos => p (x,v) j)
  meas : Measurable (Function.uncurry p)
  grad : Measurable (Function.uncurry (midPrimitiveG p))
  bounded : ∃ P0 : ℝ, 0 ≤ P0 ∧ (∀ i j, |p i j| ≤ P0) ∧ (∀ i j, ‖midPrimitiveG p i j‖ ≤ P0)
  center : ∀ i a, (∫ j, midPrimitiveG p i j a ∂μ) = 0
  second : ∀ i, (∫ j, p i j^2 ∂μ) ≤ P^2
  gradSecond : ∀ i, (∫ j, ‖midPrimitiveG p i j‖^2 ∂μ) ≤ G^2

set_option maxHeartbeats 790000 in
theorem cut_nine_outer (D : CutTrial) {d : ℝ}
    (hd : 0 ≤ d) (hdhalf : d < 1/2) (hdα : d ≤ 2-D.α) :
    ∃ M C₂ : ℝ, 0 ≤ M ∧ 0 ≤ C₂ ∧
    ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ B : ℝ, 0 < B → B ≤ 1 →
    ∀ K : ℝ, cut_nine_slice (D.F N) s K →
    let μ := vlasovMeasure (D.F N) s
    let R (i k : Phase) := regularisedKernel D.α D.χ B (position i-position k) -
      ∫ y, regularisedKernel D.α D.χ B (position i-position y) ∂μ
    ∀ p : Phase → Phase → ℝ, ∀ P G : ℝ, 0 ≤ P → 0 ≤ G →
    cut_nine_primitive μ p P G →
    let V := midForceTriple (N:=N) (midPrimitiveG p) R
    Integrable V (productLaw (D.F N) s N) ∧
      configL1Norm (D.F N) s V ≤ Real.sqrt 240 *
        (3*(K+1)*M*P+G*(C₂*B^(-(1:ℝ)/2+d))/Real.sqrt (N:ℝ)) := by
  obtain ⟨M,C₂,hM,hC₂,HR⟩ := cut_nine_soft D hd hdhalf hdα
  refine ⟨M,C₂,hM,hC₂,?_⟩
  intro N hN s hs B hB hB1 K L μ R p P G hP hG hp V
  haveI : IsProbabilityMeasure μ := L.prob
  let law := productLaw (D.F N) s N
  haveI : IsProbabilityMeasure law := isProbabilityMeasure_productLaw L.prob
  let C := 3*(K+1)
  have hC : 0 ≤ C := by have := L.nonneg; unfold C; positivity
  let g := midPrimitiveG p
  obtain ⟨hpd,hpm,hgmeas,⟨P0,hP0,hpb,hgb⟩,hgc,hp2,hg⟩ := hp
  obtain ⟨hRm,hRb,hRc,hR1,hR2,hRder⟩ := HR N hN s hs B hB hB1
  have hRdm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) := by
    have he : (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>R (q.1.1,v) q.2) q.1.2) = fun _=>0 := funext fun q=>hRder q.1 q.2
    rw [he]
    exact measurable_const
  have hRd (x : Pos) (k : Phase) : Differentiable ℝ (fun v : Pos=>R (x,v) k) := by
    intro v
    change DifferentiableAt ℝ (fun _ : Pos=>regularisedKernel D.α D.χ B (x-position k)-∫ y,regularisedKernel D.α D.χ B (x-position y) ∂μ) v
    exact differentiableAt_const _
  let Q := 2*B^(-2+d)
  have hQ : 0≤Q := by unfold Q; positivity
  have hRdb (i k : Phase) : ‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖≤Q := by
    rw [hRder,norm_zero]
    exact hQ
  have hRdr (k : Phase) : Integrable (fun i : Phase=>‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖) μ ∧
      ∫ i,‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖ ∂μ≤0 := by
    have he : (fun i : Phase=>‖fderiv ℝ (fun v : Pos=>R (i.1,v) k) i.2‖) = fun _=>0 := funext fun i=>by rw [hRder i k,norm_zero]
    rw [he]
    simp
  have hW (k : Phase) : ∫ i,|midVelocityTransfer (D.F N) s (fun z=>R z k) i| ∂μ≤C*M := by
    simpa using (cut_nine_velocity_transfer_row L R hRm hRdm M 0 hR1 hRdr k).2
  have hProj := cut_nine_vector_i_projection_of_rows L p R hpd hRd hpm hRm hgmeas hRdm hP0 hQ
    hP (mul_nonneg hC hM)
    hpb
    hRb
    hgb hRdb hp2 hW
  have H := mid_T_norm_of_rows hN g R hgmeas hRm hP0 (by positivity : 0≤2*B^(-2+d)) hG
    (by positivity : 0≤C₂*B^(-(1:ℝ)/2+d)) (by positivity : 0≤C*M*P)
    hgb hRb hgc hRc hg hR2 hProj
  obtain ⟨hi,hi2⟩ := mid_force_triple_integrable (μ:=law) g R hgmeas hRm hP0 hQ hgb hRb
  have hm := mid_force_triple_measurable (N:=N) g R hgmeas hRm
  refine ⟨hi,(mid_real_L1_le_L2 V hm.aestronglyMeasurable hi2).2.trans ((Real.sqrt_le_sqrt H).trans_eq ?_)⟩
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq (by positivity)]

end RieszChaos.ProofsB
