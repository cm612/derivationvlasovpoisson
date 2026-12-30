module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.ProofsB.SoftReverse.SdyKer
public import RieszChaos.ProofsB.SoftReverse.SdyTaylor
public import RieszChaos.ProofsB.SoftReverse.SdyMono
public import RieszChaos.ProofsB.SoftUniform.T1aTaylor

/-! # `sdy_of_setup`: the uniform dynamics data of a `SoftSetup` (prefix `sdy_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

lemma sdyE_nonneg (a d : ℝ) (hd : 0 < d) (x : Pos) : 0 ≤ sdyE a d x :=
  Real.rpow_nonneg (le_trans hd.le (le_max_right _ _)) _

theorem sdy_of_setup {σ T0 : ℝ} (χ : ℝ → ℝ) (B : SoftBounds) (hσ0 : 0 < σ) (hσ : σ < 1/3)
    (hT0 : 0 < T0) (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ T : ℝ, 0 < T → T ≤ T0 → 4 * C * T ≤ 1 →
      ∀ (f : ℝ → Phase → ℝ) (fd : ℕ → ℝ → Phase → ℝ), SoftSetup σ T0 χ B f fd →
      ∀ N : ℕ, 1 ≤ N → ∀ Φ, sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T0
        (fd N) Φ → SdyData C (softCutoffScale σ N) T χ (fd N) Φ := by
  obtain ⟨D, hD0, hD⟩ := sun_regKernel_fderiv_bound_scaled hχ
  obtain ⟨E₀, hE₀def⟩ : ∃ E₀ : ℝ, E₀ = Real.exp (max 1 (2 * B.field_lipschitz) * T0) := ⟨_, rfl⟩
  have hE₀ : 0 ≤ E₀ := by rw [hE₀def]; exact (Real.exp_pos _).le
  have hEE : 0 ≤ E₀ * E₀ := mul_nonneg hE₀ hE₀
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = 1 + max (8 * D) 2 + B.field_bound + B.field_lipschitz +
      B.score_bound + 2 * B.score_lipschitz + (B.decay 0 14 + B.decay 1 14 + B.decay 2 14) +
      (E₀ * E₀) * (1 + B.field_lipschitz) := ⟨_, rfl⟩
  have hL := B.field_lipschitz_nonneg
  have hprod : B.field_lipschitz * (E₀ * E₀) ≤ (E₀ * E₀) * (1 + B.field_lipschitz) := by
    have : (E₀ * E₀) * (1 + B.field_lipschitz) = B.field_lipschitz * (E₀ * E₀) + E₀ * E₀ := by ring
    linarith
  have hC1 : 1 ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  have hCD : max (8 * D) 2 ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    rw [hCdef]; nlinarith
  have hCfield : B.field_bound ≤ C := by
    have := B.score_bound_nonneg; have := B.score_lipschitz_nonneg
    have := B.decay_nonneg 0 14; have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  have hCL : B.field_lipschitz ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  have hCs : B.score_bound ≤ C := by
    have := B.field_bound_nonneg; have := B.score_lipschitz_nonneg
    have := B.decay_nonneg 0 14; have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  have hCs2 : 2 * B.score_lipschitz ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.decay_nonneg 0 14; have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  have hCdec : ∀ j : ℕ, j ≤ 2 → B.decay j 14 ≤ C := by
    intro j hj
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    have := mul_nonneg hEE (by linarith : (0:ℝ) ≤ 1 + B.field_lipschitz)
    rw [hCdef]
    interval_cases j <;> nlinarith
  have hCflow : E₀ * E₀ ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    have : E₀ * E₀ ≤ (E₀ * E₀) * (1 + B.field_lipschitz) := by nlinarith
    rw [hCdef]; nlinarith
  have hCLE : B.field_lipschitz * (E₀ * E₀) ≤ C := by
    have := B.field_bound_nonneg; have := B.score_bound_nonneg
    have := B.score_lipschitz_nonneg; have := B.decay_nonneg 0 14
    have := B.decay_nonneg 1 14; have := B.decay_nonneg 2 14
    have := le_max_right (8 * D) 2
    rw [hCdef]; nlinarith
  refine ⟨C, hC1, fun T hT hTT hT4 f fd hS N hN Φ hΦ => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hd0 : 0 < softCutoffScale σ N := Real.rpow_pos_of_pos hN0 _
  have hd1 : softCutoffScale σ N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)
  have hI : softTimeInterval T ⊆ softTimeInterval T0 := Icc_subset_Icc le_rfl hTT
  -- flow bounds from `sun_regularised_flow_bounds`
  have hflow := sun_regularised_flow_bounds hS N hΦ
  have hf1 : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      dist (Φ t 0 z) (Φ t 0 z') ≤ E₀ * dist z z' := fun t ht z z' => by
    rw [hE₀def]; exact hflow.1 t (hI ht) z z'
  have hb1 : ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      dist (Φ 0 t z) (Φ 0 t z') ≤ E₀ * dist z z' := fun t ht z z' => by
    rw [hE₀def]; exact hflow.2.2.1 t (hI ht) z z'
  have hframeT : sun_KernelSoftVlasovFrameOn (regularisedKernel 2 χ (softCutoffScale σ N)) T
      (fd N) Φ := sun_KernelSoftVlasovFrameOn.sun_mono hΦ hTT
  have h0T : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hT.le⟩
  have hflowLip := sdy_flow_lip_of_bounds hframeT hE₀ hf1 hb1 h0T
  have hL' : ∀ t ∈ softTimeInterval T, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x₁ -
        kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x₂‖ ≤
          B.field_lipschitz * ‖x₁ - x₂‖ := fun t ht x₁ x₂ => by
    have h := hS.regularised.field_lipschitz N t (hI ht) (x₁, 0) (x₂, 0)
    rw [sdy_phaseDist_zero] at h
    exact h
  refine
    { C_one := hC1
      d_pos := hd0
      d_le := hd1
      T_pos := hT
      T_small := hT4
      cutoff := hχ
      ker := fun x => (sdy_norm_regKernel_le hχ hd0 x).trans
        (le_mul_of_one_le_left (sdyE_nonneg _ _ hd0 x) hC1)
      ker_deriv := fun x => (sdy_fderiv_regKernel_le hχ hD0 hD hd0 x).trans
        (mul_le_mul_of_nonneg_right hCD (sdyE_nonneg _ _ hd0 x))
      frame := hframeT
      classical := sdy_classical_mono (hS.regularised.classical N) hT hTT
      regularity := sdy_regularity_of_uniform hS.regularised.regularity N hTT
      pos := fun t ht z => SoftRegularisedFamilyBounded.positive_at hχ hS.regularised N (hI ht) z
      prob := fun t ht => SoftSetup.isProbabilityMeasure_vlasovMeasure_regularised hS N (hI ht)
      decay := fun j hj t ht z =>
        (hS.regularised.decay_bound j hj 14 N t (hI ht) z).trans (hCdec j hj)
      field := fun t ht x => by
        have h := hS.regularised.field_bound N t (hI ht) (x, 0)
        exact h.trans hCfield
      field_lip := fun t ht x y => by
        have h := hS.regularised.field_lipschitz N t (hI ht) (x, 0) (y, 0)
        rw [sdy_phaseDist_zero] at h
        exact h.trans (mul_le_mul_of_nonneg_right hCL (norm_nonneg _))
      score := fun t ht z => (hS.regularised.score_bound N t (hI ht) z).trans hCs
      score_lip := fun t ht z z' => by
        have h := hS.regularised.score_lipschitz N t (hI ht) z z'
        have h2 := sdy_phaseDist_le_two z z'
        calc _ ≤ B.score_lipschitz * phaseDist z z' := h
          _ ≤ B.score_lipschitz * (2 * dist z z') :=
            mul_le_mul_of_nonneg_left h2 B.score_lipschitz_nonneg
          _ = (2 * B.score_lipschitz) * dist z z' := by ring
          _ ≤ C * dist z z' := mul_le_mul_of_nonneg_right hCs2 dist_nonneg
      flow_lip := fun t ht s hs z z' =>
        (hflowLip t ht s hs z z').trans (mul_le_mul_of_nonneg_right hCflow dist_nonneg)
      taylor := fun t ht s hs z z' =>
        (sdy_taylor_abstract hframeT B.field_lipschitz_nonneg hEE hL' hflowLip t ht s hs z z').trans
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCLE (sq_nonneg _))
            dist_nonneg) }

end RieszChaos.ProofsB
