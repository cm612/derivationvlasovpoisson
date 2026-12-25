module

public import RieszChaos.ProofsB.ECStoppedAux
public import RieszChaos.ProofsB.ExactCoulombIdentityReduction

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- `exactCoulombLambda` at fixed time is measurable for `s` in the soft
interval. -/
lemma measurable_exactCoulombLambda_time_of_mem
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N => exactCoulombLambda (D.S N) f s Z) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hf0m : Measurable (f 0) :=
    (hf.regularity.slice_contDiff 0 h0).continuous.measurable
  have hfsm : Measurable (f s) :=
    (hf.regularity.slice_contDiff s hs).continuous.measurable
  have hS : Measurable (D.S N s) := (D.flow N).measurable s
  unfold exactCoulombLambda pathLogRatio
  refine Finset.measurable_sum _ fun i _ => ?_
  have h1 : Measurable (fun Z : Config N => f 0 (Z i)) :=
    hf0m.comp (measurable_pi_apply i)
  have h2 : Measurable (fun Z : Config N => f s ((D.S N s Z) i)) :=
    hfsm.comp ((measurable_pi_apply i).comp hS)
  exact h1.log.sub h2.log

/-- `densityRatio` at a fixed time is measurable. -/
lemma measurable_densityRatio_time
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    Measurable (fun Z : Config N =>
      densityRatio (D.S N) f (f 0) s Z) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  have hf0m : Measurable (f 0) :=
    (hf.regularity.slice_contDiff 0 h0).continuous.measurable
  have hfsm : Measurable (f s) :=
    (hf.regularity.slice_contDiff s hs).continuous.measurable
  unfold densityRatio jointDensity productDensity
  have hnum : Measurable (fun Z : Config N =>
      ∏ i : Fin N, f 0 ((D.S N (-s) Z) i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hf0m.comp ((measurable_pi_apply i).comp ((D.flow N).measurable (-s)))
  have hden : Measurable (fun Z : Config N => ∏ i : Fin N, f s (Z i)) := by
    refine Finset.measurable_prod _ fun i _ => ?_
    exact hfsm.comp (measurable_pi_apply i)
  exact hnum.div hden

lemma exactCoulombLambda_zero
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (Z : Config N) :
    exactCoulombLambda (D.S N) f 0 Z = 0 := by
  unfold exactCoulombLambda pathLogRatio
  rw [(D.flow N).zero Z]
  simp

/-- The exact-Coulomb stopped change-of-measure inequality (`eq:stop`) for
positive `γ` and horizon `T ≤ T0`. -/
theorem exactCoulomb_stoppedChangeOfMeasure_proof
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T γ : ℝ}
    (hT : T ≤ T0) (hγ : 0 < γ) :
    ExactCoulombStoppedChangeOfMeasure D T γ := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  refine eventually_ge_atTop 2 |>.mono ?_
  intro N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNgeR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNgeR
  have hlevel0 : 0 ≤ γ * Real.log (N : ℝ) := mul_nonneg hγ.le hlogN0
  have hexp_level : Real.exp (γ * Real.log (N : ℝ)) = (N : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos hNposR]
    congr 1
    ring
  have hNpow0 : 0 ≤ (N : ℝ) ^ γ := le_of_lt (Real.rpow_pos_of_pos hNposR γ)
  intro s hs h hmeas hnn
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  let μ0 := initialProductLaw (f 0) N
  let Fs := particleLaw (D.S N) (f 0) s
  let Gs := productLaw f s N
  let τ : Config N → ℝ := fun Z => softFirstPassage
    (fun r : ℝ => exactCoulombLambda (D.S N) f r Z) (γ * Real.log (N : ℝ)) T
  let B : Config N → ℝ := fun Z => exactCoulombLambda (D.S N) f s Z
  let level : ℝ := γ * Real.log (N : ℝ)
  let R : Config N → ℝ := fun Z => densityRatio (D.S N) f (f 0) s Z
  let φ : Config N → ENNReal := fun y =>
    ENNReal.ofReal (if B (D.S N (-s) y) ≤ level then h y else 0)
  -- Measurability of the auxiliary functions.
  have hBmeas : Measurable B :=
    measurable_exactCoulombLambda_time_of_mem D N hsT0
  have hRmeas : Measurable R := measurable_densityRatio_time D N hsT0
  have hSneg : Measurable (D.S N (-s)) := (D.flow N).measurable (-s)
  have hφmeas : Measurable φ := by
    refine ENNReal.measurable_ofReal.comp ?_
    have hcond : MeasurableSet {y : Config N | B (D.S N (-s) y) ≤ level} :=
      measurableSet_le (hBmeas.comp hSneg) measurable_const
    exact Measurable.ite hcond hmeas measurable_const
  have hφaemeas : AEMeasurable φ Gs := hφmeas.aemeasurable
  -- Step 1: replace the unmeasurable stopping event by the measurable event
  -- `Λ_s ≤ level`.
  have hI0 : (∫⁻ Z0 : Config N,
        ENNReal.ofReal
          (if s ≤ τ Z0 then h (D.S N s Z0) else 0) ∂μ0)
      ≤ ∫⁻ Z0 : Config N,
          ENNReal.ofReal (if B Z0 ≤ level then h (D.S N s Z0) else 0) ∂μ0 := by
    apply lintegral_mono_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_initialProductLaw_collisionSet_eq_zero hf hT0 N)] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hcont : ContinuousOn (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
        (Set.Icc (0 : ℝ) T) :=
      (continuousOn_exactCoulombLambda D hfree).mono (fun r hr =>
        ⟨hr.1, hr.2.trans hT⟩)
    have hΛ0 : exactCoulombLambda (D.S N) f 0 Z0 = 0 :=
      exactCoulombLambda_zero D N Z0
    have hBle : s ≤ τ Z0 → B Z0 ≤ level := fun hτs => by
      have h := softFirstPassage_ge_imp_le (Λ := fun r : ℝ =>
        exactCoulombLambda (D.S N) f r Z0) (level := level) (T := T)
        (s := s) hcont (by rw [hΛ0]; exact hlevel0) hs hτs
      simpa [B, level] using h
    by_cases hτs : s ≤ τ Z0
    · have hle := hBle hτs
      simp only [if_pos hτs, if_pos hle]
      exact le_rfl
    · simp only [if_neg hτs]
      refine ENNReal.ofReal_le_ofReal ?_
      split_ifs with hle
      · exact hnn _
      · exact le_rfl
  -- Step 2: push forward the measurable event under the flow.
  have hI1 : (∫⁻ Z0 : Config N,
        ENNReal.ofReal (if B Z0 ≤ level then h (D.S N s Z0) else 0) ∂μ0)
      = ∫⁻ y : Config N, φ y ∂Fs := by
    have hmap : Fs = Measure.map (D.S N s) μ0 := rfl
    rw [hmap]
    rw [lintegral_map hφmeas ((D.flow N).measurable s)]
    apply lintegral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_initialProductLaw_collisionSet_eq_zero hf hT0 N)] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hinv : D.S N (-s) (D.S N s Z0) = Z0 :=
      (D.flow N).flow_neg_apply s hfree
    simp only [φ, hinv]
  -- Step 3: use the density of `Fs` with respect to `Gs`.
  have hI2 : (∫⁻ y : Config N, φ y ∂Fs)
      = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
    have hdens : Fs = (productLaw f s N).withDensity
        (fun Z : Config N => ENNReal.ofReal
          (densityRatio (D.S N) f (f 0) s Z)) := by
      dsimp [Fs]
      exact soft_particleLaw_eq_withDensity_densityRatio D hsT0 N
    rw [hdens]
    have hwd : (∫⁻ y : Config N, φ y ∂Gs.withDensity
        (fun Z : Config N => ENNReal.ofReal (R Z))) =
      ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
      have h := lintegral_withDensity_eq_lintegral_mul₀ (μ := Gs)
        (f := fun Z : Config N => ENNReal.ofReal (R Z)) (g := φ)
        ((ENNReal.measurable_ofReal.comp hRmeas).aemeasurable) hφaemeas
      simpa using h
    exact hwd
  -- Step 4: pointwise density bound off the collision set.
  have hbound : (∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs)
      ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * ENNReal.ofReal (h y) ∂Gs := by
    apply lintegral_mono_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_productLaw_collisionSet_eq_zero hf hsT0 N)] with y hy
    have hfree : IsCollisionFree y :=
      (isCollisionFree_iff_not_mem_collisionSet y).mpr hy
    let Z0 : Config N := D.S N (-s) y
    have hZ0free : IsCollisionFree Z0 :=
      (D.flow N).preserves_collisionFree (-s) y hfree
    have hback : D.S N s Z0 = y := by
      have h := (D.flow N).flow_add s (-s) y hfree
      have hsum : s + (-s) = 0 := by ring
      rw [hsum, (D.flow N).zero y] at h
      exact h.symm
    have hReq : R y = Real.exp (B Z0) := by
      have h := soft_densityRatio_along_eq_exp_lambda D hsT0 hZ0free
      simpa [R, B, Z0, hback] using h
    by_cases hle : B Z0 ≤ level
    · have hRle : R y ≤ (N : ℝ) ^ γ := by
        rw [hReq, ← hexp_level]
        exact Real.exp_le_exp.mpr hle
      have hR0 : 0 ≤ R y := by rw [hReq]; exact (Real.exp_pos _).le
      have hle' : B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      calc ENNReal.ofReal (R y) * φ y
          = ENNReal.ofReal (R y) * ENNReal.ofReal (h y) := by
              simp only [φ, if_pos hle']
        _ = ENNReal.ofReal (R y * h y) := (ENNReal.ofReal_mul hR0).symm
        _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ * h y) :=
              ENNReal.ofReal_le_ofReal
                (mul_le_mul_of_nonneg_right hRle (hnn y))
        _ = ENNReal.ofReal ((N : ℝ) ^ γ) * ENNReal.ofReal (h y) :=
              ENNReal.ofReal_mul hNpow0
    · have hle' : ¬ B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      have hzero : φ y = 0 := by simp [φ, hle']
      rw [hzero, mul_zero]
      exact (zero_le : (0 : ℝ≥0∞) ≤ _)
  -- Step 5: combine.
  calc (∫⁻ Z0 : Config N,
        ENNReal.ofReal
          (if s ≤ τ Z0 then h (D.S N s Z0) else 0) ∂μ0)
      ≤ ∫⁻ Z0 : Config N,
          ENNReal.ofReal (if B Z0 ≤ level then h (D.S N s Z0) else 0) ∂μ0 := hI0
    _ = ∫⁻ y : Config N, φ y ∂Fs := hI1
    _ = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := hI2
    _ ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * ENNReal.ofReal (h y) ∂Gs := hbound
    _ = ENNReal.ofReal ((N : ℝ) ^ γ) *
          ∫⁻ y : Config N, ENNReal.ofReal (h y) ∂Gs := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- ENNReal-valued form of the exact-Coulomb stopped change of measure. -/
theorem exactCoulomb_stoppedChangeOfMeasure_ennreal
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T γ : ℝ}
    (hT : T ≤ T0) (hγ : 0 < γ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (G : Config N → ENNReal), Measurable G →
        (∫⁻ Z0 : Config N,
            (if s ≤ softFirstPassage
                (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
                (γ * Real.log (N : ℝ)) T
              then G (D.S N s Z0) else 0)
          ∂(initialProductLaw (f 0) N)) ≤
        ENNReal.ofReal ((N : ℝ) ^ γ) *
          (∫⁻ Z : Config N, G Z ∂(productLaw f s N)) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  refine eventually_ge_atTop 2 |>.mono ?_
  intro N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hNgeR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNgeR
  have hlevel0 : 0 ≤ γ * Real.log (N : ℝ) := mul_nonneg hγ.le hlogN0
  have hexp_level : Real.exp (γ * Real.log (N : ℝ)) = (N : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos hNposR]
    congr 1
    ring
  have hNpow0 : 0 ≤ (N : ℝ) ^ γ := le_of_lt (Real.rpow_pos_of_pos hNposR γ)
  intro s hs G hGmeas
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  let μ0 := initialProductLaw (f 0) N
  let Fs := particleLaw (D.S N) (f 0) s
  let Gs := productLaw f s N
  let τ : Config N → ℝ := fun Z => softFirstPassage
    (fun r : ℝ => exactCoulombLambda (D.S N) f r Z) (γ * Real.log (N : ℝ)) T
  let B : Config N → ℝ := fun Z => exactCoulombLambda (D.S N) f s Z
  let level : ℝ := γ * Real.log (N : ℝ)
  let R : Config N → ℝ := fun Z => densityRatio (D.S N) f (f 0) s Z
  let φ : Config N → ENNReal := fun y =>
    if B (D.S N (-s) y) ≤ level then G y else 0
  have hBmeas : Measurable B :=
    measurable_exactCoulombLambda_time_of_mem D N hsT0
  have hRmeas : Measurable R := measurable_densityRatio_time D N hsT0
  have hSneg : Measurable (D.S N (-s)) := (D.flow N).measurable (-s)
  have hφmeas : Measurable φ := by
    have hcond : MeasurableSet {y : Config N | B (D.S N (-s) y) ≤ level} :=
      measurableSet_le (hBmeas.comp hSneg) measurable_const
    exact Measurable.ite hcond hGmeas measurable_const
  have hφaemeas : AEMeasurable φ Gs := hφmeas.aemeasurable
  have hI0 : (∫⁻ Z0 : Config N,
        (if s ≤ τ Z0 then G (D.S N s Z0) else 0) ∂μ0)
      ≤ ∫⁻ Z0 : Config N,
          (if B Z0 ≤ level then G (D.S N s Z0) else 0) ∂μ0 := by
    apply lintegral_mono_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_initialProductLaw_collisionSet_eq_zero hf hT0 N)] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hcont : ContinuousOn (fun r : ℝ => exactCoulombLambda (D.S N) f r Z0)
        (Set.Icc (0 : ℝ) T) :=
      (continuousOn_exactCoulombLambda D hfree).mono (fun r hr =>
        ⟨hr.1, hr.2.trans hT⟩)
    have hΛ0 : exactCoulombLambda (D.S N) f 0 Z0 = 0 :=
      exactCoulombLambda_zero D N Z0
    have hBle : s ≤ τ Z0 → B Z0 ≤ level := fun hτs => by
      have h := softFirstPassage_ge_imp_le (Λ := fun r : ℝ =>
        exactCoulombLambda (D.S N) f r Z0) (level := level) (T := T)
        (s := s) hcont (by rw [hΛ0]; exact hlevel0) hs hτs
      simpa [B, level] using h
    by_cases hτs : s ≤ τ Z0
    · have hle := hBle hτs
      simp only [if_pos hτs, if_pos hle]
      exact le_rfl
    · simp only [if_neg hτs]
      exact zero_le
  have hI1 : (∫⁻ Z0 : Config N,
        (if B Z0 ≤ level then G (D.S N s Z0) else 0) ∂μ0)
      = ∫⁻ y : Config N, φ y ∂Fs := by
    have hmap : Fs = Measure.map (D.S N s) μ0 := rfl
    rw [hmap]
    rw [lintegral_map hφmeas ((D.flow N).measurable s)]
    apply lintegral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_initialProductLaw_collisionSet_eq_zero hf hT0 N)] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hinv : D.S N (-s) (D.S N s Z0) = Z0 :=
      (D.flow N).flow_neg_apply s hfree
    simp only [φ, hinv]
  have hI2 : (∫⁻ y : Config N, φ y ∂Fs)
      = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
    have hdens : Fs = (productLaw f s N).withDensity
        (fun Z : Config N => ENNReal.ofReal
          (densityRatio (D.S N) f (f 0) s Z)) := by
      dsimp [Fs]
      exact soft_particleLaw_eq_withDensity_densityRatio D hsT0 N
    rw [hdens]
    have hwd : (∫⁻ y : Config N, φ y ∂Gs.withDensity
        (fun Z : Config N => ENNReal.ofReal (R Z))) =
      ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
      have h := lintegral_withDensity_eq_lintegral_mul₀ (μ := Gs)
        (f := fun Z : Config N => ENNReal.ofReal (R Z)) (g := φ)
        ((ENNReal.measurable_ofReal.comp hRmeas).aemeasurable) hφaemeas
      simpa using h
    exact hwd
  have hbound : (∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs)
      ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * G y ∂Gs := by
    apply lintegral_mono_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_productLaw_collisionSet_eq_zero hf hsT0 N)] with y hy
    have hfree : IsCollisionFree y :=
      (isCollisionFree_iff_not_mem_collisionSet y).mpr hy
    let Z0 : Config N := D.S N (-s) y
    have hZ0free : IsCollisionFree Z0 :=
      (D.flow N).preserves_collisionFree (-s) y hfree
    have hback : D.S N s Z0 = y := by
      have h := (D.flow N).flow_add s (-s) y hfree
      have hsum : s + (-s) = 0 := by ring
      rw [hsum, (D.flow N).zero y] at h
      exact h.symm
    have hReq : R y = Real.exp (B Z0) := by
      have h := soft_densityRatio_along_eq_exp_lambda D hsT0 hZ0free
      simpa [R, B, Z0, hback] using h
    by_cases hle : B Z0 ≤ level
    · have hRle : R y ≤ (N : ℝ) ^ γ := by
        rw [hReq, ← hexp_level]
        exact Real.exp_le_exp.mpr hle
      have hle' : B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      calc ENNReal.ofReal (R y) * φ y
          = ENNReal.ofReal (R y) * G y := by simp only [φ, if_pos hle']
        _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ) * G y := by
              gcongr
    · have hle' : ¬ B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      have hzero : φ y = 0 := by simp [φ, hle']
      rw [hzero, mul_zero]
      exact zero_le
  calc (∫⁻ Z0 : Config N,
        (if s ≤ τ Z0 then G (D.S N s Z0) else 0) ∂μ0)
      ≤ ∫⁻ Z0 : Config N,
          (if B Z0 ≤ level then G (D.S N s Z0) else 0) ∂μ0 := hI0
    _ = ∫⁻ y : Config N, φ y ∂Fs := hI1
    _ = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := hI2
    _ ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * G y ∂Gs := hbound
    _ = ENNReal.ofReal ((N : ℝ) ^ γ) *
          ∫⁻ y : Config N, G y ∂Gs := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Level-set form of the exact-Coulomb change of measure: on the event
`Λ_{N,s} ≤ γ log N` the density ratio is at most `N^γ`. -/
theorem exactCoulomb_levelChangeOfMeasure_ennreal
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {T γ : ℝ}
    (hT : T ≤ T0) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) T,
      ∀ (G : Config N → ENNReal), Measurable G →
        (∫⁻ Z0 : Config N,
            (if exactCoulombLambda (D.S N) f s Z0 ≤ γ * Real.log (N : ℝ)
              then G (D.S N s Z0) else 0)
          ∂(initialProductLaw (f 0) N)) ≤
        ENNReal.ofReal ((N : ℝ) ^ γ) *
          (∫⁻ Z : Config N, G Z ∂(productLaw f s N)) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  refine eventually_ge_atTop 2 |>.mono ?_
  intro N hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hNposR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hNpos
  have hexp_level : Real.exp (γ * Real.log (N : ℝ)) = (N : ℝ) ^ γ := by
    rw [Real.rpow_def_of_pos hNposR]
    congr 1
    ring
  intro s hs G hGmeas
  have hsT0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  let μ0 := initialProductLaw (f 0) N
  let Fs := particleLaw (D.S N) (f 0) s
  let Gs := productLaw f s N
  let B : Config N → ℝ := fun Z => exactCoulombLambda (D.S N) f s Z
  let level : ℝ := γ * Real.log (N : ℝ)
  let R : Config N → ℝ := fun Z => densityRatio (D.S N) f (f 0) s Z
  let φ : Config N → ENNReal := fun y => if B (D.S N (-s) y) ≤ level then G y else 0
  have hBmeas : Measurable B :=
    measurable_exactCoulombLambda_time_of_mem D N hsT0
  have hRmeas : Measurable R := measurable_densityRatio_time D N hsT0
  have hSneg : Measurable (D.S N (-s)) := (D.flow N).measurable (-s)
  have hφmeas : Measurable φ := by
    have hcond : MeasurableSet {y : Config N | B (D.S N (-s) y) ≤ level} :=
      measurableSet_le (hBmeas.comp hSneg) measurable_const
    exact Measurable.ite hcond hGmeas measurable_const
  have hφaemeas : AEMeasurable φ Gs := hφmeas.aemeasurable
  have hI1 : (∫⁻ Z0 : Config N,
        (if B Z0 ≤ level then G (D.S N s Z0) else 0) ∂μ0)
      = ∫⁻ y : Config N, φ y ∂Fs := by
    have hmap : Fs = Measure.map (D.S N s) μ0 := rfl
    rw [hmap]
    rw [lintegral_map hφmeas ((D.flow N).measurable s)]
    apply lintegral_congr_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_initialProductLaw_collisionSet_eq_zero hf hT0 N)] with Z0 hZ0
    have hfree : IsCollisionFree Z0 :=
      (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hZ0
    have hinv : D.S N (-s) (D.S N s Z0) = Z0 :=
      (D.flow N).flow_neg_apply s hfree
    simp only [φ, hinv]
  have hI2 : (∫⁻ y : Config N, φ y ∂Fs)
      = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
    have hdens : Fs = (productLaw f s N).withDensity
        (fun Z : Config N => ENNReal.ofReal
          (densityRatio (D.S N) f (f 0) s Z)) := by
      dsimp [Fs]
      exact soft_particleLaw_eq_withDensity_densityRatio D hsT0 N
    rw [hdens]
    have hwd : (∫⁻ y : Config N, φ y ∂Gs.withDensity
        (fun Z : Config N => ENNReal.ofReal (R Z))) =
      ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := by
      have h := lintegral_withDensity_eq_lintegral_mul₀ (μ := Gs)
        (f := fun Z : Config N => ENNReal.ofReal (R Z)) (g := φ)
        ((ENNReal.measurable_ofReal.comp hRmeas).aemeasurable) hφaemeas
      simpa using h
    exact hwd
  have hbound : (∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs)
      ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * G y ∂Gs := by
    apply lintegral_mono_ae
    filter_upwards [compl_mem_ae_iff.mpr
      (soft_productLaw_collisionSet_eq_zero hf hsT0 N)] with y hy
    have hfree : IsCollisionFree y :=
      (isCollisionFree_iff_not_mem_collisionSet y).mpr hy
    let Z0 : Config N := D.S N (-s) y
    have hZ0free : IsCollisionFree Z0 :=
      (D.flow N).preserves_collisionFree (-s) y hfree
    have hback : D.S N s Z0 = y := by
      have h := (D.flow N).flow_add s (-s) y hfree
      have hsum : s + (-s) = 0 := by ring
      rw [hsum, (D.flow N).zero y] at h
      exact h.symm
    have hReq : R y = Real.exp (B Z0) := by
      have h := soft_densityRatio_along_eq_exp_lambda D hsT0 hZ0free
      simpa [R, B, Z0, hback] using h
    by_cases hle : B Z0 ≤ level
    · have hRle : R y ≤ (N : ℝ) ^ γ := by
        rw [hReq, ← hexp_level]
        exact Real.exp_le_exp.mpr hle
      have hle' : B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      calc ENNReal.ofReal (R y) * φ y
          = ENNReal.ofReal (R y) * G y := by simp only [φ, if_pos hle']
        _ ≤ ENNReal.ofReal ((N : ℝ) ^ γ) * G y := by
              gcongr
    · have hle' : ¬ B (D.S N (-s) y) ≤ level := by simpa [Z0] using hle
      have hzero : φ y = 0 := by simp [φ, hle']
      rw [hzero, mul_zero]
      exact zero_le
  calc (∫⁻ Z0 : Config N,
        (if B Z0 ≤ level then G (D.S N s Z0) else 0) ∂μ0)
      = ∫⁻ y : Config N, φ y ∂Fs := hI1
    _ = ∫⁻ y : Config N, ENNReal.ofReal (R y) * φ y ∂Gs := hI2
    _ ≤ ∫⁻ y : Config N,
          ENNReal.ofReal ((N : ℝ) ^ γ) * G y ∂Gs := hbound
    _ = ENNReal.ofReal ((N : ℝ) ^ γ) *
          ∫⁻ y : Config N, G y ∂Gs := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

end RieszChaos.ProofsB
