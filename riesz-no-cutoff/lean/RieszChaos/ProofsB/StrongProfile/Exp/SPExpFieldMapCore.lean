module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDensityGain

/-!
# The non-Gaussian self-consistent field map and its fixed point

We define the field map `T(E) = K_α * ρ_E` for the transported non-Gaussian
density `spExpTransDens E` on the clamped interval `[0, τ]`, prove its
boundedness, spatial Lipschitz bound, field-difference bound and joint
continuity on the bounded Lipschitz class, and obtain a fixed field
`E = T(E)` by the Banach fixed point theorem.  This is the non-Gaussian
analogue of `SFFieldMap`, `SFFieldMapBounds`, `SFFieldMapContinuity`,
`SFFieldMapContraction` and `SFFixedPoint`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace BoundedContinuousFunction
open Classical

namespace RieszChaos.I1

open RieszChaos

/-- The Riesz field map for the transported non-Gaussian datum. -/
noncomputable def spExpFieldMap (α τ : ℝ) (E : ℝ → Pos → Pos) : ℝ → Pos → Pos :=
  fun t x => rieszField α (spExpTransDens E) (spClamp τ t) x

/-! ## Kernel constants for the exponential weight `spExpDiffA` -/

/-- Uniform `L¹` kernel bound against the exponential weight. -/
noncomputable def spExpKernelC (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  Classical.choose (spExp_kernel_exp_bound (α := α) (a := spExpDiffA) hα hα2 spExpDiffA_pos)

lemma spExpKernelC_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spExpKernelC α hα hα2 ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) volume) ∧
      (∀ x : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) ≤
          spExpKernelC α hα hα2) :=
  Classical.choose_spec (spExp_kernel_exp_bound (α := α) (a := spExpDiffA) hα hα2 spExpDiffA_pos)

/-- Lipschitz kernel constant against the exponential weight. -/
noncomputable def spExpKernelLipC (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  Classical.choose (spExpKernelLipExpBound (α := α) (a := spExpDiffA) hα hα2 spExpDiffA_pos)

lemma spExpKernelLipC_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spExpKernelLipC α hα hα2 ∧
      (∀ x x' : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
          Real.exp (-(spExpDiffA * ‖y‖))) volume) ∧
      ∀ x x' : Pos,
        (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
            Real.exp (-(spExpDiffA * ‖y‖))) ≤ spExpKernelLipC α hα hα2 * ‖x - x'‖ :=
  Classical.choose_spec (spExpKernelLipExpBound (α := α) (a := spExpDiffA) hα hα2 spExpDiffA_pos)

/-! ## The small-time constants -/

noncomputable def spExpM (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  spExpDensC * spExpKernelC α hα hα2 + 1

noncomputable def spExpL (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  max (spExpDensC * spExpKernelLipC α hα hα2) 1

noncomputable def spExpQ (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  spExpDensDiffC * spExpKernelC α hα hα2

noncomputable def spExpTau (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  min (1 / 4)
    (min (1 / (32 * (spExpM α hα hα2 + 1)))
      (min (1 / (max 1 (spExpL α hα hα2) + 1))
        (1 / (8 * (spExpQ α hα hα2 + 1)))))

lemma spExpKernelC_nonneg (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spExpKernelC α hα hα2 := (spExpKernelC_spec α hα hα2).1

lemma spExpKernelLipC_nonneg (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spExpKernelLipC α hα hα2 := (spExpKernelLipC_spec α hα hα2).1

lemma spExpConsts_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spExpM α hα hα2 ∧
    0 ≤ spExpL α hα hα2 ∧
    0 < spExpTau α hα hα2 ∧
    spExpTau α hα hα2 ≤ 1 / 4 ∧
    spExpM α hα hα2 * spExpTau α hα hα2 ≤ 1 / 32 ∧
    spExpQ α hα hα2 * Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) *
      spExpTau α hα hα2 ≤ 1 / 2 := by
  have hKC0 := spExpKernelC_nonneg α hα hα2
  have hKL0 := spExpKernelLipC_nonneg α hα hα2
  have hM0 : 0 ≤ spExpM α hα hα2 := by
    have h1 : 0 ≤ spExpDensC * spExpKernelC α hα hα2 :=
      mul_nonneg spExpDensC_nonneg hKC0
    simp only [spExpM]
    linarith
  have hL0 : 0 ≤ spExpL α hα hα2 := by
    have h1 : 0 ≤ spExpDensC * spExpKernelLipC α hα hα2 :=
      mul_nonneg spExpDensC_nonneg hKL0
    simp only [spExpL]
    exact le_trans h1 (le_max_left _ _)
  have hL1 : 1 ≤ spExpL α hα hα2 := by simp only [spExpL]; exact le_max_right _ _
  have hQ0 : 0 ≤ spExpQ α hα hα2 :=
    mul_nonneg spExpDensDiffC_nonneg hKC0
  have hM1 : 1 ≤ spExpM α hα hα2 := by
    simp only [spExpM]
    have h1 : 0 ≤ spExpDensC * spExpKernelC α hα hα2 :=
      mul_nonneg spExpDensC_nonneg hKC0
    linarith
  have hMpos : 0 < spExpM α hα hα2 + 1 := by linarith
  have hKpos : 0 < max 1 (spExpL α hα hα2) + 1 := by
    have := le_trans zero_le_one (le_max_left 1 (spExpL α hα hα2)); linarith
  have hQpos : 0 < spExpQ α hα hα2 + 1 := by linarith
  have hTau_pos : 0 < spExpTau α hα hα2 := by
    rw [spExpTau]
    refine lt_min (by norm_num) (lt_min ?_ (lt_min ?_ ?_)) <;> positivity
  have hTau_le : spExpTau α hα hα2 ≤ 1 / 4 := by
    rw [spExpTau]; exact min_le_left _ _
  have hTau_M : spExpTau α hα hα2 ≤ 1 / (32 * (spExpM α hα hα2 + 1)) := by
    rw [spExpTau]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hTau_L : spExpTau α hα hα2 ≤ 1 / (max 1 (spExpL α hα hα2) + 1) := by
    rw [spExpTau]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_left _ _)
  have hTau_Q : spExpTau α hα hα2 ≤ 1 / (8 * (spExpQ α hα hα2 + 1)) := by
    rw [spExpTau]
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans (min_le_right _ _)
  have hMtau : spExpM α hα hα2 * spExpTau α hα hα2 ≤ 1 / 32 := by
    have h1 : spExpM α hα hα2 * spExpTau α hα hα2 ≤
        spExpM α hα hα2 * (1 / (32 * (spExpM α hα hα2 + 1))) :=
      mul_le_mul_of_nonneg_left hTau_M hM0
    have h2 : spExpM α hα hα2 * (1 / (32 * (spExpM α hα hα2 + 1))) ≤ 1 / 32 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hM0]
    linarith
  have hKtau : (max 1 (spExpL α hα hα2)) * spExpTau α hα hα2 ≤ 1 := by
    have hK0 : 0 ≤ max 1 (spExpL α hα hα2) := le_trans zero_le_one (le_max_left _ _)
    have h1 : (max 1 (spExpL α hα hα2)) * spExpTau α hα hα2 ≤
        (max 1 (spExpL α hα hα2)) * (1 / (max 1 (spExpL α hα hα2) + 1)) :=
      mul_le_mul_of_nonneg_left hTau_L hK0
    have h2 : (max 1 (spExpL α hα hα2)) * (1 / (max 1 (spExpL α hα hα2) + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]
      linarith
    linarith
  have hexp_le : Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) ≤ 3 := by
    have h1 : Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) ≤ Real.exp 1 :=
      Real.exp_le_exp.mpr hKtau
    have h2 : Real.exp 1 ≤ 3 := Real.exp_one_lt_three.le
    linarith
  have hQtau : spExpQ α hα hα2 * spExpTau α hα hα2 ≤ 1 / 8 := by
    have h1 : spExpQ α hα hα2 * spExpTau α hα hα2 ≤
        spExpQ α hα hα2 * (1 / (8 * (spExpQ α hα hα2 + 1))) :=
      mul_le_mul_of_nonneg_left hTau_Q hQ0
    have h2 : spExpQ α hα hα2 * (1 / (8 * (spExpQ α hα hα2 + 1))) ≤ 1 / 8 := by
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [hQ0]
    linarith
  have hQexp : spExpQ α hα hα2 * Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) *
      spExpTau α hα hα2 ≤ 1 / 2 := by
    have hstep : spExpQ α hα hα2 * Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) *
        spExpTau α hα hα2 =
        (spExpQ α hα hα2 * spExpTau α hα hα2) *
          Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2) := by ring
    rw [hstep]
    have hQtau0 : 0 ≤ spExpQ α hα hα2 * spExpTau α hα hα2 := mul_nonneg hQ0 hTau_pos.le
    calc (spExpQ α hα hα2 * spExpTau α hα hα2) *
          Real.exp ((max 1 (spExpL α hα hα2)) * spExpTau α hα hα2)
        ≤ (1 / 8) * 3 := by gcongr
      _ = 3 / 8 := by norm_num
      _ ≤ 1 / 2 := by norm_num
  exact ⟨hM0, hL0, hTau_pos, hTau_le, hMtau, hQexp⟩

/-! ## Joint continuity of the transported density for a Lipschitz field -/

lemma spExp_flow_continuous_initial {E : ℝ → Pos → Pos} {L : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖) (t : ℝ) :
    Continuous (fun z : Phase => spFlow E 0 t z) := by
  have hflow : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have h := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hflow 0 t
  exact LipschitzWith.continuous (K := Real.toNNReal (Real.exp ((max 1 L) * |0 - t|)))
    (by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simpa [dist_eq_norm] using h x y)

/-- Continuity in the velocity integral at fixed time for any bounded Lipschitz
field (no differentiability assumption on the field). -/
lemma spExp_density_continuous_y {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    Continuous (fun y : Pos => spatialDensity (spExpTransDens E) t y) := by
  have hflow_cont := spExp_flow_continuous_initial (E := E) (L := L) hL0 hEc hLip t
  let F : Pos → Pos → ℝ := fun y v => spExpTransDens E t (y, v)
  let bound : Pos → ℝ := fun v =>
    (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(1 / 3 : ℝ) * ‖v‖)
  have hbound_int : Integrable bound volume := by
    have h := (spExp_integrable_exp_neg_norm (a := 1 / 3) (by norm_num)).const_mul
      (∫ w : Phase, spExpRaw w)⁻¹
    simpa [bound] using h
  have hcont := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := Pos) (α := Pos) (G := ℝ) (s := (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · have h : Continuous (fun y : Pos => ∫ v : Pos, F y v) := by
      rw [← continuousOn_univ]
      exact hcont
    simpa [F, spatialDensity] using h
  · intro y hy
    have hvc : Continuous (fun v : Pos => F y v) := by
      have hz : Continuous (fun v : Pos => ((y, v) : Phase)) :=
        continuous_const.prodMk continuous_id
      exact spExpDatum_contDiff.continuous.comp (hflow_cont.comp hz)
    exact hvc.aestronglyMeasurable
  · intro y hy
    refine Filter.Eventually.of_forall fun v => ?_
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht0 htτ (y, v)
    have hnn : 0 ≤ spExpTransDens E t (y, v) := by
      unfold spExpTransDens spExpDatum
      exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
    change ‖spExpTransDens E t (y, v)‖ ≤ bound v
    rw [Real.norm_of_nonneg hnn]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    apply Real.exp_le_exp.mpr
    have hjbs : ‖v‖ ≤ japaneseBracket (y, v) := le_japaneseBracket_snd (y, v)
    nlinarith
  · apply Filter.Eventually.of_forall
    intro v
    have hz : Continuous (fun y : Pos => ((y, v) : Phase)) :=
      continuous_id.prodMk continuous_const
    exact (spExpDatum_contDiff.continuous.comp (hflow_cont.comp hz)).continuousOn

/-- Integrability of `ρ_t(y) • K_α(x - y)` for the transported non-Gaussian
density of any bounded Lipschitz field. -/
lemma spExp_fieldIntegrand_integrable {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (x : Pos) {s : ℝ} (hs0 : 0 ≤ s) (hsτ : s ≤ τ) :
    Integrable (fun y : Pos =>
      spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)) volume := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelC_spec α hα hα2
  have hρcont := spExp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ hs0 hsτ
  have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)) volume :=
    (hρcont.measurable.smul hKmeas).aestronglyMeasurable
  have hmajor : Integrable (fun y : Pos =>
      spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))) volume :=
    (hKint x).const_mul spExpDensC
  refine hmajor.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  have hρ := spExp_density_boundC (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ s ⟨hs0, hsτ⟩ y
  rw [norm_smul]
  have hexp : Real.exp (-(spExpDensA * ‖y‖)) ≤ Real.exp (-spExpDiffA * ‖y‖) := by
    apply Real.exp_le_exp.mpr
    have hle := spExpDiffA_le_densA
    have h0 : 0 ≤ ‖y‖ := norm_nonneg y
    nlinarith
  have hdens0 : 0 ≤ spExpDensC := spExpDensC_nonneg
  calc ‖spatialDensity (spExpTransDens E) s y‖ * ‖rieszKernel α (x - y)‖
      ≤ (spExpDensC * Real.exp (-(spExpDensA * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    _ ≤ (spExpDensC * Real.exp (-spExpDiffA * ‖y‖)) * ‖rieszKernel α (x - y)‖ := by
        gcongr
    _ = spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by ring

/-- Uniform bound of the non-Gaussian field map on the clamped interval. -/
lemma spExp_fieldMap_bound {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    ∀ (t : ℝ) (x : Pos),
      ‖spExpFieldMap α τ E t x‖ ≤ spExpDensC * spExpKernelC α hα hα2 := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelC_spec α hα hα2
  intro t x
  set s := spClamp τ t with hs_def
  obtain ⟨hs0, hsτ⟩ := spClamp_mem hτ0 t
  have hint := spExp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x hs0 hsτ
  have hnorm_int : ‖rieszField α (spExpTransDens E) s x‖ ≤
      ∫ y : Pos, ‖spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)‖ :=
    norm_integral_le_integral_norm _
  have hmajor : Integrable (fun y : Pos =>
      spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))) volume :=
    (hKint x).const_mul spExpDensC
  have hmono : (∫ y : Pos,
        ‖spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)‖) ≤
      ∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun y => ?_)
    have hρ := spExp_density_boundC (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ s ⟨hs0, hsτ⟩ y
    change ‖spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)‖ ≤
      spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))
    rw [norm_smul]
    have hexp : Real.exp (-(spExpDensA * ‖y‖)) ≤ Real.exp (-spExpDiffA * ‖y‖) := by
      apply Real.exp_le_exp.mpr
      have hle := spExpDiffA_le_densA
      have h0 : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
    have hdens0 : 0 ≤ spExpDensC := spExpDensC_nonneg
    calc ‖spatialDensity (spExpTransDens E) s y‖ * ‖rieszKernel α (x - y)‖
        ≤ (spExpDensC * Real.exp (-(spExpDensA * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
      _ ≤ (spExpDensC * Real.exp (-spExpDiffA * ‖y‖)) * ‖rieszKernel α (x - y)‖ := by gcongr
      _ = spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by ring
  have hint_form : (∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖))) =
      spExpDensC * (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖)) := integral_const_mul _ _
  calc ‖spExpFieldMap α τ E t x‖ = ‖rieszField α (spExpTransDens E) s x‖ := rfl
    _ ≤ ∫ y : Pos, ‖spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)‖ := hnorm_int
    _ ≤ ∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y)‖ *
          Real.exp (-spExpDiffA * ‖y‖)) := hmono
    _ = spExpDensC * (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
          Real.exp (-spExpDiffA * ‖y‖)) := hint_form
    _ ≤ spExpDensC * spExpKernelC α hα hα2 :=
        mul_le_mul_of_nonneg_left (hKbd x) spExpDensC_nonneg

/-- Uniform spatial Lipschitz bound of the non-Gaussian field map. -/
lemma spExp_fieldMap_lipschitz {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    ∀ (t : ℝ) (x x' : Pos),
      ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x'‖ ≤
        spExpDensC * spExpKernelLipC α hα hα2 * ‖x - x'‖ := by
  obtain ⟨hKL0, hKLint, hKL⟩ := spExpKernelLipC_spec α hα hα2
  have hKLint' : ∀ x x' : Pos, Integrable (fun y : Pos =>
      ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖)) volume := by
    intro x x'
    simpa only [← neg_mul] using hKLint x x'
  have hKL' : ∀ x x' : Pos,
      (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
          Real.exp (-spExpDiffA * ‖y‖)) ≤ spExpKernelLipC α hα hα2 * ‖x - x'‖ := by
    intro x x'
    simpa only [← neg_mul] using hKL x x'
  intro t x x'
  set s := spClamp τ t with hs_def
  obtain ⟨hs0, hsτ⟩ := spClamp_mem hτ0 t
  let ρ : Pos → ℝ := spatialDensity (spExpTransDens E) s
  have hρcont := spExp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ hs0 hsτ
  have hintx := spExp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x hs0 hsτ
  have hintx' := spExp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x' hs0 hsτ
  have hdifference : (∫ y : Pos, ρ y • rieszKernel α (x - y)) -
        (∫ y : Pos, ρ y • rieszKernel α (x' - y)) =
      ∫ y : Pos, ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y)) := by
    have hsub := integral_sub hintx hintx'
    calc (∫ y : Pos, ρ y • rieszKernel α (x - y)) -
          (∫ y : Pos, ρ y • rieszKernel α (x' - y))
        = ∫ y : Pos, (ρ y • rieszKernel α (x - y) -
            ρ y • rieszKernel α (x' - y)) := hsub.symm
      _ = ∫ y : Pos, ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y)) := by
          congr 1
          funext y
          rw [smul_sub]
  have hfun : spExpFieldMap α τ E t x - spExpFieldMap α τ E t x' =
      ∫ y : Pos, ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y)) := by
    have h1 : spExpFieldMap α τ E t x = ∫ y : Pos, ρ y • rieszKernel α (x - y) := rfl
    have h2 : spExpFieldMap α τ E t x' = ∫ y : Pos, ρ y • rieszKernel α (x' - y) := rfl
    rw [h1, h2]
    exact hdifference
  have hmajor : Integrable (fun y : Pos =>
      spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖))) volume :=
    (hKLint' x x').const_mul spExpDensC
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))) volume := by
    have hKmeas : ∀ w : Pos, Measurable (fun y : Pos => rieszKernel α (w - y)) :=
      fun w => (RieszChaos.ProofsB.measurable_rieszKernel α).comp
        (measurable_const.sub measurable_id)
    exact (hρcont.measurable.smul ((hKmeas x).sub (hKmeas x'))).aestronglyMeasurable
  have hdens0 : 0 ≤ spExpDensC := spExpDensC_nonneg
  have hpt : ∀ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ ≤
      spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖)) := by
    intro y
    have hρ := spExp_density_boundC (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ s ⟨hs0, hsτ⟩ y
    rw [norm_smul]
    have hexp : Real.exp (-(spExpDensA * ‖y‖)) ≤ Real.exp (-spExpDiffA * ‖y‖) := by
      apply Real.exp_le_exp.mpr
      have hle := spExpDiffA_le_densA
      have h0 : 0 ≤ ‖y‖ := norm_nonneg y
      nlinarith
    calc ‖ρ y‖ * ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖
        ≤ (spExpDensC * Real.exp (-(spExpDensA * ‖y‖))) *
            ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ :=
          mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
      _ ≤ (spExpDensC * Real.exp (-spExpDiffA * ‖y‖)) *
            ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ := by gcongr
      _ = spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
            Real.exp (-spExpDiffA * ‖y‖)) := by ring
  have hint : Integrable (fun y : Pos =>
      ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))) volume :=
    hmajor.mono' hmeas (Filter.Eventually.of_forall fun y => hpt y)
  have hnorm_le : ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x'‖ ≤
      ∫ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ := by
    rw [hfun]
    exact norm_integral_le_integral_norm _
  have hmono : (∫ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖) ≤
      ∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖)) := by
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun y => hpt y)
  have hint_eq : (∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖))) =
      spExpDensC * (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
        Real.exp (-spExpDiffA * ‖y‖)) := integral_const_mul _ _
  calc ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x'‖
      ≤ ∫ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ := hnorm_le
    _ ≤ ∫ y : Pos, spExpDensC * (‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
          Real.exp (-spExpDiffA * ‖y‖)) := hmono
    _ = spExpDensC * (∫ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ *
          Real.exp (-spExpDiffA * ‖y‖)) := hint_eq
    _ ≤ spExpDensC * (spExpKernelLipC α hα hα2 * ‖x - x'‖) :=
        mul_le_mul_of_nonneg_left (hKL' x x') spExpDensC_nonneg
    _ = spExpDensC * spExpKernelLipC α hα hα2 * ‖x - x'‖ := by ring


end RieszChaos.I1
