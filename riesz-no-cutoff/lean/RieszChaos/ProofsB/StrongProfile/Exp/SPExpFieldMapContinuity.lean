module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpDensityGain

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpFieldMapCore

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
/-- Field-difference bound: two fields with the same bounds `M, L` and pointwise
difference `≤ D` have field maps differing by at most `q * D` in sup norm. -/
lemma spExp_fieldMap_diff_bound {α τ M L D : ℝ} {E1 E2 : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L) (hD0 : 0 ≤ D)
    (hEc1 : Continuous (fun p : ℝ × Pos => E1 p.1 p.2))
    (hEc2 : Continuous (fun p : ℝ × Pos => E2 p.1 p.2))
    (hLip1 : ∀ (t : ℝ) (x y : Pos), ‖E1 t x - E1 t y‖ ≤ L * ‖x - y‖)
    (hLip2 : ∀ (t : ℝ) (x y : Pos), ‖E2 t x - E2 t y‖ ≤ L * ‖x - y‖)
    (hM1 : ∀ (t : ℝ) (x : Pos), ‖E1 t x‖ ≤ M)
    (hM2 : ∀ (t : ℝ) (x : Pos), ‖E2 t x‖ ≤ M)
    (hD : ∀ (r : ℝ) (x : Pos), ‖E1 r x - E2 r x‖ ≤ D) :
    ∀ (t : ℝ) (x : Pos),
      ‖spExpFieldMap α τ E1 t x - spExpFieldMap α τ E2 t x‖ ≤
        (spExpQ α hα hα2 * Real.exp ((max 1 L) * τ) * τ) * D := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelC_spec α hα hα2
  intro t x
  set s := spClamp τ t with hs_def
  obtain ⟨hs0, hsτ⟩ := spClamp_mem hτ0 t
  have hρdiff := spExp_density_diff_bound (E1 := E1) (E2 := E2) (M := M) (L := L)
    (τ := τ) (D := D) hL0 hD0 hτ1 hMτ hEc1 hEc2 hLip1 hLip2 hM1 hM2 hD hs0 hsτ
  have hρcont1 := spExp_density_continuous_y (E := E1) (M := M) (L := L) (τ := τ)
    hL0 hEc1 hLip1 hM1 hτ1 hMτ hs0 hsτ
  have hρcont2 := spExp_density_continuous_y (E := E2) (M := M) (L := L) (τ := τ)
    hL0 hEc2 hLip2 hM2 hτ1 hMτ hs0 hsτ
  have hint1 := spExp_fieldIntegrand_integrable (E := E1) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc1 hLip1 hM1 hτ1 hMτ x hs0 hsτ
  have hint2 := spExp_fieldIntegrand_integrable (E := E2) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc2 hLip2 hM2 hτ1 hMτ x hs0 hsτ
  let ρ1 : Pos → ℝ := spatialDensity (spExpTransDens E1) s
  let ρ2 : Pos → ℝ := spatialDensity (spExpTransDens E2) s
  have hfun : spExpFieldMap α τ E1 t x - spExpFieldMap α τ E2 t x =
      ∫ y : Pos, (ρ1 y - ρ2 y) • rieszKernel α (x - y) := by
    have h1 : spExpFieldMap α τ E1 t x = ∫ y : Pos, ρ1 y • rieszKernel α (x - y) := rfl
    have h2 : spExpFieldMap α τ E2 t x = ∫ y : Pos, ρ2 y • rieszKernel α (x - y) := rfl
    rw [h1, h2]
    have hsub := integral_sub hint1 hint2
    calc (∫ y : Pos, ρ1 y • rieszKernel α (x - y)) -
          (∫ y : Pos, ρ2 y • rieszKernel α (x - y))
        = ∫ y : Pos, (ρ1 y • rieszKernel α (x - y) -
            ρ2 y • rieszKernel α (x - y)) := hsub.symm
      _ = ∫ y : Pos, (ρ1 y - ρ2 y) • rieszKernel α (x - y) := by
          congr 1
          funext y
          rw [sub_smul]
  have hA : ∀ y : Pos, ‖ρ1 y - ρ2 y‖ ≤
      spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s)) *
        Real.exp (-spExpDiffA * ‖y‖) := by
    intro y
    simpa only [← neg_mul] using hρdiff y
  have hcoef0 : 0 ≤ spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s)) := by
    have hDs : 0 ≤ D * s := mul_nonneg hD0 hs0
    exact mul_nonneg spExpDensDiffC_nonneg (mul_nonneg (Real.exp_pos _).le hDs)
  have hpt : ∀ y : Pos, ‖(ρ1 y - ρ2 y) • rieszKernel α (x - y)‖ ≤
      (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
        (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by
    intro y
    rw [norm_smul]
    calc ‖ρ1 y - ρ2 y‖ * ‖rieszKernel α (x - y)‖
        ≤ (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s)) *
            Real.exp (-spExpDiffA * ‖y‖)) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right (hA y) (norm_nonneg _)
      _ = (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
            (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by ring
  have hmajor : Integrable (fun y : Pos =>
      (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
        (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))) volume :=
    (hKint x).const_mul _
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      (ρ1 y - ρ2 y) • rieszKernel α (x - y)) volume := by
    have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
      (RieszChaos.ProofsB.measurable_rieszKernel α).comp
        (measurable_const.sub measurable_id)
    exact ((hρcont1.measurable.sub hρcont2.measurable).smul hKmeas).aestronglyMeasurable
  have hint : Integrable (fun y : Pos => (ρ1 y - ρ2 y) • rieszKernel α (x - y)) volume :=
    hmajor.mono' hmeas (Filter.Eventually.of_forall fun y => hpt y)
  have hnorm_le : ‖spExpFieldMap α τ E1 t x - spExpFieldMap α τ E2 t x‖ ≤
      ∫ y : Pos, ‖(ρ1 y - ρ2 y) • rieszKernel α (x - y)‖ := by
    rw [hfun]
    exact norm_integral_le_integral_norm _
  have hmono : (∫ y : Pos, ‖(ρ1 y - ρ2 y) • rieszKernel α (x - y)‖) ≤
      ∫ y : Pos, (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
        (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by
    exact integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun y => hpt y)
  have hint_eq : (∫ y : Pos,
      (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
        (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))) =
      (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
        (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) :=
    integral_const_mul _ _
  calc ‖spExpFieldMap α τ E1 t x - spExpFieldMap α τ E2 t x‖
      ≤ ∫ y : Pos, ‖(ρ1 y - ρ2 y) • rieszKernel α (x - y)‖ := hnorm_le
    _ ≤ ∫ y : Pos, (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
          (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := hmono
    _ = (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
          (∫ y : Pos, ‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := hint_eq
    _ ≤ (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s))) *
          spExpKernelC α hα hα2 := mul_le_mul_of_nonneg_left (hKbd x) hcoef0
    _ ≤ (spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * τ))) * spExpKernelC α hα hα2 := by
        have hexp0 : 0 ≤ Real.exp ((max 1 L) * τ) := (Real.exp_pos _).le
        have hsD : D * s ≤ D * τ := mul_le_mul_of_nonneg_left hsτ hD0
        have h1 : spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * s)) ≤
            spExpDensDiffC * (Real.exp ((max 1 L) * τ) * (D * τ)) := by
          apply mul_le_mul_of_nonneg_left _ spExpDensDiffC_nonneg
          exact mul_le_mul_of_nonneg_left hsD hexp0
        exact mul_le_mul_of_nonneg_right h1 hCk0
    _ = (spExpQ α hα hα2 * Real.exp ((max 1 L) * τ) * τ) * D := by
        simp only [spExpQ]; ring

/-! ## Continuity of the field map -/

lemma spExp_density_continuous_t {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32) (y : Pos) :
    ContinuousOn (fun s : ℝ => spatialDensity (spExpTransDens E) s y) (Set.Icc 0 τ) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  have hjoint_flow : Continuous (fun p : (ℝ × ℝ) × Phase => spFlow E p.1.1 p.1.2 p.2) := by
    have h := hφ.continuous_joint hF_lip
    exact h.comp (by fun_prop : Continuous fun p : (ℝ × ℝ) × Phase =>
      (p.1.1, (p.1.2, p.2)))
  have htrans_joint : Continuous (fun p : ℝ × Phase => spExpTransDens E p.1 p.2) := by
    have h1 : Continuous (fun p : ℝ × Phase => spFlow E 0 p.1 p.2) := by
      have hpath : Continuous (fun p : ℝ × Phase => (((0 : ℝ), p.1), p.2)) := by fun_prop
      exact hjoint_flow.comp hpath
    exact spExpDatum_contDiff.continuous.comp h1
  let F : ℝ → Pos → ℝ := fun s v => spExpTransDens E s (y, v)
  let bound : Pos → ℝ := fun v =>
    (∫ w : Phase, spExpRaw w)⁻¹ * Real.exp (-(1 / 3 : ℝ) * ‖v‖)
  have hbound_int : Integrable bound volume := by
    have h := (spExp_integrable_exp_neg_norm (a := 1 / 3) (by norm_num)).const_mul
      (∫ w : Phase, spExpRaw w)⁻¹
    simpa [bound] using h
  have hcont := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := ℝ) (α := Pos) (G := ℝ) (s := Set.Icc 0 τ)
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · simpa [F, spatialDensity] using hcont
  · intro s hs
    have hvc : Continuous (fun v : Pos => F s v) := by
      have hmap : Continuous (fun v : Pos => ((s, (y, v)) : ℝ × Phase)) :=
        continuous_const.prodMk (continuous_const.prodMk continuous_id)
      have := htrans_joint.comp hmap
      simpa [F, Function.comp_def] using this
    exact hvc.aestronglyMeasurable
  · intro s hs
    refine Filter.Eventually.of_forall fun v => ?_
    have h := spExp_transDens_point_bound (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ hs.1 hs.2 (y, v)
    have hnn : 0 ≤ spExpTransDens E s (y, v) := by
      unfold spExpTransDens spExpDatum
      exact mul_nonneg (inv_pos.mpr spExpRaw_integral_pos).le (spExpRaw_pos _).le
    change ‖spExpTransDens E s (y, v)‖ ≤ bound v
    rw [Real.norm_of_nonneg hnn]
    refine h.trans ?_
    apply mul_le_mul_of_nonneg_left _ (inv_pos.mpr spExpRaw_integral_pos).le
    apply Real.exp_le_exp.mpr
    have hjbs : ‖v‖ ≤ japaneseBracket (y, v) := le_japaneseBracket_snd (y, v)
    nlinarith
  · apply Filter.Eventually.of_forall
    intro v
    have hmap : Continuous (fun s : ℝ => ((s, (y, v)) : ℝ × Phase)) :=
      continuous_id.prodMk continuous_const
    exact (htrans_joint.comp hmap).continuousOn

lemma spExp_fieldMap_continuous_t {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) (x : Pos) :
    Continuous (fun t : ℝ => spExpFieldMap α τ E t x) := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spExpKernelC_spec α hα hα2
  let bound : Pos → ℝ := fun y =>
    spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖))
  have hbound_int : Integrable bound volume := (hKint x).const_mul spExpDensC
  let F : ℝ → Pos → Pos := fun s y =>
    spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)
  have hcontOn : ContinuousOn (fun s : ℝ => ∫ y : Pos, F s y) (Set.Icc 0 τ) := by
    refine continuousOn_of_dominated (μ := (volume : Measure Pos))
      (X := ℝ) (α := Pos) (G := Pos) (s := Set.Icc 0 τ)
      (F := F) (bound := bound) ?_ ?_ hbound_int ?_
    · intro s hs
      have hρcont := spExp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ hs.1 hs.2
      have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
        (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
      exact (hρcont.measurable.smul hKmeas).aestronglyMeasurable
    · intro s hs
      refine Filter.Eventually.of_forall fun y => ?_
      have hρ := spExp_density_boundC (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ s hs y
      change ‖spatialDensity (spExpTransDens E) s y • rieszKernel α (x - y)‖ ≤ bound y
      rw [norm_smul]
      have hexp : Real.exp (-(spExpDensA * ‖y‖)) ≤ Real.exp (-spExpDiffA * ‖y‖) := by
        apply Real.exp_le_exp.mpr
        have hle := spExpDiffA_le_densA
        have h0 : 0 ≤ ‖y‖ := norm_nonneg y
        nlinarith
      have hdens0 : 0 ≤ spExpDensC := spExpDensC_nonneg
      simp only [bound]
      calc ‖spatialDensity (spExpTransDens E) s y‖ * ‖rieszKernel α (x - y)‖
          ≤ (spExpDensC * Real.exp (-(spExpDensA * ‖y‖))) * ‖rieszKernel α (x - y)‖ :=
            mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
        _ ≤ (spExpDensC * Real.exp (-spExpDiffA * ‖y‖)) * ‖rieszKernel α (x - y)‖ := by gcongr
        _ = spExpDensC * (‖rieszKernel α (x - y)‖ * Real.exp (-spExpDiffA * ‖y‖)) := by ring
    · apply Filter.Eventually.of_forall
      intro y
      have hρt := spExp_density_continuous_t (E := E) (M := M) (L := L) (τ := τ)
        hL0 hEc hLip hM hτ1 hMτ y
      have hKcont : ContinuousOn (fun s : ℝ => rieszKernel α (x - y)) (Set.Icc 0 τ) :=
        continuousOn_const
      exact hρt.smul hKcont
  have hriesz : (fun s : ℝ => ∫ y : Pos, F s y) =
      (fun s : ℝ => rieszField α (spExpTransDens E) s x) := by
    funext s
    rfl
  rw [hriesz] at hcontOn
  have hclamp : Continuous (fun t : ℝ =>
      rieszField α (spExpTransDens E) (spClamp τ t) x) :=
    hcontOn.comp_continuous (continuous_spClamp τ) (fun t => spClamp_mem hτ0 t)
  simpa [spExpFieldMap] using hclamp

lemma spExp_fieldMap_continuous {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    Continuous (fun p : ℝ × Pos => spExpFieldMap α τ E p.1 p.2) := by
  let L' : ℝ := spExpDensC * spExpKernelLipC α hα hα2
  have hL'0 : 0 ≤ L' := mul_nonneg spExpDensC_nonneg (spExpKernelLipC_spec α hα hα2).1
  have hlip : ∀ (t : ℝ) (x x' : Pos),
      ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x'‖ ≤ L' * ‖x - x'‖ :=
    spExp_fieldMap_lipschitz (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM
  rw [continuous_iff_continuousAt]
  intro p0
  obtain ⟨t0, x0⟩ := p0
  rw [Metric.continuousAt_iff]
  intro ε hε
  have hct : ContinuousAt (fun t : ℝ => spExpFieldMap α τ E t x0) t0 :=
    (spExp_fieldMap_continuous_t (E := E) (τ := τ) (M := M) (L := L)
      hα hα2 hτ0 hτ1 hMτ hL0 hEc hLip hM x0).continuousAt
  obtain ⟨δt, hδt, hδ⟩ := Metric.continuousAt_iff.mp hct (ε / 2) (by positivity)
  let δx : ℝ := ε / (2 * (L' + 1))
  have hδx : 0 < δx := by positivity
  refine ⟨min δt δx, lt_min hδt hδx, fun p hp => ?_⟩
  obtain ⟨t, x⟩ := p
  have hp' : max (dist t t0) (dist x x0) < min δt δx := by
    simpa [Prod.dist_eq] using hp
  have htdist : dist t t0 < δt :=
    (le_max_left (dist t t0) (dist x x0)).trans_lt (hp'.trans_le (min_le_left _ _))
  have hxdist : dist x x0 < δx :=
    (le_max_right (dist t t0) (dist x x0)).trans_lt (hp'.trans_le (min_le_right _ _))
  have h1 : ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x0‖ ≤
      L' * ‖x - x0‖ := by
    simpa [dist_eq_norm] using hlip t x x0
  have h2 : ‖spExpFieldMap α τ E t x0 - spExpFieldMap α τ E t0 x0‖ < ε / 2 := by
    have := hδ htdist
    simpa [dist_eq_norm] using this
  have hxnorm : ‖x - x0‖ < δx := by simpa [dist_eq_norm] using hxdist
  have h3 : L' * ‖x - x0‖ < ε / 2 := by
    have hL'le : L' ≤ L' + 1 := by linarith
    calc L' * ‖x - x0‖ ≤ (L' + 1) * ‖x - x0‖ := by gcongr
      _ < (L' + 1) * δx := by gcongr
      _ = ε / 2 := by
          simp only [δx]
          have hpos : 0 < L' + 1 := by linarith
          field_simp
  have htri : ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t0 x0‖ ≤
      ‖spExpFieldMap α τ E t x - spExpFieldMap α τ E t x0‖ +
        ‖spExpFieldMap α τ E t x0 - spExpFieldMap α τ E t0 x0‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  rw [dist_eq_norm]
  linarith
