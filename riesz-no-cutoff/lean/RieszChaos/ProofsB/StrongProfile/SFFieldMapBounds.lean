module

public import RieszChaos.ProofsB.StrongProfile.SFFieldMap
public import RieszChaos.ProofsB.StrongProfile.SFKernelDiff
public import RieszChaos.ProofsB.StrongProfile.SFTransportBounds

/-!
# Boundedness and Lipschitz estimates for the Riesz field map

For a bounded Lipschitz field `E` and `1 < α < 2`, the field `T(E)` is
bounded and uniformly Lipschitz in the spatial variable, with constants
depending only on `α` and the Gaussian datum (not on `E`).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace
open Classical

namespace RieszChaos.I1

open RieszChaos

/-- Chosen uniform kernel `L¹` constant at decay rate `1/8`. -/
noncomputable def spKernelC (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  Classical.choose (spKernelIntegralBound (α := α) (c := 1 / 8) hα hα2 (by norm_num))

lemma spKernelC_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spKernelC α hα hα2 ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos, (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) ≤ spKernelC α hα hα2) :=
  Classical.choose_spec (spKernelIntegralBound (α := α) (c := 1 / 8) hα hα2 (by norm_num))

/-- Chosen uniform singular-power constant at decay rate `1/8`. -/
noncomputable def spPowC (α : ℝ) (hα : 1 < α) (hα2 : α < 2) : ℝ :=
  Classical.choose (spKernelPowerIntegralBound (α := α) (c := 1 / 8) hα hα2 (by norm_num))

lemma spPowC_spec (α : ℝ) (hα : 1 < α) (hα2 : α < 2) :
    0 ≤ spPowC α hα hα2 ∧
      (∀ x : Pos, Integrable (fun y : Pos =>
        ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume) ∧
      (∀ x : Pos, (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) ≤ spPowC α hα hα2) :=
  Classical.choose_spec (spKernelPowerIntegralBound (α := α) (c := 1 / 8) hα hα2 (by norm_num))

lemma sp_density_continuous_y {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    Continuous (fun y : Pos => spatialDensity (spTransDens E) t y) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  have hF_lip : ∀ r : ℝ, LipschitzWith (Real.toNNReal (max 1 L)) (spVF E r) :=
    fun r => spVF_lipschitzWith hL0 hLip r
  -- continuity of the flow in the initial phase point at fixed times `0, t`
  have hflow_cont : Continuous (fun z : Phase => spFlow E 0 t z) := by
    have hlip := CoulombCutoff.timedepFlow_lipschitz_in_initial hF_lip hφ 0 t
    have hc : LipschitzWith (Real.toNNReal (Real.exp ((max 1 L) * |0 - t|)))
        (spFlow E 0 t) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.coe_toNNReal _ (Real.exp_pos _).le]
      simpa [dist_eq_norm] using hlip x y
    exact hc.continuous
  let F : Pos → Pos → ℝ := fun y v => spTransDens E t (y, v)
  let bound : Pos → ℝ := fun v => spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
  have hbound_int : Integrable bound volume :=
    (spGaussIntegrable (1 / 8) (by norm_num)).const_mul spDensConst
  have hcont := continuousOn_of_dominated (μ := (volume : Measure Pos))
    (X := Pos) (α := Pos) (G := ℝ) (s := (Set.univ : Set Pos))
    (F := F) (bound := bound) ?_ ?_ hbound_int ?_
  · have hc : Continuous (fun y : Pos => spatialDensity (spTransDens E) t y) := by
      have h : Continuous (fun y : Pos => ∫ v : Pos, F y v) := by
        rw [← continuousOn_univ]
        exact hcont
      simpa [F, spTransDens, spatialDensity] using h
    exact hc
  · intro y hy
    have hvc : Continuous (fun v : Pos => F y v) := by
      have hz : Continuous (fun v : Pos => ((y, v) : Phase)) := continuous_const.prodMk continuous_id
      exact spDatum_contDiff_one.continuous.comp (hflow_cont.comp hz)
    exact hvc.aestronglyMeasurable
  · intro y hy
    refine Filter.Eventually.of_forall fun v => ?_
    change ‖spDatum (spFlow E 0 t (y, v))‖ ≤ spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)
    have hraw := sp_transport_spRaw_bound (E := E) (M := M) (L := L) (τ := τ)
      (φ := spFlow E) hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ (y, v)
    have hQ : phaseNormSq ((y, v) : Phase) = ‖y‖ ^ 2 + ‖v‖ ^ 2 := rfl
    have hC0 : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ :=
      inv_nonneg.mpr (Real.rpow_pos_of_pos Real.pi_pos 3).le
    have hsp : spDatum (spFlow E 0 t (y, v)) =
        ((Real.pi ^ (3 : ℝ))⁻¹) * spRaw (spFlow E 0 t (y, v)) := rfl
    rw [hsp, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC0 (spRaw_pos _).le)]
    have hsplit : Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((y, v) : Phase)) =
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      rw [hQ, ← Real.exp_add]; congr 1; ring
    have h1 : spRaw (spFlow E 0 t (y, v)) ≤
        Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      calc spRaw (spFlow E 0 t (y, v))
          ≤ Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * phaseNormSq ((y, v) : Phase)) := hraw
        _ = Real.exp (1 / 4) * (Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by rw [hsplit]
        _ ≤ Real.exp (1 / 4) * (1 * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) := by
            gcongr
            exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ‖y‖])
        _ = Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by ring
    have hmul : (Real.pi ^ (3 : ℝ))⁻¹ * spRaw (spFlow E 0 t (y, v)) ≤
        ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
          Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      calc (Real.pi ^ (3 : ℝ))⁻¹ * spRaw (spFlow E 0 t (y, v))
          ≤ (Real.pi ^ (3 : ℝ))⁻¹ *
              (Real.exp (1 / 4) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left h1 hC0
        _ = ((Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4)) *
              Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by ring
    have hCpos : 0 ≤ (Real.pi ^ (3 : ℝ))⁻¹ * Real.exp (1 / 4) := by
      have hpi : 0 ≤ Real.pi ^ (3 : ℝ) := (Real.rpow_pos_of_pos Real.pi_pos 3).le
      positivity
    have hK : 1 ≤ (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) := by
      have hbase : (1 : ℝ) ≤ Real.pi / (1 / 8 : ℝ) := by
        have := Real.pi_gt_three
        norm_num
        linarith
      simpa using Real.one_le_rpow hbase (by norm_num : (0 : ℝ) ≤ (3 / 2 : ℝ))
    have hexp0 : 0 ≤ Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := (Real.exp_pos _).le
    have hKstep : Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) ≤
        (Real.pi / (1 / 8 : ℝ)) ^ (3 / 2 : ℝ) * Real.exp (-(1 / 8 : ℝ) * ‖v‖ ^ 2) := by
      simpa using mul_le_mul_of_nonneg_right hK hexp0
    have hstep := mul_le_mul_of_nonneg_left hKstep hCpos
    exact hmul.trans (by simpa [spDensConst, mul_assoc] using hstep)
  · apply Filter.Eventually.of_forall
    intro v
    have hz : Continuous (fun y : Pos => ((y, v) : Phase)) := continuous_id.prodMk continuous_const
    have hy : Continuous (fun y : Pos => spFlow E 0 t (y, v)) := hflow_cont.comp hz
    exact (spDatum_contDiff_one.continuous.comp hy).continuousOn

lemma sp_density_bound_y {E : ℝ → Pos → Pos} {M L τ : ℝ}
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) (y : Pos) :
    ‖spatialDensity (spTransDens E) t y‖ ≤ spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) := by
  have hφ : CoulombCutoff.IsTimeDepFlow (spVF E) (spFlow E) :=
    spFlow_isFlow (spFlow_exists hL0 hEc hLip)
  exact sp_transport_density_bound_const (E := E) (M := M) (L := L) (τ := τ)
    (φ := spFlow E) hL0 hEc hLip hφ hM hτ1 hMτ ht0 htτ y

/-- Integrability of `ρ_t(y) • K_α(x-y)` for a Gaussian-decaying continuous
density `ρ_t`. -/
lemma sp_fieldIntegrand_integrable {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M)
    (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (x : Pos) {t : ℝ} (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    Integrable (fun y : Pos =>
      spatialDensity (spTransDens E) t y • rieszKernel α (x - y)) volume := by
  obtain ⟨Ck, hCk0, hKint, hKbd⟩ :=
    spKernelIntegralBound (α := α) (c := 1 / 8) hα hα2 (by norm_num)
  have hρcont := sp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht0 htτ
  have hKmeas : Measurable (fun y : Pos => rieszKernel α (x - y)) :=
    (RieszChaos.ProofsB.measurable_rieszKernel α).comp (measurable_const.sub measurable_id)
  have hmeas : AEStronglyMeasurable (fun y : Pos =>
      spatialDensity (spTransDens E) t y • rieszKernel α (x - y)) volume :=
    (hρcont.measurable.smul hKmeas).aestronglyMeasurable
  have hmajor : Integrable (fun y : Pos =>
      spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) volume :=
    (hKint x).const_mul spDensConst
  refine hmajor.mono' hmeas (Filter.Eventually.of_forall fun y => ?_)
  have hρ := sp_density_bound_y (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht0 htτ y
  rw [norm_smul, Real.norm_eq_abs]
  calc ‖spatialDensity (spTransDens E) t y‖ * ‖rieszKernel α (x - y)‖
      ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
        mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
    _ = spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by ring

/-- Uniform bound of `T(E)` on the clamped time interval. -/
lemma sp_fieldMap_bound {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    ∀ (t : ℝ) (x : Pos),
      ‖spFieldMap α τ E t x‖ ≤ spDensConst * spKernelC α hα hα2 := by
  obtain ⟨hCk0, hKint, hKbd⟩ := spKernelC_spec α hα hα2
  intro t x
  set t' := spClamp τ t with ht'_def
  obtain ⟨ht'0, ht'τ⟩ := spClamp_mem hτ0 t
  have hint := sp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x ht'0 ht'τ
  have hnorm_int : ‖rieszField α (spTransDens E) t' x‖ ≤
      ∫ y : Pos, ‖spatialDensity (spTransDens E) t' y • rieszKernel α (x - y)‖ :=
    norm_integral_le_integral_norm _
  have hmajor : Integrable (fun y : Pos =>
      spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) volume :=
    (hKint x).const_mul spDensConst
  have hmono : (∫ y : Pos,
        ‖spatialDensity (spTransDens E) t' y • rieszKernel α (x - y)‖) ≤
      ∫ y : Pos, spDensConst * (‖rieszKernel α (x - y)‖ *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg _)
      hmajor (Filter.Eventually.of_forall fun y => ?_)
    have hρ := sp_density_bound_y (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'0 ht'τ y
    change ‖spatialDensity (spTransDens E) t' y • rieszKernel α (x - y)‖ ≤
      spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))
    rw [norm_smul, Real.norm_eq_abs]
    calc ‖spatialDensity (spTransDens E) t' y‖ * ‖rieszKernel α (x - y)‖
        ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) * ‖rieszKernel α (x - y)‖ :=
          mul_le_mul_of_nonneg_right hρ (norm_nonneg _)
      _ = spDensConst * (‖rieszKernel α (x - y)‖ * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by ring
  have hint_form : (∫ y : Pos, spDensConst * (‖rieszKernel α (x - y)‖ *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) =
      spDensConst * (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
        Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := integral_const_mul _ _
  calc ‖spFieldMap α τ E t x‖ = ‖rieszField α (spTransDens E) t' x‖ := rfl
    _ ≤ ∫ y : Pos, ‖spatialDensity (spTransDens E) t' y • rieszKernel α (x - y)‖ := hnorm_int
    _ ≤ ∫ y : Pos, spDensConst * (‖rieszKernel α (x - y)‖ *
          Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := hmono
    _ = spDensConst * (∫ y : Pos, ‖rieszKernel α (x - y)‖ *
          Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := hint_form
    _ ≤ spDensConst * spKernelC α hα hα2 := mul_le_mul_of_nonneg_left (hKbd x) spDensConst_pos.le

/-- Uniform Lipschitz bound in `x` of `T(E)`, valid for every field in the
bounded Lipschitz class. -/
lemma sp_fieldMap_lipschitz {α τ M L : ℝ} {E : ℝ → Pos → Pos}
    (hα : 1 < α) (hα2 : α < 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1 / 4) (hMτ : M * τ ≤ 1 / 32)
    (hL0 : 0 ≤ L)
    (hEc : Continuous (fun p : ℝ × Pos => E p.1 p.2))
    (hLip : ∀ (t : ℝ) (x y : Pos), ‖E t x - E t y‖ ≤ L * ‖x - y‖)
    (hM : ∀ (t : ℝ) (x : Pos), ‖E t x‖ ≤ M) :
    ∀ (t : ℝ) (x x' : Pos),
      ‖spFieldMap α τ E t x - spFieldMap α τ E t x'‖ ≤
        spDensConst * (2 * α + 6) * (2 * spPowC α hα hα2) * ‖x - x'‖ := by
  let Cp := spPowC α hα hα2
  obtain ⟨hCp0, hPowInt, hPowBd⟩ := spPowC_spec α hα hα2
  intro t x x'
  set t' := spClamp τ t with ht'_def
  obtain ⟨ht'0, ht'τ⟩ := spClamp_mem hτ0 t
  let ρ : Pos → ℝ := spatialDensity (spTransDens E) t'
  have hρcont := sp_density_continuous_y (E := E) (M := M) (L := L) (τ := τ)
    hL0 hEc hLip hM hτ1 hMτ ht'0 ht'τ
  have hintx := sp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x ht'0 ht'τ
  have hintx' := sp_fieldIntegrand_integrable (E := E) (τ := τ) (M := M) (L := L)
    hα hα2 hL0 hEc hLip hM hτ1 hMτ x' ht'0 ht'τ
  -- Pointwise kernel difference bound.
  have hKdiff : ∀ y : Pos, ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ ≤
      (2 * α + 6) * ‖x - x'‖ *
        (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α))) := by
    intro y
    have h1 := norm_rieszKernel_sub_le (α := α) (by linarith) (x - y) (x' - y)
    have hsub : (x - y) - (x' - y) = x - x' := by abel
    rwa [hsub] at h1
  -- Majorant integrability.
  have hPowSum : Integrable (fun y : Pos =>
      ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
      ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) volume :=
    (hPowInt x).add (hPowInt x')
  let C0 : ℝ := spDensConst * (2 * α + 6) * ‖x - x'‖
  have hC0 : 0 ≤ C0 := by
    have hCα : 0 ≤ 2 * α + 6 := by linarith
    simp only [C0]
    exact mul_nonneg (mul_nonneg spDensConst_pos.le hCα) (norm_nonneg _)
  have hmajor : Integrable (fun y : Pos => C0 *
      (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
       ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) volume :=
    hPowSum.const_mul C0
  have hρmeas : Measurable ρ := hρcont.measurable
  have hKmeas : ∀ w : Pos, Measurable (fun y : Pos => rieszKernel α (w - y)) :=
    fun w => (RieszChaos.ProofsB.measurable_rieszKernel α).comp
      (measurable_const.sub measurable_id)
  have hdiff_meas : AEStronglyMeasurable (fun y : Pos =>
      ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))) volume :=
    (hρmeas.smul ((hKmeas x).sub (hKmeas x'))).aestronglyMeasurable
  have hdiff_int : Integrable (fun y : Pos =>
      ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))) volume := by
    refine hmajor.mono' hdiff_meas (Filter.Eventually.of_forall fun y => ?_)
    have hρ := sp_density_bound_y (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'0 ht'τ y
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖ρ y‖ * ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ ≤
        (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
          ((2 * α + 6) * ‖x - x'‖ *
            (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α)))) :=
      mul_le_mul hρ (hKdiff y) (norm_nonneg _)
        (mul_nonneg spDensConst_pos.le (Real.exp_pos _).le)
    calc ‖ρ y‖ * ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖
        ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
            ((2 * α + 6) * ‖x - x'‖ *
              (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α)))) := h1
      _ = C0 * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
            ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by
          simp only [C0]; ring
  -- Difference of the two integrals.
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
  have hnorm_le : ‖spFieldMap α τ E t x - spFieldMap α τ E t x'‖ ≤
      ∫ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ := by
    have hfun : spFieldMap α τ E t x - spFieldMap α τ E t x' =
        (∫ y : Pos, ρ y • rieszKernel α (x - y)) -
          (∫ y : Pos, ρ y • rieszKernel α (x' - y)) := rfl
    rw [hfun, hdifference]
    exact norm_integral_le_integral_norm _
  have hpoint : ∀ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ ≤
      C0 * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
        ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by
    intro y
    have hρ := sp_density_bound_y (E := E) (M := M) (L := L) (τ := τ)
      hL0 hEc hLip hM hτ1 hMτ ht'0 ht'τ y
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : ‖ρ y‖ * ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖ ≤
        (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
          ((2 * α + 6) * ‖x - x'‖ *
            (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α)))) :=
      mul_le_mul hρ (hKdiff y) (norm_nonneg _)
        (mul_nonneg spDensConst_pos.le (Real.exp_pos _).le)
    calc ‖ρ y‖ * ‖rieszKernel α (x - y) - rieszKernel α (x' - y)‖
        ≤ (spDensConst * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) *
            ((2 * α + 6) * ‖x - x'‖ *
              (‖x - y‖ ^ (-(1 + α)) + ‖x' - y‖ ^ (-(1 + α)))) := h1
      _ = C0 * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
            ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := by
          simp only [C0]; ring
  have hmono : (∫ y : Pos,
        ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖) ≤
      ∫ y : Pos, C0 * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
        ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) :=
    integral_mono hdiff_int.norm hmajor hpoint
  have hint_eq : (∫ y : Pos, C0 *
        (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
         ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) =
      C0 * ((∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) +
        (∫ y : Pos, ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) := by
    rw [integral_const_mul, integral_add (hPowInt x) (hPowInt x')]
  have hbd : (∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) +
        (∫ y : Pos, ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) ≤
      2 * Cp := by
    have := hPowBd x; have := hPowBd x'
    linarith
  calc ‖spFieldMap α τ E t x - spFieldMap α τ E t x'‖
      ≤ ∫ y : Pos, ‖ρ y • (rieszKernel α (x - y) - rieszKernel α (x' - y))‖ := hnorm_le
    _ ≤ ∫ y : Pos, C0 * (‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2) +
          ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) := hmono
    _ = C0 * ((∫ y : Pos, ‖x - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2)) +
          (∫ y : Pos, ‖x' - y‖ ^ (-(1 + α)) * Real.exp (-(1 / 8 : ℝ) * ‖y‖ ^ 2))) := hint_eq
    _ ≤ C0 * (2 * Cp) := mul_le_mul_of_nonneg_left hbd hC0
    _ = spDensConst * (2 * α + 6) * (2 * Cp) * ‖x - x'‖ := by simp only [C0]; ring

end RieszChaos.I1
