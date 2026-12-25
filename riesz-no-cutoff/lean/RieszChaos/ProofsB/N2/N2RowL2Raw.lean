module

public import RieszChaos.ProofsB.N2.N2TimePair

/-!
# N2: the raw `L²` time-integral bound

Given the double-time visit bound `∫∫ μ(E_u ∩ E_{u'}) ≤ 3 C_d L a^4`, the
square of the time integral of the raw annular kernel has `L²(μ_s)` norm at
most `C N^η √L B^d` up to constants and the shell count.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma norm_rawKernel_swap (α : ℝ) (χ : ℝ → ℝ) (B c nu : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r s : ℝ) (p x : Phase) :
    ‖rawKernel α χ B c nu Φ r s p x‖ = ‖rawKernel α χ B c nu Φ r s x p‖ := by
  unfold rawKernel cutFactor relPos relVel
  rw [show position (Φ r s p) - position (Φ r s x) =
      -(position (Φ r s x) - position (Φ r s p)) by abel,
    show velocity (Φ r s p) - velocity (Φ r s x) =
      -(velocity (Φ r s x) - velocity (Φ r s p)) by abel]
  simp only [norm_neg, rieszKernel_neg, smul_neg, norm_neg]

/-- Measurability of the restricted integral of a jointly measurable family. -/
lemma aeStronglyMeasurable_restrictIntegral {μ : Measure Phase} [SFinite μ]
    {f : ℝ → Phase → ℝ} {L : ℝ}
    (h : AEStronglyMeasurable (fun q : ℝ × Phase => f q.1 q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod μ)) :
    AEStronglyMeasurable (fun x : Phase =>
      ∫ u : ℝ, f u x ∂(volume.restrict (Set.Ioc 0 L))) μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hswap : AEStronglyMeasurable (fun q : Phase × ℝ => f q.2 q.1) (μ.prod ν) := by
    have h' := h.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def, ν] using h'
  exact hswap.integral_prod_right'

/-- Core `L²` estimate for the raw annular time integral, in the orientation
with the second variable fixed at `p`. -/
lemma raw_timeIntegral_sq_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα : 0 < α) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {B c nu d L : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B) (h2B : 2 * B ≤ 1)
    (hdα : α ≤ 2 - d) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hLpos : 0 < L) (hL1 : L ≤ 1)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (p : Phase)
    {Cd : ℝ} (hCd : 0 ≤ Cd)
    (hdbl : ∀ j : ℕ, 0 < shellA B j → shellA B j ≤ 1 →
      ∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ (s + u) s x p‖ ≤ shellA B j ∧
          ‖relPos Φ (s + u') s x p‖ ≤ shellA B j} ∂volume ∂volume
        ≤ 3 * Cd * L * (shellA B j) ^ 4)
    (φ : ℝ → ℝ) (hφ_cont : Continuous φ)
    (hφ0 : ∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1) :
    ∫ x : Phase, (∫ u in (0:ℝ)..L,
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂volume) ^ 2
          ∂(vlasovMeasure f s)
      ≤ 3 * Cd * L * 32 * (shellJ B c : ℝ) ^ 2 * B ^ (2 * d) := by
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f s) :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  let μ := vlasovMeasure f s
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hvol : volume (Set.Ioc (0:ℝ) L) ≠ ⊤ := by rw [Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  have hνreal : ν.real Set.univ = L := by
    rw [measureReal_def]
    dsimp only [ν]
    rw [Measure.restrict_apply_univ, Real.volume_Ioc]
    simp [ENNReal.toReal_ofReal hLpos.le]
  let J : ℕ := shellJ B c
  let E : ℕ → ℝ → Set Phase := fun j u =>
    {x : Phase | ‖relPos Φ (s + clamp01 L u) s x p‖ ≤ shellA B j}
  let Eact : ℕ → ℝ → Set Phase := fun j u =>
    {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j}
  have hEjoint : ∀ j : ℕ, MeasurableSet {q : ℝ × Phase | q.2 ∈ E j q.1} := by
    intro j
    exact measurableSet_visit_clamped_joint (f := f) hframe hs hLpos.le hL1 p (shellA B j)
  let rawN : ℝ → Phase → ℝ := fun u x =>
    ‖rawKernel α χ B c nu Φ (s + u) s x p‖
  have hraw_meas : AEStronglyMeasurable (fun q : ℝ × Phase => rawN q.1 q.2) (ν.prod μ) :=
    (aeStronglyMeasurable_raw_time_col (f := f) hframe hs hLpos.le hL1 hχ hB hc hnu p).norm
  let shellFun : ℝ → Phase → ℝ := fun u x =>
    ∑ j ∈ Finset.range J, shellM B d j * (E j u).indicator (fun _ => (1:ℝ)) x
  have hshell_meas : AEStronglyMeasurable (fun q : ℝ × Phase => shellFun q.1 q.2)
      (ν.prod μ) := by
    have hmeas_j : ∀ j, Measurable (fun q : ℝ × Phase =>
        shellM B d j * (E j q.1).indicator (fun _ => (1:ℝ)) q.2) := by
      intro j
      have hind : Measurable (fun q : ℝ × Phase =>
          (E j q.1).indicator (fun _ => (1:ℝ)) q.2) :=
        measurable_const.indicator (hEjoint j)
      exact measurable_const.mul hind
    exact (Finset.measurable_sum _ (fun j _ => hmeas_j j)).aestronglyMeasurable
  have hprof : ∀ u ∈ Set.Ioc (0:ℝ) L, s + u ∈ profileTimeInterval T := by
    intro u hu
    exact ⟨by linarith [hs.1, hu.1.le], by linarith [hs.2, hu.2, hL1]⟩
  have hE_ae : ∀ j : ℕ, ∀ᵐ u ∂ν, E j u = Eact j u := by
    intro j
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
      with u hu
    ext x
    simp [E, Eact, clamp01_eq_of_mem_Ioc hu]
  have hraw_le_shell : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ x : Phase,
      rawN u x ≤ shellFun u x := by
    intro u hu x
    have hc_eq := clamp01_eq_of_mem_Ioc hu
    have hraw := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hdα hα h2B
      Φ (s + u) s x p
    refine hraw.trans_eq ?_
    apply Finset.sum_congr rfl
    intro j _
    have hind_eq : Set.indicator {q : Phase × Phase | ‖relPos Φ (s + u) s q.1 q.2‖ ≤ shellA B j}
        (fun _ => (1:ℝ)) (x, p) =
        Set.indicator (E j u) (fun _ => (1:ℝ)) x := by
      rw [indicator_relPos_pair_right Φ (s + u) s p (shellA B j) x]
      simp [E, hc_eq]
    rw [hind_eq]
  -- the time-integral function and comparison with the indicator integrals
  let F : Phase → ℝ := fun x => ∫ u : ℝ, φ u * rawN u x ∂ν
  let v : ℕ → Phase → ℝ := fun j x => ∫ u : ℝ, (E j u).indicator (fun _ => (1:ℝ)) x ∂ν
  have hF_le : ∀ᵐ x ∂μ, F x ≤ ∑ j ∈ Finset.range J, shellM B d j * v j x := by
    have hsec_raw : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ => rawN u x) ν :=
      hraw_meas.prodMk_right
    have hsec_shell : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ => shellFun u x) ν :=
      hshell_meas.prodMk_right
    filter_upwards [hsec_raw, hsec_shell] with x hrx hsx
    have hint_raw : Integrable (fun u : ℝ => φ u * rawN u x) ν := by
      refine Integrable.of_bound ?_ (c ^ (-α)) ?_
      · exact ((hφ_cont.measurable.comp measurable_id).aestronglyMeasurable (μ := ν)).mul hrx
      · filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
          with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
          abs_of_nonneg (norm_nonneg _)]
        have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
        calc φ u * rawN u x ≤ 1 * c ^ (-α) :=
              mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
          _ = c ^ (-α) := one_mul _
    have hint_shell : Integrable (fun u : ℝ => shellFun u x) ν := by
      refine Integrable.of_bound hsx (∑ j ∈ Finset.range J, shellM B d j) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs]
      have hnonneg : 0 ≤ shellFun u x :=
        Finset.sum_nonneg fun j _ => mul_nonneg (shellM_nonneg hB d j)
          (Set.indicator_nonneg (fun _ _ => by norm_num) _)
      rw [abs_of_nonneg hnonneg]
      dsimp only [shellFun]
      exact Finset.sum_le_sum fun j _ => by
        have hind : (E j u).indicator (fun _ => (1:ℝ)) x ≤ 1 := by
          by_cases hx : x ∈ E j u <;> simp [hx]
        calc shellM B d j * (E j u).indicator (fun _ => (1:ℝ)) x
            ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
          _ = shellM B d j := mul_one _
    have hle_u : ∀ᵐ u ∂ν, φ u * rawN u x ≤ shellFun u x := by
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      calc φ u * rawN u x ≤ 1 * rawN u x :=
            mul_le_mul_of_nonneg_right (hφ1 u hu) (norm_nonneg _)
        _ = rawN u x := one_mul _
        _ ≤ shellFun u x := hraw_le_shell u hu x
    have hmono := integral_mono_ae hint_raw hint_shell hle_u
    have hsum_int : ∫ u : ℝ, shellFun u x ∂ν =
        ∑ j ∈ Finset.range J, shellM B d j * v j x := by
      have hint_j : ∀ j ∈ Finset.range J, Integrable (fun u : ℝ =>
          shellM B d j * (E j u).indicator (fun _ => (1:ℝ)) x) ν := by
        intro j _
        have hmeas_u : AEStronglyMeasurable (fun u : ℝ =>
            (E j u).indicator (fun _ => (1:ℝ)) x) ν := by
          have hpred : Measurable (fun u : ℝ => (u, x)) :=
            measurable_id.prodMk measurable_const
          exact ((measurable_const.indicator (hEjoint j)).comp hpred).aestronglyMeasurable
        refine Integrable.of_bound (measurable_const.aestronglyMeasurable.mul hmeas_u)
          (shellM B d j) ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
          with u hu
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (shellM_nonneg hB d j)]
        have hind : |(E j u).indicator (fun _ => (1:ℝ)) x| ≤ 1 := by
          by_cases hx : x ∈ E j u <;> simp [hx]
        calc shellM B d j * |(E j u).indicator (fun _ => (1:ℝ)) x|
            ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
          _ = shellM B d j := mul_one _
      dsimp only [shellFun]
      rw [MeasureTheory.integral_finsetSum _ hint_j]
      apply Finset.sum_congr rfl
      intro j _
      rw [integral_const_mul]
    dsimp only [F]
    calc ∫ u : ℝ, φ u * rawN u x ∂ν
        ≤ ∫ u : ℝ, shellFun u x ∂ν := hmono
      _ = ∑ j ∈ Finset.range J, shellM B d j * v j x := hsum_int
  -- measurability and bounds for `F` and `v_j`
  have hF_meas : AEStronglyMeasurable F μ := by
    have hprod : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.1 * rawN q.1 q.2)
        (ν.prod μ) :=
      ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).mul hraw_meas
    exact aeStronglyMeasurable_restrictIntegral (μ := μ) (L := L) hprod
  have hv_meas : ∀ j : ℕ, AEStronglyMeasurable (v j) μ := by
    intro j
    have hprod : AEStronglyMeasurable (fun q : ℝ × Phase =>
        (E j q.1).indicator (fun _ => (1:ℝ)) q.2) (ν.prod μ) :=
      (measurable_const.indicator (hEjoint j)).aestronglyMeasurable
    exact aeStronglyMeasurable_restrictIntegral (μ := μ) (L := L) hprod
  have hF_nonneg : ∀ᵐ x ∂μ, 0 ≤ F x := by
    have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ => φ u * rawN u x) ν := by
      have hprod : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.1 * rawN q.1 q.2)
          (ν.prod μ) :=
        ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).mul hraw_meas
      exact hprod.prodMk_right
    filter_upwards [hsec] with x hx
    have hint : Integrable (fun u : ℝ => φ u * rawN u x) ν := by
      refine Integrable.of_bound hx (c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg (norm_nonneg _)]
      have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
      calc φ u * rawN u x ≤ 1 * c ^ (-α) :=
            mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
        _ = c ^ (-α) := one_mul _
    calc (0 : ℝ) = ∫ _u : ℝ, (0 : ℝ) ∂ν := by simp
      _ ≤ ∫ u : ℝ, φ u * rawN u x ∂ν := by
          refine integral_mono_ae (integrable_const 0) hint ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
            with u hu
          exact mul_nonneg (hφ0 u hu) (norm_nonneg _)
  have hv_nonneg : ∀ j : ℕ, ∀ᵐ x ∂μ, 0 ≤ v j x := by
    intro j
    have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ =>
        (E j u).indicator (fun _ => (1:ℝ)) x) ν := by
      have hprod : AEStronglyMeasurable (fun q : ℝ × Phase =>
          (E j q.1).indicator (fun _ => (1:ℝ)) q.2) (ν.prod μ) :=
        (measurable_const.indicator (hEjoint j)).aestronglyMeasurable
      exact hprod.prodMk_right
    filter_upwards [hsec] with x hx
    dsimp only [v]
    exact integral_nonneg fun u => by
      by_cases hx' : x ∈ E j u <;> simp [hx']
  have hv_bound : ∀ j : ℕ, ∀ᵐ x ∂μ, |v j x| ≤ L := by
    intro j
    have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ =>
        (E j u).indicator (fun _ => (1:ℝ)) x) ν := by
      have hprod : AEStronglyMeasurable (fun q : ℝ × Phase =>
          (E j q.1).indicator (fun _ => (1:ℝ)) q.2) (ν.prod μ) :=
        (measurable_const.indicator (hEjoint j)).aestronglyMeasurable
      exact hprod.prodMk_right
    filter_upwards [hsec] with x hx
    have hint : Integrable (fun u : ℝ =>
        (E j u).indicator (fun _ => (1:ℝ)) x) ν := by
      refine Integrable.of_bound hx 1 ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs]
      by_cases hx' : x ∈ E j u <;> simp [hx']
    dsimp only [v]
    calc |∫ u : ℝ, (E j u).indicator (fun _ => (1:ℝ)) x ∂ν|
        = ‖∫ u : ℝ, (E j u).indicator (fun _ => (1:ℝ)) x ∂ν‖ := by
            rw [Real.norm_eq_abs]
      _ ≤ ∫ u : ℝ, ‖(E j u).indicator (fun _ => (1:ℝ)) x‖ ∂ν :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _u : ℝ, (1 : ℝ) ∂ν := by
          refine integral_mono_ae hint.norm (integrable_const 1) ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
            with u hu
          rw [Real.norm_eq_abs]
          by_cases hx' : x ∈ E j u <;> simp [hx']
      _ = L := by rw [integral_const, hνreal, smul_eq_mul, mul_one]
  have hv_sq_int : ∀ j : ℕ, Integrable (fun x : Phase => (v j x) ^ 2) μ := by
    intro j
    have hae : AEStronglyMeasurable (fun x : Phase => (v j x) ^ 2) μ := by
      have h := (hv_meas j).mul (hv_meas j)
      convert h using 1
      funext x
      simp [Pi.mul_apply, sq]
    refine Integrable.of_bound hae (L ^ 2) ?_
    filter_upwards [hv_bound j] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hx' : |v j x| ≤ L := hx
    calc (v j x) ^ 2 = |v j x| ^ 2 := (sq_abs _).symm
      _ ≤ L ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hx' 2
  have hF_sq_int : Integrable (fun x : Phase => (F x) ^ 2) μ := by
    have hae : AEStronglyMeasurable (fun x : Phase => (F x) ^ 2) μ := by
      have h := hF_meas.mul hF_meas
      convert h using 1
      funext x
      simp [Pi.mul_apply, sq]
    -- uniform bound `|F x| ≤ L * c^{-α}`
    have hLc : 0 ≤ L * c ^ (-α) := mul_nonneg hLpos.le (Real.rpow_nonneg hc.le _)
    refine Integrable.of_bound hae ((L * c ^ (-α)) ^ 2) ?_
    have hsec : ∀ᵐ x ∂μ, AEStronglyMeasurable (fun u : ℝ => φ u * rawN u x) ν := by
      have hprod : AEStronglyMeasurable (fun q : ℝ × Phase => φ q.1 * rawN q.1 q.2)
          (ν.prod μ) :=
        ((hφ_cont.comp continuous_fst).measurable.aestronglyMeasurable).mul hraw_meas
      exact hprod.prodMk_right
    filter_upwards [hsec] with x hx
    have hint : Integrable (fun u : ℝ => φ u * rawN u x) ν := by
      refine Integrable.of_bound hx (c ^ (-α)) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
        with u hu
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
        abs_of_nonneg (norm_nonneg _)]
      have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
      calc φ u * rawN u x ≤ 1 * c ^ (-α) :=
            mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
        _ = c ^ (-α) := one_mul _
    have hFbound : |F x| ≤ L * c ^ (-α) := by
      dsimp only [F]
      calc |∫ u : ℝ, φ u * rawN u x ∂ν|
          = ‖∫ u : ℝ, φ u * rawN u x ∂ν‖ := by rw [Real.norm_eq_abs]
        _ ≤ ∫ u : ℝ, ‖φ u * rawN u x‖ ∂ν := norm_integral_le_integral_norm _
        _ ≤ ∫ _u : ℝ, c ^ (-α) ∂ν := by
            refine integral_mono_ae hint.norm (integrable_const _) ?_
            filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))]
              with u hu
            rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφ0 u hu),
              abs_of_nonneg (norm_nonneg _)]
            have hrawb := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ (s + u) s x p
            calc φ u * rawN u x ≤ 1 * c ^ (-α) :=
                  mul_le_mul (hφ1 u hu) hrawb (norm_nonneg _) zero_le_one
              _ = c ^ (-α) := one_mul _
        _ = L * c ^ (-α) := by
            rw [integral_const, hνreal, smul_eq_mul]
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    calc (F x) ^ 2 = |F x| ^ 2 := (sq_abs _).symm
      _ ≤ (L * c ^ (-α)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hFbound 2
  -- pointwise nonnegativity and square comparison
  have hv_nonneg_all : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range J, 0 ≤ v j x := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact hv_nonneg j
  have hv_bound_all : ∀ᵐ x ∂μ, ∀ j ∈ Finset.range J, |v j x| ≤ L := by
    rw [Filter.eventually_all_finset]
    intro j _
    exact hv_bound j
  have hF_sq_le : ∀ᵐ x ∂μ, (F x) ^ 2 ≤
      (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2 := by
    filter_upwards [hF_le, hF_nonneg, hv_nonneg_all] with x hle hF0 hv0
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, shellM B d j * v j x :=
      Finset.sum_nonneg fun j hj => mul_nonneg (shellM_nonneg hB d j) (hv0 j hj)
    exact pow_le_pow_left₀ hF0 hle 2
  have hsum_meas : AEStronglyMeasurable
      (fun x : Phase => ∑ j ∈ Finset.range J, shellM B d j * v j x) μ := by
    classical
    induction (Finset.range J) using Finset.induction_on with
    | empty =>
        simpa using (MeasureTheory.aestronglyMeasurable_const (μ := μ) (b := (0 : ℝ)))
    | insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact ((hv_meas a).const_mul _).add ih
  have hsum_sq_int : Integrable
      (fun x : Phase => (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2) μ := by
    have hae : AEStronglyMeasurable
        (fun x : Phase => (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2) μ := by
      have h := hsum_meas.mul hsum_meas
      convert h using 1
      funext x
      simp [Pi.mul_apply, sq]
    let SL : ℝ := ∑ j ∈ Finset.range J, shellM B d j * L
    refine Integrable.of_bound hae (SL ^ 2) ?_
    filter_upwards [hv_bound_all] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hsum_le : |∑ j ∈ Finset.range J, shellM B d j * v j x| ≤ SL := by
      calc |∑ j ∈ Finset.range J, shellM B d j * v j x|
          ≤ ∑ j ∈ Finset.range J, |shellM B d j * v j x| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range J, shellM B d j * |v j x| := by
            apply Finset.sum_congr rfl
            intro j _
            rw [abs_mul, abs_of_nonneg (shellM_nonneg hB d j)]
        _ ≤ ∑ j ∈ Finset.range J, shellM B d j * L := by
            apply Finset.sum_le_sum
            intro j hj
            exact mul_le_mul_of_nonneg_left (hx j hj) (shellM_nonneg hB d j)
    calc (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2
        = |∑ j ∈ Finset.range J, shellM B d j * v j x| ^ 2 := (sq_abs _).symm
      _ ≤ SL ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hsum_le 2
  -- Chebyshev's inequality over the shell index
  have hcheb_point : ∀ x : Phase,
      (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2 ≤
        (J : ℝ) * ∑ j ∈ Finset.range J, (shellM B d j * v j x) ^ 2 := by
    intro x
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.range J)
      (f := fun j => shellM B d j * v j x)
    simpa [Finset.card_range] using h
  have hterm_int : ∀ j : ℕ, Integrable (fun x : Phase =>
      (shellM B d j * v j x) ^ 2) μ := by
    intro j
    have h := (hv_sq_int j).const_mul ((shellM B d j) ^ 2)
    refine h.congr ?_
    filter_upwards with x
    ring
  have hcheb_int : ∫ x : Phase,
        (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2 ∂μ ≤
      (J : ℝ) * ∑ j ∈ Finset.range J,
        (shellM B d j) ^ 2 * ∫ x : Phase, (v j x) ^ 2 ∂μ := by
    have hRHS_int : Integrable (fun x : Phase =>
        (J : ℝ) * ∑ j ∈ Finset.range J, (shellM B d j * v j x) ^ 2) μ :=
      (MeasureTheory.integrable_finsetSum _ (fun j _ => hterm_int j)).const_mul _
    have hmono : ∫ x : Phase,
          (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2 ∂μ ≤
        ∫ x : Phase, ((J : ℝ) * ∑ j ∈ Finset.range J,
          (shellM B d j * v j x) ^ 2) ∂μ :=
      integral_mono_ae hsum_sq_int hRHS_int (Eventually.of_forall hcheb_point)
    have hRHS : ∫ x : Phase, ((J : ℝ) * ∑ j ∈ Finset.range J,
          (shellM B d j * v j x) ^ 2) ∂μ =
        (J : ℝ) * ∑ j ∈ Finset.range J,
          (shellM B d j) ^ 2 * ∫ x : Phase, (v j x) ^ 2 ∂μ := by
      rw [MeasureTheory.integral_const_mul]
      congr 1
      rw [MeasureTheory.integral_finsetSum _ (fun j _ => hterm_int j)]
      apply Finset.sum_congr rfl
      intro j _
      have hcongr : (fun x : Phase => (shellM B d j * v j x) ^ 2) =
          fun x => (shellM B d j) ^ 2 * (v j x) ^ 2 := by
        funext x; ring
      rw [hcongr, MeasureTheory.integral_const_mul]
    rwa [hRHS] at hmono
  -- bound each shell by the two-visit double integral
  have hv_sq_le : ∀ j : ℕ, ∫ x : Phase, (v j x) ^ 2 ∂μ ≤
      3 * Cd * L * (shellA B j) ^ 4 := by
    intro j
    have ha_pos : 0 < shellA B j := shellA_pos hB j
    have ha1 : shellA B j ≤ 1 := by
      calc shellA B j ≤ 2 * B := shellA_le_twoB hB j
        _ ≤ 1 := h2B
    have hv_sq_int_j : ∫ x : Phase, (v j x) ^ 2 ∂μ =
        ∫ u : ℝ, ∫ u' : ℝ, μ.real (E j u ∩ E j u') ∂ν ∂ν := by
      have hEq := integral_sq_timeIndicator_eq (μ := μ) (E := E j) hLpos.le (hEjoint j)
      have hleft : ∫ x : Phase,
          (∫ u in (0:ℝ)..L, (E j u).indicator (fun _ => (1:ℝ)) x ∂volume) ^ 2 ∂μ =
          ∫ x : Phase, (v j x) ^ 2 ∂μ := by
        congr 1
        funext x
        congr 1
        rw [intervalIntegral.integral_of_le hLpos.le]
      have hright : (∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
            μ.real (E j u ∩ E j u') ∂volume ∂volume) =
          ∫ u : ℝ, ∫ u' : ℝ, μ.real (E j u ∩ E j u') ∂ν ∂ν := by
        rw [intervalIntegral.integral_of_le hLpos.le]
        congr 1
        funext u
        rw [intervalIntegral.integral_of_le hLpos.le]
      rw [← hleft, hEq, hright]
    rw [hv_sq_int_j]
    -- replace `E` by `Eact` on `Ioc`, and compare with the interval double integral
    have hcongr : ∫ u : ℝ, ∫ u' : ℝ, μ.real (E j u ∩ E j u') ∂ν ∂ν =
        ∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
          μ.real (Eact j u ∩ Eact j u') ∂volume ∂volume := by
      have hRν : (∫ u in (0:ℝ)..L, ∫ u' in (0:ℝ)..L,
            μ.real (Eact j u ∩ Eact j u') ∂volume ∂volume) =
          ∫ u : ℝ, ∫ u' : ℝ, μ.real (Eact j u ∩ Eact j u') ∂ν ∂ν := by
        rw [intervalIntegral.integral_of_le hLpos.le]
        congr 1
        funext u
        rw [intervalIntegral.integral_of_le hLpos.le]
      rw [hRν]
      refine integral_congr_ae ?_
      filter_upwards [hE_ae j] with u hu
      refine integral_congr_ae ?_
      filter_upwards [hE_ae j] with u' hu'
      rw [hu, hu']
    rw [hcongr]
    apply hdbl j ha_pos ha1
  -- final assembly
  have hsum_v_sq : ∑ j ∈ Finset.range J,
        (shellM B d j) ^ 2 * ∫ x : Phase, (v j x) ^ 2 ∂μ ≤
      ∑ j ∈ Finset.range J, (shellM B d j) ^ 2 * (3 * Cd * L * (shellA B j) ^ 4) := by
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (hv_sq_le j) (sq_nonneg _)
  have hsum_le2 : ∑ j ∈ Finset.range J,
        (shellM B d j) ^ 2 * (3 * Cd * L * (shellA B j) ^ 4) ≤
      3 * Cd * L * (32 * (J : ℝ) * B ^ (2 * d)) := by
    calc ∑ j ∈ Finset.range J, (shellM B d j) ^ 2 * (3 * Cd * L * (shellA B j) ^ 4)
        = 3 * Cd * L * ∑ j ∈ Finset.range J,
            (shellM B d j) ^ 2 * (shellA B j) ^ (4 : ℕ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
      _ ≤ 3 * Cd * L * (32 * (J : ℝ) * B ^ (2 * d)) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_shellM_sq_four_le hB hd0 hdhalf J
  have hF_interval : ∫ x : Phase, (∫ u in (0:ℝ)..L,
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂volume) ^ 2 ∂μ =
      ∫ x : Phase, (F x) ^ 2 ∂μ := by
    congr 1
    funext x
    congr 1
    dsimp only [F, rawN]
    rw [intervalIntegral.integral_of_le hLpos.le]
  calc ∫ x : Phase, (∫ u in (0:ℝ)..L,
        φ u * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂volume) ^ 2 ∂μ
      = ∫ x : Phase, (F x) ^ 2 ∂μ := hF_interval
    _ ≤ ∫ x : Phase, (∑ j ∈ Finset.range J, shellM B d j * v j x) ^ 2 ∂μ :=
        integral_mono_ae hF_sq_int hsum_sq_int hF_sq_le
    _ ≤ (J : ℝ) * ∑ j ∈ Finset.range J,
          (shellM B d j) ^ 2 * ∫ x : Phase, (v j x) ^ 2 ∂μ := hcheb_int
    _ ≤ (J : ℝ) * (3 * Cd * L * (32 * (J : ℝ) * B ^ (2 * d))) := by
        refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg J)
        exact hsum_v_sq.trans hsum_le2
    _ = 3 * Cd * L * 32 * (shellJ B c : ℝ) ^ 2 * B ^ (2 * d) := by
        dsimp only [J]
        ring

end RieszChaos.N2
