module

public import RieszChaos.ProofsB.N2.N2Meas
public import RieszChaos.ProofsB.N2.N2Shell
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# N2: row `L¹` bounds for the annular time integral

This file contains the shell-integration estimate and its consequence for
the time integral of the raw annular kernel.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-! ## Integrating a dyadic shell sum -/

lemma integral_shell_sum_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {B d Cv : ℝ} {J : ℕ} {E : ℕ → Set Phase}
    (hB : 0 < B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hCv : 0 ≤ Cv)
    (hEmeas : ∀ j, MeasurableSet (E j))
    (hμE : ∀ j, μ.real (E j) ≤ Cv * (shellA B j) ^ (3 : ℕ)) :
    ∫ x : Phase, (∑ j ∈ Finset.range J,
        shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x) ∂μ
      ≤ Cv * 16 * (J : ℝ) * B ^ (1 + d) := by
  let f : ℕ → Phase → ℝ := fun j x =>
    shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x
  have hfint : ∀ j ∈ Finset.range J, Integrable (f j) μ := by
    intro j _
    have hmeasj : Measurable (f j) :=
      measurable_const.mul (measurable_const.indicator (hEmeas j))
    refine Integrable.of_bound hmeasj.aestronglyMeasurable (shellM B d j)
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs]
    dsimp only [f]
    rw [abs_mul, abs_of_nonneg (shellM_nonneg hB d j)]
    have hind : |(E j).indicator (fun _ => (1 : ℝ)) x| ≤ 1 := by
      by_cases hx : x ∈ E j
      · rw [Set.indicator_of_mem hx]; simp
      · rw [Set.indicator_of_notMem hx]; simp
    calc shellM B d j * |(E j).indicator (fun _ => (1 : ℝ)) x|
        ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
      _ = shellM B d j := mul_one _
  rw [MeasureTheory.integral_finsetSum _ hfint]
  have hterm : ∀ j ∈ Finset.range J, ∫ x, f j x ∂μ ≤
      Cv * (shellM B d j * (shellA B j) ^ (3 : ℕ)) := by
    intro j _
    have h1 : ∫ x, f j x ∂μ = shellM B d j * μ.real (E j) := by
      dsimp only [f]
      rw [integral_const_mul]
      congr 1
      have hEq : (fun x : Phase => (E j).indicator (fun _ => (1 : ℝ)) x) =
          (E j).indicator (1 : Phase → ℝ) := by
        funext x
        by_cases hx : x ∈ E j <;> simp [hx]
      rw [hEq]
      exact MeasureTheory.integral_indicator_one (hEmeas j)
    rw [h1]
    calc shellM B d j * μ.real (E j)
        ≤ shellM B d j * (Cv * (shellA B j) ^ (3 : ℕ)) :=
          mul_le_mul_of_nonneg_left (hμE j) (shellM_nonneg hB d j)
      _ = Cv * (shellM B d j * (shellA B j) ^ (3 : ℕ)) := by ring
  calc ∑ j ∈ Finset.range J, ∫ x, f j x ∂μ
      ≤ ∑ j ∈ Finset.range J, Cv * (shellM B d j * (shellA B j) ^ (3 : ℕ)) :=
        Finset.sum_le_sum hterm
    _ = Cv * ∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ (3 : ℕ) := by
        rw [Finset.mul_sum]
    _ ≤ Cv * (16 * (J : ℝ) * B ^ (1 + d)) :=
        mul_le_mul_of_nonneg_left (sum_shellM_cube_le hB hd0 hdhalf J) hCv
    _ = Cv * 16 * (J : ℝ) * B ^ (1 + d) := by ring


lemma integrable_shell_sum {μ : Measure Phase} [IsProbabilityMeasure μ]
    {B d : ℝ} {J : ℕ} {E : ℕ → Set Phase}
    (hB : 0 < B) (hEmeas : ∀ j, MeasurableSet (E j)) :
    Integrable (fun x : Phase => ∑ j ∈ Finset.range J,
      shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x) μ := by
  refine Integrable.of_bound ?_ (∑ j ∈ Finset.range J, shellM B d j) (Eventually.of_forall fun x => ?_)
  · have hmeasj : ∀ j, Measurable (fun x : Phase =>
        shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x) := fun j =>
      measurable_const.mul (measurable_const.indicator (hEmeas j))
    exact (Finset.measurable_sum _ fun j _ => hmeasj j).aestronglyMeasurable
  · rw [Real.norm_eq_abs]
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range J,
        shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x :=
      Finset.sum_nonneg fun j _ => mul_nonneg (shellM_nonneg hB d j)
        (Set.indicator_nonneg (fun _ _ => by norm_num) _)
    rw [abs_of_nonneg hnonneg]
    apply Finset.sum_le_sum
    intro j _
    have hind : (E j).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
      by_cases hx : x ∈ E j
      · simp [hx]
      · simp [hx]
    calc shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x
        ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
      _ = shellM B d j := mul_one _

lemma timeIntegral_norm_le_of_shell {μ : Measure Phase} [IsProbabilityMeasure μ]
    {g : ℝ → Phase → Pos} {φ : ℝ → ℝ} {B d L Cv Cextra : ℝ} {J : ℕ} {E : ℝ → ℕ → Set Phase}
    (hB : 0 < B) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hL : 0 < L) (hCv : 0 ≤ Cv)
    (hCextra : 0 ≤ Cextra) (hφ_cont : Continuous φ)
    (hφ0 : ∀ u ∈ Set.Ioc (0:ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0:ℝ) L, φ u ≤ 1)
    (hEmeas : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j, MeasurableSet (E u j))
    (hμE : ∀ u ∈ Set.Ioc (0:ℝ) L, ∀ j, μ.real (E u j) ≤ Cv * (shellA B j) ^ (3 : ℕ))
    (hmeas : AEStronglyMeasurable (fun q : ℝ × Phase => g q.1 q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod μ))
    (hbound : ∀ x : Phase, ∀ u ∈ Set.Ioc (0:ℝ) L,
      ‖g u x‖ ≤ Cextra + ∑ j ∈ Finset.range J,
        shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) :
    ∫ x : Phase, ‖∫ u in (0:ℝ)..L, φ u • g u x ∂volume‖ ∂μ ≤
      (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) * L := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hvol : volume (Set.Ioc (0:ℝ) L) ≠ ⊤ := by
    rw [Real.volume_Ioc]; simp
  haveI hνfin : IsFiniteMeasure ν := isFiniteMeasure_restrict.2 hvol
  let F : ℝ × Phase → ℝ := fun q => φ q.1 * ‖g q.1 q.2‖
  have hfac_cont : Continuous (fun q : ℝ × Phase => φ q.1) :=
    hφ_cont.comp continuous_fst
  have hF_ae : AEStronglyMeasurable F (ν.prod μ) := by
    exact hfac_cont.measurable.aestronglyMeasurable.mul hmeas.norm
  have hae_mem : ∀ᵐ q ∂(ν.prod μ), q.1 ∈ Set.Ioc (0:ℝ) L := by
    have hEq : ν.prod μ = (volume.prod μ).restrict (Set.Ioc 0 L ×ˢ (Set.univ : Set Phase)) := by
      dsimp only [ν]
      rw [← Measure.prod_restrict (μ := volume) (ν := μ) (s := Set.Ioc 0 L) (t := Set.univ)]
      simp
    rw [hEq]
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with q hq
    exact hq.1
  have hF_bound : ∀ᵐ q ∂(ν.prod μ),
      ‖F q‖ ≤ Cextra + ∑ j ∈ Finset.range J, shellM B d j := by
    filter_upwards [hae_mem] with q hq
    have hf0 : 0 ≤ φ q.1 := hφ0 q.1 hq
    have hf1 : φ q.1 ≤ 1 := hφ1 q.1 hq
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range J, shellM B d j :=
      Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
    have hbound' : ‖g q.1 q.2‖ ≤ Cextra + ∑ j ∈ Finset.range J, shellM B d j := by
      refine (hbound q.2 q.1 hq).trans ?_
      gcongr with j hj
      have hind : (E q.1 j).indicator (fun _ => (1 : ℝ)) q.2 ≤ 1 := by
        by_cases hx : q.2 ∈ E q.1 j
        · simp [hx]
        · simp [hx]
      calc shellM B d j * (E q.1 j).indicator (fun _ => (1 : ℝ)) q.2
          ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
        _ = shellM B d j := mul_one _
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hf0, abs_of_nonneg (norm_nonneg _)]
    calc φ q.1 * ‖g q.1 q.2‖
        ≤ 1 * (Cextra + ∑ j ∈ Finset.range J, shellM B d j) :=
          mul_le_mul hf1 hbound' (norm_nonneg _) zero_le_one
      _ = Cextra + ∑ j ∈ Finset.range J, shellM B d j := one_mul _
  have hF_int : Integrable F (ν.prod μ) :=
    Integrable.of_bound hF_ae (Cextra + ∑ j ∈ Finset.range J, shellM B d j) hF_bound
  have hvec_ae : AEStronglyMeasurable
      (fun q : ℝ × Phase => φ q.1 • g q.1 q.2) (ν.prod μ) :=
    hfac_cont.measurable.aestronglyMeasurable.smul hmeas
  have hvec_swap_ae : AEStronglyMeasurable
      (fun q : Phase × ℝ => φ q.2 • g q.2 q.1) (μ.prod ν) := by
    have h := hvec_ae.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hint_ae : AEStronglyMeasurable
      (fun x : Phase => ∫ u : ℝ, φ u • g u x ∂ν) μ :=
    hvec_swap_ae.integral_prod_right'
  have hR_int : Integrable (fun x : Phase => ∫ u : ℝ, F (u, x) ∂ν) μ := by
    have hF_swap : Integrable (fun q : Phase × ℝ => F (q.2, q.1)) (μ.prod ν) := hF_int.swap
    exact hF_swap.integral_prod_left
  have hpt : ∀ᵐ x ∂μ, ‖∫ u : ℝ, φ u • g u x ∂ν‖ ≤ ∫ u : ℝ, F (u, x) ∂ν := by
    filter_upwards [hvec_swap_ae.prodMk_left] with x hx
    have hint : Integrable (fun u : ℝ => φ u • g u x) ν := by
      refine Integrable.of_bound hx (Cextra + ∑ j ∈ Finset.range J, shellM B d j) ?_
      filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))] with u hu
      have hf0 : 0 ≤ φ u := hφ0 u hu
      have hf1 : φ u ≤ 1 := hφ1 u hu
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hf0]
      have hbound' : ‖g u x‖ ≤ Cextra + ∑ j ∈ Finset.range J, shellM B d j := by
        refine (hbound x u hu).trans ?_
        gcongr with j hj
        have hind : (E u j).indicator (fun _ => (1 : ℝ)) x ≤ 1 := by
          by_cases hx' : x ∈ E u j
          · simp [hx']
          · simp [hx']
        calc shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x
            ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
          _ = shellM B d j := mul_one _
      calc φ u * ‖g u x‖
          ≤ 1 * (Cextra + ∑ j ∈ Finset.range J, shellM B d j) :=
            mul_le_mul hf1 hbound' (norm_nonneg _) zero_le_one
        _ = Cextra + ∑ j ∈ Finset.range J, shellM B d j := one_mul _
    calc ‖∫ u : ℝ, φ u • g u x ∂ν‖
        ≤ ∫ u : ℝ, ‖φ u • g u x‖ ∂ν := norm_integral_le_integral_norm _
      _ = ∫ u : ℝ, F (u, x) ∂ν := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L))] with u hu
          dsimp only [F]
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 u hu)]
  have hpt' : ∀ᵐ x ∂μ, ‖‖∫ u : ℝ, φ u • g u x ∂ν‖‖ ≤ ∫ u : ℝ, F (u, x) ∂ν := by
    filter_upwards [hpt] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
    exact hx
  have hLHS_int : Integrable
      (fun x : Phase => ‖∫ u : ℝ, φ u • g u x ∂ν‖) μ :=
    Integrable.mono' hR_int hint_ae.norm hpt'
  have hmain : ∫ x : Phase, ‖∫ u : ℝ, φ u • g u x ∂ν‖ ∂μ ≤
      ∫ x : Phase, ∫ u : ℝ, F (u, x) ∂ν ∂μ :=
    integral_mono_ae hLHS_int hR_int hpt
  have hswap_int : ∫ x : Phase, ∫ u : ℝ, F (u, x) ∂ν ∂μ =
      ∫ u : ℝ, ∫ x : Phase, F (u, x) ∂μ ∂ν := by
    have h1 := MeasureTheory.integral_prod_symm F hF_int
    have h2 := MeasureTheory.integral_prod F hF_int
    exact h1.symm.trans h2
  have hswap_g : AEStronglyMeasurable (fun q : Phase × ℝ => g q.2 q.1) (μ.prod ν) := by
    have h := hmeas.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def] using h
  have hsec_x : ∀ᵐ u ∂ν, AEStronglyMeasurable (fun x : Phase => g u x) μ :=
    hswap_g.prodMk_right
  have hμ_univ : μ.real Set.univ = 1 := by
    rw [measureReal_def]
    simp
  have hinner_ae : ∀ᵐ u ∂ν,
      ∫ x : Phase, F (u, x) ∂μ ≤ Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0:ℝ) L)), hsec_x]
      with u hu hux
    have hf0 : 0 ≤ φ u := hφ0 u hu
    have hf1 : φ u ≤ 1 := hφ1 u hu
    have hsum_int := integrable_shell_sum (μ := μ) (B := B) (d := d) (J := J)
      (E := E u) hB (hEmeas u hu)
    have hb_le : ∀ x : Phase, ‖g u x‖ ≤
        Cextra + ∑ j ∈ Finset.range J,
          shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x :=
      fun x => hbound x u hu
    have hg_int : Integrable (fun x : Phase => ‖g u x‖) μ := by
      refine Integrable.mono' ((integrable_const Cextra).add hsum_int) ?_ ?_
      · exact hux.norm
      · filter_upwards with x
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hb_le x
    have hF_eq : ∫ x : Phase, F (u, x) ∂μ = φ u * ∫ x : Phase, ‖g u x‖ ∂μ := by
      dsimp only [F]
      rw [integral_const_mul]
    have hle_shell : ∫ x : Phase, ‖g u x‖ ∂μ ≤
        ∫ x : Phase, (Cextra + ∑ j ∈ Finset.range J,
          shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
      exact integral_mono hg_int ((integrable_const Cextra).add hsum_int) hb_le
    have hsum_integral : ∫ x : Phase, (Cextra + ∑ j ∈ Finset.range J,
          shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) ∂μ =
        Cextra + ∫ x : Phase, (∑ j ∈ Finset.range J,
          shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
      rw [integral_add (integrable_const Cextra) hsum_int, integral_const]
      simp [hμ_univ]
    have hshell_le := integral_shell_sum_le (μ := μ) (B := B) (d := d) (Cv := Cv) (J := J)
      (E := E u) hB hd0 hdhalf hCv (hEmeas u hu) (hμE u hu)
    have hg_nonneg : 0 ≤ ∫ x : Phase, ‖g u x‖ ∂μ :=
      integral_nonneg fun x => norm_nonneg _
    calc ∫ x : Phase, F (u, x) ∂μ
        = φ u * ∫ x : Phase, ‖g u x‖ ∂μ := hF_eq
      _ ≤ 1 * ∫ x : Phase, ‖g u x‖ ∂μ :=
          mul_le_mul_of_nonneg_right hf1 hg_nonneg
      _ ≤ ∫ x : Phase, (Cextra + ∑ j ∈ Finset.range J,
            shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) ∂μ := by
          simpa using hle_shell
      _ = Cextra + ∫ x : Phase, (∑ j ∈ Finset.range J,
            shellM B d j * (E u j).indicator (fun _ => (1 : ℝ)) x) ∂μ := hsum_integral
      _ ≤ Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d) := by
          linarith
  have hR_time_int : Integrable (fun u : ℝ => ∫ x : Phase, F (u, x) ∂μ) ν :=
    hF_int.integral_prod_left
  have hlast : ∫ u : ℝ, ∫ x : Phase, F (u, x) ∂μ ∂ν ≤
      ∫ u : ℝ, (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) ∂ν :=
    integral_mono_ae hR_time_int (integrable_const _) hinner_ae
  have hconstint : ∫ u : ℝ, (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) ∂ν =
      (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) * L := by
    rw [integral_const]
    have hνreal : ν.real Set.univ = L := by
      rw [measureReal_def]
      dsimp only [ν]
      rw [Measure.restrict_apply_univ, Real.volume_Ioc]
      simp [ENNReal.toReal_ofReal hL.le]
    rw [hνreal, smul_eq_mul, mul_comm]
  have hstep : ∫ x : Phase, ‖∫ u : ℝ, φ u • g u x ∂ν‖ ∂μ ≤
      (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) * L :=
    hmain.trans (hswap_int.le.trans (hlast.trans_eq hconstint))
  have hconv : ∀ x : Phase, ∫ u in (0:ℝ)..L, φ u • g u x ∂volume =
      ∫ u : ℝ, φ u • g u x ∂ν := by
    intro x
    rw [intervalIntegral.integral_of_le hL.le]
  calc ∫ x : Phase, ‖∫ u in (0:ℝ)..L, φ u • g u x ∂volume‖ ∂μ
      = ∫ x : Phase, ‖∫ u : ℝ, φ u • g u x ∂ν‖ ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [hconv x]
    _ ≤ (Cextra + Cv * 16 * (J : ℝ) * B ^ (1 + d)) * L := hstep


/-- Measurability of a Bochner integral over `(0,L)` in a phase variable. -/
lemma aeStronglyMeasurable_intervalIntegral {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {μ : Measure Phase} [SFinite μ] {f : ℝ → Phase → E} {L : ℝ} (hL : 0 ≤ L)
    (h : AEStronglyMeasurable (fun q : ℝ × Phase => f q.1 q.2)
      ((volume.restrict (Set.Ioc 0 L)).prod μ)) :
    AEStronglyMeasurable (fun x : Phase => ∫ u in (0:ℝ)..L, f u x ∂volume) μ := by
  let ν : Measure ℝ := volume.restrict (Set.Ioc 0 L)
  have hswap : AEStronglyMeasurable (fun q : Phase × ℝ => f q.2 q.1) (μ.prod ν) := by
    have h' := h.comp_quasiMeasurePreserving
      (Measure.measurePreserving_swap (μ := μ) (ν := ν)).quasiMeasurePreserving
    simpa [Function.comp_def, ν] using h'
  have hint : AEStronglyMeasurable (fun x : Phase => ∫ u : ℝ, f u x ∂ν) μ :=
    hswap.integral_prod_right'
  have hconv : (fun x : Phase => ∫ u in (0:ℝ)..L, f u x ∂volume) =
      fun x => ∫ u : ℝ, f u x ∂ν := by
    funext x
    rw [intervalIntegral.integral_of_le hL]
  rw [hconv]
  exact hint

end RieszChaos.N2
