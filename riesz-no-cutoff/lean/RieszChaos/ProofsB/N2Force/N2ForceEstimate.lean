module

public import RieszChaos.ProofsB.N2Force.N2ForceVisit
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# N2: force-weighted shell estimates and time integration

This file turns the force-weighted two-time visit bound into weighted shell
bounds for `rawKernel`, its centring and the velocity-derivative majorant,
and integrates the resulting bounds in time to obtain the fixed-scale
force-weighted estimates for `A`, `LU` and `∂_v A` in both directions.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- The force-weighted two-time visit bound in the form used below. -/
def WeightedVisitBound (α T d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (h₁ Cv : ℝ) : Prop :=
  ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ u ∈ Set.Icc (0 : ℝ) h₁,
    ∀ a : ℝ, 0 < a → a ≤ h₁ → ∀ p : Phase,
      Integrable (fun x : Phase => forceWeight α p x *
          Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
            (fun _ => (1 : ℝ)) x) (vlasovMeasure f s) ∧
        (∫ x : Phase, forceWeight α p x *
            Set.indicator {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ a}
              (fun _ => (1 : ℝ)) x ∂(vlasovMeasure f s)) ≤
          Cv * a ^ 3 * (a + u) ^ (-2 + d)

/-- Existence of a force-weighted visit constant. -/
lemma weighted_visit_exists {α T d : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hd : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ) :
    ∃ h₁ Cv : ℝ, 0 < h₁ ∧ 0 ≤ Cv ∧ WeightedVisitBound α T d f Φ h₁ Cv := by
  obtain ⟨h₁, h1pos, Cv, hCv0, h⟩ :=
    weighted_visit_le hα1 hα2 hd0 hdα hd hbase hframe
  exact ⟨h₁, Cv, h1pos, hCv0, h⟩

/-- Pointwise `2 c^{-α}` bound for the centred annular kernel. -/
lemma norm_centredKernel_le_two_cpow {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hα : 0 < α) (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    {r s : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (z w : Phase) :
    ‖centredKernel α f χ B c nu Φ r s z w‖ ≤ 2 * c ^ (-α) := by
  have hraw := norm_rawKernel_le_cpow hα hχ hB hc hnu hcB Φ r s z w
  have hcen := norm_centring_le_cpow hα hbase hframe hχ hB hc hnu hcB hr hs z
  calc ‖centredKernel α f χ B c nu Φ r s z w‖
      ≤ ‖rawKernel α χ B c nu Φ r s z w‖ +
          ‖centring α f χ B c nu Φ r s z‖ := by
        unfold centredKernel
        exact norm_sub_le _ _
    _ ≤ c ^ (-α) + c ^ (-α) := add_le_add hraw hcen
    _ = 2 * c ^ (-α) := by ring

/-- Integrate a shell majorant against a nonnegative weight with prescribed
weighted shell bounds. -/
lemma weighted_finset_shell_le {μ : Measure Phase} [IsProbabilityMeasure μ]
    {W : Phase → ℝ} (hW0 : ∀ x, 0 ≤ W x)
    {f : Phase → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hfi : Integrable (fun x => W x * f x) μ)
    {ι : Type*} (s : Finset ι) (coeff : ι → ℝ) (E : ι → Set Phase) (bound : ι → ℝ)
    (hcoeff0 : ∀ j ∈ s, 0 ≤ coeff j)
    (hWj_int : ∀ j ∈ s, Integrable (fun x => W x * (E j).indicator (fun _ => (1 : ℝ)) x) μ)
    (hWj : ∀ j ∈ s, (∫ x : Phase, W x * (E j).indicator (fun _ => (1 : ℝ)) x ∂μ) ≤ bound j)
    (hpoint : ∀ x : Phase, W x * f x ≤
      ∑ j ∈ s, coeff j * (W x * (E j).indicator (fun _ => (1 : ℝ)) x)) :
    (∫ x : Phase, W x * f x ∂μ) ≤ ∑ j ∈ s, coeff j * bound j := by
  have hsum_int : Integrable (fun x : Phase =>
      ∑ j ∈ s, coeff j * (W x * (E j).indicator (fun _ => (1 : ℝ)) x)) μ := by
    refine MeasureTheory.integrable_finsetSum _ fun j hj => ?_
    exact (hWj_int j hj).const_mul (coeff j)
  have hmono := integral_mono hfi hsum_int hpoint
  refine hmono.trans ?_
  rw [MeasureTheory.integral_finsetSum _ (fun j hj => (hWj_int j hj).const_mul (coeff j))]
  refine Finset.sum_le_sum fun j hj => ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hWj j hj) (hcoeff0 j hj)

/-- Weighted `L¹` bound for the raw annular kernel in the second variable. -/
lemma weighted_rawKernel_integral_le_row
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα0 : 0 < α) (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu L h₁ Cv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s)) :
    (∫ x : Phase, forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ∂(vlasovMeasure f s)) ≤
      Cv * ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) := by
  let μ := vlasovMeasure f s
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsI
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
    linarith [hs.2, hu.2, hL1]
  let E : ℕ → Set Phase := fun j => {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ shellA B j}
  have ha_le : ∀ j, shellA B j ≤ h₁ := fun j =>
    (shellA_le_twoB hB j).trans (h2BL.trans hLh)
  have hWj_int : ∀ j ∈ Finset.range (shellJ B c),
      Integrable (fun x : Phase => forceWeight α p x *
        (E j).indicator (fun _ => (1 : ℝ)) x) μ := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).1
  have hWj : ∀ j ∈ Finset.range (shellJ B c),
      (∫ x : Phase, forceWeight α p x *
        (E j).indicator (fun _ => (1 : ℝ)) x ∂μ) ≤
      Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).2
  have hraw_meas : AEStronglyMeasurable
      (fun x : Phase => forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s p x‖) μ :=
    hWint.aestronglyMeasurable.mul
      (aeStronglyMeasurable_rawKernel_row hframe hrI hsI hχ hB hc hnu p).norm
  have hraw_int : Integrable (fun x : Phase => forceWeight α p x *
      ‖rawKernel α χ B c nu Φ (s + u) s p x‖) μ := by
    refine Integrable.mono' (hWint.const_mul (c ^ (-α))) hraw_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_rawKernel_le_cpow hα0 hχ hB hc hnu hcB Φ (s + u) s p x
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hpoint : ∀ x : Phase, forceWeight α p x *
      ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ≤
      ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (forceWeight α p x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    have hα_le : α ≤ 2 - d := by linarith
    have h := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hα_le hα0 h2B
      Φ (s + u) s p x
    calc forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s p x‖
        ≤ forceWeight α p x * (∑ j ∈ Finset.range (shellJ B c),
            shellM B d j * Set.indicator
              {q : Phase × Phase | ‖relPos Φ (s + u) s q.1 q.2‖ ≤ shellA B j}
              (fun _ => (1 : ℝ)) (p, x)) :=
          mul_le_mul_of_nonneg_left h (forceWeight_nonneg α p x)
      _ = ∑ j ∈ Finset.range (shellJ B c),
            shellM B d j * (forceWeight α p x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [indicator_relPos_pair_left Φ (s + u) s p (shellA B j) x]
          ring
  have hmain := weighted_finset_shell_le (μ := μ) (W := fun x => forceWeight α p x)
    (f := fun x => ‖rawKernel α χ B c nu Φ (s + u) s p x‖)
    (forceWeight_nonneg α p) (fun x => norm_nonneg _) hraw_int
    (Finset.range (shellJ B c)) (shellM B d) E
    (fun j => Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))
    (fun j _ => shellM_nonneg hB d j) hWj_int hWj hpoint
  refine hmain.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Weighted `L¹` bound for the raw annular kernel in the first variable. -/
lemma weighted_rawKernel_integral_le_col
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα0 : 0 < α) (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu L h₁ Cv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s)) :
    (∫ x : Phase, forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂(vlasovMeasure f s)) ≤
      Cv * ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) := by
  let μ := vlasovMeasure f s
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsI
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
    linarith [hs.2, hu.2, hL1]
  let E : ℕ → Set Phase := fun j => {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ shellA B j}
  have ha_le : ∀ j, shellA B j ≤ h₁ := fun j =>
    (shellA_le_twoB hB j).trans (h2BL.trans hLh)
  have hE_col : ∀ j, {x : Phase | ‖relPos Φ (s + u) s x p‖ ≤ shellA B j} = E j := by
    intro j
    ext x
    simp only [E, Set.mem_setOf_eq]
    rw [show relPos Φ (s + u) s x p = -(relPos Φ (s + u) s p x) by
      unfold relPos; abel, norm_neg]
  have hWj_int : ∀ j ∈ Finset.range (shellJ B c),
      Integrable (fun x : Phase => forceWeight α p x *
        (E j).indicator (fun _ => (1 : ℝ)) x) μ := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).1
  have hWj : ∀ j ∈ Finset.range (shellJ B c),
      (∫ x : Phase, forceWeight α p x *
        (E j).indicator (fun _ => (1 : ℝ)) x ∂μ) ≤
      Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).2
  have hraw_meas : AEStronglyMeasurable
      (fun x : Phase => forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s x p‖) μ :=
    hWint.aestronglyMeasurable.mul
      (aeStronglyMeasurable_rawKernel_col hframe hrI hsI hχ hB hc hnu p).norm
  have hraw_int : Integrable (fun x : Phase => forceWeight α p x *
      ‖rawKernel α χ B c nu Φ (s + u) s x p‖) μ := by
    refine Integrable.mono' (hWint.const_mul (c ^ (-α))) hraw_meas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_rawKernel_le_cpow hα0 hχ hB hc hnu hcB Φ (s + u) s x p
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hpoint : ∀ x : Phase, forceWeight α p x *
      ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ≤
      ∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (forceWeight α p x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    have hα_le : α ≤ 2 - d := by linarith
    have h := norm_rawKernel_le_shellSum hχ hB hc hnu hcB hα_le hα0 h2B
      Φ (s + u) s x p
    calc forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s x p‖
        ≤ forceWeight α p x * (∑ j ∈ Finset.range (shellJ B c),
            shellM B d j * Set.indicator
              {q : Phase × Phase | ‖relPos Φ (s + u) s q.1 q.2‖ ≤ shellA B j}
              (fun _ => (1 : ℝ)) (x, p)) :=
          mul_le_mul_of_nonneg_left h (forceWeight_nonneg α p x)
      _ = ∑ j ∈ Finset.range (shellJ B c),
            shellM B d j * (forceWeight α p x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [indicator_relPos_pair_right Φ (s + u) s p (shellA B j) x, ← hE_col j]
          ring
  have hmain := weighted_finset_shell_le (μ := μ) (W := fun x => forceWeight α p x)
    (f := fun x => ‖rawKernel α χ B c nu Φ (s + u) s x p‖)
    (forceWeight_nonneg α p) (fun x => norm_nonneg _) hraw_int
    (Finset.range (shellJ B c)) (shellM B d) E
    (fun j => Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))
    (fun j _ => shellM_nonneg hB d j) hWj_int hWj hpoint
  refine hmain.trans (le_of_eq ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma measurable_shellMajorantM (B d : ℝ) (J : ℕ) :
    Measurable (shellMajorantM B d J) := by
  unfold shellMajorantM
  refine Finset.measurable_sum _ fun j _ => ?_
  exact measurable_const.mul
    (measurable_const.indicator ((continuous_norm.measurable) measurableSet_Iic))

lemma shellMajorant2V_le_shellMajorantM {B d ν : ℝ} (hB : 0 < B) (J : ℕ)
    (Y W : Pos) :
    shellMajorant2V B d ν J Y W ≤ shellMajorantM B d J Y := by
  rw [shellMajorant2V_eq]
  by_cases h : ‖W‖ ≤ 3 * ν
  · rw [if_pos h]
  · rw [if_neg h]
    exact shellMajorantM_nonneg hB J Y

/-- Weighted `L¹` bound for the centring field in both directions. -/
lemma weighted_centring_integral_le
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα0 : 0 < α) (hd0 : 0 ≤ d) (hdα : α ≤ 2 - d) (hdhalf : d < 1 / 2)
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1) {Cv Cconv : ℝ} (hCv : 0 ≤ Cv) (hCconv0 : 0 ≤ Cconv)
    {s r : ℝ} (hr : r ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T)
    (hvisit3 : ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv * a ^ 3)
    {p : Phase} (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s))
    (hWconv : (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv) :
    (∫ x : Phase, forceWeight α p x *
        ‖centring α f χ B c nu Φ r s p‖ ∂(vlasovMeasure f s)) ≤
        Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) * Cconv ∧
      (∫ x : Phase, forceWeight α p x *
        ‖centring α f χ B c nu Φ r s x‖ ∂(vlasovMeasure f s)) ≤
        Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) * Cconv := by
  let μ := vlasovMeasure f s
  have hCcent0 : 0 ≤ Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d) := by
    have hJ : 0 ≤ (shellJ B c : ℝ) := Nat.cast_nonneg _
    have hBpow : 0 ≤ B ^ (1 + d) := Real.rpow_nonneg hB.le _
    positivity
  constructor
  · have hcent := norm_centring_le hα0 hbase hframe hχ hB hc hnu hcB hdα hd0 hdhalf h2B
      hr hs hCv hvisit3 p
    have hrhs_int : Integrable
        (fun x : Phase => (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x) μ :=
      hWint.const_mul _
    have hlhs_int : Integrable
        (fun x : Phase => forceWeight α p x * ‖centring α f χ B c nu Φ r s p‖) μ := by
      refine Integrable.mono' hrhs_int (hWint.aestronglyMeasurable.mul_const _) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
      calc forceWeight α p x * ‖centring α f χ B c nu Φ r s p‖
          ≤ forceWeight α p x * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) :=
            mul_le_mul_of_nonneg_left hcent (forceWeight_nonneg α p x)
        _ = (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x := by ring
    have hle : ∀ x : Phase, forceWeight α p x * ‖centring α f χ B c nu Φ r s p‖ ≤
        (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x := by
      intro x
      calc forceWeight α p x * ‖centring α f χ B c nu Φ r s p‖
          ≤ forceWeight α p x * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) :=
            mul_le_mul_of_nonneg_left hcent (forceWeight_nonneg α p x)
        _ = (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x := by ring
    calc (∫ x : Phase, forceWeight α p x * ‖centring α f χ B c nu Φ r s p‖ ∂μ)
        ≤ ∫ x : Phase, (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) *
            forceWeight α p x ∂μ := integral_mono hlhs_int hrhs_int hle
      _ = (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) *
            (∫ x : Phase, forceWeight α p x ∂μ) := by rw [integral_const_mul]
      _ ≤ (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * Cconv :=
          mul_le_mul_of_nonneg_left hWconv hCcent0
  · have hrhs_int : Integrable
        (fun x : Phase => (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x) μ :=
      hWint.const_mul _
    have hle : ∀ x : Phase, forceWeight α p x *
        ‖centring α f χ B c nu Φ r s x‖ ≤
        (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x := by
      intro x
      have hcent := norm_centring_le hα0 hbase hframe hχ hB hc hnu hcB hdα hd0 hdhalf h2B
        hr hs hCv hvisit3 x
      calc forceWeight α p x * ‖centring α f χ B c nu Φ r s x‖
          ≤ forceWeight α p x * (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) :=
            mul_le_mul_of_nonneg_left hcent (forceWeight_nonneg α p x)
        _ = (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * forceWeight α p x := by ring
    have hlhs_int : Integrable
        (fun x : Phase => forceWeight α p x * ‖centring α f χ B c nu Φ r s x‖) μ := by
      have hcent_meas : AEStronglyMeasurable
          (fun x : Phase => ‖centring α f χ B c nu Φ r s x‖) μ :=
        (stronglyMeasurable_centring hframe hr hs hχ hB hc hnu).norm.aestronglyMeasurable
      refine Integrable.mono' hrhs_int (hWint.aestronglyMeasurable.mul hcent_meas) ?_
      filter_upwards with x
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
      exact hle x
    calc (∫ x : Phase, forceWeight α p x * ‖centring α f χ B c nu Φ r s x‖ ∂μ)
        ≤ ∫ x : Phase, (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) *
            forceWeight α p x ∂μ := integral_mono hlhs_int hrhs_int hle
      _ = (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) *
            (∫ x : Phase, forceWeight α p x ∂μ) := by rw [integral_const_mul]
      _ ≤ (Cv * 16 * (shellJ B c : ℝ) * B ^ (1 + d)) * Cconv :=
          mul_le_mul_of_nonneg_left hWconv hCcent0
