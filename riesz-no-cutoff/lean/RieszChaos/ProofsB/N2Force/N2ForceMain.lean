module

public import RieszChaos.ProofsB.N2Force.N2ForceTime

/-!
# N2: force-weighted estimates for `A`, `LU` and `∂_v A`
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma weighted_centredKernel_integral_le_row
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu L h₁ Cv Cv3 Cconv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu)
    (hcB : c ≤ B) (h2B : 2 * B ≤ 1) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L)
    (hCv0 : 0 ≤ Cv) (hCv30 : 0 ≤ Cv3) (hCconv0 : 0 ≤ Cconv) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv3 * a ^ 3)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s))
    (hWconv : (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv) :
    (∫ x : Phase, forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂(vlasovMeasure f s)) ≤
      Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) +
        Cv3 * 16 * (shellJ B c : ℝ) * B ^ (1 + d) * Cconv := by
  have hα0 : 0 < α := by linarith
  let μ := vlasovMeasure f s
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
    linarith [hs.2, hu.2, hL1]
  have hraw_bound := weighted_rawKernel_integral_le_row (f := f) (Φ := Φ)
    hα0 hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hB hc hnu hcB h2B hL0 hL1 h2BL hLh
    hvisit hs hu p hWint
  have hcent_bound := (weighted_centring_integral_le (f := f) (Φ := Φ)
    (Cv := Cv3) (Cconv := Cconv)
    hα0 hd0 (by linarith : α ≤ 2 - d) hdhalf hbase hframe hχ hB hc hnu hcB h2B
    (p := p) hCv30 hCconv0 hrI hsI (hvisit3 (s + u) hrI) hWint hWconv).1
  have hrawW_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s p x‖) μ := by
    have hmeas : AEStronglyMeasurable
        (fun x : Phase => forceWeight α p x *
          ‖rawKernel α χ B c nu Φ (s + u) s p x‖) μ :=
      hWint.aestronglyMeasurable.mul
        (aeStronglyMeasurable_rawKernel_row hframe hrI hsI hχ hB hc hnu p).norm
    refine Integrable.mono' (hWint.const_mul (c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_rawKernel_le_cpow hα0 hχ hB hc hnu hcB Φ (s + u) s p x
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hcentW_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖centring α f χ B c nu Φ (s + u) s p‖) μ := by
    have hconst : Integrable
        (fun x : Phase => ‖centring α f χ B c nu Φ (s + u) s p‖ * forceWeight α p x) μ :=
      hWint.const_mul _
    refine hconst.congr ?_
    filter_upwards with x
    ring
  have hlhs_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) μ := by
    have hmeas : AEStronglyMeasurable
        (fun x : Phase => forceWeight α p x *
          ‖centredKernel α f χ B c nu Φ (s + u) s p x‖) μ :=
      hWint.aestronglyMeasurable.mul
        (aeStronglyMeasurable_centredKernel_row hframe hrI hsI hχ hB hc hnu p).norm
    refine Integrable.mono' (hWint.const_mul (2 * c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_centredKernel_le_two_cpow hα0 hbase hframe hχ hB hc hnu hcB
      hrI hsI p x
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hle : ∀ x : Phase, forceWeight α p x *
      ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ≤
      forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
        forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s p‖ := by
    intro x
    have h := norm_sub_le (rawKernel α χ B c nu Φ (s + u) s p x)
      (centring α f χ B c nu Φ (s + u) s p)
    have hW := forceWeight_nonneg α p x
    calc forceWeight α p x * ‖centredKernel α f χ B c nu Φ (s + u) s p x‖
        = forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s p x -
            centring α f χ B c nu Φ (s + u) s p‖ := rfl
      _ ≤ forceWeight α p x * (‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
            ‖centring α f χ B c nu Φ (s + u) s p‖) :=
          mul_le_mul_of_nonneg_left h hW
      _ = forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
            forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s p‖ := by ring
  have hmono := integral_mono hlhs_int (hrawW_int.add hcentW_int) hle
  calc (∫ x : Phase, forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s p x‖ ∂μ)
      ≤ ∫ x : Phase, (forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s p x‖ +
          forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s p‖) ∂μ := hmono
    _ = (∫ x : Phase, forceWeight α p x *
          ‖rawKernel α χ B c nu Φ (s + u) s p x‖ ∂μ) +
        (∫ x : Phase, forceWeight α p x *
          ‖centring α f χ B c nu Φ (s + u) s p‖ ∂μ) := integral_add hrawW_int hcentW_int
    _ ≤ _ := add_le_add hraw_bound hcent_bound

lemma weighted_centredKernel_integral_le_col
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c nu L h₁ Cv Cv3 Cconv : ℝ} (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu)
    (hcB : c ≤ B) (h2B : 2 * B ≤ 1) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L)
    (hCv0 : 0 ≤ Cv) (hCv30 : 0 ≤ Cv3) (hCconv0 : 0 ≤ Cconv) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv3 * a ^ 3)
    {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s))
    (hWconv : (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv) :
    (∫ x : Phase, forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ∂(vlasovMeasure f s)) ≤
      Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) +
        Cv3 * 16 * (shellJ B c : ℝ) * B ^ (1 + d) * Cconv := by
  have hα0 : 0 < α := by linarith
  let μ := vlasovMeasure f s
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
    linarith [hs.2, hu.2, hL1]
  have hraw_bound := weighted_rawKernel_integral_le_col (f := f) (Φ := Φ)
    hα0 hα1 hα2 hd0 hdα hdhalf hbase hframe hχ hB hc hnu hcB h2B hL0 hL1 h2BL hLh
    hvisit hs hu p hWint
  have hcent_bound := (weighted_centring_integral_le (f := f) (Φ := Φ)
    (Cv := Cv3) (Cconv := Cconv)
    hα0 hd0 (by linarith : α ≤ 2 - d) hdhalf hbase hframe hχ hB hc hnu hcB h2B
    (p := p) hCv30 hCconv0 hrI hsI (hvisit3 (s + u) hrI) hWint hWconv).2
  have hcent_meas : AEStronglyMeasurable
      (fun x : Phase => ‖centring α f χ B c nu Φ (s + u) s x‖) μ :=
    (stronglyMeasurable_centring hframe hrI hsI hχ hB hc hnu).norm.aestronglyMeasurable
  have hrawW_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖rawKernel α χ B c nu Φ (s + u) s x p‖) μ := by
    have hmeas : AEStronglyMeasurable
        (fun x : Phase => forceWeight α p x *
          ‖rawKernel α χ B c nu Φ (s + u) s x p‖) μ :=
      hWint.aestronglyMeasurable.mul
        (aeStronglyMeasurable_rawKernel_col hframe hrI hsI hχ hB hc hnu p).norm
    refine Integrable.mono' (hWint.const_mul (c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_rawKernel_le_cpow hα0 hχ hB hc hnu hcB Φ (s + u) s x p
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hcentW_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖centring α f χ B c nu Φ (s + u) s x‖) μ := by
    refine Integrable.mono' (hWint.const_mul (c ^ (-α)))
      (hWint.aestronglyMeasurable.mul hcent_meas) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_centring_le_cpow hα0 hbase hframe hχ hB hc hnu hcB hrI hsI x
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hlhs_int : Integrable
      (fun x : Phase => forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s x p‖) μ := by
    have hmeas : AEStronglyMeasurable
        (fun x : Phase => forceWeight α p x *
          ‖centredKernel α f χ B c nu Φ (s + u) s x p‖) μ :=
      hWint.aestronglyMeasurable.mul
        (aeStronglyMeasurable_centredKernel_col hframe hrI hsI hχ hB hc hnu p).norm
    refine Integrable.mono' (hWint.const_mul (2 * c ^ (-α))) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    have hKle := norm_centredKernel_le_two_cpow hα0 hbase hframe hχ hB hc hnu hcB
      hrI hsI x p
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
  have hle : ∀ x : Phase, forceWeight α p x *
      ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ≤
      forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
        forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s x‖ := by
    intro x
    have h := norm_sub_le (rawKernel α χ B c nu Φ (s + u) s x p)
      (centring α f χ B c nu Φ (s + u) s x)
    have hW := forceWeight_nonneg α p x
    calc forceWeight α p x * ‖centredKernel α f χ B c nu Φ (s + u) s x p‖
        = forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s x p -
            centring α f χ B c nu Φ (s + u) s x‖ := rfl
      _ ≤ forceWeight α p x * (‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
            ‖centring α f χ B c nu Φ (s + u) s x‖) :=
          mul_le_mul_of_nonneg_left h hW
      _ = forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
            forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s x‖ := by ring
  have hmono := integral_mono hlhs_int (hrawW_int.add hcentW_int) hle
  calc (∫ x : Phase, forceWeight α p x *
        ‖centredKernel α f χ B c nu Φ (s + u) s x p‖ ∂μ)
      ≤ ∫ x : Phase, (forceWeight α p x * ‖rawKernel α χ B c nu Φ (s + u) s x p‖ +
          forceWeight α p x * ‖centring α f χ B c nu Φ (s + u) s x‖) ∂μ := hmono
    _ = (∫ x : Phase, forceWeight α p x *
          ‖rawKernel α χ B c nu Φ (s + u) s x p‖ ∂μ) +
        (∫ x : Phase, forceWeight α p x *
          ‖centring α f χ B c nu Φ (s + u) s x‖ ∂μ) := integral_add hrawW_int hcentW_int
    _ ≤ _ := add_le_add hraw_bound hcent_bound

lemma norm_n2A_le_integral_centredKernel
    {α : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {B c nu L s : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 < L) (z w : Phase) :
    ‖n2A α f χ B c nu L s Φ z w‖ ≤
      ∫ u : ℝ, (1 - u / L) * ‖centredKernel α f χ B c nu Φ (s + u) s z w‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  rw [n2A, intervalIntegral.integral_of_le hL0.le]
  calc ‖∫ u : ℝ, (1 - u / L) • centredKernel α f χ B c nu Φ (s + u) s z w
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L))‖
      ≤ ∫ u : ℝ, ‖(1 - u / L) • centredKernel α f χ B c nu Φ (s + u) s z w‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := norm_integral_le_integral_norm _
    _ = ∫ u : ℝ, (1 - u / L) * ‖centredKernel α f χ B c nu Φ (s + u) s z w‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
          with u hu
        have hnonneg : 0 ≤ 1 - u / L := by
          rw [sub_nonneg, div_le_one hL0]
          exact hu.2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnonneg]

lemma norm_n2LU_le_integral_centredKernel
    {α : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {B c nu L s : ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hL0 : 0 < L) (z w : Phase) :
    ‖n2LU α f χ B c nu L s Φ z w‖ ≤
      ∫ u : ℝ, ‖centredKernel α f χ B c nu Φ (s + u) s z w‖
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  rw [n2LU, intervalIntegral.integral_of_le hL0.le]
  exact norm_integral_le_integral_norm _

lemma integrable_shifted_rpow_Tv {a d L : ℝ} (ha : 0 < a) (hL0 : 0 < L)
    (hdnegative : -2 + d < 0) :
    Integrable (fun u : ℝ => (a + u) ^ (-2 + d))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  have hcont : ContinuousOn (fun u : ℝ => (a + u) ^ (-2 + d)) (Set.Ioc (0 : ℝ) L) := by
    intro u hu
    have hpos : 0 < a + u := by
      have : 0 < u := hu.1
      linarith
    have hlin : ContinuousAt (fun u : ℝ => a + u) u :=
      (continuous_const.add continuous_id).continuousAt
    exact (hlin.rpow_const (Or.inl hpos.ne')).continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun u : ℝ => (a + u) ^ (-2 + d))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  refine Integrable.of_bound hmeas (a ^ (-2 + d)) ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
    with u hu
  rw [Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (by linarith [hu.1]) _)]
  exact Real.rpow_le_rpow_of_nonpos ha (by linarith [hu.1]) hdnegative.le

lemma integrable_phi_shifted_rpow_Tv {a d L : ℝ} (ha : 0 < a) (hL0 : 0 < L)
    (hdnegative : -2 + d < 0) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, φ u ≤ 1) :
    Integrable (fun u : ℝ => φ u * (a + u) ^ (-2 + d))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
  have hbase := integrable_shifted_rpow_Tv (a := a) (d := d) ha hL0 hdnegative
  have hmeas : AEStronglyMeasurable (fun u : ℝ => φ u * (a + u) ^ (-2 + d))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) :=
    (hφ_cont.measurable.comp measurable_id).aestronglyMeasurable.mul
      hbase.aestronglyMeasurable
  refine Integrable.mono' hbase hmeas ?_
  filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
    with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (hφ0 u hu) (Real.rpow_nonneg (by linarith [hu.1]) _))]
  have hpow0 : 0 ≤ (a + u) ^ (-2 + d) := Real.rpow_nonneg (by linarith [hu.1]) _
  calc φ u * (a + u) ^ (-2 + d) ≤ 1 * (a + u) ^ (-2 + d) :=
        mul_le_mul_of_nonneg_right (hφ1 u hu) hpow0
    _ = (a + u) ^ (-2 + d) := one_mul _

lemma integral_phi_shifted_rpow_Tv_le {a d L : ℝ} (ha : 0 < a) (hd : d < 1)
    (hL0 : 0 < L) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, φ u ≤ 1) :
    (∫ u : ℝ, φ u * (a + u) ^ (-2 + d) ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) ≤
      a ^ (-1 + d) / (1 - d) := by
  have hdneg : -2 + d < 0 := by linarith
  have hphi_int := integrable_phi_shifted_rpow_Tv (a := a) (d := d) ha hL0 hdneg
    hφ_cont hφ0 hφ1
  have hbase_int := integrable_shifted_rpow_Tv (a := a) (d := d) ha hL0 hdneg
  have hle : ∀ᵐ u ∂(volume.restrict (Set.Ioc (0 : ℝ) L)),
      φ u * (a + u) ^ (-2 + d) ≤ (a + u) ^ (-2 + d) := by
    filter_upwards [ae_restrict_mem (measurableSet_Ioc : MeasurableSet (Set.Ioc (0 : ℝ) L))]
      with u hu
    have hpow0 : 0 ≤ (a + u) ^ (-2 + d) := Real.rpow_nonneg (by linarith [hu.1]) _
    calc φ u * (a + u) ^ (-2 + d) ≤ 1 * (a + u) ^ (-2 + d) :=
          mul_le_mul_of_nonneg_right (hφ1 u hu) hpow0
      _ = (a + u) ^ (-2 + d) := one_mul _
  have hmono := integral_mono_ae hphi_int hbase_int hle
  have hval : (∫ u : ℝ, (a + u) ^ (-2 + d) ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
      ∫ u : ℝ in (0 : ℝ)..L, (a + u) ^ (-2 + d) :=
    (intervalIntegral.integral_of_le hL0.le).symm
  rw [hval] at hmono
  exact hmono.trans (integral_shifted_rpow_le ha hd hL0)

lemma Tv_real_univ {L : ℝ} (hL0 : 0 < L) :
    (volume.restrict (Set.Ioc (0 : ℝ) L)).real Set.univ = L := by
  rw [measureReal_def, Measure.restrict_apply_univ, Real.volume_Ioc]
  simp [ENNReal.toReal_ofReal hL0.le]

lemma integral_phi_shellSum_le
    {B c d L : ℝ} (hB : 0 < B) (hc : 0 < c) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2)
    (hL0 : 0 < L) {φ : ℝ → ℝ} (hφ_cont : Continuous φ)
    (hφ0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ φ u)
    (hφ1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, φ u ≤ 1) :
    (∫ u : ℝ, φ u * (∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))
      ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) ≤
      32 * (shellJ B c : ℝ) * B ^ (2 * d) := by
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  let J := shellJ B c
  have hdneg : -2 + d < 0 := by linarith
  have hd1 : d < 1 := by linarith
  let term : ℕ → ℝ → ℝ := fun j u =>
    shellM B d j * (shellA B j) ^ 3 * (φ u * (shellA B j + u) ^ (-2 + d))
  have hterm_int : ∀ j ∈ Finset.range J, Integrable (term j) Tv := by
    intro j _
    have hbase := integrable_phi_shifted_rpow_Tv (a := shellA B j) (d := d)
      (shellA_pos hB j) hL0 hdneg hφ_cont hφ0 hφ1
    exact hbase.const_mul _
  have hsum_int : Integrable (fun u => φ u * (∑ j ∈ Finset.range J,
      shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))) Tv := by
    have hEq : (fun u => φ u * (∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))) =
        fun u => ∑ j ∈ Finset.range J, term j u := by
      funext u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      ring
    rw [hEq]
    exact MeasureTheory.integrable_finsetSum _ hterm_int
  have hEq_int : (∫ u : ℝ, φ u * (∑ j ∈ Finset.range J,
      shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) ∂Tv) =
      ∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv := by
    have hEq : (fun u => φ u * (∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))) =
        fun u => ∑ j ∈ Finset.range J, term j u := by
      funext u
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [term]
      ring
    rw [hEq]
    exact MeasureTheory.integral_finsetSum _ hterm_int
  have hterm_bound : ∀ j ∈ Finset.range J,
      (∫ u : ℝ, term j u ∂Tv) ≤
        shellM B d j * (shellA B j) ^ 3 *
          (shellA B j ^ (-1 + d) / (1 - d)) := by
    intro j _
    dsimp only [term]
    rw [integral_const_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (shellM_nonneg hB d j)
      (pow_nonneg (shellA_pos hB j).le 3))
    simpa [Tv] using integral_phi_shifted_rpow_Tv_le (a := shellA B j) (d := d)
      (shellA_pos hB j) hd1 hL0 hφ_cont hφ0 hφ1
  have hsum_bound : (∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv) ≤
      ∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ 3 *
        (shellA B j ^ (-1 + d) / (1 - d)) := Finset.sum_le_sum hterm_bound
  have hrewrite : (∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ 3 *
        (shellA B j ^ (-1 + d) / (1 - d))) =
      (1 / (1 - d)) * ∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ 3 * (shellA B j) ^ (-1 + d) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hsum := sum_shellM_cube_rpow_le (B := B) (d := d) hB hd0 hdhalf J
  have hinv : 1 / (1 - d) ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hsum0 : 0 ≤ ∑ j ∈ Finset.range J,
      shellM B d j * (shellA B j) ^ 3 * (shellA B j) ^ (-1 + d) := by
    refine Finset.sum_nonneg fun j _ => ?_
    exact mul_nonneg (mul_nonneg (shellM_nonneg hB d j)
      (pow_nonneg (shellA_pos hB j).le 3)) (Real.rpow_nonneg (shellA_pos hB j).le _)
  calc (∫ u : ℝ, φ u * (∑ j ∈ Finset.range (shellJ B c),
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) ∂Tv)
      = ∑ j ∈ Finset.range J, ∫ u : ℝ, term j u ∂Tv := hEq_int
    _ ≤ ∑ j ∈ Finset.range J, shellM B d j * (shellA B j) ^ 3 *
        (shellA B j ^ (-1 + d) / (1 - d)) := hsum_bound
    _ = (1 / (1 - d)) * ∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ 3 * (shellA B j) ^ (-1 + d) := hrewrite
    _ ≤ 2 * (16 * (J : ℝ) * B ^ (2 * d)) := by
        exact mul_le_mul hinv hsum hsum0 (by norm_num)
    _ = 32 * (J : ℝ) * B ^ (2 * d) := by ring
