module

public import RieszChaos.ProofsB.N2Force.N2ForceEstimate
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# N2: force-weighted bounds for the velocity-derivative majorant
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma shellMajorant3_le_sum {B d : ℝ} (hB : 0 < B) (J : ℕ) (Y : Pos) :
    shellMajorant3 B d J Y ≤ ∑ j ∈ Finset.range J, shellM3 B d j := by
  unfold shellMajorant3
  refine Finset.sum_le_sum fun j _ => ?_
  have hind : Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y ≤ 1 := by
    by_cases hx : Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} <;> simp [hx]
  calc shellM3 B d j * Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y
      ≤ shellM3 B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM3_nonneg hB d j)
    _ = shellM3 B d j := mul_one _

lemma shellMajorantM_le_sum {B d : ℝ} (hB : 0 < B) (J : ℕ) (Y : Pos) :
    shellMajorantM B d J Y ≤ ∑ j ∈ Finset.range J, shellM B d j := by
  unfold shellMajorantM
  refine Finset.sum_le_sum fun j _ => ?_
  have hind : Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y ≤ 1 := by
    by_cases hx : Y ∈ {x : Pos | ‖x‖ ≤ shellA B j} <;> simp [hx]
  calc shellM B d j * Set.indicator {x : Pos | ‖x‖ ≤ shellA B j} (fun _ => (1 : ℝ)) Y
      ≤ shellM B d j * 1 := mul_le_mul_of_nonneg_left hind (shellM_nonneg hB d j)
    _ = shellM B d j := mul_one _

/-- Weighted `L¹` bound for the velocity-derivative majorant in the second
variable. -/
lemma weighted_rawMajorant_integral_le
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {B c nu L h₁ Cv P Q Bv : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu)
    (hBv0 : 0 ≤ Bv) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s)) :
    (∫ x : Phase, forceWeight α p x *
        rawMajorant P Q B c d nu Bv s Φ u p x ∂(vlasovMeasure f s)) ≤
      P * (2 * u) * (Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) +
      Q * Bv * nu⁻¹ * (Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) := by
  let μ := vlasovMeasure f s
  let W : Phase → ℝ := fun x => forceWeight α p x
  have hW0 : ∀ x : Phase, 0 ≤ W x := forceWeight_nonneg α p
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsI
  have hrI : s + u ∈ profileTimeInterval T := by
    refine ⟨by linarith [hs.1, hu.1.le], ?_⟩
    linarith [hs.2, hu.2, hL1]
  let J : ℕ := shellJ B c
  let E : ℕ → Set Phase := fun j => {x : Phase | ‖relPos Φ (s + u) s p x‖ ≤ shellA B j}
  have hEmeas : ∀ j, MeasurableSet (E j) := fun j =>
    measurableSet_relPos_row hframe hrI hsI p (shellA B j)
  have ha_le : ∀ j, shellA B j ≤ h₁ := fun j =>
    (shellA_le_twoB hB j).trans (h2BL.trans hLh)
  have hWj_int : ∀ j ∈ Finset.range J,
      Integrable (fun x : Phase => W x * (E j).indicator (fun _ => (1 : ℝ)) x) μ := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).1
  have hWj : ∀ j ∈ Finset.range J,
      (∫ x : Phase, W x * (E j).indicator (fun _ => (1 : ℝ)) x ∂μ) ≤
        Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d) := by
    intro j _
    exact (hvisit s hs u ⟨hu.1.le, by linarith [hu.2, hLh]⟩ (shellA B j)
      (shellA_pos hB j) (ha_le j) p).2
  have hrel_meas : Measurable (fun x : Phase => relPos Φ (s + u) s p x) := by
    have hflow := continuous_flow_shifted hframe hrI hsI
    have hpos : Continuous (fun x : Phase => position (Φ (s + u) s x)) :=
      continuous_fst.comp hflow
    have hcont : Continuous (fun x : Phase =>
        position (Φ (s + u) s p) - position (Φ (s + u) s x)) :=
      continuous_const.sub hpos
    exact hcont.measurable
  have hM3_meas : Measurable
      (fun x : Phase => shellMajorant3 B d J (relPos Φ (s + u) s p x)) :=
    (measurable_shellMajorant3 B d J).comp hrel_meas
  have hM_meas : Measurable
      (fun x : Phase => shellMajorantM B d J (relPos Φ (s + u) s p x)) :=
    (measurable_shellMajorantM B d J).comp hrel_meas
  let raw3 : Phase → ℝ := fun x =>
    P * (2 * u) * shellMajorant3 B d J (relPos Φ (s + u) s p x)
  let raw2 : Phase → ℝ := fun x =>
    Q * Bv * nu⁻¹ * shellMajorantM B d J (relPos Φ (s + u) s p x)
  have h2u0 : 0 ≤ 2 * u := by linarith [hu.1]
  have hQv0 : 0 ≤ Q * Bv * nu⁻¹ :=
    mul_nonneg (mul_nonneg hQ hBv0) (inv_nonneg.mpr hnu.le)
  have hraw3_nonneg : ∀ x : Phase, 0 ≤ raw3 x := by
    intro x
    exact mul_nonneg (mul_nonneg hP h2u0)
      (shellMajorant3_nonneg hB J (relPos Φ (s + u) s p x))
  have hraw2_nonneg : ∀ x : Phase, 0 ≤ raw2 x := by
    intro x
    exact mul_nonneg hQv0 (shellMajorantM_nonneg hB J (relPos Φ (s + u) s p x))
  have hWraw3_int : Integrable (fun x : Phase => W x * raw3 x) μ := by
    have hmeas : AEStronglyMeasurable (fun x : Phase => W x * raw3 x) μ :=
      hWint.aestronglyMeasurable.mul
        ((measurable_const.mul hM3_meas).aestronglyMeasurable)
    have hK0 : 0 ≤ P * (2 * u) * ∑ j ∈ Finset.range J, shellM3 B d j := by
      have hS : 0 ≤ ∑ j ∈ Finset.range J, shellM3 B d j :=
        Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
      positivity
    refine Integrable.mono' (hWint.const_mul (P * (2 * u) * ∑ j ∈ Finset.range J, shellM3 B d j))
      hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 x) (hraw3_nonneg x))]
    have hle : raw3 x ≤ P * (2 * u) * ∑ j ∈ Finset.range J, shellM3 B d j := by
      dsimp only [raw3]
      exact mul_le_mul_of_nonneg_left (shellMajorant3_le_sum hB J _) (mul_nonneg hP h2u0)
    calc W x * raw3 x ≤ W x * (P * (2 * u) * ∑ j ∈ Finset.range J, shellM3 B d j) :=
          mul_le_mul_of_nonneg_left hle (hW0 x)
      _ = (P * (2 * u) * ∑ j ∈ Finset.range J, shellM3 B d j) * W x := by ring
  have hWraw2_int : Integrable (fun x : Phase => W x * raw2 x) μ := by
    have hmeas : AEStronglyMeasurable (fun x : Phase => W x * raw2 x) μ :=
      hWint.aestronglyMeasurable.mul
        ((measurable_const.mul hM_meas).aestronglyMeasurable)
    have hK0 : 0 ≤ Q * Bv * nu⁻¹ * ∑ j ∈ Finset.range J, shellM B d j := by
      have hS : 0 ≤ ∑ j ∈ Finset.range J, shellM B d j :=
        Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
      positivity
    refine Integrable.mono' (hWint.const_mul
      (Q * Bv * nu⁻¹ * ∑ j ∈ Finset.range J, shellM B d j)) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hW0 x) (hraw2_nonneg x))]
    have hle : raw2 x ≤ Q * Bv * nu⁻¹ * ∑ j ∈ Finset.range J, shellM B d j := by
      dsimp only [raw2]
      exact mul_le_mul_of_nonneg_left (shellMajorantM_le_sum hB J _) hQv0
    calc W x * raw2 x ≤ W x * (Q * Bv * nu⁻¹ * ∑ j ∈ Finset.range J, shellM B d j) :=
          mul_le_mul_of_nonneg_left hle (hW0 x)
      _ = (Q * Bv * nu⁻¹ * ∑ j ∈ Finset.range J, shellM B d j) * W x := by ring
  have hraw3_le : ∀ x : Phase, W x * raw3 x ≤
      ∑ j ∈ Finset.range J,
        (P * (2 * u) * shellM3 B d j) * (W x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    have hcollapse : raw3 x = ∑ j ∈ Finset.range J,
        (P * (2 * u)) * (shellM3 B d j * (E j).indicator (fun _ => (1 : ℝ)) x) := by
      dsimp only [raw3]
      unfold shellMajorant3
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hind : Set.indicator {y : Pos | ‖y‖ ≤ shellA B j} (fun _ => (1 : ℝ))
          (relPos Φ (s + u) s p x) = (E j).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : ‖relPos Φ (s + u) s p x‖ ≤ shellA B j <;> simp [E, hx]
      rw [hind]
    rw [hcollapse, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact le_of_eq (by ring)
  have hW3 := weighted_finset_shell_le (μ := μ) (W := W)
    (f := raw3) hW0 hraw3_nonneg hWraw3_int
    (Finset.range J) (fun j => P * (2 * u) * shellM3 B d j) E
    (fun j => Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))
    (fun j _ => mul_nonneg (mul_nonneg hP h2u0) (shellM3_nonneg hB d j))
    hWj_int hWj hraw3_le
  have hW3' : (∫ x : Phase, W x * raw3 x ∂μ) ≤
      P * (2 * u) * (Cv * ∑ j ∈ Finset.range J,
        shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) := by
    refine hW3.trans (le_of_eq ?_)
    rw [Finset.mul_sum (s := Finset.range J) (a := Cv)]
    rw [Finset.mul_sum (s := Finset.range J) (a := P * (2 * u))]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hraw2_le : ∀ x : Phase, W x * raw2 x ≤
      ∑ j ∈ Finset.range J,
        (Q * Bv * nu⁻¹ * shellM B d j) * (W x * (E j).indicator (fun _ => (1 : ℝ)) x) := by
    intro x
    have hcollapse : raw2 x = ∑ j ∈ Finset.range J,
        (Q * Bv * nu⁻¹) * (shellM B d j * (E j).indicator (fun _ => (1 : ℝ)) x) := by
      dsimp only [raw2]
      unfold shellMajorantM
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hind : Set.indicator {y : Pos | ‖y‖ ≤ shellA B j} (fun _ => (1 : ℝ))
          (relPos Φ (s + u) s p x) = (E j).indicator (fun _ => (1 : ℝ)) x := by
        by_cases hx : ‖relPos Φ (s + u) s p x‖ ≤ shellA B j <;> simp [E, hx]
      rw [hind]
    rw [hcollapse, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    exact le_of_eq (by ring)
  have hW2 := weighted_finset_shell_le (μ := μ) (W := W)
    (f := raw2) hW0 hraw2_nonneg hWraw2_int
    (Finset.range J) (fun j => Q * Bv * nu⁻¹ * shellM B d j) E
    (fun j => Cv * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d))
    (fun j _ => mul_nonneg hQv0 (shellM_nonneg hB d j))
    hWj_int hWj hraw2_le
  have hW2' : (∫ x : Phase, W x * raw2 x ∂μ) ≤
      Q * Bv * nu⁻¹ * (Cv * ∑ j ∈ Finset.range J,
        shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) := by
    refine hW2.trans (le_of_eq ?_)
    rw [Finset.mul_sum (s := Finset.range J) (a := Cv)]
    rw [Finset.mul_sum (s := Finset.range J) (a := Q * Bv * nu⁻¹)]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  have hraw_eq_le : ∀ x : Phase,
      W x * rawMajorant P Q B c d nu Bv s Φ u p x ≤ W x * raw3 x + W x * raw2 x := by
    intro x
    have hle : rawMajorant P Q B c d nu Bv s Φ u p x ≤ raw3 x + raw2 x := by
      dsimp only [rawMajorant, rawMajorant', raw3, raw2]
      have hM2V := shellMajorant2V_le_shellMajorantM (B := B) (d := d) (ν := nu)
        hB J (relPos Φ (s + u) s p x) (relVel Φ (s + u) s p x)
      have h1 : P * (2 * u) * shellMajorant3 B d J (relPos Φ (s + u) s p x) ≤
          P * (2 * u) * shellMajorant3 B d J (relPos Φ (s + u) s p x) := le_rfl
      have h2 : Q * Bv * nu⁻¹ * shellMajorant2V B d nu J
          (relPos Φ (s + u) s p x) (relVel Φ (s + u) s p x) ≤
          Q * Bv * nu⁻¹ * shellMajorantM B d J (relPos Φ (s + u) s p x) :=
        mul_le_mul_of_nonneg_left hM2V hQv0
      linarith
    calc W x * rawMajorant P Q B c d nu Bv s Φ u p x
        ≤ W x * (raw3 x + raw2 x) := mul_le_mul_of_nonneg_left hle (hW0 x)
      _ = W x * raw3 x + W x * raw2 x := by ring
  have hrawMajorant_nonneg : ∀ x : Phase,
      0 ≤ rawMajorant P Q B c d nu Bv s Φ u p x := by
    intro x
    unfold rawMajorant
    exact rawMajorant'_nonneg hP hQ hB hnu h2u0 hBv0 _ _
  have hraw_majorant_meas : Measurable
      (fun x : Phase => rawMajorant P Q B c d nu Bv s Φ u p x) := by
    have hflow := continuous_flow_shifted hframe hrI hsI
    have hY : Measurable (fun x : Phase => relPos Φ (s + u) s p x) := by
      have hpos : Continuous (fun x : Phase => position (Φ (s + u) s x)) :=
        continuous_fst.comp hflow
      exact (continuous_const.sub hpos).measurable
    have hW : Measurable (fun x : Phase => relVel Φ (s + u) s p x) := by
      have hvel : Continuous (fun x : Phase => velocity (Φ (s + u) s x)) :=
        continuous_snd.comp hflow
      exact (continuous_const.sub hvel).measurable
    have hm := measurable_rawMajorant'_param_comp (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := nu) (Bv := Bv) (Ap := fun _ : Phase => 2 * u)
      measurable_const hY hW
    simpa [rawMajorant] using hm
  have hrawMajorant_int : Integrable
      (fun x : Phase => W x * rawMajorant P Q B c d nu Bv s Φ u p x) μ := by
    refine Integrable.mono' (hWraw3_int.add hWraw2_int)
      (hWint.aestronglyMeasurable.mul hraw_majorant_meas.aestronglyMeasurable) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (hW0 x) (hrawMajorant_nonneg x))]
    exact hraw_eq_le x
  calc (∫ x : Phase, W x * rawMajorant P Q B c d nu Bv s Φ u p x ∂μ)
      ≤ ∫ x : Phase, (W x * raw3 x + W x * raw2 x) ∂μ :=
        integral_mono hrawMajorant_int (hWraw3_int.add hWraw2_int) hraw_eq_le
    _ = (∫ x : Phase, W x * raw3 x ∂μ) + (∫ x : Phase, W x * raw2 x ∂μ) :=
        integral_add hWraw3_int hWraw2_int
    _ ≤ P * (2 * u) * (Cv * ∑ j ∈ Finset.range J,
          shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) +
        Q * Bv * nu⁻¹ * (Cv * ∑ j ∈ Finset.range J,
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) :=
        add_le_add hW3' hW2'

/-- Weighted `L¹` bound for the velocity-derivative majorant in the first
variable; follows from symmetry of `rawMajorant`. -/
lemma weighted_rawMajorant_integral_le_col
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {B c nu L h₁ Cv P Q Bv : ℝ}
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu)
    (hBv0 : 0 ≤ Bv) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) {u : ℝ} (hu : u ∈ Set.Ioc (0 : ℝ) L)
    (p : Phase) (hWint : Integrable (fun x : Phase => forceWeight α p x)
      (vlasovMeasure f s)) :
    (∫ x : Phase, forceWeight α p x *
        rawMajorant P Q B c d nu Bv s Φ u x p ∂(vlasovMeasure f s)) ≤
      P * (2 * u) * (Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) +
      Q * Bv * nu⁻¹ * (Cv * ∑ j ∈ Finset.range (shellJ B c),
          shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)) := by
  have hcongr : (∫ x : Phase, forceWeight α p x *
      rawMajorant P Q B c d nu Bv s Φ u x p ∂(vlasovMeasure f s)) =
      ∫ x : Phase, forceWeight α p x *
        rawMajorant P Q B c d nu Bv s Φ u p x ∂(vlasovMeasure f s) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    change forceWeight α p x * rawMajorant P Q B c d nu Bv s Φ u x p =
      forceWeight α p x * rawMajorant P Q B c d nu Bv s Φ u p x
    rw [rawMajorant_swap]
  rw [hcongr]
  exact weighted_rawMajorant_integral_le hbase hframe hP hQ hB hc hnu hBv0 hL1 h2BL hLh
    hvisit hs hu p hWint
