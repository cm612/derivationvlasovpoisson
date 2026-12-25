module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowFubini

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

/-- Fubini and the phase-average bound evaluated on the time integral. -/
lemma integral_rawMajorant_time_row_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ)
    {P Q B c d ν Bv : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q)
    (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hBv0 : 0 ≤ Bv)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3)
    (z : Phase) :
    ∫ w : Phase, (∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w
        ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) ∂(vlasovMeasure f s)
      ≤ P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let g : Phase → ℝ → ℝ := fun w u =>
    (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w
  have hHprod : Integrable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 z q.2)
      (Tv.prod μ) :=
    integrable_rawMajorant_time_prod_row (f := f) (Φ := Φ) hbase hframe
      hP hQ hB hν hBv0 hs hL0 hL1 z
  have huncurry : (Function.uncurry g) =
      fun q : Phase × ℝ => (1 - q.2 / L) *
        rawMajorant P Q B c d ν Bv s Φ q.2 z q.1 := rfl
  have hIntegrable_g : Integrable (Function.uncurry g) (μ.prod Tv) := by
    rw [huncurry]
    exact hHprod.swap
  have hswap := integral_integral_swap (μ := μ) (ν := Tv) (f := g) hIntegrable_g
  let A3 : ℝ := derivRowA3 B c d Cv
  let A2 : ℝ := derivRowA2 B c d ν Cbox
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hν.le hCbox
  have hQv : 0 ≤ Q * Bv * ν⁻¹ :=
    mul_nonneg (mul_nonneg hQ hBv0) (inv_nonneg.mpr hν.le)
  have hInt_left : Integrable (fun u : ℝ => ∫ w : Phase, g w u ∂μ) Tv := by
    have h := hHprod.integral_prod_left
    simpa [g, μ, Tv] using h
  have hwgt_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) :=
    continuous_one_sub_div L
  have hKb_meas : Measurable (fun u : ℝ => P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
    have h1 : Measurable (fun u : ℝ => P * (2 * u) * A3) :=
      (measurable_const.mul (measurable_const.mul measurable_id)).mul measurable_const
    exact h1.add measurable_const
  let KbMax : ℝ := P * (2 * L) * A3 + Q * Bv * ν⁻¹ * A2
  have hKbMax0 : 0 ≤ KbMax := by
    dsimp only [KbMax]
    have hLhalf : 0 ≤ L / 2 := by positivity
    have h1 : 0 ≤ P * (2 * L) * A3 :=
      mul_nonneg (mul_nonneg hP (by positivity)) hA30
    have h2 : 0 ≤ Q * Bv * ν⁻¹ * A2 := mul_nonneg hQv hA20
    linarith
  have hInt_right : Integrable (fun u : ℝ =>
      (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.mul hKb_meas).aestronglyMeasurable KbMax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hw0 : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hw1 : 1 - u / L ≤ 1 := by
      have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
      linarith
    have hnonneg : 0 ≤ P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2 := by
      have h1 : 0 ≤ P * (2 * u) * A3 :=
        mul_nonneg (mul_nonneg hP (by linarith [hu.1])) hA30
      have h2 : 0 ≤ Q * Bv * ν⁻¹ * A2 := mul_nonneg hQv hA20
      linarith
    have hle : P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2 ≤ KbMax := by
      have hcoef : P * (2 * u) * A3 ≤ P * (2 * L) * A3 := by
        have h2u : 0 ≤ 2 * u := by linarith [hu.1]
        have huL : 2 * u ≤ 2 * L := by linarith [hu.2]
        have hc0 : 0 ≤ P * A3 := mul_nonneg hP hA30
        nlinarith
      dsimp only [KbMax]
      have h2 : 0 ≤ Q * Bv * ν⁻¹ * A2 := mul_nonneg hQv hA20
      have h2' : Q * Bv * ν⁻¹ * A2 ≤ Q * Bv * ν⁻¹ * A2 := le_rfl
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hw0, abs_of_nonneg hnonneg]
    calc (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)
        ≤ 1 * KbMax := mul_le_mul hw1 hle hnonneg zero_le_one
      _ = KbMax := one_mul _
  have hae_le : ∀ᵐ u ∂Tv,
      (∫ w : Phase, g w u ∂μ) ≤
        (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hphase := integral_rawMajorant_le_phaseBound (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP hQ hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox hu z
    have hconst : ∫ w : Phase, g w u ∂μ =
        (1 - u / L) * ∫ w : Phase, rawMajorant P Q B c d ν Bv s Φ u z w ∂μ := by
      simp only [g]
      rw [integral_const_mul]
    rw [hconst]
    have hw0 : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    exact mul_le_mul_of_nonneg_left hphase.2 hw0
  calc ∫ w : Phase, (∫ u : ℝ,
        (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w ∂Tv) ∂μ
      = ∫ w : Phase, (∫ u : ℝ, g w u ∂Tv) ∂μ := by rfl
    _ = ∫ u : ℝ, (∫ w : Phase, g w u ∂μ) ∂Tv := hswap
    _ ≤ ∫ u : ℝ, (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) ∂Tv :=
        integral_mono_ae hInt_left hInt_right hae_le
    _ = P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
        simpa [Tv, A3, A2] using integral_one_sub_div_derivRowKb
          (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
          (L := L) (Cv := Cv) (Cbox := Cbox) (Bv := Bv) hL0

end RieszChaos.N2
