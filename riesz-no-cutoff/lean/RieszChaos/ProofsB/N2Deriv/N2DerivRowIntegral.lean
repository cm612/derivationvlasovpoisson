module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowBound

/-!
# N2: integrated row and column bounds for `∂_v A`

This file proves the `L²`-weighted shell-sum bounds on the row and column
integrals of the velocity derivative of `A`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Integrability and the weighted time integral of the phase average of
the raw majorant, with a fixed first phase. -/
lemma weighted_phase_mean_integrable_le {α T : ℝ} {f : ℝ → Phase → ℝ}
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
    Integrable (fun u : ℝ => (1 - u / L) *
      (∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w'
        ∂(vlasovMeasure f s)))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) ∧
    (∫ u : ℝ, (1 - u / L) *
      (∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w'
        ∂(vlasovMeasure f s))
      ∂(volume.restrict (Set.Ioc (0 : ℝ) L)) ≤
      P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
        Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2)) := by
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let A3 : ℝ := derivRowA3 B c d Cv
  let A2 : ℝ := derivRowA2 B c d ν Cbox
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hν.le hCbox
  let Kb : ℝ → ℝ := fun u => P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2
  let K : ℝ → ℝ := fun u =>
    ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ
  have hKmeas : AEStronglyMeasurable K Tv :=
    measurable_integral_rawMajorant_row (f := f) (Φ := Φ) hframe hs hL0.le hL1
      z P Q B c d ν Bv
  have hphase := fun u (hu : u ∈ Set.Ioc (0 : ℝ) L) =>
    integral_rawMajorant_le_phaseBound (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP hQ hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox hu z
  have hK_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ K u := by
    intro u hu
    exact integral_nonneg fun w' => by
      unfold rawMajorant
      exact rawMajorant'_nonneg hP hQ hB hν (by linarith [hu.1]) hBv0 _ _
  have hK_bound : ∀ u ∈ Set.Ioc (0 : ℝ) L, K u ≤ Kb u := fun u hu => (hphase u hu).2
  let KbMax : ℝ := P * (2 * L) * A3 + Q * Bv * ν⁻¹ * A2
  have hQv : 0 ≤ Q * Bv * ν⁻¹ :=
    mul_nonneg (mul_nonneg hQ hBv0) (inv_nonneg.mpr hν.le)
  have hKbMax0 : 0 ≤ KbMax := by
    dsimp only [KbMax]
    have h1 : 0 ≤ P * (2 * L) * A3 :=
      mul_nonneg (mul_nonneg hP (by positivity)) hA30
    have h2 : 0 ≤ Q * Bv * ν⁻¹ * A2 := mul_nonneg hQv hA20
    linarith
  have hKb_le_const : ∀ u ∈ Set.Ioc (0 : ℝ) L, Kb u ≤ KbMax := by
    intro u hu
    have hcoef : P * (2 * u) * A3 ≤ P * (2 * L) * A3 := by
      have hc0 : 0 ≤ P * A3 := mul_nonneg hP hA30
      nlinarith [hu.1, hu.2]
    dsimp only [Kb, KbMax]
    linarith [mul_nonneg hQv hA20]
  have hwgt_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) :=
    continuous_one_sub_div L
  have hwgt_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ 1 - u / L := by
    intro u hu
    rw [sub_nonneg, div_le_one hL0]
    exact hu.2
  have hwgt_le1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 1 - u / L ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
    linarith
  have hIntK : Integrable (fun u : ℝ => (1 - u / L) * K u) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.aestronglyMeasurable.mul hKmeas) KbMax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu),
      abs_of_nonneg (hK_nonneg u hu)]
    calc (1 - u / L) * K u ≤ 1 * KbMax :=
        mul_le_mul (hwgt_le1 u hu) ((hK_bound u hu).trans (hKb_le_const u hu))
          (hK_nonneg u hu) zero_le_one
      _ = KbMax := one_mul _
  have hKb_meas : Measurable (fun u : ℝ => P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
    have h1 : Measurable (fun u : ℝ => P * (2 * u) * A3) :=
      (measurable_const.mul (measurable_const.mul measurable_id)).mul measurable_const
    exact h1.add measurable_const
  have hIntKb : Integrable
      (fun u : ℝ => (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)) Tv := by
    refine Integrable.of_bound
      (hwgt_cont.measurable.mul hKb_meas).aestronglyMeasurable KbMax ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hnonneg : 0 ≤ P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2 := by
      have h1 : 0 ≤ P * (2 * u) * A3 :=
        mul_nonneg (mul_nonneg hP (by linarith [hu.1])) hA30
      have h2 : 0 ≤ Q * Bv * ν⁻¹ * A2 := mul_nonneg hQv hA20
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hwgt_nonneg u hu), abs_of_nonneg hnonneg]
    calc (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2)
        ≤ 1 * KbMax := by
          refine mul_le_mul (hwgt_le1 u hu) ?_ hnonneg zero_le_one
          exact hKb_le_const u hu
      _ = KbMax := one_mul _
  have hle : ∀ᵐ u ∂Tv, (1 - u / L) * K u ≤
      (1 - u / L) * (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    exact mul_le_mul_of_nonneg_left (hK_bound u hu) (hwgt_nonneg u hu)
  have hIntK_Tv : Integrable (fun u : ℝ => (1 - u / L) *
      (∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂(vlasovMeasure f s)))
      (volume.restrict (Set.Ioc (0 : ℝ) L)) := by
    simpa [K, μ, Tv] using hIntK
  refine ⟨hIntK_Tv, ?_⟩
  calc ∫ u : ℝ, (1 - u / L) *
        (∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w'
          ∂(vlasovMeasure f s)) ∂(volume.restrict (Set.Ioc (0 : ℝ) L))
      = ∫ u : ℝ, (1 - u / L) * K u ∂Tv := by rfl
    _ ≤ ∫ u : ℝ, (1 - u / L) *
          (P * (2 * u) * A3 + Q * Bv * ν⁻¹ * A2) ∂Tv :=
        integral_mono_ae hIntK hIntKb hle
    _ = P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
          Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
        simpa [Tv, A3, A2] using integral_one_sub_div_derivRowKb
          (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
          (L := L) (Cv := Cv) (Cbox := Cbox) (Bv := Bv) hL0

/-- Row integral bound for `∂_v A`, integrated against the time-`s` marginal
in the second phase. -/
lemma norm_partialVA_row_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hbase : BaseProfile α T f)
    (hframe : IsVlasovFrame α T f Φ) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {B c ν d L Bv : ℝ} (hB : 0 < B) (hc : 0 < c) (hν : 0 < ν) (hcB : c ≤ B)
    (hα : 0 < α) (hd0 : 0 ≤ d) (hdhalf : d < 1 / 2) (hdα : α ≤ 2 - d)
    (h2B : 2 * B ≤ 1 / 2)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hBv0 : 0 ≤ Bv)
    {Cv Cbox : ℝ} (hCv : 0 ≤ Cv) (hCbox : 0 ≤ Cbox)
    {s : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 < L) (hL1 : L ≤ 1)
    (hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase | ‖relPos Φ r s x p‖ ≤ a} ≤ Cv * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b →
      ∀ p : Phase,
        (vlasovMeasure f s).real {x : Phase |
          ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
            Cbox * a ^ 3 * b ^ 3)
    (z : Phase) :
    ∫ w : Phase, ‖partialVA α f χ B c ν L s Φ z w‖ ∂(vlasovMeasure f s) ≤
      derivRowPhaseBound (derivP α Cχ) (derivQ Cχ) B c d ν L Cv Cbox Bv := by
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  let μ := vlasovMeasure f s
  let Tv := volume.restrict (Set.Ioc (0 : ℝ) L)
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsprof
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl]
    rw [isFiniteMeasure_restrict, Real.volume_Ioc]
    simp
  let K : ℝ → ℝ := fun u =>
    ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ
  have hHelp := weighted_phase_mean_integrable_le (f := f) (Φ := Φ)
    hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
    (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
    hs hL0 hL1 hvisit3 hvisitbox z
  have hIntK : Integrable (fun u : ℝ => (1 - u / L) * K u) Tv := by
    simpa [K, μ, Tv] using hHelp.1
  let Bcst : ℝ := ∫ u : ℝ, (1 - u / L) * K u ∂Tv
  have hBcst_le : Bcst ≤ P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
      Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
    simpa [Bcst, K, μ, Tv] using hHelp.2
  have hInt_f : Integrable (fun w : Phase => ‖partialVA α f χ B c ν L s Φ z w‖) μ :=
    (integrable_partialVA_row_col (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox z z).1
  have hHprod : Integrable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 z q.2) (Tv.prod μ) :=
    integrable_rawMajorant_time_prod_row (f := f) (Φ := Φ) hbase hframe
      hP0 hQ0 hB hν hBv0 hs hL0 hL1 z
  let Arow : Phase → ℝ := fun w =>
    ∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w ∂Tv
  have hA_int : Integrable Arow μ := by
    have h := hHprod.integral_prod_right
    simpa [Arow, μ, Tv] using h
  have hpoint_ae : ∀ᵐ w ∂μ,
      ‖partialVA α f χ B c ν L s Φ z w‖ ≤ Arow w + Bcst := by
    filter_upwards [hHprod.prod_left_ae] with w hIntM_w
    have hN := norm_partialVA_le_integral_rawMajorant (f := f) (Φ := Φ)
      hbase hframe hχ hB hc hν hcB hα hd0 hdhalf hdα h2B
      hCχ0 hCχ hBv0 hs hL0 hL1 hposlip hvellip z w
    have hIntM_w' : Integrable (fun u : ℝ =>
        (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w) Tv := by
      simpa [P, Q, μ, Tv] using hIntM_w
    have heq : (∫ u : ℝ, (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z w +
            ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ) ∂Tv) =
        Arow w + Bcst := by
      have hfun : (fun u : ℝ => (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z w +
            ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ)) =
          fun u => (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z w +
            (1 - u / L) * K u := by
        funext u
        simp [K]
        ring
      rw [hfun, integral_add hIntM_w' hIntK]
    have hN' : ‖partialVA α f χ B c ν L s Φ z w‖ ≤
        ∫ u : ℝ, (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z w +
            ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ) ∂Tv := by
      simpa [P, Q, μ, Tv] using hN
    exact hN'.trans (le_of_eq heq)
  have hAB_int : Integrable (fun w : Phase => Arow w + Bcst) μ :=
    hA_int.add (integrable_const Bcst)
  have hA_le : ∫ w : Phase, Arow w ∂μ ≤
      P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
        Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
    have hraw := integral_rawMajorant_time_row_le (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox z
    simpa [Arow, μ, Tv] using hraw
  have hint_const : ∫ _w : Phase, Bcst ∂μ = Bcst := by
    rw [integral_const]
    have h1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
    rw [h1, one_smul]
  have hfinal : ∫ w : Phase, ‖partialVA α f χ B c ν L s Φ z w‖ ∂μ ≤
      derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
    calc ∫ w : Phase, ‖partialVA α f χ B c ν L s Φ z w‖ ∂μ
        ≤ ∫ w : Phase, (Arow w + Bcst) ∂μ :=
          integral_mono_ae hInt_f hAB_int hpoint_ae
      _ = (∫ w : Phase, Arow w ∂μ) + ∫ _w : Phase, Bcst ∂μ :=
          integral_add hA_int (integrable_const Bcst)
      _ = (∫ w : Phase, Arow w ∂μ) + Bcst := by rw [hint_const]
      _ ≤ (P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
              Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2)) +
            (P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
              Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2)) :=
          add_le_add hA_le hBcst_le
      _ = derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
          unfold derivRowPhaseBound
          ring
  simpa [P, Q] using hfinal


end RieszChaos.N2
