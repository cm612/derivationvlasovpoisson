module

public import RieszChaos.ProofsB.N2Deriv.N2DerivRowIntegral

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators

namespace RieszChaos.N2

/-- Strong measurability in `(first phase, time)` of the time-weighted
clamped phase average, used to integrate the `K` term of the column bound. -/
lemma stronglyMeasurable_weighted_phaseMean_clamped {α T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hframe : IsVlasovFrame α T f Φ)
    {s L : ℝ} (hs : s ∈ Set.Icc 0 T) (hL0 : 0 ≤ L) (hL1 : L ≤ 1)
    (P Q B c d ν Bv : ℝ) :
    StronglyMeasurable (fun q : Phase × ℝ =>
      (1 - q.2 / L) *
        ∫ w' : Phase,
          rawMajorantClamped P Q B c d ν Bv s L Φ q.2 q.1 w'
            ∂(vlasovMeasure f s)) := by
  have hthree : StronglyMeasurable (fun q : (ℝ × Phase) × Phase =>
      rawMajorantClamped P Q B c d ν Bv s L Φ q.1.1 q.1.2 q.2) :=
    (measurable_rawMajorantClamped_three (f := f) (Φ := Φ) hframe hs hL0 hL1
      P Q B c d ν Bv).stronglyMeasurable
  have hK : StronglyMeasurable (fun q : ℝ × Phase =>
      ∫ w' : Phase,
        rawMajorantClamped P Q B c d ν Bv s L Φ q.1 q.2 w'
          ∂(vlasovMeasure f s)) :=
    hthree.integral_prod_right' (ν := vlasovMeasure f s)
  have hKswap : StronglyMeasurable (fun q : Phase × ℝ =>
      ∫ w' : Phase,
        rawMajorantClamped P Q B c d ν Bv s L Φ q.2 q.1 w'
          ∂(vlasovMeasure f s)) := hK.prod_swap
  have hwgt : StronglyMeasurable (fun q : Phase × ℝ => (1 - q.2 / L : ℝ)) :=
    (continuous_const.sub (continuous_snd.div_const L)).stronglyMeasurable
  exact hwgt.mul hKswap

/-- Column integral bound for `∂_v A`, integrated against the time-`s`
marginal in the first phase. -/
lemma norm_partialVA_col_integral_le {α T : ℝ} {f : ℝ → Phase → ℝ}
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
    (p : Phase) :
    ∫ z : Phase, ‖partialVA α f χ B c ν L s Φ z p‖ ∂(vlasovMeasure f s) ≤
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
  let K : ℝ → Phase → ℝ := fun u z =>
    ∫ w' : Phase, rawMajorant P Q B c d ν Bv s Φ u z w' ∂μ
  let Acol : Phase → ℝ := fun z =>
    ∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z p ∂Tv
  let Bcol : Phase → ℝ := fun z =>
    ∫ u : ℝ, (1 - u / L) * K u z ∂Tv
  have hKint_z : ∀ z : Phase, Integrable (fun u : ℝ =>
      (1 - u / L) * K u z) Tv := by
    intro z
    have hHelp := weighted_phase_mean_integrable_le (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox z
    simpa [K, μ, Tv] using hHelp.1
  have hBcol_le_z : ∀ z : Phase,
      Bcol z ≤ P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
        Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
    intro z
    have hHelp := weighted_phase_mean_integrable_le (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox z
    simpa [Bcol, K, μ, Tv] using hHelp.2
  have hBcol_nonneg : ∀ z : Phase, 0 ≤ Bcol z := by
    intro z
    refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hw0 : 0 ≤ 1 - u / L := by
      rw [sub_nonneg, div_le_one hL0]
      exact hu.2
    have hK0 : 0 ≤ K u z := by
      exact integral_nonneg fun w' => by
        unfold rawMajorant
        exact rawMajorant'_nonneg hP0 hQ0 hB hν (by linarith [hu.1]) hBv0 _ _
    exact mul_nonneg hw0 hK0
  let half : ℝ := P * derivRowA3 B c d Cv * (L ^ 2 / 3) +
    Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2)
  have hA30 : 0 ≤ derivRowA3 B c d Cv := derivRowA3_nonneg hB.le hCv
  have hA20 : 0 ≤ derivRowA2 B c d ν Cbox := derivRowA2_nonneg hB.le hν.le hCbox
  have hhalf0 : 0 ≤ half := by
    dsimp only [half]
    have hQv : 0 ≤ Q * Bv * ν⁻¹ :=
      mul_nonneg (mul_nonneg hQ0 hBv0) (inv_nonneg.mpr hν.le)
    have h1 : 0 ≤ P * derivRowA3 B c d Cv * (L ^ 2 / 3) :=
      mul_nonneg (mul_nonneg hP0 hA30) (by positivity)
    have h2 : 0 ≤ Q * Bv * ν⁻¹ * derivRowA2 B c d ν Cbox * (L / 2) := by
      have hLh : 0 ≤ L / 2 := by positivity
      exact mul_nonneg (mul_nonneg hQv hA20) hLh
    linarith
  have hBcol_meas : AEStronglyMeasurable Bcol μ := by
    have hclamp_s := stronglyMeasurable_weighted_phaseMean_clamped (f := f) (Φ := Φ)
      hframe hs hL0.le hL1 P Q B c d ν Bv
    have hint_s : StronglyMeasurable (fun z : Phase =>
        ∫ u : ℝ, (1 - u / L) *
          (∫ w' : Phase, rawMajorantClamped P Q B c d ν Bv s L Φ u z w'
            ∂μ) ∂Tv) :=
      hclamp_s.integral_prod_right' (ν := Tv)
    have heq : Bcol = fun z : Phase =>
        ∫ u : ℝ, (1 - u / L) *
          (∫ w' : Phase, rawMajorantClamped P Q B c d ν Bv s L Φ u z w'
            ∂μ) ∂Tv := by
      funext z
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      congr 1
      refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
      exact (rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
        (d := d) (ν := ν) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := z)
        (w := w') hu).symm
      -- note: the order of phases in rawMajorantClamped is (u z w')
    rw [heq]
    exact hint_s.aestronglyMeasurable
  have hBcol_int : Integrable Bcol μ := by
    refine Integrable.of_bound hBcol_meas half ?_
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg (hBcol_nonneg z)]
    exact hBcol_le_z z
  have hHprod : Integrable (fun q : ℝ × Phase =>
      (1 - q.1 / L) * rawMajorant P Q B c d ν Bv s Φ q.1 p q.2) (Tv.prod μ) :=
    integrable_rawMajorant_time_prod_row (f := f) (Φ := Φ) hbase hframe
      hP0 hQ0 hB hν hBv0 hs hL0 hL1 p
  have hAcol_eq : Acol = fun z : Phase =>
      ∫ u : ℝ, (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u p z ∂Tv := by
    funext z
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only [Acol]
    rw [rawMajorant_swap (P := P) (Q := Q) (B := B) (c := c) (d := d)
      (ν := ν) (Bv := Bv) (s := s) (Φ := Φ) u p z]
  have hAcol_int : Integrable Acol μ := by
    rw [hAcol_eq]
    have h := hHprod.integral_prod_right
    simpa [μ, Tv] using h
  have hInt_f : Integrable (fun z : Phase => ‖partialVA α f χ B c ν L s Φ z p‖) μ :=
    (integrable_partialVA_row_col (f := f) (Φ := Φ) hbase hframe hχ
      hB hc hν hcB hα hd0 hdhalf hdα h2B hCχ0 hCχ hBv0 hCv hCbox
      hs hL0 hL1 hposlip hvellip hvisit3 hvisitbox p p).2
  have hpoint_ae : ∀ᵐ z ∂μ,
      ‖partialVA α f χ B c ν L s Φ z p‖ ≤ Acol z + Bcol z := by
    filter_upwards [hHprod.prod_left_ae] with z hIntH_z
    have hN := norm_partialVA_le_integral_rawMajorant (f := f) (Φ := Φ)
      hbase hframe hχ hB hc hν hcB hα hd0 hdhalf hdα h2B
      hCχ0 hCχ hBv0 hs hL0 hL1 hposlip hvellip z p
    have hIntM_z : Integrable (fun u : ℝ =>
        (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z p) Tv := by
      have heqM : (fun u : ℝ => (1 - u / L) *
          rawMajorant P Q B c d ν Bv s Φ u p z) =
          fun u => (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z p := by
        funext u
        rw [rawMajorant_swap (P := P) (Q := Q) (B := B) (c := c) (d := d)
          (ν := ν) (Bv := Bv) (s := s) (Φ := Φ) u p z]
      have h' : Integrable (fun u : ℝ => (1 - u / L) *
          rawMajorant P Q B c d ν Bv s Φ u p z) Tv := by
        simpa [P, Q, μ, Tv] using hIntH_z
      rw [← heqM]
      exact h'
    have heq : (∫ u : ℝ, (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z p + K u z) ∂Tv) =
        Acol z + Bcol z := by
      have hfun : (fun u : ℝ => (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z p + K u z)) =
          fun u => (1 - u / L) * rawMajorant P Q B c d ν Bv s Φ u z p +
            (1 - u / L) * K u z := by
        funext u
        ring
      rw [hfun, integral_add hIntM_z (hKint_z z)]
    have hN' : ‖partialVA α f χ B c ν L s Φ z p‖ ≤
        ∫ u : ℝ, (1 - u / L) *
          (rawMajorant P Q B c d ν Bv s Φ u z p + K u z) ∂Tv := by
      simpa [P, Q, K, μ, Tv] using hN
    exact hN'.trans (le_of_eq heq)
  have hAcol_le : ∫ z : Phase, Acol z ∂μ ≤ half := by
    rw [hAcol_eq]
    have hraw := integral_rawMajorant_time_row_le (f := f) (Φ := Φ)
      hbase hframe (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := ν)
      (Bv := Bv) hP0 hQ0 hB hc hν hcB hd0 hdhalf hBv0 hCv hCbox
      hs hL0 hL1 hvisit3 hvisitbox p
    simpa [half, μ, Tv] using hraw
  have hBcol_le : ∫ z : Phase, Bcol z ∂μ ≤ half := by
    calc ∫ z : Phase, Bcol z ∂μ ≤ ∫ _z : Phase, half ∂μ :=
          integral_mono hBcol_int (integrable_const half) fun z => hBcol_le_z z
      _ = half := by
          rw [integral_const]
          have h1 : μ.real Set.univ = 1 := by rw [measureReal_def]; simp
          rw [h1, one_smul]
  have hAB_int : Integrable (fun z : Phase => Acol z + Bcol z) μ :=
    hAcol_int.add hBcol_int
  have hfinal : ∫ z : Phase, ‖partialVA α f χ B c ν L s Φ z p‖ ∂μ ≤
      derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
    calc ∫ z : Phase, ‖partialVA α f χ B c ν L s Φ z p‖ ∂μ
        ≤ ∫ z : Phase, (Acol z + Bcol z) ∂μ :=
          integral_mono_ae hInt_f hAB_int hpoint_ae
      _ = (∫ z : Phase, Acol z ∂μ) + ∫ z : Phase, Bcol z ∂μ :=
          integral_add hAcol_int hBcol_int
      _ ≤ half + half := add_le_add hAcol_le hBcol_le
      _ = derivRowPhaseBound P Q B c d ν L Cv Cbox Bv := by
          unfold derivRowPhaseBound
          dsimp only [half]
          ring
  simpa [P, Q] using hfinal

end RieszChaos.N2
