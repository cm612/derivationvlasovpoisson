module

public import RieszChaos.ProofsB.N2Force.N2ForceDerivRow

/-!
# N2: force-weighted column bound for `∂_v A` at fixed scales
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace ENNReal BigOperators Interval

namespace RieszChaos.N2

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

lemma weighted_partialVA_col_le
    {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hα1 : 1 < α) (hα2 : α ≤ 2) (hd0 : 0 ≤ d) (hdα : d ≤ 2 - α)
    (hdhalf : d < 1 / 2) (hbase : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Cχ : ℝ} (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    {B c nu L h₁ Cv Cv3 Cbox Cconv Bv : ℝ}
    (hB : 0 < B) (hc : 0 < c) (hnu : 0 < nu) (hcB : c ≤ B)
    (h2B : 2 * B ≤ 1 / 2) (hL0 : 0 < L) (hL1 : L ≤ 1) (h2BL : 2 * B ≤ L)
    (hnu1 : nu ≤ 1)
    (hCv0 : 0 ≤ Cv) (hCv30 : 0 ≤ Cv3) (hCbox0 : 0 ≤ Cbox) (hCconv0 : 0 ≤ Cconv)
    (hBv0 : 0 ≤ Bv) (hLh : L ≤ h₁)
    (hvisit : WeightedVisitBound α T d f Φ h₁ Cv)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hvisit3 : ∀ r ∈ profileTimeInterval T, ∀ a : ℝ, 0 < a → ∀ z' : Phase,
      (vlasovMeasure f s).real {z : Phase |
        ‖position (Φ r s z) - position (Φ r s z')‖ ≤ a} ≤ Cv3 * a ^ 3)
    (hvisitbox : ∀ r ∈ profileTimeInterval T, ∀ a b : ℝ, 0 < a → 0 < b → ∀ p : Phase,
      (vlasovMeasure f s).real {x : Phase |
        ‖relPos Φ r s x p‖ ≤ a ∧ ‖relVel Φ r s x p‖ ≤ b} ≤
          Cbox * a ^ 3 * b ^ 3)
    (hposlip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖position (Φ (s + u) s (x, v₁)) - position (Φ (s + u) s (x, v₂))‖ ≤
        2 * u * ‖v₁ - v₂‖)
    (hvellip : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ (x v₁ v₂ : Pos),
      ‖velocity (Φ (s + u) s (x, v₁)) - velocity (Φ (s + u) s (x, v₂))‖ ≤
        Bv * ‖v₁ - v₂‖)
    (p : Phase)
    (hWint : Integrable (fun x : Phase => forceWeight α p x) (vlasovMeasure f s))
    (hWconv : (∫ x : Phase, forceWeight α p x ∂(vlasovMeasure f s)) ≤ Cconv) :
    Integrable (fun x : Phase => forceWeight α p x *
        ‖partialVA α f χ B c nu L s Φ x p‖) (vlasovMeasure f s) ∧
      (∫ x : Phase, forceWeight α p x *
        ‖partialVA α f χ B c nu L s Φ x p‖ ∂(vlasovMeasure f s)) ≤
        forceScaleD B c nu d Cv Cv3 Cconv Bv Cbox (derivP α Cχ) (derivQ Cχ) := by
  have hα0 : 0 < α := by linarith
  have hdα2 : α ≤ 2 - d := by linarith
  let μ := vlasovMeasure f s
  let Tv : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) L)
  let J : ℕ := shellJ B c
  let P : ℝ := derivP α Cχ
  let Q : ℝ := derivQ Cχ
  have hP0 : 0 ≤ P := by unfold P derivP; positivity
  have hQ0 : 0 ≤ Q := by unfold Q derivQ; positivity
  let S3 : ℝ → ℝ := fun u => ∑ j ∈ Finset.range J,
    shellM3 B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)
  let S : ℝ → ℝ := fun u => ∑ j ∈ Finset.range J,
    shellM B d j * (shellA B j) ^ 3 * (shellA B j + u) ^ (-2 + d)
  let A3 : ℝ := derivRowA3 B c d Cv3
  let A2 : ℝ := derivRowA2 B c d nu Cbox
  have hA30 : 0 ≤ A3 := derivRowA3_nonneg hB.le hCv30
  have hA20 : 0 ≤ A2 := derivRowA2_nonneg hB.le hnu.le hCbox0
  let K : ℝ → Phase → ℝ := fun u x =>
    ∫ w' : Phase, rawMajorant P Q B c d nu Bv s Φ u x w' ∂μ
  let Kconst : ℝ := P * 2 * (∑ j ∈ Finset.range J, shellM3 B d j) +
    Q * Bv * nu⁻¹ * (∑ j ∈ Finset.range J, shellM B d j)
  let R : ℝ → ℝ := fun u => P * (2 * u) * Cv * S3 u +
    Q * Bv * nu⁻¹ * Cv * S u +
    Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)
  have hsI : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  haveI hprob : IsProbabilityMeasure μ :=
    hbase.isProbabilityMeasure_vlasovMeasure hframe hsI
  haveI hTvfin : IsFiniteMeasure Tv := by
    rw [show Tv = volume.restrict (Set.Ioc (0 : ℝ) L) from rfl, isFiniteMeasure_restrict,
      Real.volume_Ioc]
    simp
  have hKconst0 : 0 ≤ Kconst := by
    dsimp only [Kconst]
    have hnuinv : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
    have hS3 : 0 ≤ ∑ j ∈ Finset.range J, shellM3 B d j :=
      Finset.sum_nonneg fun j _ => shellM3_nonneg hB d j
    have hS : 0 ≤ ∑ j ∈ Finset.range J, shellM B d j :=
      Finset.sum_nonneg fun j _ => shellM_nonneg hB d j
    positivity
  -- uniform bound for `partialVA`
  obtain ⟨Ccen, hCcen0, hCcen⟩ := norm_fderiv_centredKernel_phase_le (f := f) (Φ := Φ)
    hbase hframe hχ hB hc hnu hcB hα0 hd0 hdα2 h2B
  have hpartial_bound : ∀ x : Phase, ‖partialVA α f χ B c nu L s Φ x p‖ ≤ Ccen := by
    intro x
    exact norm_partialVA_le_phaseC (f := f) (Φ := Φ) hbase hframe hχ hB hc hnu hcB
      hα0 hd0 hdα2 h2B hCcen0 hCcen hs hL0 hL1 x p
  have hFint : Integrable (fun x : Phase =>
      forceWeight α p x * ‖partialVA α f χ B c nu L s Φ x p‖) μ := by
    have hmeas : AEStronglyMeasurable (fun x : Phase =>
        forceWeight α p x * ‖partialVA α f χ B c nu L s Φ x p‖) μ :=
      hWint.aestronglyMeasurable.mul
        (measurable_partialVA_col (f := f) (Φ := Φ) hbase hframe hχ hB hc hnu hcB
          hα0 hd0 hdα2 h2B hs hL0 hL1 p).norm
    refine Integrable.mono' (hWint.const_mul Ccen) hmeas ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (forceWeight_nonneg α p x) (norm_nonneg _))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left (hpartial_bound x) (forceWeight_nonneg α p x)
  -- nonnegativity and bound for `K`
  have hraw_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ z w : Phase,
      0 ≤ rawMajorant P Q B c d nu Bv s Φ u z w := by
    intro u hu z w
    unfold rawMajorant
    exact rawMajorant'_nonneg hP0 hQ0 hB hnu (by linarith [hu.1]) hBv0 _ _
  have hK_nonneg : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ x : Phase, 0 ≤ K u x := by
    intro u hu x
    exact integral_nonneg fun w' => hraw_nonneg u hu x w'
  have hK_bound : ∀ u ∈ Set.Ioc (0 : ℝ) L, ∀ x : Phase, K u x ≤ Kconst := by
    intro u hu x
    have h := rawMajorant_integral_le_const (f := f) (Φ := Φ) hbase hframe
      (P := P) (Q := Q) (B := B) (c := c) (d := d) (ν := nu) (Bv := Bv)
      hB hnu hP0 hQ0 hBv0 hs hL0 hL1 hu x
    simpa [K, Kconst, J, μ] using h.2
  -- measurability and product integrability of the majorant
  have hWprod_ae : AEStronglyMeasurable
      (fun q : ℝ × Phase => forceWeight α p q.2) (Tv.prod μ) :=
    hWint.aestronglyMeasurable.comp_snd
  have hraw_prod_ae : AEStronglyMeasurable
      (fun q : ℝ × Phase => rawMajorant P Q B c d nu Bv s Φ q.1 q.2 p) (Tv.prod μ) := by
    have hcl := measurable_rawMajorantClamped_col (f := f) (Φ := Φ) hframe hs hL0.le hL1
      p P Q B c d nu Bv
    refine hcl.aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_Ioc_prod_Tv (L := L) (μ := μ)] with q hq
    exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := nu) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := q.2) (w := p) hq
  have hWraw_int_prod : Integrable
      (fun q : ℝ × Phase => forceWeight α p q.2 *
        rawMajorant P Q B c d nu Bv s Φ q.1 q.2 p) (Tv.prod μ) := by
    refine Integrable.mono' ((hWint.comp_snd Tv).const_mul Kconst)
      (hWprod_ae.mul hraw_prod_ae) ?_
    filter_upwards [ae_mem_Ioc_prod_Tv (L := L) (μ := μ)] with q hq
    have hu : q.1 ∈ Set.Ioc (0 : ℝ) L := hq
    have hrawle : rawMajorant P Q B c d nu Bv s Φ q.1 q.2 p ≤ Kconst := by
      have h := rawMajorant_le_const (P := P) (Q := Q) (B := B) (c := c) (d := d)
        (ν := nu) (Bv := Bv) (s := s) (Φ := Φ) hB hnu hP0 hQ0 hBv0 hu.1.le
        (by linarith [hu.2, hL1]) q.2 p
      simpa [Kconst, J] using h
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (forceWeight_nonneg α p q.2) (hraw_nonneg q.1 hu q.2 p))]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hrawle (forceWeight_nonneg α p q.2)
  have hK_smeas : StronglyMeasurable (fun q : ℝ × Phase =>
      ∫ w' : Phase, rawMajorantClamped P Q B c d nu Bv s L Φ q.1 q.2 w' ∂μ) :=
    (measurable_rawMajorantClamped_three (f := f) (Φ := Φ) hframe hs hL0.le hL1
      P Q B c d nu Bv).stronglyMeasurable.integral_prod_right' (ν := μ)
  have hKprod_ae : AEStronglyMeasurable
      (fun q : ℝ × Phase => K q.1 q.2) (Tv.prod μ) := by
    refine hK_smeas.aestronglyMeasurable.congr ?_
    filter_upwards [ae_mem_Ioc_prod_Tv (L := L) (μ := μ)] with q hq
    dsimp only [K]
    refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
    exact (rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
      (d := d) (ν := nu) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := q.2) (w := w') hq)
  have hWK_int_prod : Integrable
      (fun q : ℝ × Phase => forceWeight α p q.2 * K q.1 q.2) (Tv.prod μ) := by
    refine Integrable.mono' ((hWint.comp_snd Tv).const_mul Kconst)
      (hWprod_ae.mul hKprod_ae) ?_
    filter_upwards [ae_mem_Ioc_prod_Tv (L := L) (μ := μ)] with q hq
    have hu : q.1 ∈ Set.Ioc (0 : ℝ) L := hq
    have hKle := hK_bound q.1 hu q.2
    have hK0 := hK_nonneg q.1 hu q.2
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (forceWeight_nonneg α p q.2) hK0)]
    simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p q.2)
  have hMprod_int : Integrable
      (fun q : ℝ × Phase => forceWeight α p q.2 *
        (rawMajorant P Q B c d nu Bv s Φ q.1 q.2 p + K q.1 q.2)) (Tv.prod μ) := by
    have h := hWraw_int_prod.add hWK_int_prod
    refine h.congr ?_
    filter_upwards with q
    simp only [Pi.add_apply]
    ring
  -- pointwise phase bound
  have hpt : ∀ u ∈ Set.Ioc (0 : ℝ) L,
      (∫ x : Phase, forceWeight α p x *
        (rawMajorant P Q B c d nu Bv s Φ u x p + K u x) ∂μ) ≤ R u := by
    intro u hu
    have hraw_meas_u : AEStronglyMeasurable
        (fun x : Phase => rawMajorant P Q B c d nu Bv s Φ u x p) μ := by
      have hcl := measurable_rawMajorantClamped_col (f := f) (Φ := Φ) hframe hs hL0.le hL1
        p P Q B c d nu Bv
      have hcomp : Measurable (fun x : Phase =>
          rawMajorantClamped P Q B c d nu Bv s L Φ u x p) :=
        hcl.comp (measurable_const.prodMk measurable_id)
      refine hcomp.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
        (d := d) (ν := nu) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := x) (w := p) hu
    have hraw_u_int : Integrable
        (fun x : Phase => forceWeight α p x *
          rawMajorant P Q B c d nu Bv s Φ u x p) μ := by
      refine Integrable.mono' (hWint.const_mul Kconst)
        (hWint.aestronglyMeasurable.mul hraw_meas_u) ?_
      filter_upwards with x
      have hrawle : rawMajorant P Q B c d nu Bv s Φ u x p ≤ Kconst := by
        have h := rawMajorant_le_const (P := P) (Q := Q) (B := B) (c := c) (d := d)
          (ν := nu) (Bv := Bv) (s := s) (Φ := Φ) hB hnu hP0 hQ0 hBv0 hu.1.le
          (by linarith [hu.2, hL1]) x p
        simpa [Kconst, J] using h
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (forceWeight_nonneg α p x) (hraw_nonneg u hu x p))]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hrawle (forceWeight_nonneg α p x)
    have hK_u_meas : AEStronglyMeasurable (fun x : Phase => K u x) μ := by
      have hcomp : StronglyMeasurable (fun x : Phase =>
          ∫ w' : Phase, rawMajorantClamped P Q B c d nu Bv s L Φ u x w' ∂μ) :=
        hK_smeas.comp_measurable (measurable_const.prodMk measurable_id)
      refine hcomp.aestronglyMeasurable.congr (Eventually.of_forall fun x => ?_)
      dsimp only [K]
      refine integral_congr_ae (Eventually.of_forall fun w' => ?_)
      exact rawMajorantClamped_eq_rawMajorant (P := P) (Q := Q) (B := B) (c := c)
        (d := d) (ν := nu) (Bv := Bv) (s := s) (L := L) (Φ := Φ) (z := x) (w := w') hu
    have hK_u_int : Integrable (fun x : Phase => forceWeight α p x * K u x) μ := by
      refine Integrable.mono' (hWint.const_mul Kconst)
        (hWint.aestronglyMeasurable.mul hK_u_meas) ?_
      filter_upwards with x
      have hKle := hK_bound u hu x
      have hK0 := hK_nonneg u hu x
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (forceWeight_nonneg α p x) hK0)]
      simpa [mul_comm] using mul_le_mul_of_nonneg_left hKle (forceWeight_nonneg α p x)
    have hraw_bound := weighted_rawMajorant_integral_le_col (f := f) (Φ := Φ)
      hbase hframe hP0 hQ0 hB hc hnu hBv0 hL1 h2BL hLh hvisit hs hu p hWint
    have hphase := integral_rawMajorant_le_phaseBound (f := f) (Φ := Φ)
      hbase hframe hP0 hQ0 hB hc hnu hcB hd0 hdhalf hBv0 hCv30 hCbox0
      hs hL0 hL1 hvisit3 hvisitbox hu p
    have hK_ub : ∀ x : Phase, K u x ≤ P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2 := by
      intro x
      have h := integral_rawMajorant_le_phaseBound (f := f) (Φ := Φ)
        hbase hframe hP0 hQ0 hB hc hnu hcB hd0 hdhalf hBv0 hCv30 hCbox0
        hs hL0 hL1 hvisit3 hvisitbox hu x
      simpa [K, A3, A2, derivRowA3, derivRowA2, P, Q, J, μ] using h.2
    have hInt_add : (∫ x : Phase, forceWeight α p x *
        (rawMajorant P Q B c d nu Bv s Φ u x p + K u x) ∂μ) =
        (∫ x : Phase, forceWeight α p x *
          rawMajorant P Q B c d nu Bv s Φ u x p ∂μ) +
        (∫ x : Phase, forceWeight α p x * K u x ∂μ) := by
      rw [← integral_add hraw_u_int hK_u_int]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      ring
    have hphase_nonneg : 0 ≤ P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2 := by
      have hu0 : 0 ≤ u := hu.1.le
      have hnuinv : 0 ≤ nu⁻¹ := inv_nonneg.mpr hnu.le
      have hq : 0 ≤ Q * Bv * nu⁻¹ * A2 := by positivity
      have hp : 0 ≤ P * (2 * u) * A3 := by positivity
      linarith
    have hKterm : (∫ x : Phase, forceWeight α p x * K u x ∂μ) ≤
        (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) * Cconv := by
      have hptK : ∀ x : Phase, forceWeight α p x * K u x ≤
          forceWeight α p x * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) := by
        intro x
        exact mul_le_mul_of_nonneg_left (hK_ub x) (forceWeight_nonneg α p x)
      have hrhs_int : Integrable (fun x : Phase => forceWeight α p x *
          (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) μ := by
        have h := hWint.const_mul (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)
        refine h.congr ?_
        filter_upwards with x
        ring
      have hmonoK := integral_mono hK_u_int hrhs_int hptK
      have heq : (∫ x : Phase, forceWeight α p x *
          (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) ∂μ) =
          (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) *
            (∫ x : Phase, forceWeight α p x ∂μ) := by
        have hfun : (fun x : Phase => forceWeight α p x *
            (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) =
            fun x : Phase => (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) *
              forceWeight α p x := by funext x; ring
        rw [hfun, integral_const_mul]
      rw [heq] at hmonoK
      have hWint_nonneg : 0 ≤ ∫ x : Phase, forceWeight α p x ∂μ :=
        integral_nonneg fun x => forceWeight_nonneg α p x
      exact hmonoK.trans (mul_le_mul_of_nonneg_left hWconv hphase_nonneg)
    calc (∫ x : Phase, forceWeight α p x *
          (rawMajorant P Q B c d nu Bv s Φ u x p + K u x) ∂μ)
        = (∫ x : Phase, forceWeight α p x *
            rawMajorant P Q B c d nu Bv s Φ u x p ∂μ) +
          (∫ x : Phase, forceWeight α p x * K u x ∂μ) := hInt_add
      _ ≤ (P * (2 * u) * Cv * S3 u + Q * Bv * nu⁻¹ * Cv * S u) +
          (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) * Cconv := by
          refine add_le_add ?_ hKterm
          simpa [S3, S, P, Q, J, μ, mul_assoc] using hraw_bound
      _ = R u := by dsimp only [R]; ring
  -- `R` integrable
  have hRint : Integrable R Tv := by
    have hS_int : Integrable S Tv := by
      have hterm_int : ∀ j ∈ Finset.range J,
          Integrable (fun u : ℝ => shellM B d j * (shellA B j) ^ 3 *
            (shellA B j + u) ^ (-2 + d)) Tv := by
        intro j _
        exact (integrable_shifted_rpow_Tv (a := shellA B j) (d := d)
          (shellA_pos hB j) hL0 (by linarith : -2 + d < 0)).const_mul _
      dsimp only [S]
      exact MeasureTheory.integrable_finsetSum _ hterm_int
    have hS3u_int : Integrable (fun u : ℝ => u * S3 u) Tv := by
      have hterm_int : ∀ j ∈ Finset.range J,
          Integrable (fun u : ℝ => shellM3 B d j * (shellA B j) ^ 3 *
            (u * (shellA B j + u) ^ (-2 + d))) Tv := by
        intro j _
        exact (integrable_u_mul_shifted_rpow_Tv (a := shellA B j) (d := d)
          (shellA_pos hB j) hL0 (by linarith : -2 + d < 0)).const_mul _
      have hEq : (fun u : ℝ => u * S3 u) = fun u => ∑ j ∈ Finset.range J,
          shellM3 B d j * (shellA B j) ^ 3 * (u * (shellA B j + u) ^ (-2 + d)) := by
        funext u
        dsimp only [S3]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hEq]
      exact MeasureTheory.integrable_finsetSum _ hterm_int
    have hid_int : Integrable (fun u : ℝ => u) Tv := integrable_id_Tv hL0
    have hterm1 : Integrable (fun u : ℝ => P * (2 * u) * Cv * S3 u) Tv := by
      have h := hS3u_int.const_mul (2 * P * Cv)
      refine h.congr ?_
      filter_upwards with u
      dsimp only [S3]
      ring
    have hterm2 : Integrable (fun u : ℝ => Q * Bv * nu⁻¹ * Cv * S u) Tv :=
      hS_int.const_mul (Q * Bv * nu⁻¹ * Cv)
    have hterm3 : Integrable (fun u : ℝ =>
        Cconv * (P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2)) Tv := by
      have hlin : Integrable (fun u : ℝ => P * (2 * u) * A3 + Q * Bv * nu⁻¹ * A2) Tv := by
        have h1 : Integrable (fun u : ℝ => (2 * P * A3) * u) Tv :=
          hid_int.const_mul (2 * P * A3)
        have h2 : Integrable (fun _ : ℝ => Q * Bv * nu⁻¹ * A2) Tv := integrable_const _
        have h := h1.add h2
        refine h.congr ?_
        filter_upwards with u
        simp only [Pi.add_apply]
        ring
      exact hlin.const_mul Cconv
    have h := (hterm1.add hterm2).add hterm3
    refine h.congr ?_
    filter_upwards with u
    simp only [Pi.add_apply]
    dsimp only [R]
  -- pointwise majorant and time integration
  have hFle : ∀ x : Phase, forceWeight α p x *
      ‖partialVA α f χ B c nu L s Φ x p‖ ≤
      ∫ u : ℝ, (1 - u / L) * (forceWeight α p x *
        (rawMajorant P Q B c d nu Bv s Φ u x p + K u x)) ∂Tv := by
    intro x
    have hnorm := norm_partialVA_le_integral_rawMajorant (f := f) (Φ := Φ)
      hbase hframe hχ hB hc hnu hcB hα0 hd0 hdhalf hdα2 h2B
      hCχ0 hCχ hBv0 hs hL0 hL1 hposlip hvellip x p
    have hle := mul_le_mul_of_nonneg_left hnorm (forceWeight_nonneg α p x)
    have hEq : forceWeight α p x *
        (∫ u : ℝ, (1 - u / L) * (rawMajorant P Q B c d nu Bv s Φ u x p +
          ∫ w' : Phase, rawMajorant P Q B c d nu Bv s Φ u x w' ∂(vlasovMeasure f s))
          ∂(volume.restrict (Set.Ioc (0 : ℝ) L))) =
        ∫ u : ℝ, (1 - u / L) * (forceWeight α p x *
          (rawMajorant P Q B c d nu Bv s Φ u x p + K u x)) ∂Tv := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      dsimp only [K, μ, Tv]
      ring
    refine hle.trans_eq hEq
  have hphi_cont : Continuous (fun u : ℝ => (1 - u / L : ℝ)) := by fun_prop
  have hphi0 : ∀ u ∈ Set.Ioc (0 : ℝ) L, 0 ≤ (1 - u / L : ℝ) := by
    intro u hu
    rw [sub_nonneg, div_le_one hL0]
    exact hu.2
  have hphi1 : ∀ u ∈ Set.Ioc (0 : ℝ) L, (1 - u / L : ℝ) ≤ 1 := by
    intro u hu
    have : 0 ≤ u / L := div_nonneg hu.1.le hL0.le
    linarith
  have hmain := weighted_integral_majorant_le (μ := μ) (L := L) hL0
    (W := fun x : Phase => forceWeight α p x) (forceWeight_nonneg α p) hWint
    (F := fun x : Phase => ‖partialVA α f χ B c nu L s Φ x p‖) hFint
    (M := fun (u : ℝ) (x : Phase) =>
      rawMajorant P Q B c d nu Bv s Φ u x p + K u x)
    (by intro u hu x; exact add_nonneg (hraw_nonneg u hu x p) (hK_nonneg u hu x))
    hMprod_int hphi_cont hphi0 hphi1 hFle hRint hpt
  have htime : (∫ u : ℝ, (1 - u / L) * R u ∂Tv) ≤
      forceScaleD B c nu d Cv Cv3 Cconv Bv Cbox P Q := by
    have h := integral_phiA_R_le (B := B) (c := c) (nu := nu) (d := d) (L := L)
      (Cv := Cv) (Cv3 := Cv3) (Cconv := Cconv) (Bv := Bv) (Cbox := Cbox)
      (P := P) (Q := Q) hB hc hnu hcB h2B hL0 hL1 h2BL hd0 hdhalf hnu1
      hP0 hQ0 hCv0 hCv30 hCconv0 hBv0 hCbox0
    simpa [R, S3, S, A3, A2, J, Tv] using h
  exact ⟨hFint, hmain.trans htime⟩
