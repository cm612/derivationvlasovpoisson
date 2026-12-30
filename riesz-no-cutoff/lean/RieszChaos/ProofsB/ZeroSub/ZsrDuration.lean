module

public import RieszChaos.ProofsB.ECM1Pbound

/-! # Weighted Grönwall estimate for the backward kernel -/
@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

set_option maxHeartbeats 700000 in
/-- Normalise by the two endpoint weights and change to the probability
measure with density proportional to the squared weight. The column bound
and the backward equation then have the unweighted form. -/
theorem zsr_duration_gronwall {μ : Measure Phase} {K P : ℝ → Phase → Phase → ℝ}
    {w : Phase → ℝ} (hwc : Continuous w) (hw0 : ∀ z, 0 < w z)
    (hwI : Integrable (fun z => w z ^ 2) μ) (hm : 0 < ∫ z, w z ^ 2 ∂μ)
    {T t A B CR S : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hCR : 0 ≤ CR) (hS : 0 ≤ S)
    (ht : t ∈ Icc (0 : ℝ) T)
    (hKc : Continuous (fun p : ℝ × (Phase × Phase) => K p.1 p.2.1 p.2.2))
    (hPc : Continuous (fun p : ℝ × (Phase × Phase) => P p.1 p.2.1 p.2.2))
    (hKb : ∀ r z y, |K r z y| ≤ A * w z * w y)
    (hPb : ∀ r z y, |P r z y| ≤ B * w z * w y)
    (hcol : ∀ r ∈ Icc (0 : ℝ) T, ∀ y, (∫ z, w z * |K r z y| ∂μ) ≤ CR * w y)
    (hself : ∀ z y, P t z y = 0)
    (hcore : ∀ s ∈ Icc (0 : ℝ) T, ∀ z y,
      P t z y - P s z y = ∫ r in s..t, bi_Gk μ K P r z y)
    (hSbound : ∀ s ∈ Icc (0 : ℝ) T, ∀ z y,
      |∫ r in s..t, K r z y + K r y z| ≤ S * w z * w y) :
    ∀ s ∈ Icc (0 : ℝ) T, ∀ z y, |P s z y| ≤
      (S * Real.exp (4 * CR * T)) * w z * w y := by
  let m := ∫ z, w z ^ 2 ∂μ
  let density := fun z => ENNReal.ofReal (w z ^ 2 / m)
  let ν := μ.withDensity density
  let c := fun z y => m / (w z * w y)
  let K' := fun r z y => c z y * K r z y
  let P' := fun r z y => c z y * P r z y
  have hc z y : 0 < c z y := div_pos hm (mul_pos (hw0 z) (hw0 y))
  have hsym z y : c z y = c y z := by dsimp [c]; rw [mul_comm (w z) (w y)]
  have hcan z y : c z y * w z * w y = m := by
    dsimp [c]
    field_simp [(hw0 z).ne', (hw0 y).ne']
  have hD : Measurable density :=
    ENNReal.measurable_ofReal.comp ((hwc.pow 2).div_const m).measurable
  haveI : IsProbabilityMeasure ν := by
    constructor
    change μ.withDensity density univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hnn : 0 ≤ᵐ[μ] fun z => w z ^ 2 / m :=
      ae_of_all _ fun z => div_nonneg (sq_nonneg _) hm.le
    rw [← ofReal_integral_eq_lintegral_ofReal (hwI.div_const m) hnn, integral_div]
    change ENNReal.ofReal (m / m) = 1
    rw [div_self hm.ne', ENNReal.ofReal_one]
  have hint (g : Phase → ℝ) :
      (∫ z, g z ∂ν) = ∫ z, (w z ^ 2 / m) * g z ∂μ := by
    rw [integral_withDensity_eq_integral_toReal_smul hD (ae_of_all μ fun _ => ENNReal.ofReal_lt_top) g]
    apply integral_congr_ae
    exact ae_of_all _ fun z => by
      change (ENNReal.ofReal (w z ^ 2 / m)).toReal * g z = _
      rw [ENNReal.toReal_ofReal (div_nonneg (sq_nonneg (w z)) hm.le)]
  have hcc : Continuous (fun p : ℝ × (Phase × Phase) => c p.2.1 p.2.2) :=
    continuous_const.div ((hwc.comp (continuous_fst.comp continuous_snd)).mul
      (hwc.comp (continuous_snd.comp continuous_snd)))
      (fun p => (mul_pos (hw0 p.2.1) (hw0 p.2.2)).ne')
  have habs (F : ℝ → Phase → Phase → ℝ) (D : ℝ)
      (hb : ∀ r z y, |F r z y| ≤ D * w z * w y) :
      ∀ r z y, |c z y * F r z y| ≤ m * D := by
    intro r z y
    rw [abs_mul, abs_of_pos (hc z y)]
    refine (mul_le_mul_of_nonneg_left (hb r z y) (hc z y).le).trans_eq ?_
    calc c z y * (D * w z * w y) = (c z y * w z * w y) * D := by ring
      _ = _ := by rw [hcan]
  have hcol' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) T) (y : Phase) : (∫ z, |K' r z y| ∂ν) ≤ CR := by
    calc
      _ = ∫ z, (w y)⁻¹ * (w z * |K r z y|) ∂μ := by
        rw [hint]
        apply integral_congr_ae
        refine ae_of_all _ fun z => ?_
        simp only [K', abs_mul, abs_of_pos (hc z y)]
        dsimp [c]
        field_simp [hm.ne', (hw0 z).ne', (hw0 y).ne']
        exact mul_div_cancel_left₀ _ hm.ne'
      _ ≤ _ := by
        rw [integral_const_mul]
        refine (mul_le_mul_of_nonneg_left (hcol r hr y) (inv_nonneg.2 (hw0 y).le)).trans_eq ?_
        rw [← mul_assoc, mul_comm (w y)⁻¹ CR, mul_assoc, inv_mul_cancel₀ (hw0 y).ne', mul_one]
  have hcomp (F H : ℝ → Phase → Phase → ℝ) (r : ℝ) (z y : Phase) :
      (∫ v, (c z v * F r z v) * (c v y * H r v y) ∂ν) =
        c z y * ∫ v, F r z v * H r v y ∂μ := by
    rw [hint, ← integral_const_mul]
    apply integral_congr_ae
    refine ae_of_all _ fun v => ?_
    dsimp [c]
    field_simp [hm.ne', (hw0 z).ne', (hw0 v).ne', (hw0 y).ne']
    <;> ring
  have hG r z y : bi_Gk ν K' P' r z y = c z y * bi_Gk μ K P r z y := by
    have h1 := hcomp (fun r z y => K r y z) P r z y
    have h2 := hcomp P K r z y
    have he z v : c v z = c z v := hsym v z
    unfold bi_Gk kernelComposition transposedKernel
    dsimp only [K', P']
    simp only [he z] 
    rw [h1, h2]
    ring
  have hcore' (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z y : Phase) : P' t z y - P' s z y = ∫ r in s..t, bi_Gk ν K' P' r z y := by
    calc
      _ = c z y * (P t z y - P s z y) := by dsimp [P']; ring
      _ = _ := by
        rw [hcore s hs, ← intervalIntegral.integral_const_mul]
        exact intervalIntegral.integral_congr (fun r _ => (hG r z y).symm)
  have hsrc (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (z y : Phase) :
      |∫ r in s..t, K' r z y + K' r y z| ≤ (m * S) / 1 := by
    have he : (∫ r in s..t, K' r z y + K' r y z) =
        c z y * ∫ r in s..t, K r z y + K r y z := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun r _ => ?_
      dsimp [K']
      rw [← hsym z y]
      ring
    rw [he, abs_mul, abs_of_pos (hc z y), div_one]
    exact (mul_le_mul_of_nonneg_left (hSbound s hs z y) (hc z y).le).trans_eq (by
      calc c z y * (S * w z * w y) = (c z y * w z * w y) * S := by ring
        _ = _ := by rw [hcan])
  intro s hs z y
  have hb := M6.m4_gronwall_sup_bound (μ := ν) (Kx := K') (Pk := P') (R := 1)
    one_pos hCR (mul_nonneg hm.le hS)
    (mul_nonneg hm.le hA) (mul_nonneg hm.le hB) ht
    (hcc.mul hKc) (hcc.mul hPc) (habs K A hKb) hcol' (habs P B hPb)
    (fun z y => by simp [P', hself]) hcore' hsrc s hs z y
  change |c z y * P s z y| ≤ _ at hb
  rw [abs_mul, abs_of_pos (hc z y), div_one] at hb
  refine le_of_mul_le_mul_left ?_ (hc z y)
  convert hb using 1
  calc
    _ = (c z y * w z * w y) * S * Real.exp (4 * CR * T) := by ring
    _ = _ := by rw [hcan]

#print axioms zsr_duration_gronwall

end RieszChaos.ProofsB
