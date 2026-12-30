module

public import RieszChaos.ProofsB.Lead.SplRep
public import RieszChaos.ProofsB.Lead.SfnF

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

noncomputable def splCg (B F : ℝ) : ℝ :=
  (B * (1 + 0)) ^ 2 * (F * (72 * Real.pi) + 2 * (F * (4 * Real.pi) + 1) + 1)

noncomputable def splC1 (B F : ℝ) : ℝ := splCg B F + 1

noncomputable def splK0 (B F : ℝ) : ℝ :=
  (B * (8 * Real.pi * F + 1)) ^ 2 + 32 * Real.pi * F * (splC1 B F) ^ 3

lemma spl_splC1_pos {B F : ℝ} (hF0 : 0 ≤ F) : 0 < splC1 B F := by
  have h1 := mul_nonneg hF0 (by positivity : (0:ℝ) ≤ 72 * Real.pi)
  have h2 := mul_nonneg hF0 (by positivity : (0:ℝ) ≤ 4 * Real.pi)
  have h0 : 0 ≤ splCg B F := by
    unfold splCg
    exact mul_nonneg (sq_nonneg _) (by linarith)
  unfold splC1
  linarith

lemma spl_splK0_nonneg {B F : ℝ} (hF0 : 0 ≤ F) : 0 ≤ splK0 B F := by
  unfold splK0
  have hC := spl_splC1_pos (B := B) hF0
  have h1 := mul_nonneg (mul_nonneg (by positivity : (0:ℝ) ≤ 32 * Real.pi) hF0)
    (pow_nonneg hC.le 3)
  exact add_nonneg (sq_nonneg _) h1

lemma spl_cr_nonneg {B F : ℝ} (hB0 : 0 ≤ B) (hF0 : 0 ≤ F) : 0 ≤ B * (8 * Real.pi * F + 1) := by
  have h1 := mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 8) Real.pi_pos.le) hF0
  exact mul_nonneg hB0 (by linarith)

/-- Schatten-4 bound of the difference of two regularised pulled-back operators. -/
theorem spl_diff_S4 {T0 t : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hf : SoftProfileCoulomb T0 f) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hfr : IsSoftVlasovFrameOn T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (ht : t ∈ softTimeInterval T0)
    [IsProbabilityMeasure (vlasovMeasure f 0)] [IsProbabilityMeasure (vlasovMeasure f t)]
    {F B : ℝ} (hF : ∀ x : Pos, |spatialDensity f t x| ≤ F) (hB0 : 0 ≤ B)
    (hBd : ∀ d δ : ℝ, 0 < d → d ≤ δ → ∀ w p : Phase,
      |regularisedLinearisedKernel 2 χ d f t w p - regularisedLinearisedKernel 2 χ δ f t w p| ≤
        B * ((Metric.ball (0 : Pos) (2 * δ)).indicator (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
          (w.1 - p.1) + δ))
    {d δ M1 M2 : ℝ} (hd : 0 < d) (hdδ : d ≤ δ) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hsmall : splC1 B F * δ ≤ 1 / 2)
    {T1 T2 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)}
    (hT1 : RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ d f Φ t) T1)
    (hT2 : RepresentsIntegralOperator (regularisedPulledBackKernel 2 χ δ f Φ t) T2)
    (b1 : ∀ z z' : Phase, |regularisedPulledBackKernel 2 χ d f Φ t z z'| ≤ M1)
    (b2 : ∀ z z' : Phase, |regularisedPulledBackKernel 2 χ δ f Φ t z z'| ≤ M2) :
    ∃ h : IsSchatten4 (T1 - T2), schatten4Norm (T1 - T2) h ^ 2 ≤ Real.sqrt (splK0 B F * δ) := by
  have hF0 : 0 ≤ F := (abs_nonneg _).trans (hF 0)
  have mD := ecm1_reg_pulled_measurable hf hΦ hT0 hχ hd ht
  have mδ := ecm1_reg_pulled_measurable hf hΦ hT0 hχ hδ ht
  have hrep' : RepresentsIntegralOperator
      (fun z z' : Phase => splDiff χ f d δ t (Φ t 0 z) (Φ t 0 z')) (T1 - T2) :=
    spl_rep_sub mD mδ b1 b2 hT1 hT2
  have hLmR : Measurable (fun q : Phase × Phase => splDiff χ f d δ t q.1 q.2) := by
    have m1 := measurable_regularisedLinearisedKernel_soft (χ := χ) hχ hf ht hd.le
    have m2 := measurable_regularisedLinearisedKernel_soft (χ := χ) hχ hf ht hδ.le
    exact m1.sub m2
  have hL : ∀ w p : Phase, |splDiff χ f d δ t w p| ≤
      B * ((Metric.ball (0 : Pos) (2 * δ)).indicator (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
        (w.1 - p.1) + δ) :=
    fun w p => hBd d δ hd hdδ w p
  obtain ⟨hrow_col, hrow⟩ := spl_row_col hf ht hF hB0 hδ (splDiff χ f d δ t) hL
  have hL2 : ∀ w p : Phase, |splDiff χ f d δ t w p| ≤
      (B * (1 + 0)) * (‖w.1 - p.1‖ ^ (-(2 : ℝ)) + 1) := by
    intro w p
    refine (hL w p).trans ?_
    have hind : (Metric.ball (0 : Pos) (2 * δ)).indicator (fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
        (w.1 - p.1) ≤ ‖w.1 - p.1‖ ^ (-(2 : ℝ)) :=
      (Set.indicator_le_self' (s := Metric.ball (0 : Pos) (2 * δ))
        (f := fun u : Pos => ‖u‖ ^ (-(2 : ℝ)))
        (fun x _ => Real.rpow_nonneg (norm_nonneg x) _)) (w.1 - p.1)
    have e : B * (1 + 0) = B := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (by linarith) hB0
  have hsfn : ∀ᵐ p ∂((vlasovMeasure f t).prod (vlasovMeasure f t)),
      (∫⁻ w, ‖splDiff χ f d δ t w p.1 * splDiff χ f d δ t w p.2‖ₑ ∂(vlasovMeasure f t)) ≤
        ENNReal.ofReal (schatten4PhysMajorant
          ((B * (1 + 0)) ^ 2 * (F * (72 * Real.pi) + 2 * (F * (4 * Real.pi) + 1) + 1))
          p.1 p.2) :=
    sfn_comp_generic hf ht hF0 le_rfl hB0 hF (splDiff χ f d δ t) hL2
  have hcomp : ∀ᵐ z ∂((vlasovMeasure f t).prod (vlasovMeasure f t)),
      (∫⁻ w, ‖splDiff χ f d δ t w z.1‖ₑ * ‖splDiff χ f d δ t w z.2‖ₑ ∂(vlasovMeasure f t)) ≤
        ENNReal.ofReal (splC1 B F * (1 + ‖z.1.1 - z.2.1‖ ^ (-(1 : ℝ)))) := by
    filter_upwards [hsfn] with z hz
    have e : (∫⁻ w, ‖splDiff χ f d δ t w z.1‖ₑ * ‖splDiff χ f d δ t w z.2‖ₑ
        ∂(vlasovMeasure f t)) =
        ∫⁻ w, ‖splDiff χ f d δ t w z.1 * splDiff χ f d δ t w z.2‖ₑ ∂(vlasovMeasure f t) :=
      lintegral_congr fun w => by rw [enorm_mul]
    rw [e]
    refine hz.trans (ENNReal.ofReal_le_ofReal ?_)
    unfold schatten4PhysMajorant position splC1 splCg
    have hnn : 0 ≤ 1 + ‖z.1.1 - z.2.1‖ ^ (-(1 : ℝ)) := by
      have := Real.rpow_nonneg (norm_nonneg (z.1.1 - z.2.1)) (-(1 : ℝ))
      linarith
    have hC : (B * (1 + 0)) ^ 2 * (F * (72 * Real.pi) + 2 * (F * (4 * Real.pi) + 1) + 1) ≤
        (B * (1 + 0)) ^ 2 * (F * (72 * Real.pi) + 2 * (F * (4 * Real.pi) + 1) + 1) + 1 := by
      linarith
    exact mul_le_mul_of_nonneg_right hC hnn
  have hmeas : Measurable (fun q : Phase × Phase => ‖splDiff χ f d δ t q.1 q.2‖ₑ) :=
    hLmR.enorm
  have hcr := spl_cr_nonneg hB0 hF0
  obtain ⟨A, hAm, hA0, hAc, hA2⟩ := spl_L2 hf ht hF hδ (spl_splC1_pos (B := B) hF0)
    hsmall hcr (splDiff χ f d δ t) hmeas hrow hcomp
  have hX : 0 ≤ splK0 B F * δ := mul_nonneg (spl_splK0_nonneg hF0) hδ.le
  obtain ⟨h4, h2⟩ := spl_S4_transport hfr ht (Lk := splDiff χ f d δ t) hLmR hrow hrow_col
    hAm hA0 hAc hX hA2 hrep'
  exact ⟨h4, h2⟩

lemma spl_root_quarter {s K δ : ℝ} (hs0 : 0 ≤ s) (hK : 0 ≤ K) (hδ : 0 ≤ δ)
    (h : s ^ 2 ≤ Real.sqrt (K * δ)) : s ≤ K ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := by
  have hX : 0 ≤ K * δ := mul_nonneg hK hδ
  have h4 : s ^ 4 ≤ K * δ := by
    have := mul_le_mul h h (sq_nonneg s) (Real.sqrt_nonneg _)
    rw [Real.mul_self_sqrt hX] at this
    nlinarith [this]
  have e : s = (s ^ 4) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hs0]
    norm_num
  calc s = (s ^ 4) ^ ((1 : ℝ) / 4) := e
    _ ≤ (K * δ) ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
    _ = K ^ ((1 : ℝ) / 4) * δ ^ ((1 : ℝ) / 4) := Real.mul_rpow hK hδ

noncomputable def splD0 (B F : ℝ) : ℝ := (1 / (2 * splC1 B F)) ^ ((1 : ℝ) / 4)

noncomputable def splConst (B F Cs : ℝ) : ℝ :=
  (splK0 B F) ^ ((1 : ℝ) / 4) + Cs / splD0 B F

end RieszChaos.ProofsB
