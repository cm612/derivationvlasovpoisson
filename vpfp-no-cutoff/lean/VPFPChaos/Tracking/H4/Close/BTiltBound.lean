module

public import VPFPChaos.Tracking.Core.Unique.Bound
public import VPFPChaos.Tracking.A4.KernelBounds
public import VPFPChaos.Tracking.BackwardRefData
public import VPFPChaos.Tracking.F1.InitFacts
public import VPFPChaos.Tracking.H4.Close.BTilt

/-!
# Uniform bound on the tilt exponent

`|α (u(s,z) - m_t)| ≤ 2 (C + C')` for all `s ∈ [0,t]`, `z`, where `C` is the backward bound
`trkC_backward_bound` and `C'` the kernel bound `trkA4_Ja_bound`. The constant does not depend
on `N`, `T`, the data or `α`, because `|α| ≤ a²` and `a^{-2} a² = 1`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface VPFPChaos.Tracking.S2
open VPFPChaos.Tracking.Core VPFPChaos.Tracking.A4 VPFPChaos.Tracking.P3
open VPFPChaos.Tracking.F1
open scoped NNReal ENNReal

/-- `a = (L²/N)^{1/3}` is positive for `N ≥ 1`. -/
theorem trkH4b_a_pos {N : ℕ} (hN : 1 ≤ N) : 0 < trkH4_a N := by
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)
    linarith
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hL : 0 < trkH4_L N := by
    unfold trkH4_L
    apply Real.log_pos
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  unfold trkH4_a
  apply Real.rpow_pos_of_pos
  exact div_pos (pow_pos hL 2) hN'

/-- Uniform bound on the tilt exponent `α (u(s,z) - m_t)`. -/
theorem trkH4b_tilt_bound {φ : Pos → ℝ} (hφ : trkP3_Mollifier φ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {T C₀ m κ ν C₀' : ℝ} {N : ℕ} {fIn : Phase → ℝ}
      {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
      {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
      {t : ℝ} {mfun : ℝ → ℝ} {α : ℝ} {y0 : Pos} {jc0 : Fin 3},
      1 ≤ N → 0 < T → 0 ≤ ν → ν ≤ 1 → trkP3_RefData T C₀ m κ ν C₀' N fIn W E γ →
      t ∈ Icc (0 : ℝ) T → trkH4_Backward ν t E u Gfun →
      (∀ z : Phase, u t z = trkH4_Ja φ (trkH4_a N) y0 z.1 jc0) →
      (∀ r ∈ Icc (0 : ℝ) T, mfun r = trkH4_m φ (trkH4_a N) fIn W γ r y0 jc0) →
      (α = 0 ∨ α = (trkH4_a N) ^ 2 ∨ α = -((trkH4_a N) ^ 2)) →
      ∀ s ∈ Icc (0 : ℝ) t, ∀ z : Phase, |α * (u s z - mfun t)| ≤ L := by
  obtain ⟨C, hC0, hCb⟩ := trkC_backward_bound hφ
  obtain ⟨C', hC0', hCA⟩ := trkA4_Ja_bound (trkP3_mollifier_toA4 hφ)
  refine ⟨2 * (C + C'), by linarith, ?_⟩
  intro T C₀ m κ ν C₀' N fIn W E γ u Gfun t mfun α y0 jc0 hN hT hν0 hν1 hRef ht hB hu hm hα
    s hs z
  have ha : 0 < trkH4_a N := trkH4b_a_pos hN
  have hA2 : 0 < (trkH4_a N) ^ 2 := by positivity
  have hrpow : (trkH4_a N) ^ (-(2 : ℝ)) = ((trkH4_a N) ^ 2)⁻¹ := by
    rw [Real.rpow_neg ha.le, Real.rpow_two]
  have hRnn : 0 ≤ (trkH4_a N) ^ (-(2 : ℝ)) := Real.rpow_nonneg ha.le _
  have hRa : (trkH4_a N) ^ (-(2 : ℝ)) * (trkH4_a N) ^ 2 = 1 := by
    rw [hrpow]
    exact inv_mul_cancel₀ hA2.ne'
  -- the backward bound for `u`
  have hField : trkS2_FieldData T C₀ E :=
    { bounded := fun t ht x => hRef.field_le t ht x
      lip := fun t ht x y => hRef.field_lip t ht x y
      cont := fun t _ => hRef.E_smooth.continuous.comp (continuous_const.prodMk continuous_id)
      meas := fun x =>
        (hRef.E_smooth.continuous.comp (continuous_id.prodMk continuous_const)).measurable }
  have hterm : ∀ z : Phase, u t z = trkP3_Ja φ (trkH4_a N) y0 z.1 jc0 := fun z => hu z
  have hu_bd : |u s z| ≤ C * (trkH4_a N) ^ (-(2 : ℝ)) :=
    hCb T C₀ ν E hT hν0 hν1 hField hRef.E_smooth hRef.E_deriv_bounded W hRef.wiener t ht u Gfun
      hB (trkH4_a N) ha y0 jc0 hterm s hs z
  -- the bound for `m_t`: a probability average of `J_a`
  have hmt : mfun t = trkH4_m φ (trkH4_a N) fIn W γ t y0 jc0 := hm t ht
  have : IsProbabilityMeasure (oneLaw fIn W) := by
    unfold oneLaw
    have : IsProbabilityMeasure (initialMeasure fIn) := trkF1_initialMeasure_isProb hRef.mass
    have : IsProbabilityMeasure W := hRef.wiener.isProbabilityMeasure
    infer_instance
  have hfm : AEMeasurable (fun p : Phase × C(ℝ≥0, Pos) => (γ p t).1) (oneLaw fIn W) :=
    measurable_fst.comp_aemeasurable (hRef.aemeasurable t ht)
  have hrho : IsProbabilityMeasure (trkH4_rho fIn W γ t) := by
    unfold trkH4_rho
    exact (Measure.isProbabilityMeasure_map_iff hfm).mpr inferInstance
  have hm_bd : |mfun t| ≤ C' * (trkH4_a N) ^ (-(2 : ℝ)) := by
    rw [hmt]
    unfold trkH4_m
    have hpt : ∀ᵐ x ∂(trkH4_rho fIn W γ t),
        ‖trkH4_Ja φ (trkH4_a N) y0 x jc0‖ ≤ C' * (trkH4_a N) ^ (-(2 : ℝ)) :=
      Filter.Eventually.of_forall (fun x => hCA (trkH4_a N) ha y0 x jc0)
    have h := norm_integral_le_of_norm_le_const hpt
    simpa [Real.norm_eq_abs] using h
  -- combine: `|α| ≤ a²` and `a² · a^{-2} = 1`
  have hαabs : |α| ≤ (trkH4_a N) ^ 2 := by
    rcases hα with h | h | h <;> simp [h, abs_of_pos hA2, hA2.le]
  have hu' : |u s z| ≤ (C + C') * (trkH4_a N) ^ (-(2 : ℝ)) :=
    hu_bd.trans (mul_le_mul_of_nonneg_right (by linarith) hRnn)
  have hm' : |mfun t| ≤ (C + C') * (trkH4_a N) ^ (-(2 : ℝ)) :=
    hm_bd.trans (mul_le_mul_of_nonneg_right (by linarith) hRnn)
  have h1 : |u s z - mfun t| ≤ 2 * (C + C') * (trkH4_a N) ^ (-(2 : ℝ)) := by
    have := abs_sub (u s z) (mfun t)
    linarith
  calc |α * (u s z - mfun t)| = |α| * |u s z - mfun t| := abs_mul _ _
    _ ≤ (trkH4_a N) ^ 2 * (2 * (C + C') * (trkH4_a N) ^ (-(2 : ℝ))) :=
      mul_le_mul hαabs h1 (abs_nonneg _) hA2.le
    _ = 2 * (C + C') := by linear_combination (2 * (C + C')) * hRa

end VPFPChaos.Tracking.H4.Close
