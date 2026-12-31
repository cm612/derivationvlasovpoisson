module

public import VPFPChaos.Tracking.Interface.X2
public import Mathlib.Analysis.MeanInequalitiesPow

/-!
# X2: algebraic reduction of the `D_*` moment bound

`trkX2_D` is the sum of six nonnegative terms: `1 + Z_*`, the maximal component size,
the maximal row, the maximal reference speed, the maximal martingale of `sqrt(H_J)`
before the `R/4` stop, and the maximal martingale of `sqrt(1 + E)` up to `T`.

This file proves:

* the pointwise `r`-power sum bound `(∑ f_i)^r ≤ C^r ∑ f_i^r` for `r ≥ 1` in `ℝ≥0∞`;
* the `L^r` bound of a function dominated almost everywhere by a measurable majorant;
* an assembly theorem: measurable majorants of the six summands with `L^r` budgets `B i`
  give `lpNorm r (trkX2_D) ≤ ofReal (6 * ∑ B i)`;
* the packaged form when each budget is `C i * L` with `L ≥ 1`.

Measurability of `trkX2_D` is never required: `lpNorm` is a lower Lebesgue integral,
so almost-everywhere domination by measurable functions suffices.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- For `r ≥ 1` and a finite index set, `(∑ f_i)^r ≤ card^r ∑ f_i^r` in `ℝ≥0∞`. -/
lemma trkX2_rpow_sum_le_card {ι : Type*} (s : Finset ι) (f : ι → ℝ≥0∞)
    {r : ℝ} (hr : 1 ≤ r) :
    (∑ i ∈ s, f i) ^ r ≤ (s.card : ℝ≥0∞) ^ r * (∑ i ∈ s, f i ^ r) := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · have hrpos : 0 < r := by linarith
    simp [ENNReal.zero_rpow_of_pos hrpos]
  have hcard_ne : (s.card : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr hne
  have hcard_top : (s.card : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  set C : ℝ≥0∞ := (s.card : ℝ≥0∞)
  have hw : ∑ _i ∈ s, C⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    exact ENNReal.mul_inv_cancel hcard_ne hcard_top
  have h := ENNReal.rpow_arith_mean_le_arith_mean_rpow (s := s)
    (w := fun _ => C⁻¹) (z := fun i => C * f i) hw hr
  have hL : (∑ i ∈ s, C⁻¹ * (C * f i)) = ∑ i ∈ s, f i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [← mul_assoc, ENNReal.inv_mul_cancel hcard_ne hcard_top, one_mul]
  rw [hL] at h
  refine h.trans ?_
  have hC1 : (1 : ℝ≥0∞) ≤ C := by
    have hnat : (1 : ℕ) ≤ s.card := Finset.one_le_card.mpr hne
    have hcast : ((1 : ℕ) : ℝ≥0∞) ≤ (s.card : ℝ≥0∞) := Nat.cast_le.mpr hnat
    simpa [C] using hcast
  have hinv : C⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr hC1
  calc (∑ i ∈ s, C⁻¹ * (C * f i) ^ r)
      = (∑ i ∈ s, C⁻¹ * (C ^ r * f i ^ r)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ENNReal.mul_rpow_of_nonneg _ _ (by linarith : (0 : ℝ) ≤ r)]
    _ = C⁻¹ * C ^ r * (∑ i ∈ s, f i ^ r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
    _ ≤ C ^ r * (∑ i ∈ s, f i ^ r) := by
        have h1 : C⁻¹ * C ^ r ≤ C ^ r := by
          calc C⁻¹ * C ^ r ≤ 1 * C ^ r :=
                mul_le_mul_of_nonneg_right hinv (by simp : (0 : ℝ≥0∞) ≤ _)
            _ = C ^ r := one_mul _
        exact mul_le_mul_of_nonneg_right h1 (by simp : (0 : ℝ≥0∞) ≤ _)

/-- `lpNorm` of a function dominated almost everywhere by a measurable majorant. -/
lemma trkX2_lpNorm_le_of_majorant {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {r : ℝ} (hr : 1 ≤ r) {f g : Ω → ℝ≥0∞} (_hg : Measurable g)
    (hmaj : f ≤ᵐ[P] g) {B : ℝ} (hB : 0 ≤ B)
    (hint : ∫⁻ ω, g ω ^ r ∂P ≤ ENNReal.ofReal (B ^ r)) :
    lpNorm P r f ≤ ENNReal.ofReal B := by
  have hr0 : 0 ≤ r := by linarith
  have hfin : ∫⁻ ω, f ω ^ r ∂P ≤ ENNReal.ofReal (B ^ r) := by
    refine (lintegral_mono_ae ?_).trans hint
    filter_upwards [hmaj] with ω hω
    exact ENNReal.rpow_le_rpow hω hr0
  have hpow : lpNorm P r f ≤ ENNReal.ofReal (B ^ r) ^ (1 / r) := by
    unfold lpNorm
    exact ENNReal.rpow_le_rpow hfin (by positivity)
  refine hpow.trans ?_
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    have hrpos : 0 < r := by linarith
    rw [Real.zero_rpow hrpos.ne', ENNReal.ofReal_zero,
      ENNReal.zero_rpow_of_pos (by positivity : (0 : ℝ) < 1 / r)]
  · rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hBpos r)]
    rw [← Real.rpow_mul hB]
    have hmul : r * (1 / r) = 1 := by field_simp
    rw [hmul, Real.rpow_one]

/-- **Assembly theorem for `D_*`.** If `trkX2_D` is dominated almost everywhere by a sum
of six measurable functions `g : Fin 6 → Ω → ℝ≥0∞`, each with `r`-th moment budget
`B i ^ r`, then `||D_*||_{L^r} ≤ 6 ∑ B i`. -/
theorem trkX2_lpNorm_D_le_of_majorants {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {c T ν : ℝ}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config N × Noise N → ℝ → Config N} {r : ℝ} (hr : 1 ≤ r)
    {g : Fin 6 → Config N × Noise N → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_D c T N ν γ Z ω ≤ ∑ i : Fin 6, g i ω)
    {B : Fin 6 → ℝ} (hB : ∀ i, 0 ≤ B i)
    (hint : ∀ i : Fin 6,
      ∫⁻ ω, (g i ω) ^ r ∂(sampleLaw N fIn W) ≤ ENNReal.ofReal (B i ^ r)) :
    lpNorm (sampleLaw N fIn W) r (trkX2_D c T N ν γ Z)
      ≤ ENNReal.ofReal (6 * ∑ i : Fin 6, B i) := by
  have hr0 : 0 ≤ r := by linarith
  set P : Measure (Config N × Noise N) := sampleLaw N fIn W
  have hstep1 : lpNorm P r (trkX2_D c T N ν γ Z)
      ≤ lpNorm P r (fun ω => ∑ i : Fin 6, g i ω) := by
    unfold lpNorm
    refine ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
    filter_upwards [hmaj] with ω hω
    exact ENNReal.rpow_le_rpow hω hr0
  have h6ne : (6 : ℝ≥0∞) ^ r ≠ ⊤ :=
    ENNReal.rpow_ne_top_of_nonneg (by linarith) (by norm_num)
  have hint2 : ∫⁻ ω, (∑ i : Fin 6, g i ω) ^ r ∂P
      ≤ ENNReal.ofReal ((6 * ∑ i : Fin 6, B i) ^ r) := by
    have hpt : ∀ ω, (∑ i : Fin 6, g i ω) ^ r
        ≤ (6 : ℝ≥0∞) ^ r * (∑ i : Fin 6, g i ω ^ r) := by
      intro ω
      have h := trkX2_rpow_sum_le_card (Finset.univ : Finset (Fin 6))
        (fun i => g i ω) hr
      simpa using h
    calc ∫⁻ ω, (∑ i : Fin 6, g i ω) ^ r ∂P
        ≤ ∫⁻ ω, (6 : ℝ≥0∞) ^ r * (∑ i : Fin 6, g i ω ^ r) ∂P :=
          lintegral_mono hpt
      _ = (6 : ℝ≥0∞) ^ r * (∫⁻ ω, ∑ i : Fin 6, g i ω ^ r ∂P) :=
          lintegral_const_mul' _ _ h6ne
      _ = (6 : ℝ≥0∞) ^ r * (∑ i : Fin 6, ∫⁻ ω, g i ω ^ r ∂P) := by
          rw [lintegral_finsetSum]
          intro i _
          exact (hg i).pow_const r
      _ ≤ (6 : ℝ≥0∞) ^ r * (∑ i : Fin 6, ENNReal.ofReal (B i ^ r)) := by
          gcongr with i
          exact hint i
      _ ≤ ENNReal.ofReal ((6 * ∑ i : Fin 6, B i) ^ r) := by
          have h6 : (6 : ℝ≥0∞) ^ r = ENNReal.ofReal ((6 : ℝ) ^ r) := by
            have h := ENNReal.ofReal_rpow_of_nonneg (x := (6 : ℝ)) (p := r)
              (by norm_num) (by linarith)
            have h6eq : ENNReal.ofReal (6 : ℝ) = (6 : ℝ≥0∞) := ENNReal.ofReal_natCast 6
            rwa [h6eq] at h
          rw [h6]
          have hsumB : (∑ i : Fin 6, ENNReal.ofReal (B i ^ r))
              = ENNReal.ofReal (∑ i : Fin 6, B i ^ r) := by
            rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Real.rpow_nonneg (hB i) r)]
          rw [hsumB, ← ENNReal.ofReal_mul (by positivity)]
          apply ENNReal.ofReal_le_ofReal
          have hsumBnn : 0 ≤ ∑ i : Fin 6, B i :=
            Finset.sum_nonneg fun i _ => hB i
          calc (6 : ℝ) ^ r * (∑ i : Fin 6, B i ^ r)
              ≤ (6 : ℝ) ^ r * ((∑ i : Fin 6, B i) ^ r) := by
                gcongr
                exact Real.sum_rpow_le_rpow_sum (s := Finset.univ) (fun i _ => hB i) hr
            _ = (6 * ∑ i : Fin 6, B i) ^ r := by
                rw [Real.mul_rpow (by norm_num) hsumBnn]
  have hBsum : 0 ≤ 6 * ∑ i : Fin 6, B i := by
    have := Finset.sum_nonneg (fun i (_ : i ∈ (Finset.univ : Finset (Fin 6))) => hB i)
    positivity
  have hstep2 : lpNorm P r (fun ω => ∑ i : Fin 6, g i ω)
      ≤ ENNReal.ofReal (6 * ∑ i : Fin 6, B i) := by
    unfold lpNorm
    have h := ENNReal.rpow_le_rpow hint2 (by positivity : 0 ≤ (1 : ℝ) / r)
    refine h.trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg (by positivity : 0 ≤ (6 * ∑ i : Fin 6, B i) ^ r)
      (by positivity)]
    congr 1
    rw [← Real.rpow_mul hBsum]
    have hmul : r * (1 / r) = 1 := by field_simp
    rw [hmul, Real.rpow_one]
  exact hstep1.trans hstep2

/-- Packaged form: if each of the six summands has an `L^r` bound `C_i * L` with `L ≥ 1`,
then so does `D_*`, with constant `6 * ∑ C_i`. -/
theorem trkX2_lpNorm_D_le_of_components {N : ℕ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {c T ν : ℝ}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    {Z : Config N × Noise N → ℝ → Config N} {r : ℝ} (hr : 1 ≤ r)
    {g : Fin 6 → Config N × Noise N → ℝ≥0∞} (hg : ∀ i, Measurable (g i))
    (hmaj : ∀ᵐ ω ∂(sampleLaw N fIn W),
      trkX2_D c T N ν γ Z ω ≤ ∑ i : Fin 6, g i ω)
    {C : Fin 6 → ℝ} (hC : ∀ i, 0 ≤ C i) {L : ℝ} (hL : 1 ≤ L)
    (hint : ∀ i : Fin 6,
      ∫⁻ ω, (g i ω) ^ r ∂(sampleLaw N fIn W) ≤ ENNReal.ofReal ((C i * L) ^ r)) :
    lpNorm (sampleLaw N fIn W) r (trkX2_D c T N ν γ Z)
      ≤ ENNReal.ofReal (6 * (∑ i : Fin 6, C i) * L) := by
  have hB : ∀ i : Fin 6, 0 ≤ C i * L := fun i => mul_nonneg (hC i) (by linarith)
  have h := trkX2_lpNorm_D_le_of_majorants hr hg hmaj hB hint
  refine h.trans (le_of_eq ?_)
  rw [← Finset.sum_mul]
  ring

end VPFPChaos.Tracking.X2
