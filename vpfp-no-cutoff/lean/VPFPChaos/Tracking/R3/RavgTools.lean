module

public import VPFPChaos.Tracking.R3.AvgMinkowski
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Block R3: elementary properties of the real normalized `ℓᵖ` norm

Boundedness, measurability and the real Minkowski inequality for set integrals of the
real normalized `ℓᵖ` norm `trkR3_ravg`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- A vector bounded by a nonnegative constant has normalized `ℓᵖ` norm at most that constant. -/
lemma trkR3_ravg_le_const {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 0 < p)
    {f : Fin N → ℝ} (hf_nn : ∀ i, 0 ≤ f i) {C : ℝ} (hC : 0 ≤ C)
    (hfC : ∀ i, f i ≤ C) :
    trkR3_ravg N p f ≤ C := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum : (∑ i : Fin N, |f i| ^ p) ≤ ∑ i : Fin N, C ^ p := by
    refine Finset.sum_le_sum fun i _ => ?_
    rw [abs_of_nonneg (hf_nn i)]
    exact Real.rpow_le_rpow (hf_nn i) (hfC i) hp.le
  have hsumC : (∑ i : Fin N, C ^ p) = (N : ℝ) * C ^ p := by
    simp
  have hle : (N : ℝ)⁻¹ * (∑ i : Fin N, |f i| ^ p) ≤ C ^ p := by
    calc (N : ℝ)⁻¹ * (∑ i : Fin N, |f i| ^ p)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ) * C ^ p) := by
          rw [← hsumC]
          exact mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C ^ p := by field_simp [hNpos.ne']
  have hbase_nn : 0 ≤ (N : ℝ)⁻¹ * (∑ i : Fin N, |f i| ^ p) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _)
  have hCp_nn : 0 ≤ C ^ p := Real.rpow_nonneg hC _
  have hroot := Real.rpow_le_rpow hbase_nn hle (by positivity : 0 ≤ 1 / p)
  unfold trkR3_ravg
  calc ((N : ℝ)⁻¹ * (∑ i : Fin N, |f i| ^ p)) ^ (1 / p)
      ≤ (C ^ p) ^ (1 / p) := hroot
    _ = C := by
        rw [← Real.rpow_mul hC, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Measurability of the real normalized `ℓᵖ` norm of a measurable nonnegative family. -/
lemma trkR3_ravg_measurable {N : ℕ} {p : ℝ} (hp : 0 < p)
    {α : Type} [MeasurableSpace α] {f : Fin N → α → ℝ}
    (hf : ∀ i, Measurable (f i)) (hf_nn : ∀ i r, 0 ≤ f i r) :
    Measurable (fun r => trkR3_ravg N p (fun i => f i r)) := by
  have hfun : (fun r => trkR3_ravg N p (fun i => f i r)) =
      fun r => ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i r) ^ p) ^ (1 / p) := by
    funext r
    exact trkR3_ravg_nonneg_vec hp (fun i => hf_nn i r)
  rw [hfun]
  have hsum : Measurable (fun r => ∑ i : Fin N, (f i r) ^ p) := by
    refine Finset.measurable_sum (s := Finset.univ) (fun i _ => ?_)
    exact (hf i).pow_const p
  have hcont : Continuous (fun x : ℝ => x ^ (1 / p)) :=
    Real.continuous_rpow_const (by positivity)
  exact hcont.measurable.comp (measurable_const.mul hsum)

/-- Real Minkowski inequality for the normalized `ℓᵖ` norm of a set integral. -/
lemma trkR3_ravg_integral_le {N : ℕ} (hN : 1 ≤ N) {p : ℝ} (hp : 1 ≤ p)
    {s : Set ℝ} {f : Fin N → ℝ → ℝ}
    (hf_meas : ∀ i, Measurable (f i)) (hf_nn : ∀ i r, 0 ≤ f i r)
    (hf_int : ∀ i, IntegrableOn (f i) s volume)
    (hD_int : IntegrableOn (fun r => trkR3_ravg N p (fun i => f i r)) s volume) :
    trkR3_ravg N p (fun i => ∫ r in s, f i r) ≤
      ∫ r in s, trkR3_ravg N p (fun i => f i r) := by
  have hp0 : 0 < p := lt_of_lt_of_le zero_lt_one hp
  let g : Fin N → ℝ → ℝ≥0∞ := fun i r => ENNReal.ofReal (f i r)
  have hg_meas : ∀ i, Measurable (g i) := fun i => (hf_meas i).ennreal_ofReal
  have hF : Measurable (Function.uncurry g) := trkR3_measurable_uncurry_fin hg_meas
  have hmink := trkR3_avgNorm_lintegral_le (N := N) (p := p) hp
    (α := ℝ) (ν := volume.restrict s) hF
  have hL : avgNorm p (fun i : Fin N => ∫⁻ r, g i r ∂(volume.restrict s)) =
      ENNReal.ofReal (trkR3_ravg N p (fun i => ∫ r in s, f i r)) := by
    have hconv : ∀ i : Fin N, (∫⁻ r, g i r ∂(volume.restrict s)) =
        ENNReal.ofReal (∫ r in s, f i r) := by
      intro i
      exact (ofReal_integral_eq_lintegral_ofReal (hf_int i)
        (Filter.Eventually.of_forall (fun r => hf_nn i r))).symm
    simp_rw [hconv]
    exact trkR3_ravg_eq_ofReal hN hp0 (fun i => ∫ r in s, f i r)
      (fun i => setIntegral_nonneg_of_ae (Filter.Eventually.of_forall
        (fun r => hf_nn i r)))
  have hR : (∫⁻ r, avgNorm p (fun i : Fin N => g i r) ∂(volume.restrict s)) =
      ENNReal.ofReal (∫ r in s, trkR3_ravg N p (fun i => f i r)) := by
    have hpt : (fun r => avgNorm p (fun i : Fin N => g i r)) =
        fun r => ENNReal.ofReal (trkR3_ravg N p (fun i => f i r)) := by
      funext r
      exact trkR3_ravg_eq_ofReal hN hp0 (fun i => f i r)
        (fun i => hf_nn i r)
    rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hD_int
      (Filter.Eventually.of_forall
        (fun r => trkR3_ravg_nonneg N p (fun i => f i r)))).symm
  rw [hL, hR] at hmink
  exact (ENNReal.ofReal_le_ofReal_iff
    (setIntegral_nonneg_of_ae (Filter.Eventually.of_forall
      (fun r => trkR3_ravg_nonneg N p (fun i => f i r))))).mp hmink

/-- Positive homogeneity of the real normalized `ℓᵖ` norm. -/
lemma trkR3_ravg_mul_const {N : ℕ} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c)
    (f : Fin N → ℝ) :
    trkR3_ravg N p (fun i => c * f i) = c * trkR3_ravg N p f := by
  unfold trkR3_ravg
  have hpow : ∀ i : Fin N, |c * f i| ^ p = c ^ p * |f i| ^ p := by
    intro i
    rw [abs_mul, abs_of_nonneg hc, Real.mul_rpow hc (abs_nonneg _)]
  simp_rw [hpow, ← Finset.mul_sum]
  have hsum_nn : 0 ≤ ∑ i : Fin N, |f i| ^ p :=
    Finset.sum_nonneg fun i _ => Real.rpow_nonneg (abs_nonneg _) _
  have hfac : (N : ℝ)⁻¹ * (c ^ p * ∑ i : Fin N, |f i| ^ p) =
      c ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N, |f i| ^ p) := by ring
  have hS_nn : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, |f i| ^ p :=
    mul_nonneg (by positivity) hsum_nn
  rw [hfac, Real.mul_rpow (Real.rpow_nonneg hc _) hS_nn]
  have hcp : (c ^ p) ^ (1 / p) = c := by
    rw [← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]
  rw [hcp]

end VPFPChaos.Tracking.R3
