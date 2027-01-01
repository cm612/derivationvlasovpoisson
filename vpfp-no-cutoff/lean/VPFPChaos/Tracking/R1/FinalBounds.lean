module

public import VPFPChaos.Tracking.R1.FinalAux
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block R1: averaged norm estimates

This file proves the elementary normalized `ℓ^p` bounds used in the final
assembly of `trkR1Sample`: homogeneity of `avgNorm` on nonnegative real
sequences, the geometric force error bound in terms of `trkR1U`, and the
degenerate collision case where `trkR1B` is infinite.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R1

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

open VPFPChaos.Tracking.Interface

/-- Homogeneity of `avgNorm` for a nonnegative real sequence multiplied by a
nonnegative scalar. -/
lemma trkR1_avgNorm_ofReal_mul_const {N : ℕ} (hN : 1 ≤ N) {p c : ℝ} (hp : 0 < p)
    (hc : 0 ≤ c) (f : Fin N → ℝ) (hf : ∀ i, 0 ≤ f i) :
    avgNorm p (fun i => ENNReal.ofReal (c * f i)) =
      ENNReal.ofReal c * avgNorm p (fun i => ENNReal.ofReal (f i)) := by
  rw [trkR1_avgNorm_ofReal hN hp.le _ (fun i => mul_nonneg hc (hf i)),
    trkR1_avgNorm_ofReal hN hp.le _ hf]
  rw [← ENNReal.ofReal_mul hc]
  congr 1
  have hsum : (∑ i : Fin N, (c * f i) ^ p) = c ^ p * ∑ i : Fin N, (f i) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Real.mul_rpow hc (hf i)]
  have hA_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (f i) ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hf i) p)
  calc ((N : ℝ)⁻¹ * ∑ i : Fin N, (c * f i) ^ p) ^ (1 / p)
      = ((N : ℝ)⁻¹ * (c ^ p * ∑ i : Fin N, (f i) ^ p)) ^ (1 / p) := by rw [hsum]
    _ = (c ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i) ^ p)) ^ (1 / p) := by ring_nf
    _ = (c ^ p) ^ (1 / p) * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i) ^ p) ^ (1 / p) :=
        Real.mul_rpow (Real.rpow_nonneg hc p) hA_nonneg
    _ = c * ((N : ℝ)⁻¹ * ∑ i : Fin N, (f i) ^ p) ^ (1 / p) := by
        rw [← Real.rpow_mul hc, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- The geometric force error `8 M r_i^3 / ℓ^2` has normalized `ℓ^p` norm at most
`8 M ℓ U(X)^{1/p}`. -/
lemma trkR1_avgNorm_geom_le {N : ℕ} (hN : 1 ≤ N) {M p : ℝ} (hM : 0 < M)
    (hp1 : 1 < p) (hp2 : p < 3 / 2) (X : Fin N → Pos) :
    avgNorm p (fun i : Fin N =>
      ENNReal.ofReal (8 * M * (trkR1Radius M (trkR1Ell N) N X i) ^ 3 /
        (trkR1Ell N) ^ 2)) ≤
      ENNReal.ofReal (8 * M * trkR1Ell N) *
        ENNReal.ofReal ((trkR1U M (trkR1Ell N) N X) ^ (1 / p)) := by
  have hp0 : 0 < p := lt_trans zero_lt_one hp1
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  let ℓ : ℝ := trkR1Ell N
  let r : Fin N → ℝ := fun i => trkR1Radius M ℓ N X i
  let u : Fin N → ℝ := fun i => r i / ℓ
  let b : Fin N → ℝ := fun i => 8 * M * (r i) ^ 3 / ℓ ^ 2
  have hMℓ_nonneg : 0 ≤ 8 * M * ℓ := by positivity
  have hu_pos : ∀ i, 0 < u i := by
    intro i
    dsimp [u, r, ℓ]
    exact div_pos (trkR1_radius_pos (M := M) hN X i) hellpos
  have hu_ge_one : ∀ i, 1 ≤ u i := by
    intro i
    dsimp [u, r, ℓ]
    rw [one_le_div hellpos]
    exact trkR1_radius_ge_ell M N X i
  have hb_nonneg : ∀ i, 0 ≤ b i := by
    intro i
    dsimp [b]
    have hri : 0 < r i := by
      dsimp [r, ℓ]
      exact trkR1_radius_pos (M := M) hN X i
    positivity
  have hb_eq : ∀ i, b i = (8 * M * ℓ) * (u i) ^ 3 := by
    intro i
    dsimp [b, u]
    field_simp [hellpos.ne']
  have hterm_le : ∀ i : Fin N, (b i) ^ p ≤ (8 * M * ℓ) ^ p * (u i) ^ 6 := by
    intro i
    rw [hb_eq i, Real.mul_rpow hMℓ_nonneg (pow_nonneg (hu_pos i).le 3)]
    have h3p_le : (3 : ℝ) * p ≤ 6 := by linarith
    have hpow := Real.rpow_le_rpow_of_exponent_le (hu_ge_one i) h3p_le
    have hbase : ((u i) ^ 3 : ℝ) = (u i) ^ (3 : ℝ) := (Real.rpow_natCast (u i) 3).symm
    have hcomp : ((u i) ^ 3) ^ p = (u i) ^ ((3 : ℝ) * p) := by
      rw [hbase]
      exact (Real.rpow_mul (hu_pos i).le 3 p).symm
    have hsix : (u i) ^ (6 : ℝ) = (u i) ^ 6 := Real.rpow_natCast (u i) 6
    rw [hcomp]
    calc (8 * M * ℓ) ^ p * (u i) ^ ((3 : ℝ) * p)
        ≤ (8 * M * ℓ) ^ p * (u i) ^ (6 : ℝ) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hMℓ_nonneg p)
      _ = (8 * M * ℓ) ^ p * (u i) ^ 6 := by rw [hsix]
  have hsum_le : (∑ i : Fin N, (b i) ^ p) ≤
      (8 * M * ℓ) ^ p * ∑ i : Fin N, (u i) ^ 6 := by
    calc (∑ i : Fin N, (b i) ^ p)
        ≤ ∑ i : Fin N, (8 * M * ℓ) ^ p * (u i) ^ 6 :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = (8 * M * ℓ) ^ p * ∑ i : Fin N, (u i) ^ 6 := by
          rw [Finset.mul_sum]
  have hU_eq : trkR1U M ℓ N X = (N : ℝ)⁻¹ * ∑ i : Fin N, (u i) ^ 6 := by
    unfold trkR1U
    dsimp [u, r]
  have havg_sum_le : (N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p ≤
      (8 * M * ℓ) ^ p * trkR1U M ℓ N X := by
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p
        ≤ (N : ℝ)⁻¹ * ((8 * M * ℓ) ^ p * ∑ i : Fin N, (u i) ^ 6) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
      _ = (8 * M * ℓ) ^ p * ((N : ℝ)⁻¹ * ∑ i : Fin N, (u i) ^ 6) := by ring
      _ = (8 * M * ℓ) ^ p * trkR1U M ℓ N X := by rw [← hU_eq]
  have hsum_nonneg : 0 ≤ (N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => Real.rpow_nonneg (hb_nonneg i) p)
  have hroot := Real.rpow_le_rpow hsum_nonneg havg_sum_le (by positivity : 0 ≤ 1 / p)
  have hcoef : ((8 * M * ℓ) ^ p) ^ (1 / p) = 8 * M * ℓ := by
    rw [← Real.rpow_mul hMℓ_nonneg, mul_one_div_cancel hp0.ne', Real.rpow_one]
  have hreal_le : ((N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p) ^ (1 / p) ≤
      8 * M * ℓ * (trkR1U M ℓ N X) ^ (1 / p) := by
    calc ((N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p) ^ (1 / p)
        ≤ ((8 * M * ℓ) ^ p * trkR1U M ℓ N X) ^ (1 / p) := hroot
      _ = ((8 * M * ℓ) ^ p) ^ (1 / p) * (trkR1U M ℓ N X) ^ (1 / p) :=
          Real.mul_rpow (Real.rpow_nonneg hMℓ_nonneg p) (by
            unfold trkR1U
            positivity)
      _ = 8 * M * ℓ * (trkR1U M ℓ N X) ^ (1 / p) := by rw [hcoef]
  have havg_eq : avgNorm p (fun i : Fin N => ENNReal.ofReal (b i)) =
      ENNReal.ofReal (((N : ℝ)⁻¹ * ∑ i : Fin N, (b i) ^ p) ^ (1 / p)) :=
    trkR1_avgNorm_ofReal hN hp0.le b hb_nonneg
  have hrhs : ENNReal.ofReal (8 * M * ℓ) *
      ENNReal.ofReal ((trkR1U M ℓ N X) ^ (1 / p)) =
      ENNReal.ofReal (8 * M * ℓ * (trkR1U M ℓ N X) ^ (1 / p)) := by
    rw [← ENNReal.ofReal_mul hMℓ_nonneg]
  dsimp [b, r, ℓ] at havg_eq hreal_le hrhs
  rw [havg_eq, hrhs]
  exact ENNReal.ofReal_le_ofReal hreal_le

/-- If the configuration has a collision, the frozen right-hand side `trkR1B` is
infinite. -/
lemma trkR1_B_eq_top_of_collision {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ)
    {M p : ℝ} (hM : 0 < M) (hp : 0 < p) {N : ℕ} (hN : 1 ≤ N)
    (X Y : Fin N → Pos) (ρ : Measure Pos)
    (hcoll : ∃ i j : Fin N, i ≠ j ∧ X i = X j) :
    trkR1B φ M p N X Y ρ = ⊤ := by
  obtain ⟨i, j, hij, hXeq⟩ := hcoll
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hellpos : 0 < trkR1Ell N := by
    unfold trkR1Ell
    exact Real.rpow_pos_of_pos hNpos _
  let term : Fin N → ℝ≥0∞ := fun k =>
    if ‖X i - X k‖ < trkR1Ell N then
      if X i = X k then (⊤ : ℝ≥0∞) else
        ENNReal.ofReal ((‖X i - X k‖ ^ 2)⁻¹)
    else 0
  have hmem : j ∈ Finset.univ.erase i := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact Ne.symm hij
  have hterm_j : term j = ⊤ := by
    dsimp [term]
    have hnorm : ‖X i - X j‖ = 0 := by rw [hXeq, sub_self, norm_zero]
    simp [hnorm, hellpos, hXeq]
  have hsum_top : (∑ k ∈ Finset.univ.erase i, term k) = ⊤ := by
    have hsplit := Finset.add_sum_erase (Finset.univ.erase i) term hmem
    rw [← hsplit, hterm_j]
    simp
  have hlam_top : trkR1Lambda (trkR1Ell N) N X i = ⊤ := by
    unfold trkR1Lambda
    change (N : ℝ≥0∞)⁻¹ * (∑ k ∈ Finset.univ.erase i, term k) = ⊤
    rw [hsum_top]
    exact ENNReal.mul_top (by
      rw [ENNReal.inv_ne_zero]
      exact ENNReal.natCast_ne_top N)
  have hNinv_ne : (N : ℝ≥0∞)⁻¹ ≠ 0 := by
    rw [ENNReal.inv_ne_zero]
    exact ENNReal.natCast_ne_top N
  have havg_top : avgNorm p (fun k : Fin N => trkR1Lambda (trkR1Ell N) N X k) = ⊤ := by
    unfold avgNorm
    have hterm_top : (trkR1Lambda (trkR1Ell N) N X i) ^ p = ⊤ := by
      rw [hlam_top]
      exact ENNReal.top_rpow_of_pos hp
    have hsum_top' : (∑ k : Fin N, (trkR1Lambda (trkR1Ell N) N X k) ^ p) = ⊤ := by
      have hmem' : i ∈ (Finset.univ : Finset (Fin N)) := Finset.mem_univ i
      rw [← Finset.add_sum_erase Finset.univ
        (fun k : Fin N => (trkR1Lambda (trkR1Ell N) N X k) ^ p) hmem', hterm_top]
      simp
    rw [hsum_top']
    have hmul : (N : ℝ≥0∞)⁻¹ * (⊤ : ℝ≥0∞) = ⊤ := ENNReal.mul_top hNinv_ne
    rw [hmul]
    exact ENNReal.top_rpow_of_pos (by positivity : 0 < 1 / p)
  unfold trkR1B
  rw [havg_top]
  simp

end VPFPChaos.Tracking.R1

end
