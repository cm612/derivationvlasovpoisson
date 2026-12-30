module

public import ChaosF.Final.Proofs.TrjFarA
public import ChaosF.Section2.LikelihoodDefs
public import ChaosF.Final.Proofs.TbaA

/-! # Part F, `F3` (fixed-time centred estimate), helper file B0: mean field, row identity, mass bound
(prefix `trf_`)

Definitions and proved lemmas used by `TrjFarB` (the two open theorems `trf_mean_field`, `trf_key`), by
`TrjFarD`-`TrjFarG` (the proof of `trf_key`) and by `TrjFarC`.

* `trfM f t N x = ∫ K_D(x - y) ρ_t(y) dy` (the mean of the cutoff kernel under the spatial marginal),
  `trfPhi f t N z z' = q (K_D(x - x') - trfM f t N x)`, `x = z.1`, `x' = z'.1`, `q = charge N`.
* `trf_row_split` (proved): the row identity `∑_{j≠i} q K_D(x_i - x_j) - E(x_i) = ∑_{j≠i} Φ(z_i,z_j) + R_i`,
  `R_i = (m(x_i) - E(x_i)) - q m(x_i)`.
* `trf_mass_le` (proved): `‖trfM f t N x‖ ≤ D⁻²` from the probability density. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The mean of the cutoff kernel under the spatial marginal: `m_t(x) = ∫ K_D(x - y) ρ_t(y) dy`. -/
noncomputable def trfM (f : ℝ → ChaosF.Phase → ℝ) (t : ℝ) (N : ℕ) (x : ChaosF.Pos) : ChaosF.Pos :=
  ∫ y, CoulombCutoff.spatialDensity f t y • trfK N (x - y)

/-- The centred pair kernel `Φ(z,z') = q (K_D(x - x') - m_t(x))`, `x = z.1`, `x' = z'.1`, `q = 1/N`. -/
noncomputable def trfPhi (f : ℝ → ChaosF.Phase → ℝ) (t : ℝ) (N : ℕ) (z z' : ChaosF.Phase) : ChaosF.Pos :=
  ChaosF.charge N • (trfK N (z.1 - z'.1) - trfM f t N z.1)

lemma trf_charge_mul {N : ℕ} (hN : 1 ≤ N) : ChaosF.charge N * (trfD N ^ 2)⁻¹ = trfD N := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h1 : trfD N ^ 2 = (N : ℝ) ^ (-(2 / 3 : ℝ)) := by
    unfold trfD
    rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  have h2 : ((N : ℝ) ^ (-(2 / 3 : ℝ)))⁻¹ = (N : ℝ) ^ (2 / 3 : ℝ) := by
    rw [← Real.rpow_neg hN0.le, neg_neg]
  unfold ChaosF.charge
  rw [h1, h2, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
  unfold trfD
  norm_num

lemma trf_row_split {N : ℕ} (hN : 1 ≤ N) (f : ℝ → ChaosF.Phase → ℝ) (t : ℝ) (Z : ChaosF.Config N)
    (i : Fin N) :
    ∑ j ∈ univ.erase i, ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E f t (Z i).1
      = ∑ j ∈ univ.erase i, trfPhi f t N (Z i) (Z j)
        + ((trfM f t N (Z i).1 - ChaosF.E f t (Z i).1) - ChaosF.charge N • trfM f t N (Z i).1) := by
  have hcard : ((univ.erase i).card : ℝ) = (N : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (mem_univ _), Finset.card_univ, Fintype.card_fin, Nat.cast_sub hN]
    simp
  have hN0 : (N : ℝ) ≠ 0 := by
    have : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    exact this.ne'
  have hq : ((N : ℝ) - 1) * ChaosF.charge N = 1 - ChaosF.charge N := by
    unfold ChaosF.charge
    field_simp
  unfold trfPhi
  simp only [smul_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, hcard, smul_smul, hq,
    sub_smul, one_smul]
  abel

/-- The cutoff mean is bounded: `‖m_t(x)‖ ≤ D⁻²`, since `ρ_t ≥ 0` and `∫ ρ_t = 1`. -/
lemma trf_mass_le (T pad Cf cf : ℝ) (f : ℝ → ChaosF.Phase → ℝ) (hf : BaseData T pad Cf cf f)
    {t : ℝ} (ht : t ∈ Icc 0 T) {N : ℕ} (hN : 1 ≤ N) (x : ChaosF.Pos) :
    ‖trfM f t N x‖ ≤ (trfD N ^ 2)⁻¹ := by
  have htw : t ∈ paddedWindow T pad := ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hint : Integrable (f t) ((volume : Measure ChaosF.Pos).prod (volume : Measure ChaosF.Pos)) := by
    rw [← Measure.volume_eq_prod]
    exact (hf.probability t htw).1
  have hρint : Integrable (CoulombCutoff.spatialDensity f t) := by
    unfold CoulombCutoff.spatialDensity
    exact Integrable.integral_prod_left hint
  have hρint1 : ∫ y, CoulombCutoff.spatialDensity f t y = 1 := by
    have h := integral_prod (f t) hint
    rw [← Measure.volume_eq_prod] at h
    rw [← (hf.probability t htw).2, h]
    rfl
  have hρnn : ∀ y, 0 ≤ CoulombCutoff.spatialDensity f t y := fun y =>
    integral_nonneg fun v => (hf.positive t htw (y, v)).le
  have hK : ∀ y, ‖trfK N (x - y)‖ ≤ (trfD N ^ 2)⁻¹ := fun y => trfK_norm_le hN (x - y)
  unfold trfM
  calc ‖∫ y, CoulombCutoff.spatialDensity f t y • trfK N (x - y)‖
      ≤ ∫ y, ‖CoulombCutoff.spatialDensity f t y • trfK N (x - y)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ y, CoulombCutoff.spatialDensity f t y * (trfD N ^ 2)⁻¹ := by
        refine integral_mono_of_nonneg (ae_of_all _ fun y => norm_nonneg _)
          (hρint.mul_const _) (ae_of_all _ fun y => ?_)
        dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρnn y)]
        exact mul_le_mul_of_nonneg_left (hK y) (hρnn y)
    _ = (trfD N ^ 2)⁻¹ := by
        rw [integral_mul_const, hρint1, one_mul]

end ChaosF.Proofs
