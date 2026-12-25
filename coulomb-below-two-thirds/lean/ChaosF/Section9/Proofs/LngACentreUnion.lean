module

public import ChaosF.Section9.Proofs.LngACentreMass

/-! # Part F, Section 9: mass of a finite family of launch centres -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

theorem lngA_centre_union {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {H K V R : ℝ} (hh : 0 < H) (hk : 1 ≤ K) (hr : 0 ≤ R) (hrv : R ≤ 2 * V)
    (Cen W : Finset Phase) (hw : W.card ≤ Cen.card) :
    (RepulsiveChaos.markLaw f t₀ {z | ∃ c ∈ W, ‖Sparse.mark H 0 0 z - c‖ ≤ (K + 1) * R}).toReal ≤
      (4096 * Cf * sp_C0 ^ 2) * K ^ 6 * (Cen.card * (H ^ 3 * V ^ 6)) := by
  let ν := RepulsiveChaos.markLaw f t₀
  let E (c : Phase) : Set Phase := {z | ‖Sparse.mark H 0 0 z - c‖ ≤ (K + 1) * R}
  let Q := Cf * sp_C0 ^ 2 * H ^ 3 * ((K + 1) * R) ^ 6
  have hK : 0 ≤ K := zero_le_one.trans hk
  have hV : 0 ≤ V := by linarith
  have hrad : 0 ≤ (K + 1) * R := by positivity
  have hQ : 0 ≤ Q := by dsimp [Q]; have := hf.C_pos.le; positivity
  have heq : {z | ∃ c ∈ W, ‖Sparse.mark H 0 0 z - c‖ ≤ (K + 1) * R} = ⋃ c ∈ W, E c := by
    ext z
    simp [E]
  have hmass : ν (⋃ c ∈ W, E c) ≤ ENNReal.ofReal ((W.card : ℝ) * Q) := by
    calc
      _ ≤ ∑ c ∈ W, ν (E c) := measure_biUnion_finset_le _ _
      _ ≤ ∑ _c ∈ W, ENNReal.ofReal Q := Finset.sum_le_sum fun c _ => lngA_centre_mass hf hφ ht hh hrad c
      _ = _ := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hmass
  rw [ENNReal.toReal_ofReal (mul_nonneg (Nat.cast_nonneg _) hQ)] at hreal
  have hrad' : (K + 1) * R ≤ 4 * K * V := by
    calc
      _ ≤ (2 * K) * R := mul_le_mul_of_nonneg_right (by linarith) hr
      _ ≤ (2 * K) * (2 * V) := mul_le_mul_of_nonneg_left hrv (by positivity)
      _ = _ := by ring
  have hQ' : Q ≤ (4096 * Cf * sp_C0 ^ 2) * K ^ 6 * (H ^ 3 * V ^ 6) := by
    calc
      Q ≤ (Cf * sp_C0 ^ 2 * H ^ 3) * (4 * K * V) ^ 6 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hrad hrad' _) (by have := hf.C_pos.le; positivity)
      _ = _ := by ring
  have hcard : (W.card : ℝ) ≤ Cen.card := by exact_mod_cast hw
  rw [heq]
  calc
    _ ≤ (W.card : ℝ) * Q := hreal
    _ ≤ (Cen.card : ℝ) * Q := mul_le_mul_of_nonneg_right hcard hQ
    _ ≤ (Cen.card : ℝ) * ((4096 * Cf * sp_C0 ^ 2) * K ^ 6 * (H ^ 3 * V ^ 6)) :=
      mul_le_mul_of_nonneg_left hQ' (Nat.cast_nonneg _)
    _ = _ := by ring

end ChaosF.Proofs
