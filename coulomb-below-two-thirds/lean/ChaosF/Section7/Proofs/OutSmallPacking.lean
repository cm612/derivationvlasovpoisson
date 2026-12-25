module

public import ChaosF.Section4.Proofs.PackingRow
public import ChaosF.Section3.Proofs.SparseCells

/-! Force and derivative tails from packing at the radius `scD`. -/

@[expose] public section

namespace ChaosF.Proofs

open Finset

theorem out_small_packing :
    ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 2 ≤ N → ∀ (X : Fin N → Pos) (S : Finset (Fin N)) (M : ℝ),
      1 ≤ M → (∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ scD N).card : ℝ) ≤ M) →
      ∀ (x : Pos) (r d : ℝ), 0 ≤ d → d ≤ scDprime N → scD N ≤ r →
        ∑ j ∈ S, charge N *
          ((if ‖x - X j‖ ≤ 2 * r then 1 / (max (scDprime N) ‖x - X j‖)^2 else 0) +
            d / (max (scDprime N) ‖x - X j‖)^3) ≤
          C * M * logScale N * (r + charge N / scDprime N ^ 2) := by
  obtain ⟨Cp, hCp, hpack⟩ := packing_row_proof
  refine ⟨2 + 3 * Cp, by positivity, ?_⟩
  intro N hN X S M hM hc x r d hd hd' hr
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  let D := scD N
  let D' := scDprime N
  have hD : 0 < D := Real.rpow_pos_of_pos hp _
  have hD' : 0 < D' := Real.rpow_pos_of_pos hp _
  have hdd : D' ≤ D := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [eta])
  have hr₀ : 0 ≤ r := hD.le.trans hr
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hDq : D ^ 3 = charge N := by
    unfold D scD charge
    rw [← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg_one]
    norm_num
  let R (j : Fin N) := ‖x - X j‖
  let A (j : Fin N) := max D' (R j)
  let f (j : Fin N) := charge N * ((if R j ≤ 2 * r then 1 / A j ^ 2 else 0) + d / A j ^ 3)
  let S₀ := S.filter fun j => R j ≤ D
  let S₁ := S.filter fun j => ¬ R j ≤ D
  have hnear (j : Fin N) : f j ≤ 2 * (charge N / D' ^ 2) := by
    have hAj : 0 < A j := hD'.trans_le (le_max_left _ _)
    have hsq : 1 / A j ^ 2 ≤ 1 / D' ^ 2 :=
      div_le_div_of_nonneg_left one_pos.le (pow_pos hD' _) (pow_le_pow_left₀ hD'.le (le_max_left _ _) _)
    have hcube : d / A j ^ 3 ≤ 1 / A j ^ 2 := by
      calc
        _ ≤ A j / A j ^ 3 := div_le_div_of_nonneg_right (hd'.trans (le_max_left _ _)) (by positivity)
        _ = _ := by field_simp [hAj.ne']
    have hf₁ : (if R j ≤ 2 * r then 1 / A j ^ 2 else 0) ≤ 1 / D' ^ 2 := by
      split_ifs
      · exact hsq
      · positivity
    exact (mul_le_mul_of_nonneg_left (add_le_add hf₁ (hcube.trans hsq)) hq).trans_eq (by ring)
  have hfar (j : Fin N) (hj : j ∈ S₁) :
      f j ≤ (3 * r * charge N) * (max D (R j) ^ 3)⁻¹ := by
    have hDj : D ≤ R j := (lt_of_not_ge (Finset.mem_filter.mp hj).2).le
    have hR : 0 < R j := hD.trans_le hDj
    have hA : A j = R j := max_eq_right (hdd.trans hDj)
    have he : 1 / R j ^ 2 = R j / R j ^ 3 := by field_simp [hR.ne']
    have hf₁ : (if R j ≤ 2 * r then 1 / R j ^ 2 else 0) ≤ (2 * r) / R j ^ 3 := by
      split_ifs with h
      · rw [he]; exact div_le_div_of_nonneg_right h (by positivity)
      · positivity
    have hf₂ : d / R j ^ 3 ≤ r / R j ^ 3 :=
      div_le_div_of_nonneg_right (hd'.trans (hdd.trans hr)) (by positivity)
    dsimp only [f]
    rw [hA, max_eq_right hDj]
    exact (mul_le_mul_of_nonneg_left (add_le_add hf₁ hf₂) hq).trans_eq (by ring)
  have hncard : (S₀.card : ℝ) ≤ M := by
    simpa only [S₀, R, norm_sub_rev x] using hc x
  have hnSum : ∑ j ∈ S₀, f j ≤ 2 * M * (charge N / D' ^ 2) := by
    calc
      _ ≤ ∑ _j ∈ S₀, 2 * (charge N / D' ^ 2) := sum_le_sum fun j _ => hnear j
      _ = (S₀.card : ℝ) * (2 * (charge N / D' ^ 2)) := by simp [nsmul_eq_mul]
      _ ≤ M * (2 * (charge N / D' ^ 2)) :=
        mul_le_mul_of_nonneg_right hncard (by positivity)
      _ = _ := by ring
  have hfSum : ∑ j ∈ S₁, f j ≤ 3 * Cp * M * logScale N * r := by
    calc
      _ ≤ ∑ j ∈ S₁, (3 * r * charge N) * (max D (R j) ^ 3)⁻¹ :=
        sum_le_sum hfar
      _ ≤ ∑ j ∈ S, (3 * r * charge N) * (max D (R j) ^ 3)⁻¹ := by
        exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun j _ _ =>
          mul_nonneg (by positivity) (inv_nonneg.mpr (pow_nonneg (hD.le.trans (le_max_left _ _)) _)))
      _ = (3 * r * charge N) * ∑ j ∈ S, (max D (R j) ^ 3)⁻¹ := by rw [mul_sum]
      _ ≤ (3 * r * charge N) * (Cp * M * logScale N / D ^ 3) :=
        mul_le_mul_of_nonneg_left (hpack N (by omega) X S D M hD hM hc x) (by positivity)
      _ = _ := by rw [← hDq]; field_simp [hD.ne']
  have hlog : 1 ≤ logScale N := st_logScale_one hN
  have hM₀ : 0 ≤ M := zero_le_one.trans hM
  have hnear' : 2 * M * (charge N / D' ^ 2) ≤ 2 * M * logScale N * (charge N / D' ^ 2) := by
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_mul_of_one_le_right (by positivity) hlog
  change ∑ j ∈ S, f j ≤ _
  rw [← sum_filter_add_sum_filter_not S (fun j => R j ≤ D) f]
  change (∑ j ∈ S₀, f j) + ∑ j ∈ S₁, f j ≤ _
  refine (add_le_add (hnSum.trans hnear') hfSum).trans ?_
  have h₁ : 0 ≤ 2 * M * logScale N * r := by positivity
  have h₂ : 0 ≤ 3 * Cp * M * logScale N * (charge N / D' ^ 2) := by positivity
  change _ ≤ (2 + 3 * Cp) * M * logScale N * (r + charge N / D' ^ 2)
  nlinarith only [h₁, h₂]

end ChaosF.Proofs
