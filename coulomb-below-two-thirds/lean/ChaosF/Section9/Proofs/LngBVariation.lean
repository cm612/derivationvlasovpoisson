module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section9.Proofs.OmiProjection

/-! # Part F, Section 9: velocity variation from an exterior occupation bound (L10100–10120) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block)
open Set

theorem lngB_variation {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : S9.Physical D T pad f) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    (i : Fin N) (S : Finset (Fin N)) {M : ℝ}
    (hocc : ∀ u ∈ Icc a b, ∑ j ∈ S, ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤ M) :
    ‖(D.γ b i).2 - (D.γ a i).2‖ ≤
      (16 * charge N / D.ε ^ 2) * ((Sᶜ.card : ℝ) + M) * (b - a) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have he : 0 < D.ε := Real.rpow_pos_of_pos hn _
  have hq : 0 ≤ charge N := by unfold charge; positivity
  let K := fun u j => coreForce D.ζ D.ε ((D.γ u i).1 - (D.γ u j).1)
  let w := fun u j => ((1 + D.r u i j / D.ε) ^ 2)⁻¹
  let A := 16 * charge N / D.ε ^ 2
  let F := fun u => charge N • ∑ j ∈ Finset.univ.erase i, K u j
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hsub : Icc a b ⊆ Icc 0 D.tf := Icc_subset_Icc ha hb
  have hd (u : ℝ) (hu : u ∈ Icc a b) :
      HasDerivWithinAt (fun v => (D.γ v i).2) (F u) (Icc a b) u := by
    simpa only [F, K, add_zero] using (hD.system.velocity i (Finset.mem_univ _) u (hsub hu)).mono hsub
  have hpos (u : ℝ) (j : Fin N) : 0 ≤ D.r u i j := norm_nonneg _
  have hw0 (u : ℝ) (j : Fin N) : 0 ≤ w u j := by dsimp [w]; positivity
  have hw1 (u : ℝ) (j : Fin N) : w u j ≤ 1 := by
    have hbase : 1 ≤ 1 + D.r u i j / D.ε := le_add_of_nonneg_right (div_nonneg (hpos u j) he.le)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ hbase)
  have hpair (u : ℝ) (j : Fin N) : ‖charge N • K u j‖ ≤ A * w u j := by
    let r := D.r u i j
    have hr0 : 0 ≤ r := hpos u j
    have hcap : ‖K u j‖ * D.ε ^ 2 ≤ 4 :=
      (le_div_iff₀ (pow_pos he 2)).mp (omi_core_bound hD.cut he _)
    have htail : ‖K u j‖ * r ^ 2 ≤ 1 := by
      by_cases h : r = 0
      · rw [h]; norm_num
      · apply (le_div_iff₀ (pow_pos (lt_of_le_of_ne hr0 (Ne.symm h)) 2)).mp
        rw [one_div]
        exact xt_coreForce_norm hD.cut he _
    have hsq : (D.ε + r) ^ 2 ≤ 2 * (D.ε ^ 2 + r ^ 2) := by nlinarith [sq_nonneg (D.ε - r)]
    have hforce : ‖K u j‖ ≤ 16 / (D.ε + r) ^ 2 := by
      apply (le_div_iff₀ (by positivity)).mpr
      calc
        _ ≤ ‖K u j‖ * (2 * (D.ε ^ 2 + r ^ 2)) := mul_le_mul_of_nonneg_left hsq (norm_nonneg _)
        _ = 2 * (‖K u j‖ * D.ε ^ 2 + ‖K u j‖ * r ^ 2) := by ring
        _ ≤ _ := by linarith
    rw [norm_smul, Real.norm_of_nonneg hq]
    calc
      _ ≤ charge N * (16 / (D.ε + D.r u i j) ^ 2) := mul_le_mul_of_nonneg_left hforce hq
      _ = A * w u j := by
        dsimp only [A, w]
        rw [show 1 + D.r u i j / D.ε = (D.ε + D.r u i j) / D.ε by
          field_simp, div_pow, inv_div]
        field_simp [he.ne', (add_pos_of_pos_of_nonneg he (hpos u j)).ne']
  have hbound (u : ℝ) (hu : u ∈ Icc a b) : ‖F u‖ ≤ A * ((Sᶜ.card : ℝ) + M) := by
    calc
      _ ≤ ∑ j ∈ Finset.univ.erase i, ‖charge N • K u j‖ := by
        unfold F
        rw [Finset.smul_sum]
        exact norm_sum_le _ _
      _ ≤ ∑ j ∈ Finset.univ.erase i, A * w u j := Finset.sum_le_sum fun j _ => hpair u j
      _ ≤ ∑ j : Fin N, A * w u j := Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset _ _) (fun j _ _ => mul_nonneg hA (hw0 u j))
      _ = A * ((∑ j ∈ Sᶜ, w u j) + ∑ j ∈ S, w u j) := by
        rw [← Finset.mul_sum, Finset.sum_compl_add_sum]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ hA
        refine add_le_add ?_ (hocc u hu)
        calc
          _ ≤ ∑ _j ∈ Sᶜ, (1 : ℝ) := Finset.sum_le_sum fun j _ => hw1 u j
          _ = _ := by simp
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hbound (convex_Icc a b)
    (show a ∈ Icc a b from ⟨le_rfl, hab⟩) (show b ∈ Icc a b from ⟨hab, le_rfl⟩)
  simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hab)] using h

#print axioms lngB_variation

end ChaosF.Proofs
