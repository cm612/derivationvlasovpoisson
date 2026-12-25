module

public import ChaosF.Section9.Proofs.LngBRegular

/-! # Part F, Section 9: regular labels stay near their free marks (L10058–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set

theorem lngB_inh_free (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
          ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j →
            ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤
              sc xr N / 100 := by
  obtain ⟨m₁, κ₀, hκ, hreg⟩ := lngB_regular (lngB_strong sv_projected_virial) ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ, fun P hP => ?_⟩
  by_cases hs : 0 < pad ∧ 0 < Cf
  · obtain ⟨_, _, Nr, hNr⟩ := hreg P hP
    obtain ⟨Np, hNp⟩ := lp_absorb (3 / pad) (-xT) (by norm_num [xT, eta])
    obtain ⟨Nv, hNv⟩ := lp_absorb (400 * (2 + 2 * Cf)) (xr - xf) (by norm_num [xr, xf, eta])
    refine ⟨max Nr (max Np Nv), ?_⟩
    intro f N hN₀ hN D hζD hR H hh u hu j he
    let X := sc xT N
    let K := (2 + 2 * Cf) * sc xf N
    have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have hn : (0 : ℝ) < N := zero_lt_one.trans_le hn1
    have hX : 0 < X := Real.rpow_pos_of_pos hn _
    have hCf := hs.2
    have hK : 0 ≤ K := by dsimp only [K, sc]; positivity
    have hpad : D.tf < pad := by
      have h := mul_le_mul_of_nonneg_right (hNp N (by omega)) hX.le
      change 3 / pad * sc xT N ≤ (N : ℝ) ^ (-xT) * (N : ℝ) ^ xT at h
      rw [← Real.rpow_add hn, neg_add_cancel, Real.rpow_zero, div_mul_eq_mul_div,
        div_le_iff₀ hs.1, one_mul] at h
      exact hR.physical.range.2.trans_lt (by change 2 * sc xT N < pad; linarith [show 0 < sc xT N from hX])
    have hguard : S9.guard D j ≤ 2 * sc xf N := by
      unfold S9.guard
      split
      · linarith [show 0 ≤ sc xf N from Real.rpow_nonneg hn.le _]
      · exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xD, xf, eta])) (by norm_num)
    have htime : u ≤ 2 * X := hu.2.trans hR.physical.range.2
    have hvel (v : ℝ) (hv : v ∈ Icc 0 u) : ‖(D.γ v j).2 - (D.γ 0 j).2‖ ≤ K := by
      have hvD : v ∈ Icc 0 D.tf := Icc_subset_Icc_right hu.2 hv
      have htrack := (hNr f N (by omega) hN D hζD hR H hh v hvD j (hv.2.trans he)).1
      have href := lngB_bar_vel_change D hR.physical hpad hR.data j hvD
      rw [lngB_bar_zero D hR.physical hpad j] at href
      have htime' : v ≤ 2 * sc xf N := hv.2.trans (htime.trans
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [xT, xf, eta])) (by norm_num)))
      calc
        _ ≤ ‖(D.γ v j).2 - (D.bar v j).2‖ + ‖(D.bar v j).2 - (D.γ 0 j).2‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ 2 * sc xf N + Cf * (2 * sc xf N) :=
          add_le_add (htrack.trans hguard) (href.trans (mul_le_mul_of_nonneg_left htime' hs.2.le))
        _ = _ := by dsimp [K]; ring
    let V := (D.γ 0 j).2
    let g := fun v : ℝ => (D.γ v j).1 - v • V
    have hder (v : ℝ) (hv : v ∈ Icc 0 u) :
        HasDerivWithinAt g ((D.γ v j).2 - V) (Icc 0 u) v := by
      have h₁ := (hR.physical.system.position j (Finset.mem_univ _) v
        (Icc_subset_Icc_right hu.2 hv)).mono (Icc_subset_Icc_right hu.2)
      have h₂ : HasDerivAt (fun w : ℝ => w • V) V v := by simpa using (hasDerivAt_id' v).smul_const V
      exact h₁.sub h₂.hasDerivWithinAt
    have hpos := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hvel (convex_Icc 0 u)
      (x := 0) (y := u) ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩
    rw [sub_zero, Real.norm_of_nonneg hu.1] at hpos
    have h₀ : g u - g 0 = (D.γ u j).1 - u • V - (D.γ 0 j).1 := by simp [g]
    rw [h₀] at hpos
    have hm : Sparse.mark X 0 u (D.γ u j) - Sparse.mark X 0 0 (D.γ 0 j) =
        (X⁻¹ • ((D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1), (D.γ u j).2 - V) := by
      refine Prod.ext ?_ ?_
      · simp only [Sparse.mark, sub_zero, zero_smul, Prod.fst_sub, smul_sub]
      · rfl
    have hvu := hvel u ⟨hu.1, le_rfl⟩
    have hfront : ‖(D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1‖ ≤ X * (4 * K) := by
      rw [show (D.γ u j).1 - u • (D.γ u j).2 - (D.γ 0 j).1 =
        ((D.γ u j).1 - u • V - (D.γ 0 j).1) - u • ((D.γ u j).2 - V) by rw [smul_sub]; abel]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hu.1]
      have h := mul_le_mul_of_nonneg_left hvu hu.1
      have h' := mul_le_mul_of_nonneg_right htime hK
      linarith
    have hsmall : 4 * K ≤ sc xr N / 100 := by
      apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 100)).mpr
      calc
        _ = (400 * (2 + 2 * Cf)) * sc xf N := by dsimp [K]; ring
        _ ≤ sc (xr - xf) N * sc xf N :=
          mul_le_mul_of_nonneg_right (hNv N (by omega)) (Real.rpow_nonneg hn.le _)
        _ = _ := by unfold sc; rw [← Real.rpow_add hn, sub_add_cancel]
    change ‖Sparse.mark X 0 u (D.γ u j) - Sparse.mark X 0 0 (D.γ 0 j)‖ ≤ _
    rw [hm, Prod.norm_def]
    refine max_le ?_ (hvu.trans (by linarith))
    dsimp only
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hX.le)]
    exact ((inv_mul_le_iff₀ hX).mpr (hfront.trans (mul_le_mul_of_nonneg_left hsmall hX.le)))
  · refine ⟨0, ?_⟩
    intro f N _ _ D _ hR
    exact False.elim (hs ⟨hR.data.pad_pos, hR.data.C_pos⟩)

#print axioms lngB_inh_free

end ChaosF.Proofs
