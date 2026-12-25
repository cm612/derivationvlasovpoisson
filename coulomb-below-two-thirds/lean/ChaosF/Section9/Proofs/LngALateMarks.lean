module

public import ChaosF.Section9.Proofs.LngBInhFree
public import ChaosF.Section9.Proofs.LngCLatePrior
public import ChaosF.Section9.Proofs.LngCPartNum

/-! # Source mark localization along two close contacts -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set

private lemma lngA_late_mark_pair {N : ℕ} (hN : 2 ≤ N) (D : Block N) {u : ℝ}
    (hu : u ∈ Icc 0 D.tf) (ht : D.tf ≤ 2 * sc xT N) (i j : Fin N)
    (hr : D.r u i j ≤ sc xb N) (hw : D.w u i j ≤ 2 * sc xVd N) :
    ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 u (D.γ u j)‖ ≤
      5 * sc xVd N := by
  let X := sc xT N
  let W := sc xVd N
  have hX : 0 < X := dps_sc_pos hN _
  have hW : 0 < W := dps_sc_pos hN _
  have hxb : sc xb N ≤ X * W := by
    change _ ≤ sc xT N * sc xVd N
    rw [lngC_part_mul hN]
    exact dps_sc_mono (by omega) (by norm_num [xb, xT, xVd, eta])
  have he : Sparse.mark X 0 u (D.γ u i) - Sparse.mark X 0 u (D.γ u j) =
      (X⁻¹ • (((D.γ u i).1 - (D.γ u j).1) - u • ((D.γ u i).2 - (D.γ u j).2)),
        (D.γ u i).2 - (D.γ u j).2) := by
    refine Prod.ext ?_ rfl
    simp only [Sparse.mark, sub_zero, Prod.fst_sub, smul_sub]
    abel
  change ‖Sparse.mark X 0 u (D.γ u i) - Sparse.mark X 0 u (D.γ u j)‖ ≤ 5 * W
  rw [he, Prod.norm_def]
  dsimp only
  refine max_le ?_ (hw.trans (by linarith))
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hX.le), inv_mul_le_iff₀ hX]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, Real.norm_of_nonneg hu.1]
  change D.r u i j + u * D.w u i j ≤ X * (5*W)
  have hprod := mul_le_mul (hu.2.trans ht) hw (norm_nonneg _) (by positivity : 0 ≤ 2 * X)
  change u * D.w u i j ≤ (2*X)*(2*W) at hprod
  linarith only [hr.trans hxb, hprod]

theorem lngA_late_marks (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
        ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
          ∀ t ≤ D.tf, ∀ l j, lngC_LateReached D H t l → lngC_LateReached D H t j →
          (j=l ∨ lngC_LateEdge P D H l j) → ∀ u ∈ Ico 0 (att D H (sc xDd N) j),
          ∀ k, D.r u j k ≤ sc xb N → D.w u j k ≤ 2 * sc xVd N →
          ∀ q : Phase, ‖Sparse.mark (sc xT N) 0 u (D.γ u k) - q‖ ≤ 300 * sc eW N →
            ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 l) - q‖ ≤ P.Lv N * sc xVd N := by
  obtain ⟨m₁, κ₀, hκ, hf⟩ := lngB_inh_free ζ hζ T pad Cf cf
  refine ⟨m₁, κ₀, hκ, ?_⟩
  intro P hP
  obtain ⟨N₁, h₁⟩ := hf P hP
  obtain ⟨N₂, h₂⟩ := lp_absorb 400 (P.κ / 20) (by positivity [hP.κ.1])
  refine ⟨N₁+N₂, ?_⟩
  intro f N hn hN D hζD hR H hH t ht l j hlateL hlateJ hedge u hu k hr hw q hq
  let X := sc xT N
  let W := sc xVd N
  let Z (u : ℝ) (i : Fin N) := Sparse.mark X 0 u (D.γ u i)
  have hW : 0 < W := dps_sc_pos hN _
  have hxr : sc xr N ≤ W := dps_sc_mono (by omega) (by norm_num [xr, xVd, eta])
  have heW : sc eW N ≤ W := dps_sc_mono (by omega) (by norm_num [eW, xVd, eta])
  have ht' := hR.physical.range.2
  have hfree (s : ℝ) (hs : s ∈ Icc 0 D.tf) (i : Fin N) (hi : s ≤ entry D H i) :
      ‖Z s i - Z 0 i‖ ≤ W := by
    have hz := h₁ f N (by omega) hN D hζD hR H hH s hs i hi
    exact hz.trans ((div_le_self (dps_sc_pos hN _).le (by norm_num)).trans hxr)
  have hBefore (i : Fin N) (hi : lngC_LateReached D H t i)
      (s : ℝ) (hs : s ∈ Ico 0 (att D H (sc xDd N) i)) : s ∈ Icc 0 D.tf ∧ s ≤ entry D H i := by
    obtain ⟨_, _, v, hv, he, hv'⟩ := hi
    have hsv := (hs.2.trans hv').le
    exact ⟨⟨hs.1, hsv.trans (hv.2.trans ht)⟩, hsv.trans he⟩
  obtain ⟨huD, hej⟩ := hBefore j hlateJ u hu
  have hjq : ‖Z 0 j - q‖ ≤ 306 * W := by
    have hclose := lngA_late_mark_pair hN D huD ht' j k hr hw
    have hzero := hfree u huD j hej
    rw [norm_sub_rev] at hzero
    change ‖Z u k - q‖ ≤ 300 * sc eW N at hq
    linarith only [hclose, hzero, hq, heW, norm_sub_le_norm_sub_add_norm_sub (Z 0 j) (Z u j) q,
      norm_sub_le_norm_sub_add_norm_sub (Z u j) (Z u k) q]
  have hlj : ‖Z 0 l - Z 0 j‖ ≤ 7 * W := by
    rcases hedge with rfl | he
    · rw [sub_self, norm_zero]
      positivity
    · obtain ⟨s, hs, hcur, hsR, hsW⟩ := he.1.2
      obtain ⟨hsD, hel⟩ := hBefore l hlateL s hs
      have hej' : s ≤ entry D H j :=
        le_of_not_ge fun h => hcur ((lngB_mem_cur D H j hsD).2 h)
      have hclose := lngA_late_mark_pair hN D hsD ht' l j hsR hsW
      have hl' := hfree s hsD l hel
      rw [norm_sub_rev] at hl'
      linarith only [hclose, hl', hfree s hsD j hej',
        norm_sub_le_norm_sub_add_norm_sub (Z 0 l) (Z s l) (Z 0 j),
        norm_sub_le_norm_sub_add_norm_sub (Z s l) (Z s j) (Z 0 j)]
  change ‖Z 0 l - q‖ ≤ P.Lv N * W
  calc
    _ ≤ 400 * W := by linarith only [hW, hlj, hjq, norm_sub_le_norm_sub_add_norm_sub (Z 0 l) (Z 0 j) q]
    _ ≤ _ := mul_le_mul_of_nonneg_right (h₂ N (by omega)) hW.le

end ChaosF.Proofs
