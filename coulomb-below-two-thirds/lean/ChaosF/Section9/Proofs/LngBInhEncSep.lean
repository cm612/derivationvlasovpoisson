module

public import ChaosF.Section9.Proofs.LngALocal

/-! # Part F, Section 9: geometric separation for encounter entries (L10204–10272) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9

private lemma lngB_inh_enc_mark_sub (X u : ℝ) (z z' : Phase) :
    Sparse.mark X 0 u z - Sparse.mark X 0 u z' =
      (X⁻¹ • ((z.1 - z'.1) - u • (z.2 - z'.2)), z.2 - z'.2) := by
  refine Prod.ext ?_ rfl
  simp only [Sparse.mark, sub_zero, Prod.fst_sub, smul_sub]
  abel

theorem lngB_inh_enc_sep {N : ℕ} (D : Block N) (hN : 2 ≤ N) (i j : Fin N)
    (hj : j ∉ grp D i) :
    100 * sc xr N ≤ ‖Sparse.mark (sc xT N) 0 0 (D.γ 0 i) -
      Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  have hW : 0 ≤ sc xr N := Real.rpow_nonneg hn.le _
  have hscale : sc (xT + xr) N = sc xT N * sc xr N := Real.rpow_add hn _ _
  have hne : i ≠ j := fun he => hj (he ▸ lngA_grp_self D i)
  by_contra! h
  rw [lngB_inh_enc_mark_sub, zero_smul, sub_zero, Prod.norm_def] at h
  obtain ⟨hx, hv⟩ := max_lt_iff.mp h
  dsimp only at hx hv
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hX.le), inv_mul_lt_iff₀ hX] at hx
  have hx' : ‖(D.γ 0 i).1 - (D.γ 0 j).1‖ ≤ 200 * sc (xT + xr) N := by
    rw [hscale]
    nlinarith [mul_nonneg hX.le hW]
  have ha : (linkG D).Adj i j := by
    unfold linkG
    rw [SimpleGraph.fromRel_adj]
    exact ⟨hne, Or.inl ⟨hx', hv.le⟩⟩
  apply hj
  unfold grp
  simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using ha.reachable

theorem lngB_inh_enc_zero {N : ℕ} (D : Block N) (hN : 2 ≤ N) (i j : Fin N)
    (hj : j ∉ grp D i) (u : ℝ)
    (hf : ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 i)‖ ≤ sc xr N) :
    10 * sc xr N < ‖Sparse.mark (sc xT N) 0 u (D.γ u i) -
      Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hW : 0 < sc xr N := Real.rpow_pos_of_pos hn _
  have ht := norm_sub_le_norm_sub_add_norm_sub (Sparse.mark (sc xT N) 0 0 (D.γ 0 i))
    (Sparse.mark (sc xT N) 0 u (D.γ u i)) (Sparse.mark (sc xT N) 0 0 (D.γ 0 j))
  rw [norm_sub_rev (Sparse.mark (sc xT N) 0 0 (D.γ 0 i))
    (Sparse.mark (sc xT N) 0 u (D.γ u i))] at ht
  linarith [lngB_inh_enc_sep D hN i j hj]

theorem lngB_inh_enc_one {N : ℕ} (D : Block N) (hN : 2 ≤ N) (i j : Fin N) (u : ℝ)
    (hf : ‖Sparse.mark (sc xT N) 0 u (D.γ u j) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤ sc xr N)
    (hr : D.r u i j ≤ sc (xT + xr) N) (hw : D.w u i j ≤ sc xr N)
    (hu : 0 ≤ u) (hut : u ≤ 2 * sc xT N) :
    ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 0 (D.γ 0 j)‖ ≤
      5 * sc xr N := by
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hX : 0 < sc xT N := Real.rpow_pos_of_pos hn _
  have hW : 0 ≤ sc xr N := Real.rpow_nonneg hn.le _
  have hscale : sc (xT + xr) N = sc xT N * sc xr N := Real.rpow_add hn _ _
  have hs : ‖Sparse.mark (sc xT N) 0 u (D.γ u i) - Sparse.mark (sc xT N) 0 u (D.γ u j)‖ ≤
      3 * sc xr N := by
    rw [lngB_inh_enc_mark_sub, Prod.norm_def]
    dsimp only
    refine max_le ?_ (hw.trans (by linarith))
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hX.le), inv_mul_le_iff₀ hX]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hu]
    change D.r u i j + u * D.w u i j ≤ _
    rw [hscale] at hr
    have hprod := mul_le_mul hut hw (norm_nonneg _) (by positivity : 0 ≤ 2 * sc xT N)
    linarith
  exact (norm_sub_le_norm_sub_add_norm_sub _ (Sparse.mark (sc xT N) 0 u (D.γ u j)) _).trans
    ((add_le_add hs hf).trans (by linarith))


end ChaosF.Proofs
