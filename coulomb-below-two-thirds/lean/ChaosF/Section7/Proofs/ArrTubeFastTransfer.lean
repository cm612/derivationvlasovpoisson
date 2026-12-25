module

public import ChaosF.Section7.Proofs.ArrTubeRequest
public import ChaosF.Section7.Proofs.ArrTubeFast

/-! Transferring a hit between fast windows that share a tube code. -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6

private lemma arr_tube_parameter {l r t : ℝ} (ht : t ∈ Icc l r) :
    ∃ p ∈ Icc (0 : ℝ) 1, t = l + p * (r-l) := by
  by_cases hlr : l = r
  · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    have he := le_antisymm (ht.2.trans_eq hlr.symm) ht.1
    simpa using he
  · have hpos : 0 < r-l := sub_pos.mpr (lt_of_le_of_ne (ht.1.trans ht.2) hlr)
    refine ⟨(t-l)/(r-l), ⟨div_nonneg (sub_nonneg.mpr ht.1) hpos.le,
      (div_le_one hpos).mpr (sub_le_sub_right ht.2 _)⟩, ?_⟩
    rw [div_mul_cancel₀ _ hpos.ne']
    ring

theorem arr_tube_fast_transfer {F : Pred} {s : ℝ} {N : ℕ} {pad Cf cf : ℝ}
    (h : arr_WindowSetup F s N pad Cf cf) {W W' : arr_Window}
    (hv : W.Valid F N) (hv' : W'.Valid F N) {y u : ℝ} (hy : scRf N ≤ y)
    (hf : (N : ℝ)^2 < ‖W.w.2‖) (hf' : (N : ℝ)^2 < ‖W'.w.2‖)
    {g : TubeIndex}
    (hg : arr_TubeClose (N := N) (F.E.φ W.l s W.w).1 ((W.r-W.l) • W.w.2) W.l g)
    (hg' : arr_TubeClose (N := N) (F.E.φ W'.l s W'.w).1 ((W'.r-W'.l) • W'.w.2) W'.l g)
    {z : Phase} (hz : arr_Window.Bounded N z) (hit : W.Hit F.E s y u z) :
    ∃ t ∈ Icc W'.l W'.r, ‖(F.E.φ t s W'.w).1 - (F.E.φ t s z).1‖ ≤ 4*y := by
  obtain ⟨t, ht, hhit, _⟩ := hit
  obtain ⟨p, hp, ht'⟩ := arr_tube_parameter ht
  let t' := W'.l + p * (W'.r-W'.l)
  have hti : t' ∈ Icc W'.l W'.r := by
    have hd := sub_nonneg.mpr hv'.2.1
    have hp₀ := mul_nonneg hp.1 hd
    have hp₁ := mul_le_of_le_one_left hd hp.2
    constructor <;> dsimp [t'] <;> linarith
  have hs : s ∈ Icc 0 F.E.T := ⟨h.start.trans h.time.1, h.time.2.trans h.stop⟩
  have htime (V : arr_Window) (hV : V.Valid F N) :
      V.l ∈ Icc 0 F.E.T ∧ V.r ∈ Icc 0 F.E.T :=
    ⟨⟨h.start.trans hV.1, (hV.2.1.trans hV.2.2.1).trans h.stop⟩,
      ⟨(h.start.trans hV.1).trans hV.2.1, hV.2.2.1.trans h.stop⟩⟩
  obtain ⟨hl, hr⟩ := htime W hv
  obtain ⟨hl', hr'⟩ := htime W' hv'
  have hzp : ‖z.2‖ ≤ (N : ℝ) := hz.2.trans h.speed
  have h₁ := arr_tube_fast h.env hs h.pop h.force hl hr hv.2.1 h.short W.w z hv.2.2.2 hf hzp p hp
  have h₂ := arr_tube_fast h.env hs h.pop h.force hl' hr' hv'.2.1 h.short W'.w z hv'.2.2.2 hf' hzp p hp
  let R (V : arr_Window) (t : ℝ) := (F.E.φ t s V.w).1 - (F.E.φ t s z).1
  let A (V : arr_Window) := ((F.E.φ V.l s V.w).1 + p • ((V.r-V.l) • V.w.2)) - (F.E.φ V.l s z).1
  have h₁' : ‖R W t - A W‖ ≤ 4 / (N : ℝ) := ht'.symm ▸ h₁
  have h₂' : ‖R W' t' - A W'‖ ≤ 4 / (N : ℝ) := h₂
  have hhit' : ‖R W t‖ ≤ y := by simpa only [R, norm_sub_rev] using hhit
  obtain ⟨hx, hvel, hlag⟩ := arr_tube_close hg hg'
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.pop; omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hmesh : tubeMesh N ≤ 1 / (N : ℝ)^2 := by
    unfold tubeMesh
    exact div_le_div_of_nonneg_left one_pos.le (pow_pos hn₀ _)
      (pow_le_pow_right₀ hn (by decide))
  have hmesh' : tubeMesh N ≤ 1 / (N : ℝ) := hmesh.trans
    (div_le_div_of_nonneg_left one_pos.le hn₀ (by nlinarith only [hn, sq_nonneg ((N:ℝ)-1)]))
  have hpos :
      ‖(F.E.φ W.l s z).1 - (F.E.φ W'.l s z).1‖ ≤ 4 / (N : ℝ) := by
    have hcoef : ‖z.2‖ + Cf * F.E.T ≤ 2 * (N : ℝ) := by linarith [h.force]
    have hlag' := hlag.trans (mul_le_mul_of_nonneg_left hmesh (by norm_num : (0:ℝ) ≤ 2))
    calc
      _ ≤ (‖z.2‖ + Cf * F.E.T) * |W.l - W'.l| := out_ref_position_modulus h.env hs z hl hl'
      _ ≤ (2 * (N : ℝ)) * (2 * (1 / (N : ℝ)^2)) :=
        mul_le_mul hcoef hlag' (abs_nonneg _) (by positivity)
      _ = _ := by field_simp; norm_num
  have hA : ‖A W - A W'‖ ≤ 8 / (N : ℝ) := by
    have he : A W - A W' =
        ((F.E.φ W.l s W.w).1 - (F.E.φ W'.l s W'.w).1) +
          p • (((W.r-W.l) • W.w.2) - ((W'.r-W'.l) • W'.w.2)) -
          ((F.E.φ W.l s z).1 - (F.E.φ W'.l s z).1) := by
      unfold A
      rw [smul_sub]
      abel
    have hvel' :
        ‖p • (((W.r-W.l) • W.w.2) - ((W'.r-W'.l) • W'.w.2))‖ ≤ 2 * tubeMesh N := by
      rw [norm_smul, Real.norm_of_nonneg hp.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hp.2).trans hvel
    rw [he]
    refine (norm_sub_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hx hvel')) hpos).trans ?_)
    have hbound := mul_le_mul_of_nonneg_left hmesh' (by norm_num : (0:ℝ) ≤ 4)
    simp only [div_eq_mul_inv, one_mul] at hbound hpos ⊢
    linarith only [hbound, hpos]
  have htri₁ := norm_sub_le_norm_sub_add_norm_sub (R W' t') (A W') (R W t)
  have htri₂ := norm_sub_le_norm_sub_add_norm_sub (A W') (A W) (R W t)
  rw [norm_sub_rev (A W') (A W), norm_sub_rev (A W) (R W t)] at htri₂
  have hR : ‖R W' t' - R W t‖ ≤ 16 / (N : ℝ) := by
    simp only [div_eq_mul_inv] at h₁' h₂' hA ⊢
    linarith only [htri₁, htri₂, h₁', h₂', hA]
  have htotal := norm_add_le (R W' t' - R W t) (R W t)
  rw [sub_add_cancel] at htotal
  have hmeshY : 32 / (N : ℝ) ≤ y := h.mesh.trans hy
  refine ⟨t', hti, htotal.trans ?_⟩
  have hInv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.mpr hn₀.le
  simp only [div_eq_mul_inv] at hR hmeshY
  linarith only [hR, hhit', hmeshY, hInv]

end ChaosF.Proofs
