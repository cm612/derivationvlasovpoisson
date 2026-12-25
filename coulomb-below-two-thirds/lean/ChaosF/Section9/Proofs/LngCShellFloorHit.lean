module

public import ChaosF.Section9.Proofs.LngCShellBox
public import ChaosF.Section9.Proofs.LngCShellFlight

/-! Every shell contact from a floor box is detected by its enlarged straight tube. -/

@[expose] public section

namespace ChaosF.Proofs

open Set
open S3 (Block VisitTest sc)
open S9

theorem lngC_shell_floor_hit {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N)
    (z U a : ℝ) (m₁ : ℕ) (hm₁ : 7 ≤ m₁) (A : ℝ) (hA : 0 < A) (hAl : A ≤ lngC_slabLen N z U) (w : ℝ) (hw : 0 < w) (hwU : w ≤ U)
    (e : cp_Lat) (hx : ‖(A * w) • (mx_pt e).1‖ ≤ (N : ℝ)^6)
    (hv : ‖w • (mx_pt e).2‖ ≤ (N : ℝ)^6)
    (hwidth : 4 * A * w ≤ P.Lv N * lngC_width N z U)
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (ht : a + lngC_slabLen N z U ≤ 3 * sc xT N)
    (hU : 0 < U) (hLv : 8 ≤ P.Lv N) (hcut : sc xb N ≤ lngC_width N z U) :
    ∃ τ : VisitTest, lngC_ShellTubeOk (N := N) P z U m₁ τ ∧
      ∀ i l u, u ∈ Icc a (a + A) → lngC_ShellContact D U u l i →
        lngC_floor A w (u-a) e (D.γ u l).1 (D.γ u l).2 →
        ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ U → lngC_ShellTubeHit P D U i τ u := by
  let x : Pos := (A*w) • (mx_pt e).1
  let v : Pos := w • (mx_pt e).2
  let ζ : Phase := (x - a • v, v)
  have hN₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hζ : ‖ζ‖ ≤ (N : ℝ)^m₁ :=
    (lngC_box_launch_norm hN ha ha₁ x v hx hv).trans (pow_le_pow_right₀ hN₁ hm₁)
  obtain ⟨τ, hok, _, _, hhit⟩ := lngC_shell_box P D z U a m₁ ζ hζ ha ht
  refine ⟨τ, hok, ?_⟩
  intro i l u hu hc hf htrack
  have hs : |u-a| ≤ A := by
    rw [abs_of_nonneg (sub_nonneg.mpr hu.1)]
    exact sub_le_iff_le_add.mpr (by simpa [add_comm] using hu.2)
  have hflight : ζ.1 + u • ζ.2 = x + (u - a) • v := by
    dsimp only [ζ]
    rw [sub_smul]
    abel
  obtain ⟨hp, hvs⟩ := lngC_shell_flight hA hw hf hs
  apply hhit i u ⟨hu.1, hu.2.trans (add_le_add_right hAl a)⟩
  · change ‖ζ.1 + u • ζ.2 - (D.γ u i).1‖ ≤ P.Lv N * lngC_width N z U
    have hd : ‖ζ.1 + u • ζ.2 - (D.γ u l).1‖ ≤ 2*A*w := by
      rw [hflight, norm_sub_rev]
      exact hp
    have hB : 0 ≤ lngC_width N z U := ((lp_sc_pos (by exact_mod_cast hN) xb).le).trans hcut
    have hhalf : lngC_width N z U ≤ (P.Lv N * lngC_width N z U) / 2 := by
      have hm := mul_le_mul_of_nonneg_right (show 2 ≤ P.Lv N by linarith) hB
      linarith
    calc
      _ ≤ ‖ζ.1 + u • ζ.2 - (D.γ u l).1‖ + ‖(D.γ u l).1 - (D.γ u i).1‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (P.Lv N * lngC_width N z U) / 2 + (P.Lv N * lngC_width N z U) / 2 :=
        add_le_add (by linarith [hd]) (hc.1.trans (hcut.trans hhalf))
      _ = _ := by ring
  · have hv₁ := norm_sub_le_norm_sub_add_norm_sub v (D.γ u l).2 (D.γ u i).2
    have hv₂ := norm_sub_le_norm_sub_add_norm_sub (D.γ u l).2 (D.bar u i).2 (D.γ u i).2
    rw [norm_sub_rev v (D.γ u l).2] at hv₁
    rw [norm_sub_rev (D.bar u i).2 (D.γ u i).2] at hv₂
    have hrel := hc.2.2
    change ‖v - (D.γ u i).2‖ ≤ P.Lv N * U
    have hvs' : ‖(D.γ u l).2 - v‖ ≤ U := hvs.trans hwU
    have h₄ : ‖v - (D.γ u i).2‖ ≤ 4*U := by linarith
    exact h₄.trans (mul_le_mul_of_nonneg_right (by linarith) hU.le)

end ChaosF.Proofs
