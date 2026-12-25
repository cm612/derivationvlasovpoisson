module

public import ChaosF.Section9.Proofs.TubeOmit
public import ChaosF.Section9.LongDefs

/-! Uniform tube counts for a fixed class of labels from the finite tube grid. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set Classical

/-- Grid counts for a class of labels imply the tube bound with the same class factor. -/
lemma lngC_colour_tube {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T) (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad)
    (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21) (Q : Fin N → Prop) (g C : ℝ)
    (hg : 0 ≤ g) (hc : 0 ≤ C) (hC : 128 * C ≤ P.C) (hmc : 4 ≤ P.mc)
    (hcount : ∀ τ ∈ s9TubeGrid D.φ D.t₀ (sc xT N) N P.m,
      ((live D.O fun j => Q j ∧ ∃ u, τ.Hit D.φ D.t₀ 17 u (D.γ 0 j)).card : ℝ) ≤
        C * logScale N ^ 4 * (1 + g * (N * τ.mean))) :
    TubeCounts P D.φ D.t₀ (D.γ 0) D.O Q g := by
  intro z hz u l y U hu hul hy hpoly
  have hb := hpoly y (by simp)
  have hv := hpoly U (by simp)
  rw [vc_rpow_neg] at hb hv
  have hNp : 0 < (N : ℝ) ^ P.m := by positivity
  have hbp := (inv_pos.mpr hNp).trans_le hb.1
  have hvp := (inv_pos.mpr hNp).trans_le hv.1
  have hH0 : 0 ≤ sc xT N := by unfold sc; positivity
  let τ : VisitTest := ⟨fun v => ref D.φ D.t₀ v z, u, l, y, U⟩
  have hτ : TubeGridOk D.φ D.t₀ (sc xT N) τ :=
    ⟨⟨z, rfl⟩, ⟨hu, hul⟩, hbp, hvp, (div_le_iff₀ hvp).mpr hy⟩
  obtain ⟨σ, hσ, hhit, hl₁, hl₂, hb₁, hb₂, hu₁, hu₂⟩ :=
    tube_disc_ref hf hφ ht hN (K := 16) (by norm_num) hH1 hHpad hHg hH0 τ z hz rfl hτ hb hv
  have hsub : tubeCount D.φ D.t₀ (D.γ 0) (live D.O Q) (Icc u (u + l)) y U z ⊆
      live D.O (fun j => Q j ∧ ∃ v, σ.Hit D.φ D.t₀ 17 v (D.γ 0 j)) := by
    intro j hj
    obtain ⟨hj', v, hv, hpos, hvel⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hjO, hQ⟩ := Finset.mem_filter.mp hj'
    simp only [live, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hjO, hQ, v,
      by simpa only [show (16 : ℝ) + 1 = 17 by norm_num] using hhit v _ ⟨hv, hpos, hvel⟩⟩
  have hlen : 0 ≤ τ.len := (div_pos hbp hvp).le.trans hτ.mesh
  have hm := vc_mean_ratio τ σ hlen hvp hl₂ (hlen.trans hl₁) hb₂ (hbp.le.trans hb₁)
    hu₂ (hvp.le.trans hu₁)
  have hmτ := vp_mean_nonneg τ hlen hvp.le
  have hfactor : 1 + g * ((N : ℝ) * σ.mean) ≤ 128 * (1 + g * ((N : ℝ) * τ.mean)) := by
    have h := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg N)) hg
    linarith only [h]
  have hlog : 1 ≤ logScale N := vc_L_ge_one hN
  have hpow : logScale N ^ 4 ≤ logScale N ^ P.mc := pow_le_pow_right₀ hlog hmc
  have hfac₀ : 0 ≤ 1 + g * ((N : ℝ) * τ.mean) := by positivity
  have hC₀ : 0 ≤ P.C := (mul_nonneg (by norm_num) hc).trans hC
  calc
    _ ≤ ((live D.O fun j => Q j ∧ ∃ v, σ.Hit D.φ D.t₀ 17 v (D.γ 0 j)).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hsub)
    _ ≤ C * logScale N ^ 4 * (1 + g * (N * σ.mean)) := hcount σ hσ
    _ ≤ C * logScale N ^ 4 * (128 * (1 + g * (N * τ.mean))) :=
      mul_le_mul_of_nonneg_left hfactor (by positivity)
    _ = (128 * C) * logScale N ^ 4 * (1 + g * (N * τ.mean)) := by ring
    _ ≤ P.C * logScale N ^ P.mc * (1 + g * (N * τ.mean)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hC hpow (by positivity) hC₀) hfac₀
    _ = _ := by unfold Pm.Lc VisitTest.mean τ; ring

end ChaosF.Proofs
