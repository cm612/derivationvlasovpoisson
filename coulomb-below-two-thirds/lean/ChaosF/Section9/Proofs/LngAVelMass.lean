module

public import ChaosF.Section9.Proofs.LngAVelBox
public import ChaosF.Section9.Proofs.LngAVisitGrid

/-! # Part F, Section 9: one-visit mass with a launch-velocity restriction -/

@[expose] public section

namespace ChaosF.Proofs

open S3 VisitTest MeasureTheory Set
open scoped ENNReal

private lemma lngA_vel_inv_mesh {Cf K : ℝ} (hK : 1 ≤ K) :
    (vp_c K Cf)⁻¹ ≤ 48 * (max 1 Cf + 1) * K := by
  let B := 48 * (max 1 Cf + 1)
  have hA := le_max_left (1 : ℝ) Cf
  have hB : 0 < B := by dsimp [B]; linarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hBK : 0 < B * K := mul_pos hB hK0
  have ha : 0 < 2 * (max 1 Cf + 1) * (K + 1) := by positivity
  have hb : 0 < 42 * max 1 Cf := by positivity
  have hle₁ : 2 * (max 1 Cf + 1) * (K + 1) ≤ B * K := by
    calc
      _ ≤ 2 * (max 1 Cf + 1) * (2 * K) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ _ := by
        dsimp [B]
        nlinarith [mul_nonneg (show 0 ≤ max 1 Cf + 1 by positivity) hK0.le]
  have hle₂ : 42 * max 1 Cf ≤ B * K := by
    calc
      _ ≤ B := by dsimp [B]; linarith
      _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hB.le
  have hlo : 1 / (B * K) ≤ vp_c K Cf := by
    unfold vp_c
    exact le_min (one_div_le_one_div_of_le ha hle₁) (one_div_le_one_div_of_le hb hle₂)
  simpa only [one_div, inv_inv] using inv_anti₀ (one_div_pos.mpr hBK) hlo

theorem lngA_vel_mass (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ →
      ∀ t₀ ∈ Icc 0 T, ∀ H : ℝ, 4 * H ≤ pad / 2 → H ≤ 1 / 21 →
      max 1 Cf * (4 * H) ≤ 1 / 21 → ∀ K : ℝ, 1 ≤ K → ∀ (N m : ℕ), 2 ≤ N →
      ∀ τ : VisitTest, lngA_GridOk φ t₀ H N m τ → ∀ v : Pos, ∀ V : ℝ, 0 ≤ V →
        RepulsiveChaos.markLaw f t₀ {z | ‖z.2 - v‖ ≤ V ∧ ∃ u, τ.Hit φ t₀ K u z} ≤
          ENNReal.ofReal (C * K ^ 4 * S9.cost τ * V ^ 3) := by
  let P := 1536 * |Cf| * sp_C0 ^ 2
  let B := 48 * (max 1 Cf + 1)
  have hP : 0 ≤ P := by dsimp [P]; positivity
  have hB0 : 0 ≤ B := by dsimp [B]; positivity
  refine ⟨1 + P * B, by linarith [mul_nonneg hP hB0], ?_⟩
  intro f hf φ hφ t₀ ht₀ H hH4 hH1 hHsmall K hK N m hN τ hτ v V hV
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  obtain ⟨hL, hU, hB⟩ := lngA_grid_ok_facts hN hτ
  obtain ⟨hs0, hslab⟩ := hτ.slab
  have hmesh := hτ.mesh
  have hpath : (∃ z : Phase, τ.path = fun u => ref φ t₀ u z) ∨
      (∃ x w : Pos, τ.path = (fun u => (x + u • w, w)) ∧ τ.B ≤ τ.U ^ 2) := by
    obtain ⟨z, _, h | ⟨h, hBU⟩⟩ := hτ.path
    · exact Or.inl ⟨z, h⟩
    · exact Or.inr ⟨z.1, z.2, h, hBU⟩
  let δ := vp_c K Cf * τ.B / τ.U
  have hc : 0 < vp_c K Cf := vp_c_pos K Cf hK0 hf.C_pos.le
  have hc42 : vp_c K Cf ≤ 1 / 42 := by
    have hm := (le_div_iff₀ (show 0 < 42 * max 1 Cf by positivity)).mp (vp_c_le_B K Cf)
    have hA := le_max_left (1 : ℝ) Cf
    nlinarith
  have hδ : 0 < δ := div_pos (mul_pos hc hB) hU
  have hδH : δ ≤ H := by
    have h := mul_le_mul hc42 (show τ.B / τ.U ≤ 3 * H by linarith)
      (div_nonneg hB.le hU.le) (show 0 ≤ (1 / 42 : ℝ) by norm_num)
    have he : δ = vp_c K Cf * (τ.B / τ.U) := by dsimp [δ]; ring
    rw [he]
    linarith
  have hδL : δ ≤ τ.len := by
    have h := mul_le_mul hc42 hmesh (div_nonneg hB.le hU.le) (show 0 ≤ (1 / 42 : ℝ) by norm_num)
    have he : δ = vp_c K Cf * (τ.B / τ.U) := by dsimp [δ]; ring
    rw [he]
    linarith
  let J := Finset.range (⌈τ.len / δ⌉₊ + 1)
  let s (j : ℕ) := τ.start + (j : ℝ) * δ
  let A (j : ℕ) : Set Phase :=
    {z | ‖(ref φ t₀ (s j) z).1 - (τ.path (s j)).1‖ ≤ 2 * τ.B ∧ ‖z.2 - v‖ ≤ V}
  have hcover := vp_test_cover T pad Cf cf f hf φ hφ t₀ ht₀ hf.pad_pos hf.T_pos H hH4 hH1
    K hK0 τ hpath hB hU hs0 hslab hmesh
  have hsub : {z | ‖z.2 - v‖ ≤ V ∧ ∃ u, τ.Hit φ t₀ K u z} ⊆ ⋃ j ∈ J, A j := by
    rintro z ⟨hz, hu⟩
    obtain ⟨j, hj, hp, _⟩ := Set.mem_iUnion₂.mp (hcover hu)
    exact Set.mem_iUnion₂.mpr ⟨j, hj, hp, hz⟩
  let W := Cf * (sp_C0 * (4 * (2 * τ.B)) ^ 3) * (sp_C0 * V ^ 3)
  have hW : 0 ≤ W := by dsimp [W]; have := sp_C0_nonneg; have := hf.C_pos.le; positivity
  have hmass (j : ℕ) (hj : j ∈ J) :
      RepulsiveChaos.markLaw f t₀ (A j) ≤ ENNReal.ofReal W := by
    have hs : 0 ≤ s j := add_nonneg hs0 (mul_nonneg (Nat.cast_nonneg _) hδ.le)
    have hjH : s j ≤ 4 * H := by
      have hh := vp_grid_bound τ.start τ.len δ j hδ hL hj
      dsimp only [s]
      linarith
    have hsPad : s j < pad := by linarith [hf.pad_pos]
    have hsSmall : max 1 Cf * s j ≤ 1 / 21 :=
      (mul_le_mul_of_nonneg_left hjH (by positivity)).trans hHsmall
    exact lngA_vel_box T pad Cf cf f hf φ hφ t₀ ht₀ (s j) hs hsPad hsSmall
      (τ.path (s j)).1 v (2 * τ.B) V (by positivity) hV
  have hcard : (J.card : ℝ) ≤ 3 * (τ.len / δ) := by
    dsimp only [J]
    rw [Finset.card_range]
    exact vp_mesh_count _ ((one_le_div hδ).2 hδL)
  have hnum : 3 * (τ.len / δ) * W = P * (vp_c K Cf)⁻¹ * (S9.cost τ * V ^ 3) := by
    dsimp [δ, W, P, S9.cost]
    rw [abs_of_nonneg hf.C_pos.le]
    field_simp [hc.ne', hU.ne', hB.ne']
    ring
  have hkpow : K ≤ K ^ 4 := by
    calc
      K = K * 1 := (mul_one _).symm
      _ ≤ K * K ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hK0.le
      _ = _ := by ring
  have hcost : 0 ≤ S9.cost τ * V ^ 3 := by unfold S9.cost; positivity
  have hinv : (vp_c K Cf)⁻¹ ≤ B * K ^ 4 :=
    (lngA_vel_inv_mesh (Cf := Cf) hK).trans (mul_le_mul_of_nonneg_left hkpow hB0)
  calc
    _ ≤ RepulsiveChaos.markLaw f t₀ (⋃ j ∈ J, A j) := measure_mono hsub
    _ ≤ ∑ j ∈ J, RepulsiveChaos.markLaw f t₀ (A j) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _j ∈ J, ENNReal.ofReal W := Finset.sum_le_sum hmass
    _ = ENNReal.ofReal ((J.card : ℝ) * W) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (3 * (τ.len / δ) * W) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcard hW)
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [hnum]
      calc
        _ ≤ P * (B * K ^ 4) * (S9.cost τ * V ^ 3) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv hP) hcost
        _ = (P * B) * K ^ 4 * S9.cost τ * V ^ 3 := by ring
        _ ≤ _ := by
          rw [show (1 + P * B) * K ^ 4 * S9.cost τ * V ^ 3 =
            (P * B) * K ^ 4 * S9.cost τ * V ^ 3 + K ^ 4 * (S9.cost τ * V ^ 3) by ring]
          exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg hK0.le _) hcost)

end ChaosF.Proofs
