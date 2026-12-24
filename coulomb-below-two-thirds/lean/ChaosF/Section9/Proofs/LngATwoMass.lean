module

public import ChaosF.Section9.Proofs.LngAVisitGrid
public import ChaosF.Section9.Proofs.TubeCounts

/-! # Part F, Section 9: two separated visits by one mark -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest Set
open scoped ENNReal

private lemma lngA_two_inv_mesh {Cf K : ℝ} (hK : 1 ≤ K) :
    (vp_c K Cf)⁻¹ ≤ (48 * (max 1 Cf + 1)) * K := by
  let A := max 1 Cf
  have hA : 1 ≤ A := le_max_left _ _
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  unfold vp_c
  change (min (1 / (2 * (A + 1) * (K + 1))) (1 / (42 * A)))⁻¹ ≤
    (48 * (A + 1)) * K
  rcases min_choice (1 / (2 * (A + 1) * (K + 1))) (1 / (42 * A)) with h | h
  · rw [h, one_div, inv_inv]
    have hmul := mul_le_mul_of_nonneg_left (show K + 1 ≤ 2 * K by linarith)
      (show 0 ≤ 2 * (A + 1) by linarith)
    nlinarith [mul_nonneg (show 0 ≤ A + 1 by linarith) hK0.le]
  · rw [h, one_div, inv_inv]
    calc
      _ ≤ 48 * (A + 1) := by linarith
      _ ≤ _ := by
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hK (show 0 ≤ 48 * (A + 1) by linarith)

private lemma lngA_two_path {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ}
    {τ : VisitTest} (hτ : lngA_GridOk φ t₀ H N m τ) :
    (∃ z : Phase, τ.path = fun u => ref φ t₀ u z) ∨
      (∃ x v : Pos, τ.path = (fun u => (x + u • v, v)) ∧ τ.B ≤ τ.U ^ 2) := by
  obtain ⟨z, _, h | ⟨h, hBU⟩⟩ := hτ.path
  · exact Or.inl ⟨z, h⟩
  · exact Or.inr ⟨z.1, z.2, h, hBU⟩

theorem lngA_two_mass (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ K : ℝ, 1 ≤ K →
      ∀ m : ℕ, ∀ τ τ' : VisitTest,
        lngA_GridOk φ t₀ (sc xT N) N m τ → lngA_GridOk φ t₀ (sc xT N) N m τ' →
        ∀ D' : ℝ, 0 < D' → τ.B / τ.U ≤ D' → τ'.B / τ'.U ≤ D' →
        RepulsiveChaos.markLaw f t₀ {z | τ.Hit₂ φ t₀ K D' τ' z z} ≤
          ENNReal.ofReal (C * K ^ 2 * τ.mean₂ D' τ') := by
  by_cases hgood : 0 < T ∧ 0 < pad
  swap
  · exact ⟨1, one_pos, 0, fun _ hf => (hgood ⟨hf.T_pos, hf.pad_pos⟩).elim⟩
  obtain ⟨hT, hpad⟩ := hgood
  obtain ⟨B₀, u₀, hB₀, hu₀, hTM⟩ := vp_tm_const T pad Cf cf hpad hT
  let B := 48 * (max 1 Cf + 1)
  let C := (9 * 32768 * B₀) * B ^ 2
  have hA : 0 < max 1 Cf := zero_lt_one.trans_le (le_max_left _ _)
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  let ε := min (min (pad / 16) (1 / 21)) (min (u₀ / 4) (1 / (84 * max 1 Cf)))
  have hε : 0 < ε := lt_min (lt_min (by positivity) (by norm_num))
    (lt_min (by positivity) (by positivity))
  obtain ⟨N₀, hN₀⟩ := tube_xT_small ε hε
  refine ⟨C, hC, N₀, ?_⟩
  intro f hf φ hφ N hN hN2 t₀ ht₀ K hK m τ τ' hτ hτ' D' hD hstep hstep'
  let H := sc xT N
  have hHε : H ≤ ε := hN₀ N hN
  have hHp : 0 < H := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hH8 : 8 * H ≤ pad / 2 := by
    have h := hHε.trans ((min_le_left _ _).trans (min_le_left _ _))
    linarith
  have hH1 : H ≤ 1 / 21 := hHε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hHu : 4 * H ≤ u₀ := by
    have h := hHε.trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hHs : max 1 Cf * (4 * H) ≤ 1 / 21 := by
    have h := hHε.trans ((min_le_right _ _).trans (min_le_right _ _))
    have hmul := (le_div_iff₀ (show 0 < 84 * max 1 Cf by positivity)).mp h
    nlinarith
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < vp_c K Cf := vp_c_pos K Cf hK0 hf.C_pos.le
  have hc42 : vp_c K Cf ≤ 1 / 42 := by
    have h := (le_div_iff₀ (show 0 < 42 * max 1 Cf by positivity)).mp (vp_c_le_B K Cf)
    nlinarith [le_max_left (1 : ℝ) Cf]
  have smallGrid (γ : VisitTest) (hb : 0 < γ.B) (hu : 0 < γ.U) (hγ : γ.B / γ.U ≤ D') :
      vp_c K Cf * γ.B / γ.U ≤ D' / 8 := by
    calc
      _ = vp_c K Cf * (γ.B / γ.U) := by ring
      _ ≤ (1 / 42) * D' := mul_le_mul hc42 hγ (div_nonneg hb.le hu.le) (by norm_num)
      _ ≤ _ := by linarith
  obtain ⟨hL, hU, hBτ⟩ := lngA_grid_ok_facts hN2 hτ
  obtain ⟨hL', hU', hBτ'⟩ := lngA_grid_ok_facts hN2 hτ'
  refine (vp_case_a T pad Cf cf f hf φ hφ hpad hT t₀ ht₀ H hHp hH8 hH1 hHs K hK0 B₀ u₀ hB₀
    (hTM f hf φ hφ) hHu τ τ' (lngA_two_path hτ) hBτ hU hτ.slab.1 hτ.slab.2 hτ.mesh
    (lngA_two_path hτ') hBτ' hU' hτ'.slab.1 hτ'.slab.2 hτ'.mesh D' hD
    (smallGrid τ hBτ hU hstep) (smallGrid τ' hBτ' hU' hstep')).trans ?_
  apply ENNReal.ofReal_le_ofReal
  apply mul_le_mul_of_nonneg_right _ (vp_mean2_nonneg D' hD τ τ' hL hL' hU.le hU'.le)
  have hInv : (vp_c K Cf)⁻¹ ≤ B * K := lngA_two_inv_mesh hK
  rw [div_eq_mul_inv, ← inv_pow]
  calc
    _ ≤ (9 * 32768 * B₀) * (B * K) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hc.le) hInv _) (by positivity)
    _ = C * K ^ 2 := by dsimp only [C]; ring

end ChaosF.Proofs
