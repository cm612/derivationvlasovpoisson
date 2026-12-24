module

public import ChaosF.Section9.Proofs.LngAVisitGrid

/-! # Part F, Section 9: one-visit probability for the long catalogue -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 VisitTest MeasureTheory Set Classical
open scoped ENNReal

/-- A bound for the one-visit constant after extracting the fourth power of the velocity tolerance. -/
noncomputable def lngA_visit_coeff (Cf M : ℝ) : ℝ :=
  1 + 3 * (8 * Cf * sp_C0 * (27 * sp_C0 + M)) * (48 * (max 1 Cf + 1))

lemma lngA_visit_constant {Cf M : ℝ} (hCf : 0 ≤ Cf) (hM : 0 ≤ M) :
    0 < lngA_visit_coeff Cf M ∧
      ∀ K ≥ (1 : ℝ), vp_C1 (K + 1) Cf M ≤ lngA_visit_coeff Cf M * K ^ 4 := by
  have hA := le_max_left (1 : ℝ) Cf
  have hC0 := sp_C0_nonneg
  let B := 48 * (max 1 Cf + 1)
  let C := 8 * Cf * sp_C0 * (27 * sp_C0 + M)
  have hB : 0 < B := by dsimp [B]; linarith
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hcoeff : lngA_visit_coeff Cf M = 1 + 3 * C * B := rfl
  refine ⟨by rw [hcoeff]; nlinarith [mul_nonneg hC hB.le], fun K hK => ?_⟩
  have hK0 : 0 < K := zero_lt_one.trans_le hK
  have hc : 0 < vp_c (K + 1) Cf := vp_c_pos _ _ (by linarith) hCf
  have hBK : 0 < B * K := mul_pos hB hK0
  have hmesh : (vp_c (K + 1) Cf)⁻¹ ≤ B * K := by
    have ha : 0 < 2 * (max 1 Cf + 1) * (K + 1 + 1) := by positivity
    have hb : 0 < 42 * max 1 Cf := by positivity
    have hle₁ : 2 * (max 1 Cf + 1) * (K + 1 + 1) ≤ B * K := by
      calc
        _ ≤ 2 * (max 1 Cf + 1) * (3 * K) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ _ := by
          dsimp [B]
          nlinarith [mul_nonneg (show 0 ≤ max 1 Cf + 1 by positivity) hK0.le]
    have hle₂ : 42 * max 1 Cf ≤ B * K := by
      calc
        _ ≤ B := by dsimp [B]; linarith
        _ ≤ _ := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hK hB.le
    have hlo : 1 / (B * K) ≤ vp_c (K + 1) Cf := by
      unfold vp_c
      exact le_min (one_div_le_one_div_of_le ha hle₁) (one_div_le_one_div_of_le hb hle₂)
    have h := inv_anti₀ (one_div_pos.mpr hBK) hlo
    simpa only [one_div, inv_inv] using h
  have hpow : (K + 1 + 1) ^ 3 ≤ 27 * K ^ 3 := by
    calc
      _ ≤ (3 * K) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) _
      _ = _ := by ring
  have hbox : vp_Cbox (K + 1) Cf M ≤ C * K ^ 3 := by
    unfold vp_Cbox
    have hinner : sp_C0 * (K + 1 + 1) ^ 3 + M ≤ (27 * sp_C0 + M) * K ^ 3 := by
      calc
        _ ≤ sp_C0 * (27 * K ^ 3) + M * K ^ 3 :=
          add_le_add (mul_le_mul_of_nonneg_left hpow hC0)
            (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (one_le_pow₀ hK) hM)
        _ = _ := by ring
    calc
      _ ≤ 8 * Cf * sp_C0 * ((27 * sp_C0 + M) * K ^ 3) :=
        mul_le_mul_of_nonneg_left hinner (by positivity)
      _ = _ := by dsimp [C]; ring
  unfold vp_C1
  rw [div_eq_mul_inv]
  calc
    _ ≤ (3 * (C * K ^ 3)) * (B * K) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hbox (by norm_num)) hmesh
        (inv_nonneg.mpr hc.le) (by positivity)
    _ = (3 * C * B) * K ^ 4 := by ring
    _ ≤ _ := by
      rw [hcoeff]
      exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hK0.le _)

lemma lngA_visit_grid_mass {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {H K M : ℝ} (hH4 : 4 * H ≤ pad / 2) (hH1 : H ≤ 1 / 21) (hK : 1 ≤ K) (hM0 : 0 ≤ M)
    (hM : ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-cf * ‖v‖)) ≤ ENNReal.ofReal M)
    {N m : ℕ} (hN : 2 ≤ N) (Lst : Finset VisitTest) (hLst : Lst ⊆ lngA_long_grid φ t₀ H N m) :
    RepulsiveChaos.markLaw f t₀ {z | ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ (K + 1) u z} ≤
      ENNReal.ofReal (lngA_visit_coeff Cf M * K ^ 4 * ∑ τ ∈ Lst, τ.mean) := by
  obtain ⟨hC, hconst⟩ := lngA_visit_constant hf.C_pos.le hM0
  let E (τ : VisitTest) : Set Phase := {z | ∃ u, τ.Hit φ t₀ (K + 1) u z}
  have heq : {z | ∃ τ ∈ Lst, ∃ u, τ.Hit φ t₀ (K + 1) u z} = ⋃ τ ∈ Lst, E τ := by
    ext z
    simp [E]
  have hmean (τ : VisitTest) (hτ : τ ∈ Lst) : 0 ≤ τ.mean := by
    obtain ⟨hL, hU, _⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok (hLst hτ))
    exact vp_mean_nonneg τ hL hU.le
  rw [heq]
  calc
    _ ≤ ∑ τ ∈ Lst, RepulsiveChaos.markLaw f t₀ (E τ) := measure_biUnion_finset_le _ _
    _ ≤ ∑ τ ∈ Lst, ENNReal.ofReal (lngA_visit_coeff Cf M * K ^ 4 * τ.mean) := by
      refine Finset.sum_le_sum fun τ hτ => ?_
      have hok := lngA_long_grid_mem_ok (hLst hτ)
      obtain ⟨_, hU, hB⟩ := lngA_grid_ok_facts hN hok
      have hpath : (∃ z : Phase, τ.path = fun u => ref φ t₀ u z) ∨
          (∃ p v : Pos, τ.path = (fun u => (p + u • v, v)) ∧ τ.B ≤ τ.U ^ 2) := by
        obtain ⟨z, _, h | ⟨h, hBU⟩⟩ := hok.path
        · exact Or.inl ⟨z, h⟩
        · exact Or.inr ⟨z.1, z.2, h, hBU⟩
      refine (vp_one_visit_test T pad Cf cf f hf φ hφ t₀ ht hf.pad_pos hf.T_pos H hH4 hH1
        (K + 1) (by linarith) M hM0 hM τ hpath hB hU hok.slab.1 hok.slab.2 hok.mesh).trans ?_
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hconst K hK) (hmean τ hτ))
    _ = _ := by
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
      exact fun τ hτ => mul_nonneg (mul_nonneg hC.le (pow_nonneg (by linarith) _)) (hmean τ hτ)

end ChaosF.Proofs
