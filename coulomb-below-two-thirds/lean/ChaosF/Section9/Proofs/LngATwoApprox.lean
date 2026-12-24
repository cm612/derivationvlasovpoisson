module

public import ChaosF.Section9.Proofs.LngADiscretise

/-! # Rounding two prescribed lists

The comparison of sums follows Section 3, ListDom.ld_dom. Increasing
the mesh exponent first permits any prescribed polynomial tolerance.
-/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical

lemma lngA_poly {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {τ : VisitTest} (hτ : lngA_GridOk φ t₀ (sc xT N) N m τ) :
    ((N : ℝ) ^ m)⁻¹ ≤ τ.B ∧ τ.B ≤ (N : ℝ) ^ m ∧ ((N : ℝ) ^ m)⁻¹ ≤ τ.U ∧ τ.U ≤ (N : ℝ) ^ m := by
  have hB := hτ.poly τ.B (by simp)
  have hU := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hB hU
  exact ⟨hB.1, hB.2, hU.1, hU.2⟩

theorem lngA_two_approx {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) (k : ℕ)
    (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad) (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc xT N) {D' : ℝ} (hD' : ((N : ℝ) ^ m)⁻¹ ≤ D') (L₁ L₂ : Finset VisitTest)
    (hL : ∀ τ ∈ L₁ ∪ L₂, lngA_GridOk φ t₀ (sc xT N) N m τ ∧ τ.B / τ.U ≤ D' / 8) :
    let Γ := (lngA_long_grid φ t₀ (sc xT N) N (ld_m' (m+k))).image ld_dbl
    ∃ Λ₁ Λ₂ : Finset VisitTest, Λ₁.card ≤ L₁.card ∧ Λ₂.card ≤ L₂.card ∧
      Λ₁ ⊆ Γ ∧ Λ₂ ⊆ Γ ∧ 0 < ld_D0 (vc_eps N (ld_m' (m+k))) D' ∧
      (∀ σ ∈ Λ₁ ∪ Λ₂, lngA_GridOk φ t₀ (sc xT N) N (ld_m' (m+k) + 2) σ ∧ σ.B / σ.U ≤ ld_D0 (vc_eps N (ld_m' (m+k))) D' / 8) ∧
      (N : ℝ) * ∑ σ ∈ Λ₁, ∑ σ' ∈ Λ₂, σ.meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ' ≤
        1024 * ((N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ') +
          ((N : ℝ) * ((N : ℝ) ^ (9*k+10))⁻¹) * ((L₁.card : ℝ) * L₂.card) ∧
      ∀ z z' : Phase, (∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' z z') →
        ∃ σ ∈ Λ₁, ∃ σ' ∈ Λ₂, σ.Hit₂ φ t₀ (K + 1) (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ' z z' := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
  have hε := vc_eps_pos hN (ld_m' (m+k))
  have hεf := ld_eps_small (m := m) (m' := ld_m' (m+k)) hN (by unfold ld_m'; omega)
  have hsmall : 81920 * ((N : ℝ) ^ m) ^ 9 * vc_eps N (ld_m' (m+k)) * (N : ℝ) ^ (9*k+10) ≤ 1 := by
    have h := (ld_eps_small hN (ld_m'_ge (m+k))).2
    rw [pow_add (N : ℝ) m k, mul_pow] at h
    rw [pow_add, mul_comm 9 k, pow_mul]
    linarith only [h]
  have hd : ((N : ℝ) ^ (m+k))⁻¹ ≤ D' :=
    (inv_anti₀ (pow_pos hNr _) (pow_le_pow_right₀ hN1 (by omega : m ≤ m+k))).trans hD'
  have hDb := ld_D0_bounds hX1 hε hεf.1 hD'
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos hNr m)
  have hD0pos : 0 < ld_D0 (vc_eps N (ld_m' (m+k))) D' := by linarith [hDb.1]
  have hM : (0 : ℝ) < (N : ℝ) ^ (9*k+10) := by positivity
  have hex : ∀ τ ∈ L₁ ∪ L₂, ∃ σ, σ ∈ lngA_long_grid φ t₀ (sc xT N) N (ld_m' (m+k)) ∧
      ld_Rel (vc_eps N (ld_m' (m+k))) τ σ ∧
      (∀ u z, τ.Hit φ t₀ K u z → (ld_dbl σ).Hit φ t₀ (K + 1) u z) ∧
      lngA_GridOk φ t₀ (sc xT N) N (ld_m' (m+k) + 2) (ld_dbl σ) ∧
      (ld_dbl σ).B / (ld_dbl σ).U ≤ ld_D0 (vc_eps N (ld_m' (m+k))) D' / 8 :=
    fun τ hτ => lngA_long_choice hf hφ ht hN hK hH1 hHpad hHg hH0 hd τ
      (lngA_grid_mono (hL τ hτ).1 (Nat.le_add_right m k) hN) (hL τ hτ).2
  choose! g hgm hgr hgh hgo hgq using hex
  -- the nonnegativity of the doubled grid tests
  have hnn : ∀ τ ∈ L₁ ∪ L₂, 0 ≤ (ld_dbl (g τ)).U ∧ 0 ≤ (ld_dbl (g τ)).B ∧ 0 ≤ (ld_dbl (g τ)).len :=
    fun τ hτ => by
      obtain ⟨hl,hu,hb⟩ := lngA_grid_ok_facts hN (hgo τ hτ)
      exact ⟨hu.le,hb.le,hl⟩
  -- the mean of the grid pair, as in `ld_pair`
  have hpair : ∀ τ ∈ L₁, ∀ τ' ∈ L₂,
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') (ld_dbl (g τ')) ≤
        1024 * τ.meanSharp D' τ' + ((N : ℝ) ^ (9*k+10))⁻¹ := by
    intro τ hτ τ' hτ'
    obtain ⟨hBl, hBu, hUl, hUu⟩ := lngA_poly (hL τ (Finset.mem_union_left _ hτ)).1
    obtain ⟨hBl', hBu', hUl', hUu'⟩ := lngA_poly (hL τ' (Finset.mem_union_right _ hτ')).1
    exact ld_pair hX1 hε hεf.1 hsmall hM hD' ⟨hUl, hUu⟩ ⟨hBl, hBu⟩ ⟨hUl', hUu'⟩ ⟨hBl', hBu'⟩
      (hgr τ (Finset.mem_union_left _ hτ)) (hgr τ' (Finset.mem_union_right _ hτ'))
  -- nonnegativity of the means of the grid lists
  have hmsnn : ∀ τ ∈ L₁ ∪ L₂, ∀ τ' ∈ L₁ ∪ L₂, 0 ≤ (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D')
      (ld_dbl (g τ')) := fun τ hτ τ' hτ' =>
    ld_ms_nonneg hD0pos (hnn τ hτ).1 (hnn τ' hτ').1 (hnn τ hτ).2.2 (hnn τ' hτ').2.2
  have hinner : ∀ τ ∈ L₁, ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ' ≤
        ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') (ld_dbl (g τ')) :=
    fun τ hτ => ld_img_sum L₂ (fun τ' => ld_dbl (g τ'))
      (fun σ' => (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ')
      (fun τ' hτ' => hmsnn τ (Finset.mem_union_left _ hτ) τ' (Finset.mem_union_right _ hτ'))
  have houter_nn : ∀ τ ∈ L₁, 0 ≤ ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ' := by
    intro τ hτ
    refine Finset.sum_nonneg fun σ' hσ' => ?_
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hσ'
    exact hmsnn τ (Finset.mem_union_left _ hτ) τ' (Finset.mem_union_right _ hτ')
  have houter : ∑ σ ∈ L₁.image (fun τ => ld_dbl (g τ)), ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      σ.meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ' ≤
        ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') (ld_dbl (g τ')) :=
    le_trans (ld_img_sum L₁ (fun τ => ld_dbl (g τ))
      (fun σ => ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')), σ.meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ')
      houter_nn) (Finset.sum_le_sum hinner)
  refine ⟨L₁.image (fun τ => ld_dbl (g τ)), L₂.image (fun τ => ld_dbl (g τ)),
    Finset.card_image_le, Finset.card_image_le, ?_, ?_, hD0pos, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_image_of_mem _ (hgm τ (Finset.mem_union_left _ hτ))
  · intro σ hσ
    obtain ⟨τ,hτ,rfl⟩ := Finset.mem_image.mp hσ
    exact Finset.mem_image_of_mem _ (hgm τ (Finset.mem_union_right _ hτ))
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_left _ hτ), hgq τ (Finset.mem_union_left _ hτ)⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_right _ hτ), hgq τ (Finset.mem_union_right _ hτ)⟩
  · calc (N : ℝ) * ∑ σ ∈ L₁.image (fun τ => ld_dbl (g τ)), ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
          σ.meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D') σ'
        ≤ (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' (m+k))) D')
            (ld_dbl (g τ')) := mul_le_mul_of_nonneg_left houter hNr.le
      _ ≤ (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (1024 * τ.meanSharp D' τ' + ((N : ℝ) ^ (9*k+10))⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun τ' hτ' =>
            hpair τ hτ τ' hτ') hNr.le
      _ = 1024 * ((N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ') +
            ((N : ℝ) * ((N : ℝ) ^ (9*k+10))⁻¹) * ((L₁.card : ℝ) * (L₂.card : ℝ)) := by
          rw [ld_sum_affine L₁ L₂ 1024 ((N : ℝ) ^ (9*k+10))⁻¹ (fun τ τ' => τ.meanSharp D' τ')]
          ring
  · intro z z' hH
    obtain ⟨τ, hτ, τ', hτ', hH2⟩ := hH
    obtain ⟨u, u', hd, h1', h2'⟩ := hH2
    exact ⟨ld_dbl (g τ), Finset.mem_image_of_mem _ hτ, ld_dbl (g τ'), Finset.mem_image_of_mem _ hτ',
      u, u', le_trans hDb.2.1 hd, hgh τ (Finset.mem_union_left _ hτ) u z h1',
      hgh τ' (Finset.mem_union_right _ hτ') u' z' h2'⟩

end ChaosF.Proofs
