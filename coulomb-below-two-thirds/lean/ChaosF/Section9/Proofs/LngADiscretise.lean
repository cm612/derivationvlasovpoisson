module

public import ChaosF.Section9.Proofs.LngAVisitGrid
public import ChaosF.Section3.Proofs.ListDom

/-! # Rounding long tests for a second visit

Adapt the speed doubling and separation rounding of Section 3,
ListDiscA, ListDiscB and ListDom, to the long horizon.
-/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 VisitTest MeasureTheory Set Classical

lemma lngA_grid_mono {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m m' : ℕ} {τ : VisitTest}
    (hτ : lngA_GridOk φ t₀ (sc xT N) N m τ) (hmm : m ≤ m') (hN : 2 ≤ N) : lngA_GridOk φ t₀ (sc xT N) N m' τ := by
  obtain ⟨z, hz, hp⟩ := hτ.path
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hpow : (N : ℝ) ^ m ≤ (N : ℝ) ^ m' := pow_le_pow_right₀ hN' hmm
  have hmm' : (m : ℝ) ≤ m' := by exact_mod_cast hmm
  have hneg : (N : ℝ) ^ (-(m' : ℝ)) ≤ (N : ℝ) ^ (-(m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  refine ⟨⟨z, hz.trans hpow, hp⟩, hτ.slab, hτ.mesh, ?_⟩
  intro x hx
  obtain ⟨h1, h2⟩ := hτ.poly x hx
  exact ⟨hneg.trans h1, h2.trans hpow⟩

lemma lngA_dbl_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N k : ℕ} (hN : 2 ≤ N) {σ : VisitTest}
    (h : lngA_GridOk φ t₀ (sc xT N) N k σ) : lngA_GridOk φ t₀ (sc xT N) N (k + 1) (ld_dbl σ) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN1 : (1 : ℝ) ≤ N := by linarith
  obtain ⟨hpath, hslab, hmesh, hpoly⟩ := h
  have hBp := hpoly σ.B (by simp)
  have hUp := hpoly σ.U (by simp)
  rw [vc_rpow_neg] at hBp hUp
  obtain ⟨hBl, hBu⟩ := hBp
  obtain ⟨hUl, hUu⟩ := hUp
  have hXpos : (0 : ℝ) < (N : ℝ) ^ k := pow_pos (by linarith) k
  have hkk : (N : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := pow_le_pow_right₀ hN1 (by omega)
  have hsucc : 2 * (N : ℝ) ^ k ≤ (N : ℝ) ^ (k + 1) := by
    rw [pow_succ]; nlinarith
  have hBpos : 0 < σ.B := lt_of_lt_of_le (inv_pos.2 hXpos) hBl
  have hUpos : 0 < σ.U := lt_of_lt_of_le (inv_pos.2 hXpos) hUl
  have hpath' : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ (k + 1) ∧
      ((ld_dbl σ).path = (fun u => ref φ t₀ u z) ∨
        ((ld_dbl σ).path = fun u => (z.1 + u • z.2, z.2)) ∧ (ld_dbl σ).B ≤ (ld_dbl σ).U ^ 2) := by
    obtain ⟨z, hz, hp⟩ := hpath
    refine ⟨z, hz.trans hkk, ?_⟩
    rcases hp with hp | ⟨hp, hBU⟩
    · exact Or.inl hp
    · exact Or.inr ⟨hp, by show σ.B ≤ (2 * σ.U) ^ 2; nlinarith [sq_nonneg σ.U]⟩
  refine ⟨hpath', hslab, ?_, ?_⟩
  · -- mesh: `σ.B / (2 σ.U) ≤ σ.B / σ.U ≤ len`
    show σ.B / (2 * σ.U) ≤ σ.len
    have h1 : σ.B / (2 * σ.U) ≤ σ.B / σ.U :=
      div_le_div_of_nonneg_left hBpos.le hUpos (by linarith)
    exact le_trans h1 hmesh
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [vc_rpow_neg]
    rcases hx with hx | hx
    · rw [hx]
      show ((N : ℝ) ^ (k + 1))⁻¹ ≤ σ.B ∧ σ.B ≤ (N : ℝ) ^ (k + 1)
      exact ⟨le_trans (inv_anti₀ hXpos hkk) hBl, le_trans hBu hkk⟩
    · rw [hx]
      show ((N : ℝ) ^ (k + 1))⁻¹ ≤ 2 * σ.U ∧ 2 * σ.U ≤ (N : ℝ) ^ (k + 1)
      exact ⟨le_trans (inv_anti₀ hXpos hkk) (by linarith), by linarith⟩

lemma lngA_long_choice {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K D' : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc xT N ≤ 1) (hHpad : 3 * sc xT N < pad) (hHg : max 1 Cf * (3 * sc xT N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc xT N) (hD' : ((N : ℝ) ^ m)⁻¹ ≤ D') (τ : VisitTest) (hτ : lngA_GridOk φ t₀ (sc xT N) N m τ)
    (hr : τ.B / τ.U ≤ D' / 8) :
    ∃ σ ∈ lngA_long_grid φ t₀ (sc xT N) N (ld_m' m),
      ld_Rel (vc_eps N (ld_m' m)) τ σ ∧ (∀ u z, τ.Hit φ t₀ K u z → (ld_dbl σ).Hit φ t₀ (K + 1) u z) ∧
      lngA_GridOk φ t₀ (sc xT N) N (ld_m' m + 2) (ld_dbl σ) ∧
      (ld_dbl σ).B / (ld_dbl σ).U ≤ ld_D0 (vc_eps N (ld_m' m)) D' / 8 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos hNr m)
  obtain ⟨σ, hmem, hHit, hl1, hl2, hB1, hB2, hU1, hU2, hs1, hs2, hs3, hs4⟩ :=
    lngA_long_grid_approx hf hφ ht hN hK hH1 hHpad hHg hH0 τ (lngA_grid_mono hτ (ld_m_le m) hN)
  have hσOk := lngA_long_grid_mem_ok hmem
  have hpoly := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hpoly
  obtain ⟨hτUl,hτUh⟩ := hpoly
  obtain ⟨hτ0len,hτU,hτB⟩ := lngA_grid_ok_facts hN hτ
  have hτUpos : 0 < τ.U := lt_of_lt_of_le hXinvpos hτUl
  have hσU : 0 ≤ σ.U := le_trans hτU.le hU1
  have hK1 : 0 ≤ K + 1 := by linarith
  have hε := vc_eps_pos hN (ld_m' m)
  have hεf := ld_eps_small (m := m) (m' := ld_m' m) hN (ld_m'_ge m)
  have hDb := ld_D0_bounds hX1 hε hεf.1 hD'
  have hσ1 : σ.start + σ.len ≤ 1 := le_trans hσOk.slab.2 hH1
  have hτ1 : τ.start + τ.len ≤ 1 := le_trans hτ.slab.2 hH1
  refine ⟨σ, hmem, ⟨hs1, hs2, hs3, hB1, hs4, hB2, hU1, hU2, hσOk.slab.1, hσ1, hτ.slab.1, hτ1, hτ0len, ?_⟩,
    fun u z h => ld_dbl_hit hK1 hσU (hHit u z h), ?_, ?_⟩
  · linarith
  · exact lngA_dbl_ok hN hσOk
  · exact ld_ratio hX1 hε.le hεf.1 hτUl hτUh hDb.1 hDb.2.2 hτUpos hU1 hs4 hr

end ChaosF.Proofs
