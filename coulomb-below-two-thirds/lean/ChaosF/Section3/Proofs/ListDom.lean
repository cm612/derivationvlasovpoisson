module

public import ChaosF.Section3.Proofs.ListDiscB

/-! # Domination of lists by grid lists (Job 3, `ld_`)

Every list `L₁, L₂` of tests at separation `D'` is replaced by the lists `Λ₁, Λ₂` of doubled grid tests
`ld_dbl σ` with `σ` in the grid `vc_Gam` at exponent `ld_m' m`, at the rounded separation `D₀ = ld_D0 ε D'`.
The cardinalities do not grow, the tests are `Ok` at exponent `ld_m' m + 2` with ratio `B/U ≤ D₀/8`, the
double sum of the sharp means is at most `1024` times the original one plus `A₀² N^{-9}`, and every
two-visit configuration for `(L₁, L₂, D', K)` gives one for `(Λ₁, Λ₂, D₀, K+1)`. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The exponent of the grid of the lists. -/
def ld_m' (m : ℕ) : ℕ := 4 * m + 20

lemma ld_m'_ge (m : ℕ) : 9 * m + 24 ≤ 3 * ld_m' m := by
  unfold ld_m'; omega

lemma ld_m_le (m : ℕ) : m ≤ ld_m' m := by
  unfold ld_m'; omega

/-- The polynomial bounds of an `Ok` test, with the powers written as inverses. -/
lemma ld_pow_poly {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {τ : VisitTest} (hτ : τ.Ok φ t₀ N m) :
    ((N : ℝ) ^ m)⁻¹ ≤ τ.B ∧ τ.B ≤ (N : ℝ) ^ m ∧ ((N : ℝ) ^ m)⁻¹ ≤ τ.U ∧ τ.U ≤ (N : ℝ) ^ m := by
  have hB := hτ.poly τ.B (by simp)
  have hU := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hB hU
  exact ⟨hB.1, hB.2, hU.1, hU.2⟩

/-- Nonnegativity of the speed, the width and the length of an `Ok` test. -/
lemma ld_ok_nonneg {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} (hN : 2 ≤ N) {τ : VisitTest}
    (hτ : τ.Ok φ t₀ N m) : 0 ≤ τ.U ∧ 0 ≤ τ.B ∧ 0 ≤ τ.len := by
  obtain ⟨hB1, _, hU1, _⟩ := ld_pow_poly hτ
  have hN' : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hX : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos hN' m)
  have hU : 0 ≤ τ.U := le_trans hX.le hU1
  have hB : 0 ≤ τ.B := le_trans hX.le hB1
  refine ⟨hU, hB, ?_⟩
  exact le_trans (div_nonneg hB hU) hτ.mesh

/-- The sharp mean of two tests with nonnegative speeds and lengths is nonnegative. -/
lemma ld_ms_nonneg {D : ℝ} (hD : 0 < D) {τ τ' : VisitTest} (hU : 0 ≤ τ.U) (hU' : 0 ≤ τ'.U)
    (hl : 0 ≤ τ.len) (hl' : 0 ≤ τ'.len) : 0 ≤ τ.meanSharp D τ' := by
  rw [ld_ms_eq hD τ τ' hl hl']
  refine mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hU hU') (sq_nonneg _)) (sq_nonneg _)) ?_
  exact setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) fun q _ => sg_F_nonneg D q

lemma ld_D0_bounds {X ε D' : ℝ} (hX : 1 ≤ X) (hε0 : 0 < ε) (hε1 : 1000 * X ^ 3 * ε ≤ 1) (hD' : X⁻¹ ≤ D') :
    X⁻¹ / 2 ≤ ld_D0 ε D' ∧ ld_D0 ε D' ≤ D' ∧ D' ≤ ld_D0 ε D' + ε := by
  have hXp : 0 < X := by linarith
  have hu0 : 0 < X⁻¹ := inv_pos.2 hXp
  have hXu : X⁻¹ * X = 1 := inv_mul_cancel₀ hXp.ne'
  have hεhalf : ε ≤ X⁻¹ / 2 := by
    have hX3 : X ≤ X ^ 3 := le_self_pow₀ hX (by norm_num)
    have h2 : 2 * X * ε ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_right hX3 hε0.le]
    have h3 : X⁻¹ * (2 * X * ε) = 2 * ε := by field_simp
    have := mul_le_mul_of_nonneg_left h2 hu0.le
    linarith
  have h1 := ld_D0_gt (D' := D') hε0
  exact ⟨by linarith, ld_D0_le hε0, h1.le⟩

/-- The grid choice for one test: a grid test `σ` of `vc_Gam` at exponent `ld_m' m`, with the relation
`ld_Rel`, the `Hit` transfer, the `Ok` property and the ratio bound for the doubled test. -/
lemma ld_choice {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K D' : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) (hD' : ((N : ℝ) ^ m)⁻¹ ≤ D') (τ : VisitTest) (hτ : τ.Ok φ t₀ N m)
    (hr : τ.B / τ.U ≤ D' / 8) :
    ∃ σ ∈ vc_Gam φ t₀ N (ld_m' m) (vc_eps N (ld_m' m)) (3 * sc eH N) (vc_nn N (ld_m' m)),
      ld_Rel (vc_eps N (ld_m' m)) τ σ ∧ (∀ u z, τ.Hit φ t₀ K u z → (ld_dbl σ).Hit φ t₀ (K + 1) u z) ∧
      (ld_dbl σ).Ok φ t₀ N (ld_m' m + 2) ∧
      (ld_dbl σ).B / (ld_dbl σ).U ≤ ld_D0 (vc_eps N (ld_m' m)) D' / 8 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos hNr m)
  obtain ⟨σ, hmem, hHit, hl1, hl2, hB1, hB2, hU1, hU2, hs1, hs2, hs3, hs4⟩ :=
    ld_disc_all hf hφ ht hN (ld_m_le m) hK hH1 hHpad hHg hH0 τ hτ
  have hσOk := (Finset.mem_filter.1 hmem).2
  obtain ⟨hτl, hτh, hτUl, hτUh⟩ := ld_pow_poly hτ
  obtain ⟨hτ0U, hτ0B, hτ0len⟩ := ld_ok_nonneg hN hτ
  have hτUpos : 0 < τ.U := lt_of_lt_of_le hXinvpos hτUl
  have hσU : 0 ≤ σ.U := le_trans hτ0U hU1
  have hK1 : 0 ≤ K + 1 := by linarith
  have hε := vc_eps_pos hN (ld_m' m)
  have hεf := ld_eps_small (m := m) (m' := ld_m' m) hN (ld_m'_ge m)
  have hDb := ld_D0_bounds hX1 hε hεf.1 hD'
  have hσ1 : σ.start + σ.len ≤ 1 := le_trans hσOk.slab.2 hH1
  have hτ1 : τ.start + τ.len ≤ 1 := le_trans hτ.slab.2 hH1
  refine ⟨σ, hmem, ⟨hs1, hs2, hs3, hB1, hs4, hB2, hU1, hU2, hσOk.slab.1, hσ1, hτ.slab.1, hτ1, hτ0len, ?_⟩,
    fun u z h => ld_dbl_hit hK1 hσU (hHit u z h), ?_, ?_⟩
  · linarith
  · exact ld_dbl_ok hN hσOk
  · exact ld_ratio hX1 hε.le hεf.1 hτUl hτUh hDb.1 hDb.2.2 hτUpos hU1 hs4 hr

lemma ld_img_sum {β : Type*} (s : Finset β) (g : β → VisitTest) (f : VisitTest → ℝ)
    (hf : ∀ τ ∈ s, 0 ≤ f (g τ)) : ∑ x ∈ s.image g, f x ≤ ∑ τ ∈ s, f (g τ) := by
  apply Finset.sum_image_le_of_nonneg
  intro x hx
  obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 hx
  exact hf τ hτ

lemma ld_sum_affine (s t : Finset VisitTest) (c d : ℝ) (f : VisitTest → VisitTest → ℝ) :
    ∑ τ ∈ s, ∑ τ' ∈ t, (c * f τ τ' + d) = c * ∑ τ ∈ s, ∑ τ' ∈ t, f τ τ' + (s.card : ℝ) * (t.card : ℝ) * d := by
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Domination of lists (Job 3).**  For lists `L₁, L₂` of `Ok` tests with ratio `B/U ≤ D'/8`, there are lists
`Λ₁, Λ₂` of doubled grid tests at the rounded separation `D₀`, with no larger cardinalities, all `Ok` at exponent
`ld_m' m + 2`, with the double sum of the sharp means at most `1024 A₀ + A₀² N^{-9}`, and with every two-visit
configuration for `(L₁, L₂, D', K)` one for `(Λ₁, Λ₂, D₀, K+1)`. -/
theorem ld_dom {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) {D' A₀ : ℝ} (hD' : ((N : ℝ) ^ m)⁻¹ ≤ D') (L₁ L₂ : Finset VisitTest)
    (hL : ∀ τ ∈ L₁ ∪ L₂, τ.Ok φ t₀ N m ∧ τ.B / τ.U ≤ D' / 8) (hA : 0 ≤ A₀)
    (hc₁ : (L₁.card : ℝ) ≤ A₀) (hc₂ : (L₂.card : ℝ) ≤ A₀)
    (hsum : (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ' ≤ A₀) :
    ∃ Λ₁ Λ₂ : Finset VisitTest, Λ₁.card ≤ L₁.card ∧ Λ₂.card ≤ L₂.card ∧
      (∀ σ ∈ Λ₁ ∪ Λ₂, σ.Ok φ t₀ N (ld_m' m + 2) ∧ σ.B / σ.U ≤ ld_D0 (vc_eps N (ld_m' m)) D' / 8) ∧
      (N : ℝ) * ∑ σ ∈ Λ₁, ∑ σ' ∈ Λ₂, σ.meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ' ≤
        1024 * A₀ + A₀ ^ 2 * ((N : ℝ) ^ 9)⁻¹ ∧
      ∀ z z' : Phase, (∃ τ ∈ L₁, ∃ τ' ∈ L₂, τ.Hit₂ φ t₀ K D' τ' z z') →
        ∃ σ ∈ Λ₁, ∃ σ' ∈ Λ₂, σ.Hit₂ φ t₀ (K + 1) (ld_D0 (vc_eps N (ld_m' m)) D') σ' z z' := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ hN1
  have hε := vc_eps_pos hN (ld_m' m)
  have hεf := ld_eps_small (m := m) (m' := ld_m' m) hN (ld_m'_ge m)
  have hDb := ld_D0_bounds hX1 hε hεf.1 hD'
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 (pow_pos hNr m)
  have hD0pos : 0 < ld_D0 (vc_eps N (ld_m' m)) D' := by linarith [hDb.1]
  have hM : (0 : ℝ) < ((N : ℝ) ^ 10) := pow_pos hNr 10
  have hex : ∀ τ ∈ L₁ ∪ L₂, ∃ σ, σ ∈ vc_Gam φ t₀ N (ld_m' m) (vc_eps N (ld_m' m)) (3 * sc eH N)
      (vc_nn N (ld_m' m)) ∧ ld_Rel (vc_eps N (ld_m' m)) τ σ ∧
      (∀ u z, τ.Hit φ t₀ K u z → (ld_dbl σ).Hit φ t₀ (K + 1) u z) ∧
      (ld_dbl σ).Ok φ t₀ N (ld_m' m + 2) ∧
      (ld_dbl σ).B / (ld_dbl σ).U ≤ ld_D0 (vc_eps N (ld_m' m)) D' / 8 :=
    fun τ hτ => ld_choice hf hφ ht hN hK hH1 hHpad hHg hH0 hD' τ (hL τ hτ).1 (hL τ hτ).2
  choose! g hgm hgr hgh hgo hgq using hex
  -- the nonnegativity of the doubled grid tests
  have hnn : ∀ τ ∈ L₁ ∪ L₂, 0 ≤ (ld_dbl (g τ)).U ∧ 0 ≤ (ld_dbl (g τ)).B ∧ 0 ≤ (ld_dbl (g τ)).len :=
    fun τ hτ => ld_ok_nonneg hN (hgo τ hτ)
  -- the mean of the grid pair, as in `ld_pair`
  have hpair : ∀ τ ∈ L₁, ∀ τ' ∈ L₂,
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') (ld_dbl (g τ')) ≤
        1024 * τ.meanSharp D' τ' + ((N : ℝ) ^ 10)⁻¹ := by
    intro τ hτ τ' hτ'
    obtain ⟨hBl, hBu, hUl, hUu⟩ := ld_pow_poly (hL τ (Finset.mem_union_left _ hτ)).1
    obtain ⟨hBl', hBu', hUl', hUu'⟩ := ld_pow_poly (hL τ' (Finset.mem_union_right _ hτ')).1
    exact ld_pair hX1 hε hεf.1 hεf.2 hM hD' ⟨hUl, hUu⟩ ⟨hBl, hBu⟩ ⟨hUl', hUu'⟩ ⟨hBl', hBu'⟩
      (hgr τ (Finset.mem_union_left _ hτ)) (hgr τ' (Finset.mem_union_right _ hτ'))
  -- nonnegativity of the means of the grid lists
  have hmsnn : ∀ τ ∈ L₁ ∪ L₂, ∀ τ' ∈ L₁ ∪ L₂, 0 ≤ (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D')
      (ld_dbl (g τ')) := fun τ hτ τ' hτ' =>
    ld_ms_nonneg hD0pos (hnn τ hτ).1 (hnn τ' hτ').1 (hnn τ hτ).2.2 (hnn τ' hτ').2.2
  have hinner : ∀ τ ∈ L₁, ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ' ≤
        ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') (ld_dbl (g τ')) :=
    fun τ hτ => ld_img_sum L₂ (fun τ' => ld_dbl (g τ'))
      (fun σ' => (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ')
      (fun τ' hτ' => hmsnn τ (Finset.mem_union_left _ hτ) τ' (Finset.mem_union_right _ hτ'))
  have houter_nn : ∀ τ ∈ L₁, 0 ≤ ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ' := by
    intro τ hτ
    refine Finset.sum_nonneg fun σ' hσ' => ?_
    obtain ⟨τ', hτ', rfl⟩ := Finset.mem_image.1 hσ'
    exact hmsnn τ (Finset.mem_union_left _ hτ) τ' (Finset.mem_union_right _ hτ')
  have houter : ∑ σ ∈ L₁.image (fun τ => ld_dbl (g τ)), ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
      σ.meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ' ≤
        ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') (ld_dbl (g τ')) :=
    le_trans (ld_img_sum L₁ (fun τ => ld_dbl (g τ))
      (fun σ => ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')), σ.meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ')
      houter_nn) (Finset.sum_le_sum hinner)
  have hNMi : (N : ℝ) * ((N : ℝ) ^ 10)⁻¹ = ((N : ℝ) ^ 9)⁻¹ := by
    have h10 : (N : ℝ) ^ 10 = (N : ℝ) * (N : ℝ) ^ 9 := by ring
    rw [h10, mul_inv, ← mul_assoc, mul_inv_cancel₀ hNr.ne', one_mul]
  have hNMi_nn : 0 ≤ (N : ℝ) * ((N : ℝ) ^ 10)⁻¹ := by positivity
  refine ⟨L₁.image (fun τ => ld_dbl (g τ)), L₂.image (fun τ => ld_dbl (g τ)),
    Finset.card_image_le, Finset.card_image_le, ?_, ?_, ?_⟩
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_left _ hτ), hgq τ (Finset.mem_union_left _ hτ)⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_right _ hτ), hgq τ (Finset.mem_union_right _ hτ)⟩
  · calc (N : ℝ) * ∑ σ ∈ L₁.image (fun τ => ld_dbl (g τ)), ∑ σ' ∈ L₂.image (fun τ' => ld_dbl (g τ')),
          σ.meanSharp (ld_D0 (vc_eps N (ld_m' m)) D') σ'
        ≤ (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (ld_dbl (g τ)).meanSharp (ld_D0 (vc_eps N (ld_m' m)) D')
            (ld_dbl (g τ')) := mul_le_mul_of_nonneg_left houter hNr.le
      _ ≤ (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, (1024 * τ.meanSharp D' τ' + ((N : ℝ) ^ 10)⁻¹) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun τ hτ => Finset.sum_le_sum fun τ' hτ' =>
            hpair τ hτ τ' hτ') hNr.le
      _ = 1024 * ((N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ') +
            ((N : ℝ) * ((N : ℝ) ^ 10)⁻¹) * ((L₁.card : ℝ) * (L₂.card : ℝ)) := by
          rw [ld_sum_affine L₁ L₂ 1024 ((N : ℝ) ^ 10)⁻¹ (fun τ τ' => τ.meanSharp D' τ')]
          ring
      _ ≤ 1024 * A₀ + ((N : ℝ) ^ 9)⁻¹ * (A₀ * A₀) := by
          have h1 : 1024 * ((N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ') ≤ 1024 * A₀ :=
            mul_le_mul_of_nonneg_left hsum (by norm_num)
          have h2 : ((N : ℝ) * ((N : ℝ) ^ 10)⁻¹) * ((L₁.card : ℝ) * (L₂.card : ℝ)) ≤
              ((N : ℝ) * ((N : ℝ) ^ 10)⁻¹) * (A₀ * A₀) :=
            mul_le_mul_of_nonneg_left (mul_le_mul hc₁ hc₂ (Nat.cast_nonneg _) hA) hNMi_nn
          have h3 : ((N : ℝ) * ((N : ℝ) ^ 10)⁻¹) * (A₀ * A₀) = ((N : ℝ) ^ 9)⁻¹ * (A₀ * A₀) := by
            rw [hNMi]
          linarith
      _ = 1024 * A₀ + A₀ ^ 2 * ((N : ℝ) ^ 9)⁻¹ := by ring
  · intro z z' hH
    obtain ⟨τ, hτ, τ', hτ', hH2⟩ := hH
    obtain ⟨u, u', hd, h1', h2'⟩ := hH2
    exact ⟨ld_dbl (g τ), Finset.mem_image_of_mem _ hτ, ld_dbl (g τ'), Finset.mem_image_of_mem _ hτ',
      u, u', le_trans hDb.2.1 hd, hgh τ (Finset.mem_union_left _ hτ) u z h1',
      hgh τ' (Finset.mem_union_right _ hτ') u' z' h2'⟩

end ChaosF.Proofs
