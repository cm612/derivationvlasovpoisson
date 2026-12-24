module

public import ChaosF.Section3.Proofs.ListDom
public import ChaosF.Section3.Proofs.OneList

/-! # The finite set of types of the lists (Job 3, `lc_`)

The grid lists `Λ₁, Λ₂` of the domination `ld_dom`, with the rounded separation `D₀` in the multiples of `ε`,
form the finite set `lc_Ty N m A₀` of types `(Λ₁, Λ₂, D₀)`: the lists lie in the grid `lc_Gam` (at exponent `ld_m' m`,
`Ok` at `ld_m' m + 2`), have at most `A₀` elements, and satisfy `N ∑∑ meanSharp ≤ 1025 A₀`.  Its cardinality is at
most `exp(C_m L (1 + A₀))` with `C_m` depending on `m` only. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The grid of the lists: the doubled grid tests at exponent `ld_m' m`. -/
noncomputable def lc_Gam (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) : Finset VisitTest :=
  (vc_Gam φ t₀ N (ld_m' m) (vc_eps N (ld_m' m)) (3 * sc eH N) (vc_nn N (ld_m' m))).image ld_dbl

/-- The multiples `ε j` of the grid `ε = vc_eps N (ld_m' m)` up to `⌈1/ε⌉`. -/
noncomputable def lc_Dg (N m : ℕ) : Finset ℝ :=
  (Finset.range (⌈1 / vc_eps N (ld_m' m)⌉₊ + 1)).image fun j : ℕ => vc_eps N (ld_m' m) * j

/-- The sublists of the grid of size at most `A₀`. -/
noncomputable def lc_Sub (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (A₀ : ℝ) : Finset (Finset VisitTest) :=
  (lc_Gam φ t₀ N m).powerset.filter fun σ => σ.card ≤ ⌊A₀⌋₊

/-- The finite set of types `(Λ₁, Λ₂, D₀)`. -/
noncomputable def lc_Ty (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (A₀ : ℝ) :
    Finset (Finset VisitTest × Finset VisitTest × ℝ) :=
  ((lc_Sub φ t₀ N m A₀) ×ˢ (lc_Sub φ t₀ N m A₀) ×ˢ (lc_Dg N m)).filter fun σ =>
    0 < σ.2.2 ∧ (∀ τ ∈ σ.1 ∪ σ.2.1, τ.Ok φ t₀ N (ld_m' m + 2) ∧ τ.B / τ.U ≤ σ.2.2 / 8) ∧
      (N : ℝ) * ∑ τ ∈ σ.1, ∑ τ' ∈ σ.2.1, τ.meanSharp σ.2.2 τ' ≤ 1025 * A₀

theorem lc_dom {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) {D' A₀ : ℝ} (hD' : ((N : ℝ) ^ m)⁻¹ ≤ D') (L₁ L₂ : Finset VisitTest)
    (hL : ∀ τ ∈ L₁ ∪ L₂, τ.Ok φ t₀ N m ∧ τ.B / τ.U ≤ D' / 8) (hA : 0 ≤ A₀)
    (hc₁ : (L₁.card : ℝ) ≤ A₀) (hc₂ : (L₂.card : ℝ) ≤ A₀)
    (hsum : (N : ℝ) * ∑ τ ∈ L₁, ∑ τ' ∈ L₂, τ.meanSharp D' τ' ≤ A₀) :
    ∃ Λ₁ Λ₂ : Finset VisitTest, Λ₁.card ≤ L₁.card ∧ Λ₂.card ≤ L₂.card ∧
      (∀ σ ∈ Λ₁ ∪ Λ₂, σ.Ok φ t₀ N (ld_m' m + 2) ∧ σ.B / σ.U ≤ ld_D0 (vc_eps N (ld_m' m)) D' / 8) ∧
      (∀ σ ∈ Λ₁ ∪ Λ₂, σ ∈ lc_Gam φ t₀ N m) ∧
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
    Finset.card_image_le, Finset.card_image_le, ?_, ?_, ?_, ?_⟩
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_left _ hτ), hgq τ (Finset.mem_union_left _ hτ)⟩
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact ⟨hgo τ (Finset.mem_union_right _ hτ), hgq τ (Finset.mem_union_right _ hτ)⟩
  · intro σ hσ
    rcases Finset.mem_union.1 hσ with h | h
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_image_of_mem _ (hgm τ (Finset.mem_union_left _ hτ))
    · obtain ⟨τ, hτ, rfl⟩ := Finset.mem_image.1 h
      exact Finset.mem_image_of_mem _ (hgm τ (Finset.mem_union_right _ hτ))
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

lemma lc_Dg_card (N m : ℕ) (hN : 2 ≤ N) : (lc_Dg N m).card ≤ (2 * N) ^ (3 * ld_m' m + 4) := by
  have hε : 1 / vc_eps N (ld_m' m) = ((N ^ (3 + 3 * ld_m' m) : ℕ) : ℝ) := by
    unfold vc_eps; rw [one_div_one_div]; push_cast; ring
  unfold lc_Dg
  refine (Finset.card_image_le).trans ?_
  rw [Finset.card_range, hε, Nat.ceil_natCast]
  have h1 : N ^ (3 + 3 * ld_m' m) ≤ (2 * N) ^ (3 + 3 * ld_m' m) := Nat.pow_le_pow_left (by omega) _
  have h2 : (2 * N) ^ (3 * ld_m' m + 4) = (2 * N) ^ (3 + 3 * ld_m' m) * (2 * N) := by
    rw [show 3 * ld_m' m + 4 = (3 + 3 * ld_m' m) + 1 by ring, pow_succ]
  have h3 : 1 ≤ (2 * N) ^ (3 + 3 * ld_m' m) := Nat.one_le_pow _ _ (by omega)
  rw [h2]
  nlinarith

lemma lc_sub_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (A₀ : ℝ) (hN : 2 ≤ N) :
    (lc_Sub φ t₀ N m A₀).card ≤ (2 * N) ^ ((40 * ld_m' m + 63) * ⌊A₀⌋₊) := by
  unfold lc_Sub
  refine (ol_card_sub (lc_Gam φ t₀ N m) ⌊A₀⌋₊).trans ?_
  have hG : (lc_Gam φ t₀ N m).card + 1 ≤ (2 * N) ^ (40 * ld_m' m + 62) := by
    refine le_trans ?_ (ol_card_grid φ t₀ N (ld_m' m) hN)
    exact Nat.add_le_add_right (Finset.card_image_le) 1
  have h1 : 2 * ((lc_Gam φ t₀ N m).card + 1) ≤ (2 * N) ^ (40 * ld_m' m + 63) := by
    have h2 : (2 * N) ^ (40 * ld_m' m + 63) = (2 * N) ^ (40 * ld_m' m + 62) * (2 * N) := by
      rw [show 40 * ld_m' m + 63 = (40 * ld_m' m + 62) + 1 by ring, pow_succ]
    rw [h2]
    nlinarith
  calc (2 * ((lc_Gam φ t₀ N m).card + 1)) ^ ⌊A₀⌋₊ ≤ ((2 * N) ^ (40 * ld_m' m + 63)) ^ ⌊A₀⌋₊ :=
        Nat.pow_le_pow_left h1 _
    _ = (2 * N) ^ ((40 * ld_m' m + 63) * ⌊A₀⌋₊) := (pow_mul _ _ _).symm

lemma lc_card (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (A₀ : ℝ) (hN : 2 ≤ N) (hA : 0 ≤ A₀) :
    ((lc_Ty φ t₀ N m A₀).card : ℝ) ≤
      Real.exp ((2 * (40 * ld_m' m + 63) + (3 * ld_m' m + 4) : ℝ) * logScale N * (1 + A₀)) := by
  have hT : (lc_Ty φ t₀ N m A₀).card ≤ (lc_Sub φ t₀ N m A₀).card *
      ((lc_Sub φ t₀ N m A₀).card * (lc_Dg N m).card) :=
    (Finset.card_filter_le _ _).trans (le_of_eq (by rw [Finset.card_product, Finset.card_product]))
  set d := ⌊A₀⌋₊ with hd_def
  have hd : (d : ℝ) ≤ A₀ := Nat.floor_le hA
  have hnat : (lc_Ty φ t₀ N m A₀).card ≤ (2 * N) ^ (2 * ((40 * ld_m' m + 63) * d) + (3 * ld_m' m + 4)) := by
    refine hT.trans ?_
    have hS := lc_sub_card φ t₀ N m A₀ hN
    have hD := lc_Dg_card N m hN
    calc (lc_Sub φ t₀ N m A₀).card * ((lc_Sub φ t₀ N m A₀).card * (lc_Dg N m).card)
        ≤ (2 * N) ^ ((40 * ld_m' m + 63) * d) * ((2 * N) ^ ((40 * ld_m' m + 63) * d) * (2 * N) ^ (3 * ld_m' m + 4)) :=
          Nat.mul_le_mul hS (Nat.mul_le_mul hS hD)
      _ = (2 * N) ^ (2 * ((40 * ld_m' m + 63) * d) + (3 * ld_m' m + 4)) := by
          rw [← pow_add, ← pow_add]; congr 1; ring
  have hL : 0 < logScale N := by
    unfold logScale; exact Real.log_pos (by norm_num; exact_mod_cast (by omega : 1 < 2 * N))
  have hL0 : 0 ≤ logScale N := hL.le
  have hpow := ol_pow_exp N (2 * ((40 * ld_m' m + 63) * d) + (3 * ld_m' m + 4)) (by omega)
  have hcast : ((lc_Ty φ t₀ N m A₀).card : ℝ) ≤ ((2 * N : ℕ) : ℝ) ^ (2 * ((40 * ld_m' m + 63) * d) + (3 * ld_m' m + 4)) := by
    exact_mod_cast hnat
  rw [hpow] at hcast
  refine hcast.trans (Real.exp_le_exp.2 ?_)
  have hexp : ((2 * ((40 * ld_m' m + 63) * d) + (3 * ld_m' m + 4) : ℕ) : ℝ) =
      2 * (40 * ld_m' m + 63 : ℝ) * d + (3 * ld_m' m + 4 : ℝ) := by push_cast; ring
  rw [hexp]
  have hk : 2 * (40 * (ld_m' m : ℝ) + 63) * (d : ℝ) + (3 * (ld_m' m : ℝ) + 4) ≤
      (2 * (40 * (ld_m' m : ℝ) + 63) + (3 * (ld_m' m : ℝ) + 4)) * (1 + A₀) := by
    have h0 : (0 : ℝ) ≤ ld_m' m := Nat.cast_nonneg _
    nlinarith
  have := mul_le_mul_of_nonneg_right hk hL0
  linarith

lemma lc_D0_mem (N m : ℕ) (D' : ℝ) (hD'0 : 0 ≤ D') (hD'1 : D' ≤ 1) (hε : 0 < vc_eps N (ld_m' m)) :
    ld_D0 (vc_eps N (ld_m' m)) D' ∈ lc_Dg N m := by
  have hfl0 : 0 ≤ ⌊D' / (vc_eps N (ld_m' m))⌋ := Int.floor_nonneg.2 (div_nonneg hD'0 hε.le)
  have hfl_le : ((⌊D' / (vc_eps N (ld_m' m))⌋ : ℤ) : ℝ) ≤ ((⌈1 / (vc_eps N (ld_m' m))⌉₊ : ℕ) : ℝ) :=
    (Int.floor_le _).trans ((div_le_div_of_nonneg_right hD'1 hε.le).trans (Nat.le_ceil _))
  set j := ⌊D' / (vc_eps N (ld_m' m))⌋.toNat with hjdef
  have hj : ((j : ℕ) : ℤ) = ⌊D' / (vc_eps N (ld_m' m))⌋ := Int.toNat_of_nonneg hfl0
  have hjle : j ≤ ⌈1 / (vc_eps N (ld_m' m))⌉₊ := by
    have h : ((j : ℕ) : ℤ) ≤ ((⌈1 / (vc_eps N (ld_m' m))⌉₊ : ℕ) : ℤ) := by
      rw [hj]; exact_mod_cast hfl_le
    exact_mod_cast h
  unfold lc_Dg
  refine Finset.mem_image.2 ⟨j, Finset.mem_range.2 (by omega), ?_⟩
  unfold ld_D0
  rw [← hj]
  push_cast
  rfl

lemma lc_mem (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ) (N m : ℕ) (A₀ D₀ : ℝ) (Λ₁ Λ₂ : Finset VisitTest)
    (h1 : ∀ τ ∈ Λ₁, τ ∈ lc_Gam φ t₀ N m) (h2 : ∀ τ ∈ Λ₂, τ ∈ lc_Gam φ t₀ N m)
    (hc1 : (Λ₁.card : ℝ) ≤ A₀) (hc2 : (Λ₂.card : ℝ) ≤ A₀) (hD : D₀ ∈ lc_Dg N m) (hpos : 0 < D₀)
    (hok : ∀ τ ∈ Λ₁ ∪ Λ₂, τ.Ok φ t₀ N (ld_m' m + 2) ∧ τ.B / τ.U ≤ D₀ / 8)
    (hsum : (N : ℝ) * ∑ τ ∈ Λ₁, ∑ τ' ∈ Λ₂, τ.meanSharp D₀ τ' ≤ 1025 * A₀) :
    (Λ₁, Λ₂, D₀) ∈ lc_Ty φ t₀ N m A₀ := by
  unfold lc_Ty
  refine Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨?_, Finset.mem_product.2 ⟨?_, hD⟩⟩, hpos, hok, hsum⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun τ hτ => h1 τ hτ), Nat.le_floor hc1⟩
  · exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (fun τ hτ => h2 τ hτ), Nat.le_floor hc2⟩

end ChaosF.Proofs
