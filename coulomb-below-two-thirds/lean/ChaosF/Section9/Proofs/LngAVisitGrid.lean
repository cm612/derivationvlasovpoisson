module

public import ChaosF.Section9.LongDefs
public import ChaosF.Section3.Proofs.OneList

/-! # Polynomial visit grids with a variable slab horizon for Section 9 -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 VisitTest Set Classical

structure lngA_GridOk (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) (τ : VisitTest) : Prop where
  path : ∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ.path = (fun u => ref φ t₀ u z) ∨ (τ.path = fun u => (z.1 + u • z.2, z.2)) ∧ τ.B ≤ τ.U ^ 2)
  slab : 0 ≤ τ.start ∧ τ.start + τ.len ≤ 3 * H
  mesh : τ.B / τ.U ≤ τ.len
  poly : ∀ x ∈ ({τ.B, τ.U} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ m

/-- The finite family of grid tests: the `Ok` tests among the grid data (mesh `ε`, half-size `n`, slab top `top`). -/
noncomputable def lngA_long_grid (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) : Finset VisitTest :=
  (((vc_P (vc_eps N m) (3 * H) (vc_nn N m)).image fun p => vc_testA φ t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) ∪
    ((vc_P (vc_eps N m) (3 * H) (vc_nn N m)).image fun p => vc_testB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)).filter
    fun σ => lngA_GridOk φ t₀ H N (m + 1) σ

private lemma lngA_long_grid_card_raw (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) :
    (lngA_long_grid φ t₀ H N m).card ≤ 2 * (((2 * vc_nn N m + 1) ^ 3) ^ 2 * (2 * vc_nn N m + 2) ^ 4) := by
  unfold lngA_long_grid
  refine (Finset.card_filter_le _ _).trans ?_
  refine (Finset.card_union_le _ _).trans ?_
  have hA := Finset.card_image_le (s := vc_P (vc_eps N m) (3 * H) (vc_nn N m))
    (f := fun p => vc_testA φ t₀ p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hB := Finset.card_image_le (s := vc_P (vc_eps N m) (3 * H) (vc_nn N m))
    (f := fun p => vc_testB p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
  have hP := vc_P_card (vc_eps N m) (3 * H) (vc_nn N m)
  omega

lemma lngA_long_grid_mem_ok {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ}
    {σ : VisitTest} (h : σ ∈ lngA_long_grid φ t₀ H N m) : lngA_GridOk φ t₀ H N (m + 1) σ := by
  unfold lngA_long_grid at h
  exact (Finset.mem_filter.1 h).2

lemma lngA_long_grid_card (φ : ℝ → ℝ → Phase → Phase) (t₀ H : ℝ) (N m : ℕ) (hN : 2 ≤ N) :
    (lngA_long_grid φ t₀ H N m).card + 1 ≤ (2 * N) ^ (40 * m + 62) := by
  have h := lngA_long_grid_card_raw φ t₀ H N m
  have h3 : (2 * vc_nn N m + 1) ^ 3 ≤ (2 * vc_nn N m + 2) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  have hp : ((2 * vc_nn N m + 1) ^ 3) ^ 2 * (2 * vc_nn N m + 2) ^ 4 ≤
      (2 * vc_nn N m + 2) ^ 10 := by
    calc
      _ ≤ ((2 * vc_nn N m + 2) ^ 3) ^ 2 * (2 * vc_nn N m + 2) ^ 4 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h3 2)
      _ = _ := by ring
  have hb := Nat.add_le_add_right (h.trans (Nat.mul_le_mul_left 2 hp)) 1
  rw [vc_nn_eq N m hN] at hb
  exact hb.trans (ol_numeric N m hN)

private lemma lngA_mem_grid_A {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ}
    (z : Phase) (s e B U : ℝ) (hP : (z, s, e, B, U) ∈ vc_P (vc_eps N m) (3 * H) (vc_nn N m))
    (hOk : lngA_GridOk φ t₀ H N (m + 1) (vc_testA φ t₀ z s e B U)) :
    vc_testA φ t₀ z s e B U ∈ lngA_long_grid φ t₀ H N m := by
  unfold lngA_long_grid
  exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(z, s, e, B, U), hP, rfl⟩), hOk⟩

private lemma lngA_mem_grid_B {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ}
    (z : Phase) (s e B U : ℝ) (hP : (z, s, e, B, U) ∈ vc_P (vc_eps N m) (3 * H) (vc_nn N m))
    (hOk : lngA_GridOk φ t₀ H N (m + 1) (vc_testB z s e B U)) :
    vc_testB z s e B U ∈ lngA_long_grid φ t₀ H N m := by
  unfold lngA_long_grid
  exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨(z, s, e, B, U), hP, rfl⟩), hOk⟩

private lemma lngA_disc_ref {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ H : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * H ≤ 1) (hHpad : 3 * H < pad) (hHg : max 1 Cf * (3 * H) ≤ 1 / 21)
    (hH0 : 0 ≤ H)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => ref φ t₀ u z0) (hτ : lngA_GridOk φ t₀ H N m τ) :
    ∃ σ ∈ lngA_long_grid φ t₀ H N m,
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧
      σ.len ≤ τ.len + 2 * vc_eps N m ∧ σ.B ≤ τ.B + 3 * vc_eps N m := by
  obtain ⟨hs0, hst⟩ := hτ.slab
  have hmesh := hτ.mesh
  have hBp := hτ.poly τ.B (by simp)
  have hUp := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hBp hUp
  obtain ⟨hBl, hBu⟩ := hBp
  obtain ⟨hUl, hUu⟩ := hUp
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                                      linarith)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m := by linarith
  have hXne : ((N : ℝ) ^ m) ≠ 0 := ne_of_gt hXpos
  have hBpos : 0 < τ.B := lt_of_lt_of_le (inv_pos.2 hXpos) hBl
  have hUpos : 0 < τ.U := lt_of_lt_of_le (inv_pos.2 hXpos) hUl
  have hlen : 0 ≤ τ.len := le_trans (div_pos hBpos hUpos).le hmesh
  have hsucc : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 1) := (vc_pow_facts hN m).2.1
  have hRm : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 2) := by linarith [(vc_pow_facts hN m).2.2]
  obtain ⟨g, hg, hgd, hgn⟩ := vc_approx_phase (R := (N : ℝ) ^ (m + 2)) (vc_eps_pos hN m) (z := z0)
    (le_trans hz0 hRm)
  obtain ⟨s', e', B', U', hs'm, he'm, hB'm, hU'm, hs'0, hs'le, hee, he'top, hlen2, hlen3, hB1, hB2, hU1, hU2⟩ :=
    vc_grid_params hN τ.start τ.len τ.B τ.U (3 * H) hs0 hst hH1 hlen hBl hBu hUl hUu
  have hεpos : 0 < vc_eps N m := vc_eps_pos hN m
  obtain ⟨h3, h5, h2⟩ := vc_eps_facts hN m
  rw [one_div] at h3 h5
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 hXpos
  have hsq : ((N : ℝ) ^ m) ^ 2 * ((N : ℝ) ^ m)⁻¹ = (N : ℝ) ^ m := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hXne, mul_one]
  have hXX : (N : ℝ) ^ m ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by
    have := mul_le_mul_of_nonneg_left hBl (sq_nonneg ((N : ℝ) ^ m))
    rw [hsq] at this; linarith
  have hX2B : 0 ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by positivity
  have hratio : 3 * τ.U ≤ 4 * ((N : ℝ) ^ m) ^ 2 * τ.B := by linarith
  have hXinv1 : ((N : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
  have hε1 : vc_eps N m ≤ 1 := by linarith
  have h5' : 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 := by linarith
  have hU2e' : 2 * vc_eps N m ≤ τ.U := by linarith
  have hB'pos : 0 < B' := by linarith
  have hU'pos : 0 < U' := by linarith
  have hsucc' : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 1) := by linarith
  have hinv : ((N : ℝ) ^ (m + 1))⁻¹ ≤ ((N : ℝ) ^ m)⁻¹ :=
    inv_anti₀ (by positivity) hsucc'
  have hsucc2 : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 1) := (vc_pow_facts hN m).2.1
  have hgnorm : ‖g‖ ≤ (N : ℝ) ^ (m + 1) := by
    have : ‖z0‖ + vc_eps N m ≤ (N : ℝ) ^ (m + 1) := by linarith
    linarith
  have hBlo : ((N : ℝ) ^ (m + 1))⁻¹ ≤ B' := by linarith
  have hBhi : B' ≤ (N : ℝ) ^ (m + 1) := by linarith
  have hUlo : ((N : ℝ) ^ (m + 1))⁻¹ ≤ U' := by linarith
  have hUhi : U' ≤ (N : ℝ) ^ (m + 1) := by linarith
  have hEE : s' + (e' - s') = e' := by ring
  have hOk : lngA_GridOk φ t₀ H N (m + 1) (vc_testA φ t₀ g s' e' B' U') := by
    refine ⟨⟨g, hgnorm, Or.inl rfl⟩, ⟨hs'0, ?_⟩, ?_, ?_⟩
    · show s' + (e' - s') ≤ 3 * H
      rw [hEE]; exact he'top
    · show B' / U' ≤ e' - s'
      have key : B' * τ.U ≤ τ.B * U' := by
        have ha : B' * τ.U ≤ (τ.B + 3 * vc_eps N m) * τ.U := mul_le_mul_of_nonneg_right hB2 hUpos.le
        have hb1 : τ.B * (τ.U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) ≤ τ.B * U' :=
          mul_le_mul_of_nonneg_left hU1 hBpos.le
        have hb2 : vc_eps N m * (3 * τ.U) ≤ vc_eps N m * (4 * ((N : ℝ) ^ m) ^ 2 * τ.B) :=
          mul_le_mul_of_nonneg_left hratio hεpos.le
        linarith
      have hmesh' : B' / U' ≤ τ.B / τ.U := by
        rw [div_le_div_iff₀ hU'pos hUpos]; linarith
      exact le_trans (le_trans hmesh' hmesh) hlen3
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [vc_rpow_neg]
      rcases hx with hx | hx
      · rw [hx]; exact ⟨hBlo, hBhi⟩
      · rw [hx]; exact ⟨hUlo, hUhi⟩
  have hP : (g, s', e', B', U') ∈ vc_P (vc_eps N m) (3 * H) (vc_nn N m) :=
    vc_mem_P hg hs'm he'm hB'm hU'm
  refine ⟨vc_testA φ t₀ g s' e' B' U', lngA_mem_grid_A g s' e' B' U' hP hOk, ?_, ?_⟩
  · intro u z hHit
    obtain ⟨hu, hpos, hvel⟩ := hHit
    rw [hpath] at hpos hvel
    dsimp only at hpos hvel
    have hu0 : u ∈ Icc (0 : ℝ) (3 * H) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hclose := vc_ref_close T pad Cf cf f hf φ hφ t₀ H (vc_t0_win hf.pad_pos ht) hH0
      (fun v hv => vc_win hf.pad_pos ht hH0 hHpad v hv) hHg g z0 (vc_eps N m)
      (by rw [norm_sub_rev]; exact hgd) u hu0
    have hfst : ‖(ref φ t₀ u g).1 - (ref φ t₀ u z0).1‖ ≤ 2 * vc_eps N m := by
      have := norm_fst_le (ref φ t₀ u g - ref φ t₀ u z0)
      rw [Prod.fst_sub] at this; linarith
    have hsnd : ‖(ref φ t₀ u g).2 - (ref φ t₀ u z0).2‖ ≤ 2 * vc_eps N m := by
      have := norm_snd_le (ref φ t₀ u g - ref φ t₀ u z0)
      rw [Prod.snd_sub] at this; linarith
    show u ∈ Set.Icc s' (s' + (e' - s')) ∧ ‖(ref φ t₀ u g).1 - (ref φ t₀ u z).1‖ ≤ B' ∧
      ‖(ref φ t₀ u g).2 - (ref φ t₀ u z).2‖ ≤ (K + 1) * U'
    rw [hEE]
    refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩
    · have e1 : (ref φ t₀ u g).1 - (ref φ t₀ u z).1
          = ((ref φ t₀ u g).1 - (ref φ t₀ u z0).1) + ((ref φ t₀ u z0).1 - (ref φ t₀ u z).1) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    · have e1 : (ref φ t₀ u g).2 - (ref φ t₀ u z).2
          = ((ref φ t₀ u g).2 - (ref φ t₀ u z0).2) + ((ref φ t₀ u z0).2 - (ref φ t₀ u z).2) := by abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      have hUU' : (K + 1) * τ.U ≤ (K + 1) * U' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  · have hX2e : 2 * vc_eps N m ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by
      have hid : 2 * vc_eps N m = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (2 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) := by
        field_simp
      rw [hid]
      have hnn : 0 ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left h2 hnn
      linarith
    have hBU2 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ ≤ τ.B / τ.U := by
      rw [le_div_iff₀ hUpos]
      have h1 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * τ.U ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hUu (by positivity)
      have h2 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m = ((N : ℝ) ^ m)⁻¹ := by
        field_simp
      linarith
    have hend : τ.start + τ.len ≤ s' + (e' - s') := by rwa [hEE]
    refine ⟨hlen3, ?_, ?_, ?_, ?_, ?_, hs'le, hend, hlen2, hB2⟩
    · show e' - s' ≤ 2 * τ.len
      linarith
    · show τ.B ≤ B'
      linarith
    · show B' ≤ 2 * τ.B
      linarith
    · show τ.U ≤ U'
      linarith
    · show U' ≤ 2 * τ.U
      linarith

/-- The straight-path type: the grid test `vc_testB` dominates `τ`. -/
private lemma lngA_disc_line {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ}
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K) (hH1 : 3 * H ≤ 1)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => (z0.1 + u • z0.2, z0.2)) (hBU : τ.B ≤ τ.U ^ 2) (hτ : lngA_GridOk φ t₀ H N m τ) :
    ∃ σ ∈ lngA_long_grid φ t₀ H N m,
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧
      σ.len ≤ τ.len + 2 * vc_eps N m ∧ σ.B ≤ τ.B + 3 * vc_eps N m := by
  obtain ⟨hs0, hst⟩ := hτ.slab
  have hmesh := hτ.mesh
  have hBp := hτ.poly τ.B (by simp)
  have hUp := hτ.poly τ.U (by simp)
  rw [vc_rpow_neg] at hBp hUp
  obtain ⟨hBl, hBu⟩ := hBp
  obtain ⟨hUl, hUu⟩ := hUp
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                                      linarith)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m := by linarith
  have hXne : ((N : ℝ) ^ m) ≠ 0 := ne_of_gt hXpos
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 hXpos
  have hBpos : 0 < τ.B := lt_of_lt_of_le hXinvpos hBl
  have hUpos : 0 < τ.U := lt_of_lt_of_le hXinvpos hUl
  have hlen : 0 ≤ τ.len := le_trans (div_pos hBpos hUpos).le hmesh
  have hRm : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 2) := by linarith [(vc_pow_facts hN m).2.2]
  obtain ⟨g, hg, hgd, hgn⟩ := vc_approx_phase (R := (N : ℝ) ^ (m + 2)) (vc_eps_pos hN m) (z := z0)
    (le_trans hz0 hRm)
  obtain ⟨s', e', B', U', hs'm, he'm, hB'm, hU'm, hs'0, hs'le, hee, he'top, hlen2, hlen3, hB1, hB2, hU1, hU2⟩ :=
    vc_grid_params hN τ.start τ.len τ.B τ.U (3 * H) hs0 hst hH1 hlen hBl hBu hUl hUu
  have hεpos : 0 < vc_eps N m := vc_eps_pos hN m
  obtain ⟨h3, h5, h2⟩ := vc_eps_facts hN m
  rw [one_div] at h3 h5
  have hsq : ((N : ℝ) ^ m) ^ 2 * ((N : ℝ) ^ m)⁻¹ = (N : ℝ) ^ m := by
    rw [sq, mul_assoc, mul_inv_cancel₀ hXne, mul_one]
  have hXX : (N : ℝ) ^ m ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by
    have := mul_le_mul_of_nonneg_left hBl (sq_nonneg ((N : ℝ) ^ m))
    rw [hsq] at this; linarith
  have hX2B : 0 ≤ ((N : ℝ) ^ m) ^ 2 * τ.B := by positivity
  have hratio : 3 * τ.U ≤ 4 * ((N : ℝ) ^ m) ^ 2 * τ.B := by linarith
  have hXinv1 : ((N : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
  have hε1 : vc_eps N m ≤ 1 := by linarith
  have h5' : 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 := by linarith
  have hU2e' : 2 * vc_eps N m ≤ τ.U := by linarith
  have hB'pos : 0 < B' := by linarith
  have hU'pos : 0 < U' := by linarith
  have hsucc' : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 1) := by linarith [(vc_pow_facts hN m).2.1]
  have hinv : ((N : ℝ) ^ (m + 1))⁻¹ ≤ ((N : ℝ) ^ m)⁻¹ := inv_anti₀ (by positivity) hsucc'
  have hsucc2 : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 1) := (vc_pow_facts hN m).2.1
  have hgnorm : ‖g‖ ≤ (N : ℝ) ^ (m + 1) := by
    have : ‖z0‖ + vc_eps N m ≤ (N : ℝ) ^ (m + 1) := by linarith
    linarith
  have hBlo : ((N : ℝ) ^ (m + 1))⁻¹ ≤ B' := by linarith
  have hBhi : B' ≤ (N : ℝ) ^ (m + 1) := by linarith
  have hUlo : ((N : ℝ) ^ (m + 1))⁻¹ ≤ U' := by linarith
  have hUhi : U' ≤ (N : ℝ) ^ (m + 1) := by linarith
  have hEE : s' + (e' - s') = e' := by ring
  -- the straight test of the grid dominates the bound `B' ≤ U'^2`
  have hXU : 1 ≤ ((N : ℝ) ^ m) ^ 2 * τ.U := by
    have := mul_le_mul_of_nonneg_left hUl (sq_nonneg ((N : ℝ) ^ m))
    rw [hsq] at this; linarith
  have idt : (τ.U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) ^ 2
      = τ.U ^ 2 + 8 * (((N : ℝ) ^ m) ^ 2 * τ.U) * vc_eps N m + 16 * (((N : ℝ) ^ m) ^ 2 * vc_eps N m) ^ 2 := by
    ring
  have hsqnn : 0 ≤ 16 * (((N : ℝ) ^ m) ^ 2 * vc_eps N m) ^ 2 := by positivity
  have h8 : 1 * vc_eps N m ≤ (((N : ℝ) ^ m) ^ 2 * τ.U) * vc_eps N m :=
    mul_le_mul_of_nonneg_right hXU hεpos.le
  have hW : (τ.U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) ^ 2 ≤ U' ^ 2 :=
    pow_le_pow_left₀ (by positivity) hU1 2
  have hBU' : B' ≤ U' ^ 2 := by linarith
  have hOk : lngA_GridOk φ t₀ H N (m + 1) (vc_testB g s' e' B' U') := by
    refine ⟨⟨g, hgnorm, Or.inr ⟨rfl, hBU'⟩⟩, ⟨hs'0, ?_⟩, ?_, ?_⟩
    · show s' + (e' - s') ≤ 3 * H
      rw [hEE]; exact he'top
    · show B' / U' ≤ e' - s'
      have key : B' * τ.U ≤ τ.B * U' := by
        have ha : B' * τ.U ≤ (τ.B + 3 * vc_eps N m) * τ.U := mul_le_mul_of_nonneg_right hB2 hUpos.le
        have hb1 : τ.B * (τ.U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) ≤ τ.B * U' :=
          mul_le_mul_of_nonneg_left hU1 hBpos.le
        have hb2 : vc_eps N m * (3 * τ.U) ≤ vc_eps N m * (4 * ((N : ℝ) ^ m) ^ 2 * τ.B) :=
          mul_le_mul_of_nonneg_left hratio hεpos.le
        linarith
      have hmesh' : B' / U' ≤ τ.B / τ.U := by
        rw [div_le_div_iff₀ hU'pos hUpos]; linarith
      exact le_trans (le_trans hmesh' hmesh) hlen3
    · intro x hx
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rw [vc_rpow_neg]
      rcases hx with hx | hx
      · rw [hx]; exact ⟨hBlo, hBhi⟩
      · rw [hx]; exact ⟨hUlo, hUhi⟩
  have hP : (g, s', e', B', U') ∈ vc_P (vc_eps N m) (3 * H) (vc_nn N m) :=
    vc_mem_P hg hs'm he'm hB'm hU'm
  refine ⟨vc_testB g s' e' B' U', lngA_mem_grid_B g s' e' B' U' hP hOk, ?_, ?_⟩
  · intro u z hHit
    obtain ⟨hu, hpos, hvel⟩ := hHit
    rw [hpath] at hpos hvel
    dsimp only at hpos hvel
    have hu0 : u ∈ Icc (0 : ℝ) (3 * H) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hgz : ‖g - z0‖ ≤ vc_eps N m := by rw [norm_sub_rev]; exact hgd
    have hgfst : ‖g.1 - z0.1‖ ≤ vc_eps N m := vc_fst_le hgz
    have hgsnd : ‖g.2 - z0.2‖ ≤ vc_eps N m := vc_snd_le hgz
    have hu1 : |u| ≤ 1 := by
      rw [abs_of_nonneg hu0.1]; linarith [hu0.2]
    have hsmul : ‖u • (g.2 - z0.2)‖ ≤ vc_eps N m := by
      rw [norm_smul, Real.norm_eq_abs]
      have := mul_le_mul hu1 hgsnd (norm_nonneg _) zero_le_one
      linarith
    have hd1 : ‖(g.1 + u • g.2) - (z0.1 + u • z0.2)‖ ≤ 2 * vc_eps N m := by
      have e1 : (g.1 + u • g.2) - (z0.1 + u • z0.2) = (g.1 - z0.1) + u • (g.2 - z0.2) := by
        rw [smul_sub]; abel
      rw [e1]
      refine (norm_add_le _ _).trans ?_
      linarith
    show u ∈ Set.Icc s' (s' + (e' - s')) ∧ ‖(g.1 + u • g.2) - (ref φ t₀ u z).1‖ ≤ B' ∧
      ‖g.2 - (ref φ t₀ u z).2‖ ≤ (K + 1) * U'
    rw [hEE]
    refine ⟨⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_, ?_⟩
    · have e2 : (g.1 + u • g.2) - (ref φ t₀ u z).1
          = ((g.1 + u • g.2) - (z0.1 + u • z0.2)) + ((z0.1 + u • z0.2) - (ref φ t₀ u z).1) := by abel
      rw [e2]
      refine (norm_add_le _ _).trans ?_
      linarith
    · have e3 : g.2 - (ref φ t₀ u z).2 = (g.2 - z0.2) + (z0.2 - (ref φ t₀ u z).2) := by abel
      rw [e3]
      refine (norm_add_le _ _).trans ?_
      have hUU' : (K + 1) * τ.U ≤ (K + 1) * U' := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
  · have hX2e : 2 * vc_eps N m ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by
      have hid : 2 * vc_eps N m = ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (2 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m) := by
        field_simp
      rw [hid]
      have hnn : 0 ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ := by positivity
      have := mul_le_mul_of_nonneg_left h2 hnn
      linarith
    have hBU2 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ ≤ τ.B / τ.U := by
      rw [le_div_iff₀ hUpos]
      have h1 : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * τ.U ≤ ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m :=
        mul_le_mul_of_nonneg_left hUu (by positivity)
      have h2' : ((N : ℝ) ^ m)⁻¹ * ((N : ℝ) ^ m)⁻¹ * (N : ℝ) ^ m = ((N : ℝ) ^ m)⁻¹ := by
        field_simp
      linarith
    have hend : τ.start + τ.len ≤ s' + (e' - s') := by rwa [hEE]
    refine ⟨hlen3, ?_, ?_, ?_, ?_, ?_, hs'le, hend, hlen2, hB2⟩
    · show e' - s' ≤ 2 * τ.len
      linarith
    · show τ.B ≤ B'
      linarith
    · show B' ≤ 2 * τ.B
      linarith
    · show τ.U ≤ U'
      linarith
    · show U' ≤ 2 * τ.U
      linarith

/-- Every admissible test is dominated by a grid test at the same visit time. -/
lemma lngA_long_grid_approx {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ H : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * H ≤ 1) (hHpad : 3 * H < pad) (hHg : max 1 Cf * (3 * H) ≤ 1 / 21)
    (hH0 : 0 ≤ H) (τ : VisitTest) (hτ : lngA_GridOk φ t₀ H N m τ) :
    ∃ σ ∈ lngA_long_grid φ t₀ H N m,
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧
      σ.len ≤ τ.len + 2 * vc_eps N m ∧ σ.B ≤ τ.B + 3 * vc_eps N m := by
  obtain ⟨z0, hz0, hcase⟩ := hτ.path
  rcases hcase with hp | ⟨hp, hBU⟩
  · exact lngA_disc_ref hf hφ ht hN hK hH1 hHpad hHg hH0 τ z0 hz0 hp hτ
  · exact lngA_disc_line hN hK hH1 τ z0 hz0 hp hBU hτ

private lemma lngA_approx_list {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ} {K K1 : ℝ} (Gam : Finset VisitTest)
    (hgrid : ∀ τ : VisitTest, lngA_GridOk φ t₀ H N m τ → ∃ γ ∈ Gam, (∀ u z, τ.Hit φ t₀ K u z → γ.Hit φ t₀ K1 u z) ∧
      γ.mean ≤ 128 * τ.mean ∧ 0 ≤ γ.mean) (Lst : Finset VisitTest) (hL : ∀ τ ∈ Lst, lngA_GridOk φ t₀ H N m τ) :
    ∃ σ : Finset VisitTest, σ ⊆ Gam ∧ σ.card ≤ Lst.card ∧ ∑ γ ∈ σ, γ.mean ≤ 128 * ∑ τ ∈ Lst, τ.mean ∧
      ∀ τ ∈ Lst, ∃ γ ∈ σ, ∀ u z, τ.Hit φ t₀ K u z → γ.Hit φ t₀ K1 u z := by
  classical
  induction Lst using Finset.induction_on with
  | empty => exact ⟨∅, by simp, by simp, by simp, by simp⟩
  | @insert τ₀ Lst hτ₀ ih =>
    have hL' : ∀ τ ∈ Lst, lngA_GridOk φ t₀ H N m τ := fun τ hτ => hL τ (Finset.mem_insert_of_mem hτ)
    obtain ⟨σ, hσG, hσc, hσs, hσc'⟩ := ih hL'
    obtain ⟨γ, hγG, hγh, hγm, hγ0⟩ := hgrid τ₀ (hL τ₀ (Finset.mem_insert_self _ _))
    refine ⟨insert γ σ, Finset.insert_subset hγG hσG, ?_, ?_, ?_⟩
    · calc (insert γ σ).card ≤ σ.card + 1 := Finset.card_insert_le _ _
        _ ≤ Lst.card + 1 := by omega
        _ = (insert τ₀ Lst).card := (Finset.card_insert_of_notMem hτ₀).symm
    · have h1 : ∑ x ∈ insert γ σ, x.mean ≤ γ.mean + ∑ x ∈ σ, x.mean := by
        by_cases hm : γ ∈ σ
        · rw [Finset.insert_eq_of_mem hm]; linarith
        · rw [Finset.sum_insert hm]
      rw [Finset.sum_insert hτ₀]
      linarith
    · intro τ hτ
      rcases Finset.mem_insert.1 hτ with rfl | hτ
      · exact ⟨γ, Finset.mem_insert_self _ _, hγh⟩
      · obtain ⟨γ', hγ', h⟩ := hσc' τ hτ
        exact ⟨γ', Finset.mem_insert_of_mem hγ', h⟩

/-- Bounds needed to apply the long-interval visit estimate to the catalogue. -/
lemma lngA_grid_ok_facts {φ : ℝ → ℝ → Phase → Phase} {t₀ H : ℝ} {N m : ℕ}
    {τ : VisitTest} (hN : 2 ≤ N) (hτ : lngA_GridOk φ t₀ H N m τ) :
    0 ≤ τ.len ∧ 0 < τ.U ∧ 0 < τ.B := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlo : 0 < (N : ℝ) ^ (-(m : ℝ)) := Real.rpow_pos_of_pos hN0 _
  have hB := hlo.trans_le (hτ.poly τ.B (by simp)).1
  have hU := hlo.trans_le (hτ.poly τ.U (by simp)).1
  exact ⟨(div_pos hB hU).le.trans hτ.mesh, hU, hB⟩

lemma lngA_long_grid_mean {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {N : ℕ} (hN : 2 ≤ N) (P : S9.Pm) (D : Block N) (hφ : ReferenceFlow T pad f D.φ)
    (ht : D.t₀ ∈ Icc 0 T)
    (hH1 : 3 * sc S9.xT N ≤ 1) (hHpad : 3 * sc S9.xT N < pad)
    (hHg : max 1 Cf * (3 * sc S9.xT N) ≤ 1 / 21)
    (Lst : Finset VisitTest) (hL : ∀ τ ∈ Lst, S9.LOk P D τ) :
    ∃ σ : Finset VisitTest, σ ⊆ lngA_long_grid D.φ D.t₀ (sc S9.xT N) N P.m ∧
      σ.card ≤ Lst.card ∧ ∑ γ ∈ σ, γ.mean ≤ 128 * ∑ τ ∈ Lst, τ.mean ∧
      ∀ τ ∈ Lst, ∃ γ ∈ σ, ∀ u z, τ.Hit D.φ D.t₀ (P.Lv N) u z →
        γ.Hit D.φ D.t₀ (P.Lv N + 1) u z := by
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hK : 0 < P.Lv N := Real.rpow_pos_of_pos hN0 _
  have hH0 : 0 ≤ sc S9.xT N := (Real.rpow_pos_of_pos hN0 _).le
  refine lngA_approx_list (H := sc S9.xT N) (N := N) (m := P.m) (K := P.Lv N)
    (lngA_long_grid D.φ D.t₀ (sc S9.xT N) N P.m) ?_ Lst ?_
  · intro τ hτ
    obtain ⟨γ, hγ, hhit, _, hl, _, hB, _, hU, _, _, _, _⟩ :=
      lngA_long_grid_approx hf hφ ht hN hK hH1 hHpad hHg hH0 τ hτ
    obtain ⟨htl, htu, _⟩ := lngA_grid_ok_facts hN hτ
    obtain ⟨hgl, hgu, hgb⟩ := lngA_grid_ok_facts hN (lngA_long_grid_mem_ok hγ)
    exact ⟨γ, hγ, hhit, vc_mean_ratio τ γ htl htu hl hgl hB hgb.le hU hgu.le,
      vp_mean_nonneg γ hgl hgu.le⟩
  · intro τ hτ
    have h := hL τ hτ
    exact ⟨h.path, h.slab, h.mesh, h.poly⟩

end ChaosF.Proofs
