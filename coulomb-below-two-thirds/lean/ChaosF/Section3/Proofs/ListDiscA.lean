module

public import ChaosF.Section3.Proofs.VisitCountsDisc

/-! # Finer discretisation of the tests (`ld_disc_A`, `ld_disc_B`, `ld_disc_all`)

A copy of `vc_disc_A`, `vc_disc_B` and `vc_disc_all` with the extra information that the grid test
`σ` lies inside the slab of `τ` up to the mesh: `σ.start ≤ τ.start`, `τ.start + τ.len ≤ σ.start + σ.len`,
`σ.len ≤ τ.len + 2ε` and `σ.B ≤ τ.B + 3ε`, where `ε = vc_eps N m`.
-/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- `Ok` is monotone in the exponent `m`. -/
lemma ld_ok_mono {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m m' : ℕ} {τ : VisitTest}
    (hτ : τ.Ok φ t₀ N m) (hmm : m ≤ m') (hN : 2 ≤ N) : τ.Ok φ t₀ N m' := by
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

lemma ld_disc_A {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => ref φ t₀ u z0) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧ σ.len ≤ τ.len + 2 * vc_eps N m ∧
      σ.B ≤ τ.B + 3 * vc_eps N m := by
  have hpad : 0 < pad := hf.pad_pos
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
    vc_grid_params hN τ.start τ.len τ.B τ.U (3 * sc eH N) hs0 hst hH1 hlen hBl hBu hUl hUu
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
  have hOk : (vc_testA φ t₀ g s' e' B' U').Ok φ t₀ N (m + 1) := by
    refine ⟨⟨g, hgnorm, Or.inl rfl⟩, ⟨hs'0, ?_⟩, ?_, ?_⟩
    · show s' + (e' - s') ≤ 3 * sc eH N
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
  have hP : (g, s', e', B', U') ∈ vc_P (vc_eps N m) (3 * sc eH N) (vc_nn N m) :=
    vc_mem_P hg hs'm he'm hB'm hU'm
  refine ⟨vc_testA φ t₀ g s' e' B' U', vc_mem_Gam_A g s' e' B' U' hP hOk, ?_, ?_⟩
  · intro u z hHit
    have hH := hHit
    unfold VisitTest.Hit at hH
    obtain ⟨hu, hpos, hvel⟩ := hH
    rw [hpath] at hpos hvel
    dsimp only at hpos hvel
    have hu0 : u ∈ Icc (0 : ℝ) (3 * sc eH N) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have hclose := vc_ref_close T pad Cf cf f hf φ hφ t₀ (sc eH N) (vc_t0_win hf.pad_pos ht) hH0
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show τ.len ≤ e' - s'
      exact hlen3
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
    · show s' ≤ τ.start
      exact hs'le
    · show τ.start + τ.len ≤ s' + (e' - s')
      rw [hEE]; exact hee
    · show e' - s' ≤ τ.len + 2 * vc_eps N m
      exact hlen2
    · show B' ≤ τ.B + 3 * vc_eps N m
      exact hB2


lemma ld_disc_B {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => (z0.1 + u • z0.2, z0.2)) (hBU : τ.B ≤ τ.U ^ 2) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧ σ.len ≤ τ.len + 2 * vc_eps N m ∧
      σ.B ≤ τ.B + 3 * vc_eps N m := by
  have hpad : 0 < pad := hf.pad_pos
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
    vc_grid_params hN τ.start τ.len τ.B τ.U (3 * sc eH N) hs0 hst hH1 hlen hBl hBu hUl hUu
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
  have hOk : (vc_testB g s' e' B' U').Ok φ t₀ N (m + 1) := by
    refine ⟨⟨g, hgnorm, Or.inr ⟨rfl, hBU'⟩⟩, ⟨hs'0, ?_⟩, ?_, ?_⟩
    · show s' + (e' - s') ≤ 3 * sc eH N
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
  have hP : (g, s', e', B', U') ∈ vc_P (vc_eps N m) (3 * sc eH N) (vc_nn N m) :=
    vc_mem_P hg hs'm he'm hB'm hU'm
  refine ⟨vc_testB g s' e' B' U', vc_mem_Gam_B g s' e' B' U' hP hOk, ?_, ?_⟩
  · intro u z hHit
    have hH := hHit
    unfold VisitTest.Hit at hH
    obtain ⟨hu, hpos, hvel⟩ := hH
    rw [hpath] at hpos hvel
    dsimp only at hpos hvel
    have hu0 : u ∈ Icc (0 : ℝ) (3 * sc eH N) := ⟨by linarith [hu.1], by linarith [hu.2]⟩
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show τ.len ≤ e' - s'
      exact hlen3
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
    · show s' ≤ τ.start
      exact hs'le
    · show τ.start + τ.len ≤ s' + (e' - s')
      rw [hEE]; exact hee
    · show e' - s' ≤ τ.len + 2 * vc_eps N m
      exact hlen2
    · show B' ≤ τ.B + 3 * vc_eps N m
      exact hB2

/-- Every `Ok` test at exponent `m` is dominated, at any exponent `m' ≥ m`, by a grid test of `vc_Gam` with the
mesh `vc_eps N m'`, inside the slab of `τ` up to the mesh. -/
lemma ld_disc_all {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m m' : ℕ} (hN : 2 ≤ N) (hmm : m ≤ m') {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) (τ : VisitTest) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m' (vc_eps N m') (3 * sc eH N) (vc_nn N m'),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U ∧
      σ.start ≤ τ.start ∧ τ.start + τ.len ≤ σ.start + σ.len ∧ σ.len ≤ τ.len + 2 * vc_eps N m' ∧
      σ.B ≤ τ.B + 3 * vc_eps N m' := by
  have hτ' := ld_ok_mono hτ hmm hN
  obtain ⟨z0, hz0, hcase⟩ := hτ'.path
  rcases hcase with hp | ⟨hp, hBU⟩
  · exact ld_disc_A hf hφ ht hN hK hH1 hHpad hHg hH0 τ z0 hz0 hp hτ'
  · exact ld_disc_B hf hφ ht hN hK hH1 hHpad hHg hH0 τ z0 hz0 hp hBU hτ'

end ChaosF.Proofs
