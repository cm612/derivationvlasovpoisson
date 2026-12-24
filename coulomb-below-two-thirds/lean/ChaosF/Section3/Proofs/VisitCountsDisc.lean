module

public import ChaosF.Section3.Proofs.VisitCountsGrid

/-! # Discretization of visit tests (for `visit_counts`)

Every `Ok` test `τ` is dominated by a grid test `σ` of `vc_Gam`: a `Hit` of `τ` with constant `K` is a `Hit` of
`σ` with constant `K + 1`, and the widths, lengths and speeds of `σ` are at most twice those of `τ`.  The reference
path is moved by at most `2ε` (Gronwall, `sp_gron`), the straight path by at most `2ε` directly. -/

@[expose] public section

open MeasureTheory Set Finset Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3 VisitTest

/-- The reference flow starts at the identity. -/
lemma vc_ref_zero (T pad : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht : t₀ ∈ paddedWindow T pad) (z : Phase) :
    ref φ t₀ 0 z = z := by
  unfold ref
  rw [add_zero]
  exact hφ.self t₀ ht z

/-- Two reference paths from initial data `z`, `z'` at distance `δ0` stay within `2 δ0` on `[0, 3H]`. -/
lemma vc_ref_close (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ H : ℝ)
    (ht : t₀ ∈ paddedWindow T pad) (hH : 0 ≤ H)
    (hwin : ∀ v ∈ Icc (0 : ℝ) (3 * H), t₀ + v ∈ paddedWindow T pad)
    (hK : max 1 Cf * (3 * H) ≤ 1 / 21) (z z' : Phase) (δ0 : ℝ) (hδ : ‖z - z'‖ ≤ δ0)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) (3 * H)) :
    ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * δ0 := by
  have hCf : 0 ≤ Cf := hf.C_pos.le
  have hδ0 : 0 ≤ δ0 := (norm_nonneg _).trans hδ
  have ha : ∀ v ∈ Icc (0 : ℝ) (0 + 3 * H), HasDerivAt (fun w => ref φ t₀ w z)
      ((ref φ t₀ v z).2, RepulsiveChaos.E f (t₀ + v) (ref φ t₀ v z).1) v := by
    intro v hv
    rw [zero_add] at hv
    exact sp_ref_deriv T pad f φ hφ t₀ v ht (hwin v hv) z
  have hb : ∀ v ∈ Icc (0 : ℝ) (0 + 3 * H), HasDerivAt (fun w => ref φ t₀ w z')
      ((ref φ t₀ v z').2, RepulsiveChaos.E f (t₀ + v) (ref φ t₀ v z').1) v := by
    intro v hv
    rw [zero_add] at hv
    exact sp_ref_deriv T pad f φ hφ t₀ v ht (hwin v hv) z'
  have hF : ∀ v ∈ Icc (0 : ℝ) (0 + 3 * H), ∀ x y : Pos,
      ‖(fun v x => RepulsiveChaos.E f (t₀ + v) x) v x - (fun v x => RepulsiveChaos.E f (t₀ + v) x) v y‖
        ≤ Cf * ‖x - y‖ := by
    intro v hv x y
    rw [zero_add] at hv
    exact sp_E_lip T pad Cf cf f hf (t₀ + v) (hwin v hv) x y
  have h0 : ‖(fun w => ref φ t₀ w z) 0 - (fun w => ref φ t₀ w z') 0‖ ≤ δ0 := by
    show ‖ref φ t₀ 0 z - ref φ t₀ 0 z'‖ ≤ δ0
    rw [vc_ref_zero T pad f φ hφ t₀ ht z, vc_ref_zero T pad f φ hφ t₀ ht z']
    exact hδ
  have hg := sp_gron Cf (3 * H) δ0 0 (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w z')
    (fun v x => RepulsiveChaos.E f (t₀ + v) x) (by linarith) ha hb hF h0 u
    (by rw [zero_add]; exact hu)
  have hm1 : (0 : ℝ) ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hexp := sp_exp_small (max 1 Cf * (3 * H)) (mul_nonneg hm1 (by linarith)) hK
  have hfin : δ0 * Real.exp (max 1 Cf * (3 * H)) ≤ δ0 * (21 / 20) :=
    mul_le_mul_of_nonneg_left hexp hδ0
  have := hg
  linarith

/-- The grid mesh: `ε = 1 / (N³ X³)` with `X = N^m`. -/
noncomputable def vc_eps (N m : ℕ) : ℝ := 1 / ((N : ℝ) ^ 3 * ((N : ℝ) ^ m) ^ 3)

/-- The grid half-size: all rounded quantities lie in `[-R₀, R₀]` with `R₀ = N^{m+2}`. -/
noncomputable def vc_nn (N m : ℕ) : ℕ := ⌈(N : ℝ) ^ (m + 2) / vc_eps N m⌉₊ + 1

lemma vc_eps_pos {N : ℕ} (hN : 2 ≤ N) (m : ℕ) : 0 < vc_eps N m := by
  unfold vc_eps
  have : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  positivity

/-- The numerical facts about the mesh, with `X = N^m ≥ 1`: `3ε ≤ 1/X`, `5X²ε ≤ 1/X`, `2X²ε ≤ 1`. -/
lemma vc_eps_facts {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    3 * vc_eps N m ≤ 1 / ((N : ℝ) ^ m) ∧ 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 / ((N : ℝ) ^ m) ∧
      2 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hX : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hN3 : (8 : ℝ) ≤ (N : ℝ) ^ 3 := by
    have h := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hN' 3
    norm_num at h
    linarith
  have hXp : (0 : ℝ) < (N : ℝ) ^ m := by linarith
  have hX3 : ((N : ℝ) ^ m) ≤ ((N : ℝ) ^ m) ^ 3 := le_self_pow₀ hX (by norm_num)
  unfold vc_eps
  refine ⟨?_, ?_, ?_⟩
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) hXp]
    nlinarith
  · rw [mul_one_div, div_le_div_iff₀ (by positivity) hXp]
    nlinarith [pow_pos hXp 3]
  · rw [mul_one_div, div_le_one (by positivity)]
    nlinarith [pow_pos hXp 3]

/-- Approximation of a position pair of norm at most `R`: a grid point within `ε` with norm at most `R + ε`. -/
lemma vc_approx_phase {ε R : ℝ} (hε : 0 < ε) {z : Phase} (hz : ‖z‖ ≤ R) :
    ∃ g : Phase, g ∈ vc_vgrid ε (⌈R / ε⌉₊ + 1) ×ˢ vc_vgrid ε (⌈R / ε⌉₊ + 1) ∧ ‖z - g‖ ≤ ε ∧
      ‖g‖ ≤ ‖z‖ + ε := by
  have h1 : ‖z.1‖ ≤ R := (norm_fst_le z).trans hz
  have h2 : ‖z.2‖ ≤ R := (norm_snd_le z).trans hz
  obtain ⟨g1, hg1, hd1⟩ := vc_vgrid_approx hε h1
  obtain ⟨g2, hg2, hd2⟩ := vc_vgrid_approx hε h2
  refine ⟨(g1, g2), Finset.mem_product.2 ⟨hg1, hg2⟩, ?_, ?_⟩
  · rw [Prod.norm_def]
    refine max_le ?_ ?_
    · simpa using hd1
    · simpa using hd2
  · have e1 : ‖g1‖ ≤ ‖z.1‖ + ε := by
      have := norm_le_norm_add_norm_sub' g1 z.1
      linarith [norm_sub_rev g1 z.1, hd1]
    have e2 : ‖g2‖ ≤ ‖z.2‖ + ε := by
      have := norm_le_norm_add_norm_sub' g2 z.2
      linarith [norm_sub_rev g2 z.2, hd2]
    rw [Prod.norm_def]
    refine max_le ?_ ?_
    · have h3 : ‖g1‖ ≤ ‖z‖ + ε := by linarith [norm_fst_le z]
      simpa using h3
    · have h3 : ‖g2‖ ≤ ‖z‖ + ε := by linarith [norm_snd_le z]
      simpa using h3


lemma vc_rpow_neg (N m : ℕ) : (N : ℝ) ^ (-(m : ℝ)) = ((N : ℝ) ^ m)⁻¹ := by
  rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]

lemma vc_win {T pad t₀ H : ℝ} (hpad : 0 < pad) (ht : t₀ ∈ Icc 0 T) (hH0 : 0 ≤ H) (hHp : 3 * H < pad)
    (v : ℝ) (hv : v ∈ Icc (0 : ℝ) (3 * H)) : t₀ + v ∈ paddedWindow T pad := by
  unfold paddedWindow
  rw [Set.mem_Ioo]
  constructor <;> linarith [ht.1, ht.2, hv.1, hv.2]

lemma vc_t0_win {T pad t₀ : ℝ} (hpad : 0 < pad) (ht : t₀ ∈ Icc 0 T) : t₀ ∈ paddedWindow T pad := by
  unfold paddedWindow
  rw [Set.mem_Ioo]
  constructor <;> linarith [ht.1, ht.2]

lemma vc_rgrid_mem_int {ε top : ℝ} {n : ℕ} (j : ℤ) (hj : |j| ≤ (n : ℤ)) :
    ε * (j : ℝ) ∈ vc_rgrid ε top n := by
  unfold vc_rgrid
  refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨j, ?_, rfl⟩)
  rw [Finset.mem_Icc]
  exact abs_le.1 hj

lemma vc_rgrid_mem_min {ε top e0 : ℝ} {n : ℕ} (j : ℤ) (hj : |j| ≤ (n : ℤ)) (he : e0 = ε * (j : ℝ)) :
    min e0 top ∈ vc_rgrid ε top n := by
  rcases min_choice e0 top with h | h
  · rw [h, he]; exact vc_rgrid_mem_int j hj
  · rw [h]; exact Finset.mem_insert_self _ _

lemma vc_mem_P {ε top : ℝ} {n : ℕ} {z : Phase} {s e B U : ℝ}
    (hz : z ∈ vc_vgrid ε n ×ˢ vc_vgrid ε n) (hs : s ∈ vc_rgrid ε top n) (he : e ∈ vc_rgrid ε top n)
    (hB : B ∈ vc_rgrid ε top n) (hU : U ∈ vc_rgrid ε top n) : (z, s, e, B, U) ∈ vc_P ε top n := by
  unfold vc_P
  exact Finset.mem_product.2 ⟨hz, Finset.mem_product.2 ⟨hs, Finset.mem_product.2 ⟨he,
    Finset.mem_product.2 ⟨hB, hU⟩⟩⟩⟩

lemma vc_mem_Gam_A {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {ε top : ℝ} {n : ℕ}
    (z : Phase) (s e B U : ℝ) (hP : (z, s, e, B, U) ∈ vc_P ε top n)
    (hOk : (vc_testA φ t₀ z s e B U).Ok φ t₀ N (m + 1)) :
    vc_testA φ t₀ z s e B U ∈ vc_Gam φ t₀ N m ε top n := by
  unfold vc_Gam
  exact Finset.mem_filter.2 ⟨Finset.mem_union_left _ (Finset.mem_image.2 ⟨(z, s, e, B, U), hP, rfl⟩), hOk⟩

lemma vc_mem_Gam_B {φ : ℝ → ℝ → Phase → Phase} {t₀ : ℝ} {N m : ℕ} {ε top : ℝ} {n : ℕ}
    (z : Phase) (s e B U : ℝ) (hP : (z, s, e, B, U) ∈ vc_P ε top n)
    (hOk : (vc_testB z s e B U).Ok φ t₀ N (m + 1)) :
    vc_testB z s e B U ∈ vc_Gam φ t₀ N m ε top n := by
  unfold vc_Gam
  exact Finset.mem_filter.2 ⟨Finset.mem_union_right _ (Finset.mem_image.2 ⟨(z, s, e, B, U), hP, rfl⟩), hOk⟩

lemma vc_pow_facts {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    1 ≤ (N : ℝ) ^ m ∧ (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 1) ∧ (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 2) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by linarith)
  have hX0 : (0 : ℝ) ≤ (N : ℝ) ^ m := by linarith
  refine ⟨h1, ?_, ?_⟩
  · rw [pow_succ]
    have := mul_le_mul_of_nonneg_left h2 hX0
    linarith
  · rw [pow_add]
    have h4 : (4 : ℝ) ≤ (N : ℝ) ^ 2 := by
      have := pow_le_pow_left₀ (by linarith) h2 2
      norm_num at this
      linarith
    have := mul_le_mul_of_nonneg_left h4 hX0
    linarith

/-- Rounding of the parameters of a test, with `X = N^m`, `ε = vc_eps N m`. -/
lemma vc_grid_params {N m : ℕ} (hN : 2 ≤ N) (start len B U top : ℝ)
    (hs0 : 0 ≤ start) (hst : start + len ≤ top) (htop : top ≤ 1) (hlen : 0 ≤ len)
    (hBl : ((N : ℝ) ^ m)⁻¹ ≤ B) (hBu : B ≤ (N : ℝ) ^ m) (hUl : ((N : ℝ) ^ m)⁻¹ ≤ U) (hUu : U ≤ (N : ℝ) ^ m) :
    ∃ s' e' B' U' : ℝ, s' ∈ vc_rgrid (vc_eps N m) top (vc_nn N m) ∧
      e' ∈ vc_rgrid (vc_eps N m) top (vc_nn N m) ∧
      B' ∈ vc_rgrid (vc_eps N m) top (vc_nn N m) ∧
      U' ∈ vc_rgrid (vc_eps N m) top (vc_nn N m) ∧
      0 ≤ s' ∧ s' ≤ start ∧ start + len ≤ e' ∧ e' ≤ top ∧
      e' - s' ≤ len + 2 * vc_eps N m ∧ len ≤ e' - s' ∧
      B + 2 * vc_eps N m ≤ B' ∧ B' ≤ B + 3 * vc_eps N m ∧
      U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ U' ∧ U' ≤ U + 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m := by
  have hεpos : 0 < vc_eps N m := vc_eps_pos hN m
  obtain ⟨h3, h5, h2⟩ := vc_eps_facts hN m
  rw [one_div] at h3 h5
  have hX1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                                                      linarith)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m := by linarith
  have hXinv1 : ((N : ℝ) ^ m)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hX1
  have hXinvpos : (0 : ℝ) < ((N : ℝ) ^ m)⁻¹ := inv_pos.2 hXpos
  have hε1 : vc_eps N m ≤ 1 := by linarith
  have hX2 : (1 : ℝ) ≤ ((N : ℝ) ^ m) ^ 2 := one_le_pow₀ hX1
  have hεX2 : vc_eps N m ≤ ((N : ℝ) ^ m) ^ 2 * vc_eps N m := le_mul_of_one_le_left hεpos.le hX2
  have h5' : 5 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m ≤ 1 := by linarith
  have hR : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 2) := (vc_pow_facts hN m).2.2
  have hRpos : (1 : ℝ) ≤ (N : ℝ) ^ (m + 2) := by linarith
  have hstart_abs : |start| ≤ (N : ℝ) ^ (m + 2) := by
    rw [abs_of_nonneg hs0]; linarith
  have hend_abs : |start + len| ≤ (N : ℝ) ^ (m + 2) := by
    rw [abs_of_nonneg (by linarith)]; linarith
  have hB_abs : |B + 2 * vc_eps N m| ≤ (N : ℝ) ^ (m + 2) := by
    have : 0 ≤ B + 2 * vc_eps N m := by
      have : 0 < B := lt_of_lt_of_le hXinvpos hBl
      linarith
    rw [abs_of_nonneg this]; linarith
  have hU_abs : |U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m| ≤ (N : ℝ) ^ (m + 2) := by
    have : 0 ≤ U + 4 * ((N : ℝ) ^ m) ^ 2 * vc_eps N m := by
      have : 0 < U := lt_of_lt_of_le hXinvpos hUl
      have : 0 ≤ ((N : ℝ) ^ m) ^ 2 * vc_eps N m := by positivity
      linarith
    rw [abs_of_nonneg this]
    have hR' : (N : ℝ) ^ m + 1 ≤ (N : ℝ) ^ (m + 2) := hR
    linarith
  obtain ⟨js, hjs_abs, hjs1, hjs2⟩ := vc_round_down hεpos hstart_abs
  obtain ⟨je, hje_abs, hje1, hje2⟩ := vc_round_up hεpos hend_abs
  obtain ⟨jB, hjB_abs, hjB1, hjB2⟩ := vc_round_up hεpos hB_abs
  obtain ⟨jU, hjU_abs, hjU1, hjU2⟩ := vc_round_up hεpos hU_abs
  have hjs0 : 0 ≤ js := by
    by_contra hc
    have hc' : js ≤ -1 := by omega
    have hc'' : (js : ℝ) ≤ -1 := by exact_mod_cast hc'
    have h1 : vc_eps N m * (js : ℝ) ≤ vc_eps N m * (-1) := mul_le_mul_of_nonneg_left hc'' hεpos.le
    linarith
  have hE : start + len ≤ min (vc_eps N m * je) top := le_min hje1 hst
  refine ⟨vc_eps N m * js, min (vc_eps N m * je) top, vc_eps N m * jB, vc_eps N m * jU,
    vc_rgrid_mem_int js hjs_abs, vc_rgrid_mem_min je hje_abs rfl, vc_rgrid_mem_int jB hjB_abs,
    vc_rgrid_mem_int jU hjU_abs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact mul_nonneg hεpos.le (by exact_mod_cast hjs0)
  · exact hjs1
  · exact le_min hje1 hst
  · exact min_le_right _ _
  · have := min_le_left (vc_eps N m * je) top
    linarith
  · have := min_le_left (vc_eps N m * je) top
    linarith
  · linarith
  · linarith
  · linarith
  · linarith

/-- The reference-type test `τ` is dominated by a grid test of `vc_Gam`. -/
lemma vc_disc_A {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => ref φ t₀ u z0) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U := by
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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


lemma vc_fst_le {a b : Phase} {δ : ℝ} (h : ‖a - b‖ ≤ δ) : ‖a.1 - b.1‖ ≤ δ := by
  have := norm_fst_le (a - b)
  rw [Prod.fst_sub] at this
  linarith

lemma vc_snd_le {a b : Phase} {δ : ℝ} (h : ‖a - b‖ ≤ δ) : ‖a.2 - b.2‖ ≤ δ := by
  have := norm_snd_le (a - b)
  rw [Prod.snd_sub] at this
  linarith

/-- The straight-path type: the grid test `vc_testB` dominates `τ`. -/
lemma vc_disc_B {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N)
    (τ : VisitTest) (z0 : Phase) (hz0 : ‖z0‖ ≤ (N : ℝ) ^ m)
    (hpath : τ.path = fun u => (z0.1 + u • z0.2, z0.2)) (hBU : τ.B ≤ τ.U ^ 2) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U := by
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
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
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


/-- Every `Ok` test is dominated by a grid test of `vc_Gam`. -/
lemma vc_disc_all {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ) {t₀ : ℝ} (ht : t₀ ∈ Icc 0 T)
    {N m : ℕ} (hN : 2 ≤ N) {K : ℝ} (hK : 0 < K)
    (hH1 : 3 * sc eH N ≤ 1) (hHpad : 3 * sc eH N < pad) (hHg : max 1 Cf * (3 * sc eH N) ≤ 1 / 21)
    (hH0 : 0 ≤ sc eH N) (τ : VisitTest) (hτ : τ.Ok φ t₀ N m) :
    ∃ σ ∈ vc_Gam φ t₀ N m (vc_eps N m) (3 * sc eH N) (vc_nn N m),
      (∀ u z, τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z) ∧
      τ.len ≤ σ.len ∧ σ.len ≤ 2 * τ.len ∧ τ.B ≤ σ.B ∧ σ.B ≤ 2 * τ.B ∧ τ.U ≤ σ.U ∧ σ.U ≤ 2 * τ.U := by
  obtain ⟨z0, hz0, hcase⟩ := hτ.path
  rcases hcase with hp | ⟨hp, hBU⟩
  · exact vc_disc_A hf hφ ht hN hK hH1 hHpad hHg hH0 τ z0 hz0 hp hτ
  · exact vc_disc_B hf hφ ht hN hK hH1 hHpad hHg hH0 τ z0 hz0 hp hBU hτ

lemma vc_min_le_mul (x : ℝ) (hx : 0 ≤ x) : min 1 (8 * x) ≤ 8 * min 1 x := by
  rcases le_total 1 x with h | h
  · rw [min_eq_left h, min_eq_left (by linarith : (1 : ℝ) ≤ 8 * x)]; linarith
  · rw [min_eq_right h]; exact min_le_right _ _

/-- Mean ratio: a test whose parameters are at most twice those of `τ` has mean at most `128` times. -/
lemma vc_mean_ratio (τ σ : VisitTest) (hτl : 0 ≤ τ.len) (hτU : 0 < τ.U)
    (hL : σ.len ≤ 2 * τ.len) (hL0 : 0 ≤ σ.len) (hB : σ.B ≤ 2 * τ.B) (hB0 : 0 ≤ σ.B)
    (hU : σ.U ≤ 2 * τ.U) (hU0 : 0 ≤ σ.U) :
    σ.mean ≤ 128 * τ.mean := by
  unfold VisitTest.mean
  have h3 : σ.U ^ 3 ≤ 8 * τ.U ^ 3 := by
    calc σ.U ^ 3 ≤ (2 * τ.U) ^ 3 := pow_le_pow_left₀ hU0 hU 3
      _ = 8 * τ.U ^ 3 := by ring
  have hmin : min 1 (σ.U ^ 3) ≤ 8 * min 1 (τ.U ^ 3) :=
    (min_le_min_left 1 h3).trans (vc_min_le_mul _ (pow_nonneg hτU.le 3))
  have hB2 : σ.B ^ 2 ≤ 4 * τ.B ^ 2 := by
    calc σ.B ^ 2 ≤ (2 * τ.B) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = 4 * τ.B ^ 2 := by ring
  have hB20 : 0 ≤ σ.B ^ 2 := sq_nonneg _
  have hY : 0 ≤ (2 * τ.len) * (4 * τ.B ^ 2) := by positivity
  have hX1 : σ.len * σ.B ^ 2 ≤ (2 * τ.len) * (4 * τ.B ^ 2) :=
    mul_le_mul hL hB2 hB20 (by linarith)
  have hX2 : σ.len * σ.B ^ 2 * σ.U ≤ (2 * τ.len) * (4 * τ.B ^ 2) * (2 * τ.U) :=
    mul_le_mul hX1 hU hU0 hY
  have hmin0 : 0 ≤ min 1 (σ.U ^ 3) := le_min zero_le_one (pow_nonneg hU0 3)
  have hX3 : σ.len * σ.B ^ 2 * σ.U * min 1 (σ.U ^ 3)
      ≤ (2 * τ.len) * (4 * τ.B ^ 2) * (2 * τ.U) * (8 * min 1 (τ.U ^ 3)) :=
    mul_le_mul hX2 hmin hmin0 (by positivity)
  calc σ.len * σ.B ^ 2 * σ.U * min 1 (σ.U ^ 3)
      ≤ (2 * τ.len) * (4 * τ.B ^ 2) * (2 * τ.U) * (8 * min 1 (τ.U ^ 3)) := hX3
    _ = 128 * (τ.len * τ.B ^ 2 * τ.U * min 1 (τ.U ^ 3)) := by ring

/-- Mean-two ratio: parameters at most twice, and the time separation `D ∈ (D'/2, D']`. -/
lemma vc_mean2_ratio (D D' : ℝ) (hD : 0 < D) (hDD : D ≤ D') (hDD2 : D' ≤ 2 * D)
    (σ σ' τ τ' : VisitTest)
    (hτl : 0 ≤ τ.len) (hτl' : 0 ≤ τ'.len) (hτU : 0 ≤ τ.U) (hτU' : 0 ≤ τ'.U)
    (hL : σ.len ≤ 2 * τ.len) (hL0 : 0 ≤ σ.len) (hB : σ.B ≤ 2 * τ.B) (hB0 : 0 ≤ σ.B)
    (hU : σ.U ≤ 2 * τ.U) (hU0 : 0 ≤ σ.U)
    (hL' : σ'.len ≤ 2 * τ'.len) (hL0' : 0 ≤ σ'.len) (hB' : σ'.B ≤ 2 * τ'.B) (hB0' : 0 ≤ σ'.B)
    (hU' : σ'.U ≤ 2 * τ'.U) (hU0' : 0 ≤ σ'.U) :
    σ.mean₂ D σ' ≤ 2048 * τ.mean₂ D' τ' := by
  have hD' : 0 < D' := lt_of_lt_of_le hD hDD
  unfold VisitTest.mean₂
  have hB2 : σ.B ^ 2 ≤ 4 * τ.B ^ 2 := by
    calc σ.B ^ 2 ≤ (2 * τ.B) ^ 2 := pow_le_pow_left₀ hB0 hB 2
      _ = 4 * τ.B ^ 2 := by ring
  have hB2' : σ'.B ^ 2 ≤ 4 * τ'.B ^ 2 := by
    calc σ'.B ^ 2 ≤ (2 * τ'.B) ^ 2 := pow_le_pow_left₀ hB0' hB' 2
      _ = 4 * τ'.B ^ 2 := by ring
  have hP1 : σ.len * σ'.len ≤ (2 * τ.len) * (2 * τ'.len) := mul_le_mul hL hL' hL0' (by linarith)
  have hP2 : σ.len * σ'.len * σ.U ≤ (2 * τ.len) * (2 * τ'.len) * (2 * τ.U) :=
    mul_le_mul hP1 hU hU0 (by positivity)
  have hP3 : σ.len * σ'.len * σ.U * σ'.U ≤ (2 * τ.len) * (2 * τ'.len) * (2 * τ.U) * (2 * τ'.U) :=
    mul_le_mul hP2 hU' hU0' (by positivity)
  have hP4 : σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2
      ≤ (2 * τ.len) * (2 * τ'.len) * (2 * τ.U) * (2 * τ'.U) * (4 * τ.B ^ 2) :=
    mul_le_mul hP3 hB2 (sq_nonneg _) (by positivity)
  have hP5 : σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2
      ≤ (2 * τ.len) * (2 * τ'.len) * (2 * τ.U) * (2 * τ'.U) * (4 * τ.B ^ 2) * (4 * τ'.B ^ 2) :=
    mul_le_mul hP4 hB2' (sq_nonneg _) (by positivity)
  have hPσ : 0 ≤ σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 := by positivity
  have hD3 : 0 < D ^ 3 := by positivity
  have hD'3 : 0 < D' ^ 3 := by positivity
  have hcube : D' ^ 3 ≤ 8 * D ^ 3 := by
    calc D' ^ 3 ≤ (2 * D) ^ 3 := pow_le_pow_left₀ hD'.le hDD2 3
      _ = 8 * D ^ 3 := by ring
  have hPτ : 0 ≤ τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2 := by positivity
  have hfin : σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 * D' ^ 3
      ≤ 2048 * (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * D ^ 3 := by
    have hA : σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2 * D' ^ 3
        ≤ (256 * (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2)) * (8 * D ^ 3) := by
      apply mul_le_mul _ hcube (by positivity) (by positivity)
      calc σ.len * σ'.len * σ.U * σ'.U * σ.B ^ 2 * σ'.B ^ 2
          ≤ (2 * τ.len) * (2 * τ'.len) * (2 * τ.U) * (2 * τ'.U) * (4 * τ.B ^ 2) * (4 * τ'.B ^ 2) := hP5
        _ = 256 * (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) := by ring
    calc _ ≤ (256 * (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2)) * (8 * D ^ 3) := hA
      _ = 2048 * (τ.len * τ'.len * τ.U * τ'.U * τ.B ^ 2 * τ'.B ^ 2) * D ^ 3 := by ring
  rw [← mul_div_assoc, div_le_div_iff₀ hD3 hD'3]
  linarith [hfin]

/-- The dyadic cover of a time separation `D' ∈ [N^{-m}, 1]`. -/
lemma vc_dyadic {N m : ℕ} (hN : 2 ≤ N) {D' : ℝ} (hD : 0 < D') (hD1 : D' ≤ 1)
    (hX : ((N : ℝ) ^ m)⁻¹ ≤ D') :
    ∃ n : ℕ, n < N ^ m ∧ (1 / 2 : ℝ) ^ (n + 1) ≤ D' ∧ D' ≤ 2 * (1 / 2 : ℝ) ^ (n + 1) := by
  have hx : (1 : ℝ) ≤ 1 / D' := one_le_one_div hD hD1
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (by norm_num : (1 : ℝ) < 2)
  have hXpos : (0 : ℝ) < (N : ℝ) ^ m :=
    pow_pos (by have : (2 : ℝ) ≤ N := by exact_mod_cast hN
                linarith) m
  refine ⟨n, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ (N : ℝ) ^ m * D' := by
      have := mul_le_mul_of_nonneg_left hX hXpos.le
      rw [mul_inv_cancel₀ hXpos.ne'] at this
      exact this
    have h2 : 1 / D' ≤ (N : ℝ) ^ m := by
      rw [div_le_iff₀ hD]; linarith [mul_comm ((N : ℝ) ^ m) D']
    have h3 : (2 : ℝ) ^ n ≤ (N : ℝ) ^ m := hn1.trans h2
    have h4 : (n : ℝ) < (2 : ℝ) ^ n := by
      exact_mod_cast Nat.lt_two_pow_self
    have h5 : (n : ℝ) < ((N ^ m : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast h5
  · rw [one_div_pow, div_le_iff₀ (by positivity)]
    have := (div_lt_iff₀ hD).1 hn2
    linarith [mul_comm D' ((2 : ℝ) ^ (n + 1))]
  · have h2n : 2 * ((1 : ℝ) / 2) ^ (n + 1) = 1 / 2 ^ n := by
      rw [one_div_pow, pow_succ]; field_simp
    rw [h2n, le_div_iff₀ (by positivity)]
    have := (le_div_iff₀ hD).1 hn1
    linarith [mul_comm D' ((2 : ℝ) ^ n)]

end ChaosF.Proofs
