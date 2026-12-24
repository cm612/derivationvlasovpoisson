module

public import ChaosF.Section3.Proofs.GtMass
public import ChaosF.Section3.Proofs.GtTypes
public import ChaosF.Section3.Proofs.VisitCountsGrid

/-! # Polynomial grids of general one-mark tests (`gg_grid`, File 1)

The reference map is Lipschitz in the launch phase on `[0, 3H]` with constant `2` for large `N`
(`gg_ref_lip`, from `sp_gron`). Launch phases are moved to a grid of mesh `η = N^{-(2m+1)}`,
slab ends and widths are rounded to the same mesh, and the rounded test dominates the original:
`gS g K ⊆ gS g' (K+1)` and the velocity-ball version, for every `K ≥ 0`. -/

@[expose] public section

open MeasureTheory Set Classical
open scoped ENNReal

namespace ChaosF.Proofs

open ChaosF S3

lemma gg_exp_half_le : Real.exp (1 / 2) ≤ 2 := by
  have h : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h1 := Real.exp_one_lt_d9
  have hp : 0 < Real.exp (1 / 2) := Real.exp_pos _
  nlinarith

/-- The reference map is `2`-Lipschitz in the launch phase on `[0, 3H]` when `max(1,C_f) 3H ≤ 1/2`. -/
lemma gg_ref_lip (T pad Cf cf : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad Cf cf f)
    (φ : ℝ → ℝ → Phase → Phase) (hφ : ReferenceFlow T pad f φ) (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T)
    (H : ℝ) (hH : H ≤ pad / 8) (hK : max 1 Cf * (3 * H) ≤ 1 / 2) (u : ℝ) (hu0 : 0 ≤ u) (hu : u ≤ 3 * H)
    (z z' : Phase) :
    ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ 2 * ‖z - z'‖ := by
  have hpad : 0 < pad := hf.pad_pos
  have ht₀p : t₀ ∈ paddedWindow T pad := by
    simpa using gm_win T pad t₀ 0 hpad ht₀ le_rfl (by linarith)
  have hW : ∀ w ∈ Icc (0 : ℝ) (0 + u), t₀ + w ∈ paddedWindow T pad := fun w hw =>
    gm_win T pad t₀ w hpad ht₀ hw.1 (by linarith [hw.2, hu, hH, hpad])
  have ha : ∀ w ∈ Icc (0 : ℝ) (0 + u), HasDerivAt (fun w' => ref φ t₀ w' z)
      ((ref φ t₀ w z).2, RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z).1) w :=
    fun w hw => sp_ref_deriv T pad f φ hφ t₀ w ht₀p (hW w hw) z
  have hb : ∀ w ∈ Icc (0 : ℝ) (0 + u), HasDerivAt (fun w' => ref φ t₀ w' z')
      ((ref φ t₀ w z').2, RepulsiveChaos.E f (t₀ + w) (ref φ t₀ w z').1) w :=
    fun w hw => sp_ref_deriv T pad f φ hφ t₀ w ht₀p (hW w hw) z'
  have hsub : ∀ w ∈ Icc (0 : ℝ) (0 + u), ∀ x y : Pos,
      ‖RepulsiveChaos.E f (t₀ + w) x - RepulsiveChaos.E f (t₀ + w) y‖ ≤ Cf * ‖x - y‖ :=
    fun w hw x y => sp_E_lip T pad Cf cf f hf (t₀ + w) (hW w hw) x y
  have h0 : ‖(fun w' => ref φ t₀ w' z) 0 - (fun w' => ref φ t₀ w' z') 0‖ ≤ ‖z - z'‖ := by
    simp only [gm_ref_zero T pad f φ hφ t₀ ht₀p, le_refl]
  have hg := sp_gron Cf u ‖z - z'‖ 0 (fun w => ref φ t₀ w z) (fun w => ref φ t₀ w z')
    (fun w => RepulsiveChaos.E f (t₀ + w)) hu0 ha hb hsub h0
  have key : ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ ‖z - z'‖ * Real.exp (max 1 Cf * u) :=
    hg u ⟨hu0, by linarith⟩
  have hM : 0 ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hex : Real.exp (max 1 Cf * u) ≤ 2 := by
    refine le_trans (Real.exp_le_exp.2 ?_) gg_exp_half_le
    have := mul_le_mul_of_nonneg_left hu hM
    linarith
  calc ‖ref φ t₀ u z - ref φ t₀ u z'‖ ≤ ‖z - z'‖ * Real.exp (max 1 Cf * u) := key
    _ ≤ ‖z - z'‖ * 2 := mul_le_mul_of_nonneg_left hex (norm_nonneg _)
    _ = 2 * ‖z - z'‖ := by ring

/-- An integer `j` with `x/η - 1 ≤ j ≤ x/η + 1`, where `|x| ≤ R`, lies in the index range `[-K, K]`, `K = ⌈R/η⌉₊+1`. -/
lemma gg_int_mem (η R x : ℝ) (hη : 0 < η) (hx : |x| ≤ R) {j : ℤ}
    (hj1 : x / η - 1 ≤ (j : ℝ)) (hj2 : (j : ℝ) ≤ x / η + 1) :
    j ∈ Finset.Icc (-((⌈R / η⌉₊ + 1 : ℕ) : ℤ)) ((⌈R / η⌉₊ + 1 : ℕ) : ℤ) := by
  have hR : R / η ≤ (⌈R / η⌉₊ : ℝ) := Nat.le_ceil _
  have h1 : x / η ≤ R / η := div_le_div_of_nonneg_right (le_abs_self x |>.trans hx) hη.le
  have h2 : -(R / η) ≤ x / η := by
    rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_le_of_abs_le hx) hη.le
  rw [Finset.mem_Icc]
  constructor
  · have hlo : ((-((⌈R / η⌉₊ + 1 : ℕ) : ℤ) : ℤ) : ℝ) ≤ (j : ℝ) := by
      push_cast; linarith
    exact_mod_cast hlo
  · have hhi : (j : ℝ) ≤ (((⌈R / η⌉₊ + 1 : ℕ) : ℤ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hhi

/-- Rounding up to the mesh `η`. -/
noncomputable def gg_up (η x : ℝ) : ℝ := η * ((⌈x / η⌉ : ℤ) : ℝ)

/-- Rounding down to the mesh `η`. -/
noncomputable def gg_down (η x : ℝ) : ℝ := η * ((⌊x / η⌋ : ℤ) : ℝ)

lemma gg_up_ge {η : ℝ} (hη : 0 < η) (x : ℝ) : x ≤ gg_up η x ∧ gg_up η x < x + η := by
  have h1 := (div_le_iff₀ hη).1 (Int.le_ceil (x / η))
  have h2 := Int.ceil_lt_add_one (x / η)
  have h3 : ((⌈x / η⌉ : ℤ) : ℝ) * η < (x / η + 1) * η := mul_lt_mul_of_pos_right h2 hη
  rw [add_mul, div_mul_cancel₀ _ hη.ne'] at h3
  unfold gg_up
  constructor <;> linarith [mul_comm η ((⌈x / η⌉ : ℤ) : ℝ)]

lemma gg_down_le {η : ℝ} (hη : 0 < η) (x : ℝ) : gg_down η x ≤ x ∧ x < gg_down η x + η := by
  have h1 := (le_div_iff₀ hη).1 (Int.floor_le (x / η))
  have h2 := Int.lt_floor_add_one (x / η)
  have h3 : x < (((⌊x / η⌋ : ℤ) : ℝ) + 1) * η := by
    have := mul_lt_mul_of_pos_right h2 hη
    rwa [div_mul_cancel₀ _ hη.ne'] at this
  rw [add_mul, one_mul] at h3
  unfold gg_down
  constructor <;> linarith [mul_comm η ((⌊x / η⌋ : ℤ) : ℝ)]

lemma gg_up_mono {η : ℝ} (hη : 0 < η) {x y : ℝ} (hxy : x ≤ y) : gg_up η x ≤ gg_up η y := by
  unfold gg_up
  have : ⌈x / η⌉ ≤ ⌈y / η⌉ := Int.ceil_mono (div_le_div_of_nonneg_right hxy hη.le)
  have h : ((⌈x / η⌉ : ℤ) : ℝ) ≤ ((⌈y / η⌉ : ℤ) : ℝ) := by exact_mod_cast this
  exact mul_le_mul_of_nonneg_left h hη.le

lemma gg_up_mem {η R x top : ℝ} (hη : 0 < η) (hx : |x| ≤ R) :
    gg_up η x ∈ vc_rgrid η top (⌈R / η⌉₊ + 1) := by
  have hj := gg_int_mem η R x hη hx (j := ⌈x / η⌉)
    (by linarith [Int.le_ceil (x / η)]) (by linarith [Int.ceil_lt_add_one (x / η)])
  unfold vc_rgrid
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hj, rfl⟩)

lemma gg_down_mem {η R x top : ℝ} (hη : 0 < η) (hx : |x| ≤ R) :
    gg_down η x ∈ vc_rgrid η top (⌈R / η⌉₊ + 1) := by
  have hj := gg_int_mem η R x hη hx (j := ⌊x / η⌋)
    (by linarith [Int.lt_floor_add_one (x / η)]) (by linarith [Int.floor_le (x / η)])
  unfold vc_rgrid
  exact Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨_, hj, rfl⟩)

lemma gg_phase_norm {η : ℝ} (z z' : Phase) (h1 : ‖z.1 - z'.1‖ ≤ η) (h2 : ‖z.2 - z'.2‖ ≤ η) :
    ‖z - z'‖ ≤ η := by
  rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub]
  exact max_le h1 h2

lemma gg_fst_close {p q : Phase} {c : ℝ} (h : ‖p - q‖ ≤ c) : ‖p.1 - q.1‖ ≤ c := by
  rw [← Prod.fst_sub]; exact (norm_fst_le _).trans h

lemma gg_snd_close {p q : Phase} {c : ℝ} (h : ‖p - q‖ ≤ c) : ‖p.2 - q.2‖ ≤ c := by
  rw [← Prod.snd_sub]; exact (norm_snd_le _).trans h

/-- The card bound of the grids: `n ≤ 5 N^{3m+1}` gives polynomial size `(2N)^{30m+50}`. -/
lemma gg_card_bound (N m n : ℕ) (hN : 2 ≤ N) (hn : n ≤ 5 * N ^ (3 * m + 1)) :
    ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 ≤ (2 * N) ^ (10 * (3 * m + 5)) ∧
      (2 * n + 1) ^ 3 * (2 * n + 2) ≤ (2 * N) ^ (10 * (3 * m + 5)) := by
  have hP : 1 ≤ N ^ (3 * m + 1) := Nat.one_le_pow _ _ (by omega)
  have h1 : 2 * n + 2 ≤ 16 * N ^ (3 * m + 1) := by omega
  have h16 : 16 ≤ N ^ 4 := by
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ N ^ 4 := Nat.pow_le_pow_left hN 4
  have hE : N ^ 40 * (N ^ (3 * m + 1)) ^ 10 ≤ (2 * N) ^ (10 * (3 * m + 5)) := by
    rw [← pow_mul, ← pow_add]
    calc N ^ (40 + (3 * m + 1) * 10) = N ^ (10 * (3 * m + 5)) := by congr 1; ring
      _ ≤ (2 * N) ^ (10 * (3 * m + 5)) := Nat.pow_le_pow_left (by omega) _
  have hC : (16 * N ^ (3 * m + 1)) ^ 10 ≤ N ^ 40 * (N ^ (3 * m + 1)) ^ 10 := by
    rw [mul_pow]
    refine Nat.mul_le_mul_right _ ?_
    calc (16 : ℕ) ^ 10 ≤ (N ^ 4) ^ 10 := Nat.pow_le_pow_left h16 10
      _ = N ^ 40 := by rw [← pow_mul]
  have hT : (2 * n + 2) ^ 10 ≤ (16 * N ^ (3 * m + 1)) ^ 10 := Nat.pow_le_pow_left h1 10
  constructor
  · have hA : ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 ≤ (2 * n + 2) ^ 10 := by
      have h := Nat.pow_le_pow_left (show 2 * n + 1 ≤ 2 * n + 2 by omega) 3
      calc ((2 * n + 1) ^ 3) ^ 2 * (2 * n + 2) ^ 4 ≤ ((2 * n + 2) ^ 3) ^ 2 * (2 * n + 2) ^ 4 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h 2)
        _ = (2 * n + 2) ^ 10 := by ring
    exact hA.trans (hT.trans (hC.trans hE))
  · have hA : (2 * n + 1) ^ 3 * (2 * n + 2) ≤ (2 * n + 2) ^ 10 := by
      have h := Nat.pow_le_pow_left (show 2 * n + 1 ≤ 2 * n + 2 by omega) 3
      calc (2 * n + 1) ^ 3 * (2 * n + 2) ≤ (2 * n + 2) ^ 3 * (2 * n + 2) := Nat.mul_le_mul_right _ h
        _ = (2 * n + 2) ^ 4 := by ring
        _ ≤ (2 * n + 2) ^ 10 := Nat.pow_le_pow_right (by omega) (by norm_num)
    exact hA.trans (hT.trans (hC.trans hE))

set_option maxHeartbeats 400000 in
/-- **Grids of general tests** (File 1). For each `m` there are `C_g` and `N₀` such that the tests of the box
(mass parameters between `N^{-m}` and `N^m`) are dominated by a family `Γ` of at most `(2N)^{C_g}` tests
(and the velocity balls by `Δ`), uniformly in `K ≥ 0`. -/
theorem gg_grid (T pad Cf cf : ℝ) (hpad : 0 < pad) (m : ℕ) :
    ∃ Cg : ℕ, ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ Γ : Finset GTest, ∃ Δ : Finset (Pos × ℝ), Γ.card ≤ (2 * N) ^ Cg ∧ Δ.card ≤ (2 * N) ^ Cg ∧
        ∀ g : GTest, ‖g.z.1‖ ≤ (N : ℝ) ^ m → ‖g.z.2‖ ≤ (N : ℝ) ^ m → 0 ≤ g.s → 0 ≤ g.l →
          g.s + g.l ≤ 3 * sc eH N → 1 / (N : ℝ) ^ m ≤ g.B → g.B ≤ g.U → g.U ≤ (N : ℝ) ^ m →
          ∃ g' ∈ Γ, 0 ≤ g'.s ∧ g'.s + g'.l ≤ 3 * sc eH N ∧ g'.B ≤ 2 * g.B ∧ g'.U ≤ 2 * g.U ∧
            g'.B ≤ g'.U ∧ g'.l ≤ 2 * g.l + g.B / g.U ∧
            ∀ K : ℝ, 0 ≤ K → gS φ t₀ g K ⊆ gS φ t₀ g' (K + 1) ∧
              ∀ v : Pos, ‖v‖ ≤ (N : ℝ) ^ m → ∀ R : ℝ, 1 / (N : ℝ) ^ m ≤ R → R ≤ (N : ℝ) ^ m →
                ∃ p ∈ Δ, p.2 ≤ 2 * R ∧ gV φ t₀ g K v R ⊆ gV φ t₀ g' (K + 1) p.1 p.2 := by
  obtain ⟨N₁, hN₁⟩ := gm_small_H (min (pad / 8) (1 / (6 * max 1 Cf)))
    (lt_min (by linarith) (div_pos one_pos (mul_pos (by norm_num)
      (lt_of_lt_of_le one_pos (le_max_left _ _)))))
  refine ⟨10 * (3 * m + 5), max 4 N₁, fun f hf φ hφ N hN t₀ ht₀ => ?_⟩
  have hN4 : 4 ≤ N := le_trans (le_max_left _ _) hN
  have hNN₁ : N₁ ≤ N := le_trans (le_max_right _ _) hN
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN0 : (N : ℝ) ≠ 0 := by intro h; linarith
  have hHε := hN₁ N hNN₁ (by omega)
  have hM1 : (1 : ℝ) ≤ max 1 Cf := le_max_left _ _
  have hMpos : 0 < 6 * max 1 Cf := by linarith
  have hH6 : sc eH N ≤ 1 / (6 * max 1 Cf) := hHε.trans (min_le_right _ _)
  have hHp : sc eH N ≤ pad / 8 := hHε.trans (min_le_left _ _)
  set H := sc eH N with hH_def
  have hKL : max 1 Cf * (3 * H) ≤ 1 / 2 := by
    have h6 := (le_div_iff₀ hMpos).1 hH6
    linarith
  have hH3 : 3 * H ≤ 1 / 2 := by
    have h16 : H ≤ 1 / 6 := hH6.trans (one_div_le_one_div_of_le (by norm_num) (by linarith))
    linarith
  -- the grid mesh and the box radius
  have ha1 : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by linarith)
  set a : ℝ := (N : ℝ) ^ m with ha_def
  have ha0 : 0 < a := by linarith
  set η : ℝ := 1 / ((N : ℝ) * a ^ 2) with hη_def
  have hηpos : 0 < η := by
    rw [hη_def]; exact div_pos one_pos (mul_pos (by linarith) (by positivity))
  have hηa2 : η * a ^ 2 ≤ 1 / 4 := by
    have e : η * a ^ 2 = 1 / (N : ℝ) := by
      rw [hη_def]; field_simp
    rw [e]; exact one_div_le_one_div_of_le (by norm_num) hNr
  have hηa : η * a ≤ 1 / 4 := by
    have h1 : η * a * 1 ≤ η * a * a := mul_le_mul_of_nonneg_left ha1 (mul_pos hηpos ha0).le
    nlinarith
  have hη1 : η ≤ 1 / 4 := by nlinarith [mul_le_mul_of_nonneg_left ha1 hηpos.le]
  have key2 : ∀ R : ℝ, 1 / a ≤ R → 2 * η ≤ R := by
    intro R hR
    have h1 : 1 ≤ R * a := (div_le_iff₀ ha0).1 hR
    have : 2 * η * a ≤ R * a := by nlinarith
    exact le_of_mul_le_mul_right this ha0
  have key3 : ∀ R : ℝ, 1 / a ≤ R → 3 * η ≤ R := by
    intro R hR
    have h1 : 1 ≤ R * a := (div_le_iff₀ ha0).1 hR
    have : 3 * η * a ≤ R * a := by nlinarith
    exact le_of_mul_le_mul_right this ha0
  set R₀ : ℝ := a + 3 with hR₀
  set n : ℕ := ⌈R₀ / η⌉₊ + 1 with hn_def
  -- counting: n ≤ 5 N^{3m+1}
  have hn5 : n ≤ 5 * N ^ (3 * m + 1) := by
    have e1 : (1 : ℝ) / η = (N : ℝ) * a ^ 2 := by rw [hη_def]; field_simp
    have e2 : (N : ℝ) ^ (3 * m + 1) = N * a ^ 3 := by rw [ha_def]; ring
    have hq : R₀ / η ≤ 4 * (N : ℝ) ^ (3 * m + 1) := by
      rw [div_eq_mul_one_div, e1, e2, hR₀]
      have : a + 3 ≤ 4 * a := by linarith
      have hNa : (0 : ℝ) ≤ (N : ℝ) * a ^ 2 := by positivity
      nlinarith [mul_le_mul_of_nonneg_right this hNa]
    have hc : ⌈R₀ / η⌉₊ ≤ 4 * N ^ (3 * m + 1) := by
      apply Nat.ceil_le.2
      push_cast
      exact hq
    have hP : 1 ≤ N ^ (3 * m + 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hN2 : 2 ≤ N := by omega
  -- the finite families
  refine ⟨Finset.image (fun p : Phase × ℝ × ℝ × ℝ × ℝ =>
      (⟨p.1, p.2.1, p.2.2.1 - p.2.1, p.2.2.2.1, p.2.2.2.2⟩ : GTest)) (vc_P η (3 * H) n),
    vc_vgrid η n ×ˢ vc_rgrid η 0 n, ?_, ?_, ?_⟩
  · refine (Finset.card_image_le).trans ((vc_P_card η (3 * H) n).trans ?_)
    exact (gg_card_bound N m n hN2 hn5).1
  · rw [Finset.card_product]
    exact (Nat.mul_le_mul (vc_vgrid_card η n) (vc_rgrid_card η 0 n)).trans (gg_card_bound N m n hN2 hn5).2
  intro g hz1 hz2 hs hl hsl hB hBU hUa

  have hη : 0 < η := hηpos
  have haB : 1 ≤ g.B * a := (div_le_iff₀ ha0).1 hB
  have hBpos : 0 < g.B := lt_of_lt_of_le (one_div_pos.2 ha0) hB
  have hUpos : 0 < g.U := lt_of_lt_of_le hBpos hBU
  have hB3 : 3 * η ≤ g.B := key3 g.B hB
  have hU3 : 3 * η ≤ g.U := by linarith
  have hUa' : g.U * a ≤ a * a := mul_le_mul_of_nonneg_right hUa ha0.le
  have hUη : 2 * η * g.U ≤ g.B := by
    have h1 : 2 * η * g.U * a ≤ g.B * a := by
      have h2 : η * (g.U * a) ≤ η * (a * a) := mul_le_mul_of_nonneg_left hUa' hηpos.le
      nlinarith
    exact le_of_mul_le_mul_right h1 ha0
  have h2η : 2 * η ≤ g.B / g.U := by
    rw [le_div_iff₀ hUpos]; linarith
  have hBr : |g.B + 2 * η| ≤ R₀ := by
    rw [abs_le]; constructor <;> linarith
  have hUr : |g.U + 2 * η| ≤ R₀ := by
    rw [abs_le]; constructor <;> linarith
  have hsr : |g.s| ≤ R₀ := by
    rw [abs_le]; constructor <;> linarith
  have hslr : |g.s + g.l| ≤ R₀ := by
    rw [abs_le]; constructor <;> linarith
  obtain ⟨z1, hz1g, hz1c⟩ := vc_vgrid_approx hη (x := g.z.1) (R := R₀) (by linarith)
  obtain ⟨z2, hz2g, hz2c⟩ := vc_vgrid_approx hη (x := g.z.2) (R := R₀) (by linarith)
  obtain ⟨s', hs'⟩ : ∃ x : ℝ, x = gg_down η g.s := ⟨_, rfl⟩
  obtain ⟨e', he'⟩ : ∃ x : ℝ, x = min (3 * H) (gg_up η (g.s + g.l)) := ⟨_, rfl⟩
  obtain ⟨B', hB'⟩ : ∃ x : ℝ, x = gg_up η (g.B + 2 * η) := ⟨_, rfl⟩
  obtain ⟨U', hU'⟩ : ∃ x : ℝ, x = gg_up η (g.U + 2 * η) := ⟨_, rfl⟩
  have hs'g : s' ∈ vc_rgrid η (3 * H) n := by rw [hs']; exact gg_down_mem hη hsr
  have he'g : e' ∈ vc_rgrid η (3 * H) n := by
    rw [he']
    rcases min_choice (3 * H) (gg_up η (g.s + g.l)) with h | h
    · rw [h]; exact Finset.mem_insert_self _ _
    · rw [h]; exact gg_up_mem hη hslr
  have hB'g : B' ∈ vc_rgrid η (3 * H) n := by rw [hB']; exact gg_up_mem hη hBr
  have hU'g : U' ∈ vc_rgrid η (3 * H) n := by rw [hU']; exact gg_up_mem hη hUr
  have hmem : ((z1, z2), (s', e', B', U')) ∈ vc_P η (3 * H) n :=
    Finset.mem_product.2 ⟨Finset.mem_product.2 ⟨hz1g, hz2g⟩,
      Finset.mem_product.2 ⟨hs'g, Finset.mem_product.2 ⟨he'g, Finset.mem_product.2 ⟨hB'g, hU'g⟩⟩⟩⟩
  -- the rounding facts
  have hs'0 : 0 ≤ s' := by
    rw [hs']; unfold gg_down
    exact mul_nonneg hη.le (by exact_mod_cast Int.floor_nonneg.2 (div_nonneg hs hη.le))
  have hsA := gg_down_le hη g.s
  rw [← hs'] at hsA
  have heA := gg_up_ge hη (g.s + g.l)
  have hBA := gg_up_ge hη (g.B + 2 * η)
  rw [← hB'] at hBA
  have hUA := gg_up_ge hη (g.U + 2 * η)
  rw [← hU'] at hUA
  have he_le : e' ≤ gg_up η (g.s + g.l) := by rw [he']; exact min_le_right _ _
  have he_ge : g.s + g.l ≤ e' := by rw [he']; exact le_min hsl heA.1
  have he3 : e' ≤ 3 * H := by rw [he']; exact min_le_left _ _
  have hlen : e' - s' ≤ 2 * g.l + g.B / g.U := by linarith [heA.2, hsA.2, h2η]
  have hB'2 : B' ≤ 2 * g.B := by linarith [hBA.2, hB3]
  have hU'2 : U' ≤ 2 * g.U := by linarith [hUA.2, hU3]
  have hB'U' : B' ≤ U' := by
    rw [hB', hU']; exact gg_up_mono hη (by linarith)
  have hsum : s' + (e' - s') ≤ 3 * H := by linarith
  refine ⟨⟨(z1, z2), s', e' - s', B', U'⟩, Finset.mem_image_of_mem _ hmem, hs'0, hsum, hB'2, hU'2,
    hB'U', hlen, ?_⟩
  intro K hK
  have hSub : gS φ t₀ g K ⊆ gS φ t₀ ⟨(z1, z2), s', e' - s', B', U'⟩ (K + 1) := by
    intro y hy
    obtain ⟨u, hu, h1, h2⟩ := hy
    have hu0 : 0 ≤ u := le_trans hs hu.1
    have hu3 : u ≤ 3 * H := le_trans hu.2 hsl
    have hzz : ‖g.z - (z1, z2)‖ ≤ η := gg_phase_norm g.z (z1, z2) hz1c hz2c
    have hL := gg_ref_lip T pad Cf cf f hf φ hφ t₀ ht₀ H hHp hKL u hu0 hu3 g.z (z1, z2)
    have hLη : ‖ref φ t₀ u g.z - ref φ t₀ u (z1, z2)‖ ≤ 2 * η := by linarith
    have hP1 : ‖(ref φ t₀ u (z1, z2)).1 - (ref φ t₀ u g.z).1‖ ≤ 2 * η := by
      rw [norm_sub_rev]; exact gg_fst_close hLη
    have hV1 : ‖(ref φ t₀ u (z1, z2)).2 - (ref φ t₀ u g.z).2‖ ≤ 2 * η := by
      rw [norm_sub_rev]; exact gg_snd_close hLη
    have hpos : ‖(ref φ t₀ u (z1, z2)).1 - (ref φ t₀ u y).1‖ ≤ B' := by
      have := norm_sub_le_norm_sub_add_norm_sub (ref φ t₀ u (z1, z2)).1 (ref φ t₀ u g.z).1
        (ref φ t₀ u y).1
      linarith
    have hvel : ‖(ref φ t₀ u (z1, z2)).2 - (ref φ t₀ u y).2‖ ≤ (K + 1) * U' := by
      have := norm_sub_le_norm_sub_add_norm_sub (ref φ t₀ u (z1, z2)).2 (ref φ t₀ u g.z).2
        (ref φ t₀ u y).2
      have hm : (K + 1) * (g.U + 2 * η) ≤ (K + 1) * U' :=
        mul_le_mul_of_nonneg_left hUA.1 (by linarith)
      have hexp : (K + 1) * (g.U + 2 * η) = K * g.U + 2 * (K * η) + g.U + 2 * η := by ring
      have hKη : 0 ≤ K * η := mul_nonneg hK hηpos.le
      linarith
    refine ⟨u, ⟨?_, ?_⟩, hpos, hvel⟩
    · show s' ≤ u; linarith [hu.1]
    · show u ≤ s' + (e' - s'); linarith [hu.2]
  refine ⟨hSub, ?_⟩
  intro v hv R hR1 hR2
  have hRpos : 0 < R := lt_of_lt_of_le (one_div_pos.2 ha0) hR1
  obtain ⟨v1, hv1g, hv1c⟩ := vc_vgrid_approx hη (x := v) (R := R₀) (by linarith)
  have hR'g : gg_up η (R + η) ∈ vc_rgrid η 0 n :=
    gg_up_mem hη (by rw [abs_le]; constructor <;> linarith)
  have hR2η := key2 R hR1
  have hRA := gg_up_ge hη (R + η)
  refine ⟨(v1, gg_up η (R + η)), Finset.mem_product.2 ⟨hv1g, hR'g⟩, ?_, ?_⟩
  · show gg_up η (R + η) ≤ 2 * R
    linarith [hRA.2]
  · rintro y ⟨hyS, hyv⟩
    have htri := norm_sub_le_norm_sub_add_norm_sub y.2 v v1
    have hvy : ‖y.2 - v1‖ ≤ gg_up η (R + η) := by
      have hv1 : ‖v - v1‖ ≤ η := hv1c
      have hyv' : ‖y.2 - v‖ ≤ R := hyv
      linarith [hRA.1]
    exact ⟨hSub hyS, hvy⟩

end ChaosF.Proofs

end
