module

public import ChaosF.Section3.Proofs.ForestGridDom

/-! # Grid tests dominate forest tubes (`fo_isTest`, `fo_dom`) -/

@[expose] public section
open MeasureTheory Set Finset Classical
open scoped ENNReal
namespace ChaosF.Proofs

open ChaosF S3 VisitTest

noncomputable def fo_eX (g : ℝ) : ℝ := (eH - T2 g * eP) + (eW - (T2 g / 3 - 1 / 1000) * eP)
noncomputable def fo_eY (g : ℝ) : ℝ := eW - (T2 g / 3 - 1 / 1000) * eP

lemma fo_sc_one (N : ℕ) : sc 1 N = N := by unfold sc; exact Real.rpow_one _

lemma fo_sc_natCast' (N : ℕ) (k : ℕ) : sc (k : ℝ) N = (N : ℝ) ^ k := by
  unfold sc; exact Real.rpow_natCast _ _

lemma fo_absorb {N : ℕ} (hN : 1 ≤ N) {C δ a b : ℝ} (hC : C ≤ sc δ N) (hab : a + δ ≤ b) :
    C * sc a N ≤ sc b N := by
  have hN0 : 0 < N := by omega
  have h4 : 0 ≤ sc a N := (fo_sc_pos' hN0 a).le
  calc C * sc a N ≤ sc δ N * sc a N := mul_le_mul_of_nonneg_right hC h4
    _ = sc a N * sc δ N := mul_comm _ _
    _ = sc (a + δ) N := fo_sc_mul' hN0 a δ
    _ ≤ sc b N := fo_sc_le_exp hN hab

lemma fo_N0 (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    3 ≤ sc 1 N ∧ K + 1 ≤ sc 1 N ∧ 4 * (K + 1) ≤ sc (29 / 100) N ∧
      K + 1 ≤ sc (9 / 100) N ∧ K + 1 ≤ sc (8 / 100) N ∧ 3 ≤ sc (17 / 100) N := by
  obtain ⟨N1, h1⟩ := fo_rpow_ge 3 1 (by norm_num)
  obtain ⟨N2, h2⟩ := fo_rpow_ge (K + 1) 1 (by norm_num)
  obtain ⟨N3, h3⟩ := fo_rpow_ge (4 * (K + 1)) (29 / 100) (by norm_num)
  obtain ⟨N4, h4⟩ := fo_rpow_ge (K + 1) (9 / 100) (by norm_num)
  obtain ⟨N5, h5⟩ := fo_rpow_ge (K + 1) (8 / 100) (by norm_num)
  obtain ⟨N6, h6⟩ := fo_rpow_ge 3 (17 / 100) (by norm_num)
  exact ⟨N1 + N2 + N3 + N4 + N5 + N6, fun N hN =>
    ⟨h1 N (by omega), h2 N (by omega), h3 N (by omega), h4 N (by omega), h5 N (by omega),
      h6 N (by omega)⟩⟩

lemma fo_T2_range (g : ℝ) (hg : g ∈ Icc cStar EStar) : 5 / 2 ≤ T2 g ∧ T2 g ≤ 3 := by
  obtain ⟨h0, h1⟩ := fo_t_bounds g hg
  unfold T2 affineLevel
  generalize (g - cStar) / (EStar - cStar) = t at h0 h1 ⊢
  constructor <;> norm_num <;> linarith

lemma fo_v2_bd (g : ℝ) (hg : g ∈ Icc cStar EStar) : 0 ≤ v2 g ∧ v2 g ≤ 7188 / 10000 := by
  obtain ⟨h0, h1⟩ := fo_t_bounds g hg
  unfold v2 affineLevel
  generalize (g - cStar) / (EStar - cStar) = t at h0 h1 ⊢
  constructor <;> norm_num <;> linarith

lemma fo_eY_bd (g : ℝ) (hg : g ∈ Icc cStar EStar) : fo_eY g ≤ -(969 / 10000) := by
  have hT := fo_T2_range g hg
  unfold fo_eY eW eP
  unfold eta
  linarith [hT.1]

lemma fo_eX_bd (g : ℝ) (hg : g ∈ Icc cStar EStar) :
    -(34 / 100) ≤ fo_eX g ∧ fo_eX g ≤ -(3211 / 10000) := by
  have hT := fo_T2_range g hg
  unfold fo_eX eH eW eP
  unfold eta
  constructor <;> linarith [hT.1, hT.2]

lemma fo_v2eP_ge (g : ℝ) (hg : g ∈ Icc cStar EStar) : -(145 / 10000) ≤ -(v2 g) * eP := by
  have := (fo_v2_bd g hg).2
  unfold eP eta
  linarith

lemma fo_theta_ge3 (N : ℕ) (hN : 1 ≤ N) (g : ℝ) (hg : g ∈ Icc cStar EStar) :
    1 ≤ theta2 N g * (N : ℝ) ^ 3 := by
  have hN0 : 0 < N := by omega
  have h3 : sc 3 N = (N : ℝ) ^ 3 := by rw [← fo_sc_natCast' N 3]; norm_num
  have hT := fo_T2_range g hg
  have hpos : (0 : ℝ) ≤ eH - T2 g * eP + 3 := by
    unfold eH eP
    unfold eta
    linarith [hT.2]
  rw [← h3]
  unfold theta2
  rw [fo_sc_mul' hN0]
  calc (1 : ℝ) = sc 0 N := by unfold sc; simp
    _ ≤ sc (eH - T2 g * eP + 3) N := fo_sc_le_exp hN hpos

lemma fo_X_exp (N : ℕ) (hN : 0 < N) (g : ℝ) :
    theta2 N g * sc eW N / J2 N g = sc (fo_eX g) N := by
  unfold theta2 J2 fo_eX
  rw [mul_div_assoc, fo_sc_div' hN, fo_sc_mul' hN]

lemma fo_X_Y (N : ℕ) (hN : 0 < N) (g : ℝ) :
    theta2 N g * sc eW N / J2 N g = theta2 N g * sc (fo_eY g) N := by
  unfold J2 fo_eY
  rw [mul_div_assoc, fo_sc_div' hN]

lemma fo_eps_pos (N m : ℕ) (hN : 0 < N) : 0 < fo_eps N m := by
  unfold fo_eps; exact div_pos one_pos (pow_pos (by exact_mod_cast hN) _)

lemma fo_eps_le_one (N m : ℕ) (hN : 1 ≤ N) : fo_eps N m ≤ 1 := by
  unfold fo_eps
  exact div_le_one_of_le₀ (one_le_pow₀ (by exact_mod_cast hN)) (by positivity)

lemma fo_eps_eq_sc (N m : ℕ) (hN : 1 ≤ N) : fo_eps N m = sc (-((m : ℝ) + 3)) N := by
  rw [fo_eps_eq N m hN]; rfl

lemma fo_Y (N : ℕ) (hN : 1 ≤ N) (K : ℝ) (hK9 : K + 1 ≤ sc (9 / 100) N)
    (hK8 : K + 1 ≤ sc (8 / 100) N) (g : ℝ) (hg : g ∈ Icc cStar EStar) (U₂ : ℝ)
    (hU₂ : sc (-(v2 g) * eP) N / 2 ≤ U₂) :
    (K + 1) * sc (fo_eY g) N ≤ 2 * min 1 U₂ := by
  have hY := fo_eY_bd g hg
  have hv := fo_v2eP_ge g hg
  rcases le_total 1 U₂ with h | h
  · rw [min_eq_left h]
    have := fo_absorb hN (C := K + 1) (δ := 9 / 100) (a := fo_eY g) (b := 0) hK9 (by linarith)
    have h0 : sc 0 N = 1 := by unfold sc; simp
    rw [h0] at this
    linarith
  · rw [min_eq_right h]
    have := fo_absorb hN (C := K + 1) (δ := 8 / 100) (a := fo_eY g) (b := -(v2 g) * eP) hK8
      (by linarith)
    linarith

lemma fo_BU (N : ℕ) (hN : 1 ≤ N) (K : ℝ) (hK29 : 4 * (K + 1) ≤ sc (29 / 100) N) (g : ℝ)
    (hg : g ∈ Icc cStar EStar) (U₂ : ℝ) (hU₂ : sc (-(v2 g) * eP) N / 2 ≤ U₂) :
    (K + 1) * sc (fo_eX g) N ≤ U₂ ^ 2 := by
  have hN0 : 0 < N := by omega
  have hXb := fo_eX_bd g hg
  have hv := fo_v2eP_ge g hg
  have hb := fo_absorb hN (C := 4 * (K + 1)) (δ := 29 / 100) (a := fo_eX g)
    (b := -(v2 g) * eP + -(v2 g) * eP) hK29 (by linarith)
  have hmul : sc (-(v2 g) * eP) N * sc (-(v2 g) * eP) N
      = sc (-(v2 g) * eP + -(v2 g) * eP) N := fo_sc_mul' hN0 _ _
  have hs0 : 0 ≤ sc (-(v2 g) * eP) N / 2 := by
    have := fo_sc_pos' hN0 (-(v2 g) * eP); linarith
  have hsq : (sc (-(v2 g) * eP) N / 2) ^ 2 ≤ U₂ ^ 2 := pow_le_pow_left₀ hs0 hU₂ 2
  nlinarith

lemma fo_mesh_alg {θ Y U K : ℝ} (hθ : 0 ≤ θ) (hU : 0 < U) (hY : (K + 1) * Y ≤ 2 * min 1 U) :
    (K + 1) * (θ * Y) / U ≤ 2 * (θ / max 1 U) := by
  have hM : 0 < max 1 U := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hMne : max 1 U ≠ 0 := hM.ne'
  have key : (K + 1) * Y * max 1 U ≤ 2 * U := by
    rcases le_total 1 U with h | h
    · rw [min_eq_left h] at hY
      rw [max_eq_right h]
      nlinarith [mul_le_mul_of_nonneg_right hY hU.le]
    · rw [min_eq_right h] at hY
      rw [max_eq_left h, mul_one]
      linarith
  have e : (K + 1) * (θ * Y) = θ / max 1 U * ((K + 1) * Y * max 1 U) := by
    field_simp
  rw [div_le_iff₀ hU, e]
  have h0 : 0 ≤ θ / max 1 U := div_nonneg hθ hM.le
  calc θ / max 1 U * ((K + 1) * Y * max 1 U) ≤ θ / max 1 U * (2 * U) :=
        mul_le_mul_of_nonneg_left key h0
    _ = 2 * (θ / max 1 U) * U := by ring

lemma fo_tri {E : Type*} [NormedAddCommGroup E] (a b c : E) : ‖a - c‖ ≤ ‖a - b‖ + ‖b - c‖ := by
  have : a - c = (a - b) + (b - c) := by abel
  rw [this]; exact norm_add_le _ _

lemma fo_prod_norm (z : Phase) {R : ℝ} (h1 : ‖z.1‖ ≤ R) (h2 : ‖z.2‖ ≤ R) : ‖z‖ ≤ R := by
  rw [Prod.norm_def]; exact max_le h1 h2

lemma fo_norm_le_of_coord (x : Pos) (M : ℝ) (hM : 0 ≤ M) (h : ∀ i, |x i| ≤ M) :
    ‖x‖ ≤ 3 * M := by
  rw [EuclideanSpace.norm_eq]
  have hi : ∀ i, ‖x i‖ ^ 2 ≤ M ^ 2 := fun i => by
    rw [Real.norm_eq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  calc Real.sqrt (∑ i, ‖x i‖ ^ 2) ≤ Real.sqrt ((3 * M) ^ 2) := by
        apply Real.sqrt_le_sqrt
        rw [Fin.sum_univ_three]
        nlinarith [hi 0, hi 1, hi 2, sq_nonneg M]
    _ = 3 * M := Real.sqrt_sq (by linarith)

lemma fo_Vg_norm (N m : ℕ) (hN : 1 ≤ N) (x : Pos) (hx : x ∈ fo_Vg N m) :
    ‖x‖ ≤ 9 * (N : ℝ) ^ m := by
  have hε0 := fo_eps_pos N m (by omega)
  have hε1 := fo_eps_le_one N m hN
  have hNm : (1 : ℝ) ≤ (N : ℝ) ^ m := one_le_pow₀ (by exact_mod_cast hN)
  have hceil : ((⌈(N : ℝ) ^ m / fo_eps N m⌉₊ : ℕ) : ℝ) < (N : ℝ) ^ m / fo_eps N m + 1 :=
    Nat.ceil_lt_add_one (div_nonneg (by positivity) hε0.le)
  have h1 : fo_eps N m * ((N : ℝ) ^ m / fo_eps N m) = (N : ℝ) ^ m := mul_div_cancel₀ _ hε0.ne'
  have hεn : fo_eps N m * (fo_n N m : ℝ) ≤ 3 * (N : ℝ) ^ m := by
    have h2 := mul_le_mul_of_nonneg_left hceil.le hε0.le
    have h3 : (fo_n N m : ℝ) = ((⌈(N : ℝ) ^ m / fo_eps N m⌉₊ : ℕ) : ℝ) + 1 := by
      unfold fo_n; push_cast; ring
    rw [h3]
    nlinarith [h1, h2, hε1, hNm]
  unfold fo_Vg vc_vgrid at hx
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
  have hcoord : ∀ i, |vc_pt (fo_eps N m) j i| ≤ fo_eps N m * (fo_n N m : ℝ) := by
    intro i
    obtain ⟨h1', h2'⟩ := Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hj i)
    have h1'' : -(fo_n N m : ℝ) ≤ (j i : ℝ) := by exact_mod_cast h1'
    have h2'' : (j i : ℝ) ≤ (fo_n N m : ℝ) := by exact_mod_cast h2'
    have e : vc_pt (fo_eps N m) j i = fo_eps N m * (j i : ℝ) := rfl
    rw [e, abs_mul, abs_of_pos hε0]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨h1'', h2''⟩) hε0.le
  have hb := fo_norm_le_of_coord (vc_pt (fo_eps N m) j) _
    (mul_nonneg hε0.le (Nat.cast_nonneg _)) hcoord
  linarith

lemma fo_len_le (N : ℕ) (hN : 1 ≤ N) (g : ℝ) (hg : g ∈ Icc cStar EStar) (U₂ : ℝ) :
    0 ≤ fo_len N g U₂ ∧ fo_len N g U₂ ≤ 2 * sc eH N := by
  have hθ := fo_theta_le N hN g hg
  have hθ0 : 0 ≤ theta2 N g := (fo_sc_pos' (by omega) _).le
  have hM : 1 ≤ max 1 U₂ := le_max_left _ _
  unfold fo_len
  constructor
  · exact mul_nonneg (by norm_num) (div_nonneg hθ0 (by linarith))
  · have := div_le_self hθ0 hM
    linarith

lemma fo_S_left (N m : ℕ) (g : ℝ) (U₂ : ℝ) (j : ℕ) (hj : j ≤ fo_n N m)
    (h : fo_eps N m * (j : ℝ) ≤ 3 * sc eH N - fo_len N g U₂) :
    fo_eps N m * (j : ℝ) ∈ fo_S N m g U₂ := by
  unfold fo_S
  apply Finset.mem_union_left
  rw [Finset.mem_filter]
  exact ⟨Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr (by omega), rfl⟩, h⟩

lemma fo_S_right (N m : ℕ) (g : ℝ) (U₂ : ℝ) :
    3 * sc eH N - fo_len N g U₂ ∈ fo_S N m g U₂ := by
  unfold fo_S
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

lemma fo_S_bd (N m : ℕ) (hN : 1 ≤ N) (g : ℝ) (hg : g ∈ Icc cStar EStar) (U₂ : ℝ) (s : ℝ)
    (hs : s ∈ fo_S N m g U₂) : 0 ≤ s ∧ s ≤ 3 * sc eH N - fo_len N g U₂ := by
  have hl := fo_len_le N hN g hg U₂
  have hsc : 0 ≤ sc eH N := (fo_sc_pos' (by omega) _).le
  unfold fo_S at hs
  rcases Finset.mem_union.mp hs with h | h
  · obtain ⟨hmem, hle⟩ := Finset.mem_filter.mp h
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hmem
    exact ⟨mul_nonneg (fo_eps_pos N m (by omega)).le (Nat.cast_nonneg _), hle⟩
  · rw [Finset.mem_singleton.mp h]
    constructor <;> linarith [hl.2]

theorem fo_isTest (m : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ : ℝ,
      sc (-(v2 g) * eP) N / 2 ≤ U₂ → U₂ ≤ (N : ℝ) ^ m →
      ∀ (φ : ℝ → ℝ → Phase → Phase) (t₀ : ℝ), ∀ σ ∈ fo_Gam N m g K U₂,
        FoTest φ t₀ N (m + 2) g (K + 1) U₂ σ := by
  obtain ⟨N₀, hN₀⟩ := fo_N0 K
  refine ⟨N₀, fun N hN g hg U₂ hU₂ hUm φ t₀ σ hσ => ?_⟩
  obtain ⟨hN3, hK1, hK29, hK9, hK8, -⟩ := hN₀ N hN
  rw [fo_sc_one] at hN3 hK1
  have hNR : (3 : ℝ) ≤ N := hN3
  have hN3n : 3 ≤ N := by exact_mod_cast hN3
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNR0 : (0 : ℝ) < N := by linarith
  unfold fo_Gam at hσ
  obtain ⟨⟨⟨p, q⟩, s⟩, hx, rfl⟩ := Finset.mem_image.mp hσ
  simp only [Finset.mem_product] at hx
  obtain ⟨⟨hp, hq⟩, hs⟩ := hx
  obtain ⟨hs0, hsl⟩ := fo_S_bd N m hN1 g hg U₂ s hs
  have hL := fo_len_le N hN1 g hg U₂
  have hX := fo_X_exp N hN0 g
  have hXY := fo_X_Y N hN0 g
  have hXpos : 0 ≤ sc (fo_eX g) N := (fo_sc_pos' hN0 _).le
  have hU2 : 0 < U₂ := lt_of_lt_of_le (half_pos (fo_sc_pos' hN0 _)) hU₂
  have hXb := fo_eX_bd g hg
  have hv := fo_v2eP_ge g hg
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hBlow : sc (-((m : ℝ) + 2)) N ≤ (K + 1) * sc (fo_eX g) N := by
    have h1 : sc (-((m : ℝ) + 2)) N ≤ sc (fo_eX g) N :=
      fo_sc_le_exp hN1 (by linarith [hXb.1])
    nlinarith
  have hBup : (K + 1) * sc (fo_eX g) N ≤ (N : ℝ) ^ (m + 2) := by
    have h1 : sc (fo_eX g) N ≤ 1 := fo_sc_le_one hN1 (by linarith [hXb.2])
    have h2 : (N : ℝ) ≤ (N : ℝ) ^ (m + 2) := le_self_pow₀ (by linarith) (by omega)
    nlinarith
  have hUlow : sc (-((m : ℝ) + 2)) N ≤ U₂ := by
    have h1 : 2 * sc (-((m : ℝ) + 2)) N ≤ sc (-(v2 g) * eP) N :=
      fo_absorb hN1 (C := 2) (δ := 1) (a := -((m : ℝ) + 2)) (b := -(v2 g) * eP)
        (by rw [fo_sc_one]; linarith) (by linarith)
    linarith
  have hUup : U₂ ≤ (N : ℝ) ^ (m + 2) := by
    have h2 : (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 2) := pow_le_pow_right₀ (by linarith) (by omega)
    linarith
  have hBU : (K + 1) * (theta2 N g * sc eW N / J2 N g) ≤ U₂ ^ 2 := by
    rw [hX]; exact fo_BU N hN1 K hK29 g hg U₂ hU₂
  have hmesh : (K + 1) * (theta2 N g * sc eW N / J2 N g) / U₂ ≤ fo_len N g U₂ := by
    rw [hXY]
    exact fo_mesh_alg (θ := theta2 N g) (fo_sc_pos' hN0 _).le hU2
      (fo_Y N hN1 K hK9 hK8 g hg U₂ hU₂)
  have h9 : 9 * (N : ℝ) ^ m ≤ (N : ℝ) ^ (m + 2) := by
    have h2 : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    rw [pow_add]
    nlinarith [mul_le_mul_of_nonneg_left h2 (pow_nonneg hNR0.le m)]
  have hZ : ‖((p, q) : Phase)‖ ≤ (N : ℝ) ^ (m + 2) :=
    fo_prod_norm (p, q) (le_trans (fo_Vg_norm N m hN1 p hp) h9)
      (le_trans (fo_Vg_norm N m hN1 q hq) h9)
  have hsc2 : (N : ℝ) ^ (-((m + 2 : ℕ) : ℝ)) = sc (-((m : ℝ) + 2)) N := by
    unfold sc; congr 1; push_cast; ring
  refine ⟨⟨⟨(p, q), hZ, Or.inr ⟨rfl, hBU⟩⟩, ⟨hs0, ?_⟩, hmesh, ?_⟩, le_rfl, le_rfl, rfl⟩
  · show s + fo_len N g U₂ ≤ 3 * sc eH N
    linarith
  · intro x hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rw [hsc2]
    rcases hx with hx | hx
    · rw [hx]
      show sc (-((m : ℝ) + 2)) N ≤ (K + 1) * (theta2 N g * sc eW N / J2 N g) ∧
        (K + 1) * (theta2 N g * sc eW N / J2 N g) ≤ (N : ℝ) ^ (m + 2)
      rw [hX]
      exact ⟨hBlow, hBup⟩
    · rw [hx]
      show sc (-((m : ℝ) + 2)) N ≤ U₂ ∧ U₂ ≤ (N : ℝ) ^ (m + 2)
      exact ⟨hUlow, hUup⟩

theorem fo_dom (m : ℕ) (K : ℝ) (hK : 0 < K) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ g ∈ Icc cStar EStar, ∀ U₂ : ℝ,
      sc (-(v2 g) * eP) N / 2 ≤ U₂ → U₂ ≤ (N : ℝ) ^ m →
      ∀ τ : VisitTest, ForestTube N g K U₂ m τ →
        ∃ σ ∈ fo_Gam N m g K U₂, ∀ (φ : ℝ → ℝ → Phase → Phase) (t₀ u : ℝ) (z : Phase),
          τ.Hit φ t₀ K u z → σ.Hit φ t₀ (K + 1) u z := by
  obtain ⟨N₀, hN₀⟩ := fo_N0 K
  refine ⟨N₀, fun N hN g hg U₂ hU₂ hUm τ hτ => ?_⟩
  obtain ⟨hN3, hK1, hK29, hK9, hK8, h17⟩ := hN₀ N hN
  rw [fo_sc_one] at hN3
  have hN3n : 3 ≤ N := by exact_mod_cast hN3
  have hN0 : 0 < N := by omega
  have hN1 : 1 ≤ N := by omega
  have hNR0 : (0 : ℝ) < N := by linarith
  obtain ⟨z₀, hz₀, hpath⟩ := hτ.line
  obtain ⟨hst0, hlen0, hslab, hlenθ⟩ := hτ.slab
  obtain ⟨-, hBle⟩ := hτ.width
  have hε0 := fo_eps_pos N m hN0
  have hεe := fo_eps_eq_sc N m hN1
  have hεN1 : fo_eps N m * (N : ℝ) ^ (m + 3) = 1 := by
    unfold fo_eps; field_simp
  have hX := fo_X_exp N hN0 g
  have hXb := fo_eX_bd g hg
  have hv := fo_v2eP_ge g hg
  have hU2 : 0 < U₂ := lt_of_lt_of_le (half_pos (fo_sc_pos' hN0 _)) hU₂
  have hMN : max 1 U₂ ≤ (N : ℝ) ^ m := max_le (one_le_pow₀ (by exact_mod_cast hN1)) hUm
  have hMpos : 0 < max 1 U₂ := lt_of_lt_of_le one_pos (le_max_left _ _)
  have hεM : fo_eps N m * max 1 U₂ ≤ theta2 N g := by
    have h1 : fo_eps N m * max 1 U₂ * (N : ℝ) ^ 3 ≤ fo_eps N m * (N : ℝ) ^ m * (N : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMN hε0.le) (by positivity)
    have h2 : fo_eps N m * (N : ℝ) ^ m * (N : ℝ) ^ 3 = 1 := by
      rw [show fo_eps N m * (N : ℝ) ^ m * (N : ℝ) ^ 3 = fo_eps N m * (N : ℝ) ^ (m + 3) by ring]
      exact hεN1
    have h3 : fo_eps N m * max 1 U₂ * (N : ℝ) ^ 3 ≤ theta2 N g * (N : ℝ) ^ 3 := by
      linarith [fo_theta_ge3 N hN1 g hg]
    exact le_of_mul_le_mul_right h3 (pow_pos hNR0 3)
  have hεθ : fo_eps N m ≤ theta2 N g / max 1 U₂ := by
    rw [le_div_iff₀ hMpos]; exact hεM
  have h2e : 2 * fo_eps N m ≤ sc (fo_eX g) N := by
    rw [hεe]
    exact fo_absorb hN1 (C := 2) (δ := 1) (a := -((m : ℝ) + 3)) (b := fo_eX g)
      (by rw [fo_sc_one]; linarith) (by linarith)
  have hεU : fo_eps N m ≤ U₂ := by
    have h1 : 2 * sc (-((m : ℝ) + 3)) N ≤ sc (-(v2 g) * eP) N :=
      fo_absorb hN1 (C := 2) (δ := 1) (a := -((m : ℝ) + 3)) (b := -(v2 g) * eP)
        (by rw [fo_sc_one]; linarith) (by linarith)
    rw [hεe]; linarith
  have hpN : ‖z₀.1‖ ≤ (N : ℝ) ^ m := le_trans (norm_fst_le z₀) hz₀
  have hqN : ‖z₀.2‖ ≤ (N : ℝ) ^ m := le_trans (norm_snd_le z₀) hz₀
  obtain ⟨wp, hwp, hdp⟩ := vc_vgrid_approx hε0 hpN
  obtain ⟨wq, hwq, hdq⟩ := vc_vgrid_approx hε0 hqN
  have hwp' : wp ∈ fo_Vg N m := hwp
  have hwq' : wq ∈ fo_Vg N m := hwq
  have hdp' : ‖wp - z₀.1‖ ≤ fo_eps N m := by rw [norm_sub_rev]; exact hdp
  have hdq' : ‖wq - z₀.2‖ ≤ fo_eps N m := by rw [norm_sub_rev]; exact hdq
  -- the floor of the start
  have hst' : 0 ≤ τ.start / fo_eps N m := div_nonneg hst0 hε0.le
  have hf1 : fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ) ≤ τ.start := by
    have := (le_div_iff₀ hε0).mp (Nat.floor_le hst')
    linarith
  have hf2 : τ.start < fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ) + fo_eps N m := by
    have := (div_lt_iff₀ hε0).mp (Nat.lt_floor_add_one (τ.start / fo_eps N m))
    have e : ((⌊τ.start / fo_eps N m⌋₊ : ℝ) + 1) * fo_eps N m
        = fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ) + fo_eps N m := by ring
    linarith
  have ha1 : τ.start ≤ 1 := by
    have := fo_eH_three N hN1 h17
    linarith
  have hfR : ((⌊τ.start / fo_eps N m⌋₊ : ℕ) : ℝ) ≤ (N : ℝ) ^ (m + 3) := by
    have h1 : fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ) ≤ 1 := by linarith
    have h3 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hNR0.le (m + 3))
    calc ((⌊τ.start / fo_eps N m⌋₊ : ℕ) : ℝ)
        = ((⌊τ.start / fo_eps N m⌋₊ : ℕ) : ℝ) * (fo_eps N m * (N : ℝ) ^ (m + 3)) := by
          rw [hεN1, mul_one]
      _ = fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ) * (N : ℝ) ^ (m + 3) := by ring
      _ ≤ 1 * (N : ℝ) ^ (m + 3) := h3
      _ = (N : ℝ) ^ (m + 3) := one_mul _
  have hfn : ⌊τ.start / fo_eps N m⌋₊ ≤ fo_n N m := by
    have h1 : ⌊τ.start / fo_eps N m⌋₊ ≤ N ^ (m + 3) := by exact_mod_cast hfR
    rw [fo_n_eq N m (by omega)]
    have h2 : N ^ (m + 3) ≤ N ^ (2 * m + 3) := Nat.pow_le_pow_right hN0 (by omega)
    omega
  have key : ∃ s : ℝ, 0 ≤ s ∧ s ≤ τ.start ∧ τ.start + τ.len ≤ s + fo_len N g U₂ ∧
      s + fo_len N g U₂ ≤ 3 * sc eH N ∧ s ∈ fo_S N m g U₂ := by
    have hl := fo_len_le N hN1 g hg U₂
    have hsc0 : 0 ≤ sc eH N := (fo_sc_pos' hN0 _).le
    have hlenEq : fo_len N g U₂ = 2 * (theta2 N g / max 1 U₂) := rfl
    rcases le_total (fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ))
        (3 * sc eH N - fo_len N g U₂) with h | h
    · refine ⟨fo_eps N m * (⌊τ.start / fo_eps N m⌋₊ : ℝ), mul_nonneg hε0.le (Nat.cast_nonneg _),
        hf1, ?_, by linarith, fo_S_left N m g U₂ _ hfn h⟩
      linarith [hlenθ, hεθ]
    · refine ⟨3 * sc eH N - fo_len N g U₂, ?_, ?_, ?_, ?_, fo_S_right N m g U₂⟩
      · linarith
      · linarith
      · linarith
      · linarith
  obtain ⟨s, hs0, hsa, hsint, hs3, hsS⟩ := key
  have hσmem : fo_test N K g U₂ (wp, wq) s ∈ fo_Gam N m g K U₂ := by
    unfold fo_Gam
    exact Finset.mem_image.mpr ⟨((wp, wq), s),
      by simp only [Finset.mem_product]; exact ⟨⟨hwp', hwq'⟩, hsS⟩, rfl⟩
  refine ⟨fo_test N K g U₂ (wp, wq) s, hσmem, ?_⟩
  intro φ t₀ u z hh
  obtain ⟨hu, hBh, hUh⟩ := hh
  have h3eH := fo_eH_three N hN1 h17
  have hu1 : u ≤ 1 := by linarith [hu.2, hslab, hlen0, h3eH]
  have hu0 : 0 ≤ u := le_trans hst0 hu.1
  simp only [hpath] at hBh hUh
  rw [hX] at hBle
  have e1 : ‖(wp + u • wq) - (z₀.1 + u • z₀.2)‖ ≤ 2 * fo_eps N m := by
    have eq : (wp + u • wq) - (z₀.1 + u • z₀.2) = (wp - z₀.1) + u • (wq - z₀.2) := by
      rw [smul_sub]; abel
    rw [eq]
    have h1 : ‖u • (wq - z₀.2)‖ ≤ fo_eps N m := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu0]
      have := mul_le_mul hu1 hdq' (norm_nonneg _) zero_le_one
      linarith
    have := norm_add_le (wp - z₀.1) (u • (wq - z₀.2))
    linarith
  simp only [VisitTest.Hit, fo_test]
  refine ⟨⟨by linarith [hu.1, hsa], by linarith [hu.2, hsint]⟩, ?_, ?_⟩
  · rw [hX, add_mul, one_mul]
    have tri := fo_tri (wp + u • wq) (z₀.1 + u • z₀.2) (ref φ t₀ u z).1
    linarith [tri, e1, hBh, hBle, h2e]
  · rw [hτ.speed] at hUh
    rw [add_mul, one_mul]
    have tri := fo_tri wq z₀.2 (ref φ t₀ u z).2
    linarith [tri, hdq', hUh, hεU]


end ChaosF.Proofs
