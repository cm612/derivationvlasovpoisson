module

public import ChaosF.Section3.Proofs.CpDefs
public import ChaosF.Section3.Proofs.MxSymb
public import ChaosF.Section3.Proofs.MxPack

/-! # Part F, Section 3: pointwise bounds of the test function `cp_g` (FILE CpTest, prefix `cp_`)

For one time `u` only one slab is active; in that slab the weight sums to at most a constant
(`mx_be_pack`), and each velocity derivative of order `k ≤ 3` of a term gains `1/(U w^k)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- The affine velocity map of the weight. -/
noncomputable def cp_P (a w σ u : ℝ) : Pos →L[ℝ] Phase :=
  (-((a * w)⁻¹ * (u - σ)) • ContinuousLinearMap.id ℝ Pos).prod (w⁻¹ • ContinuousLinearMap.id ℝ Pos)

lemma cp_P_apply (a w σ u : ℝ) (v : Pos) :
    cp_P a w σ u v = (-((a * w)⁻¹ * (u - σ)) • v, w⁻¹ • v) := by
  simp [cp_P]

/-- The constant part of the weight's argument. -/
noncomputable def cp_c (a w : ℝ) (e : cp_Lat) (x : Pos) : Phase :=
  ((a * w)⁻¹ • x, (0 : Pos)) - mx_pt e

lemma cp_be_eq (a w σ u : ℝ) (e : cp_Lat) (x v : Pos) :
    cp_be a w σ u e x v = mx_be (cp_P a w σ u v + cp_c a w e x) := by
  unfold cp_be cp_c
  congr 1
  rw [cp_P_apply]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.fst_sub, smul_sub, sub_smul]
    module
  · simp only [Prod.snd_add, Prod.snd_sub]
    module

lemma cp_P_norm {a w σ u : ℝ} (ha : 0 < a) (hw : 0 < w) (h0 : 0 ≤ u - σ) (h1 : u - σ ≤ a) :
    ‖cp_P a w σ u‖ ≤ w⁻¹ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  have hc0 : 0 ≤ (a * w)⁻¹ * (u - σ) := by positivity
  have hc : |-((a * w)⁻¹ * (u - σ))| ≤ w⁻¹ := by
    rw [abs_neg, abs_of_nonneg hc0]
    calc (a * w)⁻¹ * (u - σ) ≤ (a * w)⁻¹ * a :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = w⁻¹ := by field_simp
  rw [cp_P_apply]
  simp only [Prod.norm_def, norm_smul, Real.norm_eq_abs]
  refine max_le (mul_le_mul_of_nonneg_right hc (norm_nonneg v)) ?_
  rw [abs_of_pos (inv_pos.2 hw)]

/-- Constant of `mx_be_iter`, nonnegative. -/
lemma cp_be_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ C * mx_be p := by
  obtain ⟨C, hC⟩ := mx_be_iter
  refine ⟨max C 0, le_max_right _ _, fun p m hm => ?_⟩
  exact (hC p m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (mx_be_pos p).le)

lemma cp_zpow_anti {U b : ℝ} (hU : 0 < U) (hb : U ≤ b) (n : ℕ) :
    b ^ (-((n : ℤ) + 1)) ≤ U ^ (-((n : ℤ) + 1)) := by
  have e : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  exact inv_anti₀ (pow_pos hU _) (pow_le_pow_left₀ hU.le hb _)

lemma cp_zpow_split {U w : ℝ} (hw : 0 < w) (hwU : w ≤ U) (n : ℕ) :
    U ^ (-((n : ℤ) + 1)) ≤ U⁻¹ * (w ^ n)⁻¹ := by
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have e : (-((n : ℤ) + 1)) = -((n + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, zpow_neg, zpow_natCast, pow_succ', mul_inv]
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (pow_pos hw n) (pow_le_pow_left₀ hw.le hwU n))
    (inv_nonneg.2 hU.le)

/-- The `mx_J` derivatives at scale `U`. -/
lemma cp_J_bound {C : ℝ} (hC0 : 0 ≤ C) (hC : ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_J a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 1)))
    {U : ℝ} (hU : 0 < U) (V : Pos) (y : Pos) (m : ℕ) (hm : m ≤ 4) :
    ‖iteratedFDeriv ℝ m (fun v => mx_J U (v - V)) y‖ ≤ C * U ^ (-((m : ℤ) + 1)) := by
  have hfun : (fun v => mx_J U (v - V)) = fun v => mx_J U (v + (-V)) := by
    funext v; simp [sub_eq_add_neg]
  rw [hfun, iteratedFDeriv_comp_add_right]
  refine (hC U hU (y + -V) m hm).trans ?_
  apply mul_le_mul_of_nonneg_left _ hC0
  apply cp_zpow_anti hU _ _
  exact Real.le_sqrt_of_sq_le (by nlinarith [norm_nonneg (y + -V)])

lemma cp_J_const : ∃ C : ℝ, 0 ≤ C ∧ ∀ a : ℝ, 0 < a → ∀ v : Pos, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m (mx_J a) v‖ ≤ C * (√(a ^ 2 + ‖v‖ ^ 2)) ^ (-((m : ℤ) + 1)) := by
  obtain ⟨C, hC⟩ := mx_J_iter
  refine ⟨max C 0, le_max_right _ _, fun a ha v m hm => ?_⟩
  exact (hC a ha v m hm).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
    (zpow_nonneg (Real.sqrt_nonneg _) _))

lemma cp_be_contDiff (a w σ u : ℝ) (e : cp_Lat) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => cp_be a w σ u e x v) := by
  have hfun : (fun v => cp_be a w σ u e x v) = fun v => mx_be (cp_P a w σ u v + cp_c a w e x) :=
    funext fun v => cp_be_eq a w σ u e x v
  rw [hfun]
  exact mx_be_contDiff.comp ((cp_P a w σ u).contDiff.add contDiff_const)

lemma cp_inner_contDiff {U : ℝ} (hU : U ≠ 0) (G V : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => inner ℝ G (mx_J U (v - V))) :=
  ContDiff.inner ℝ contDiff_const ((mx_J_contDiff hU).comp (contDiff_id.sub contDiff_const))

/-- Derivatives of the weight in the velocity: each order `i ≤ 4` costs `w⁻¹`. -/
lemma cp_be_deriv {Cb : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p)
    {a w σ u : ℝ} (ha : 0 < a) (hw : 0 < w) (h0 : 0 ≤ u - σ) (h1 : u - σ ≤ a)
    (e : cp_Lat) (x y : Pos) (i : ℕ) (hi : i ≤ 4) :
    ‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ ≤
      Cb * (w⁻¹) ^ i * cp_be a w σ u e x y := by
  have hfun : (fun v => cp_be a w σ u e x v) =
      (fun z => mx_be (z + cp_c a w e x)) ∘ (cp_P a w σ u) :=
    funext fun v => cp_be_eq a w σ u e x v
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => mx_be (z + cp_c a w e x)) :=
    mx_be_contDiff.comp (contDiff_id.add contDiff_const)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hcont y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP := cp_P_norm ha hw h0 h1
  have hpow : ‖cp_P a w σ u‖ ^ i ≤ (w⁻¹) ^ i := pow_le_pow_left₀ (norm_nonneg _) hP i
  have hb : ‖iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + cp_c a w e x)) (cp_P a w σ u y)‖ ≤
      Cb * mx_be (cp_P a w σ u y + cp_c a w e x) := by
    rw [iteratedFDeriv_comp_add_right]
    exact hCb _ i hi
  rw [← cp_be_eq] at hb
  have hnn : 0 ≤ Cb * cp_be a w σ u e x y := mul_nonneg hCb0 (mx_be_pos _).le
  calc ‖iteratedFDeriv ℝ i (fun z : Phase => mx_be (z + cp_c a w e x)) (cp_P a w σ u y)‖ *
        ‖cp_P a w σ u‖ ^ i
      ≤ (Cb * cp_be a w σ u e x y) * ‖cp_P a w σ u‖ ^ i :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ (Cb * cp_be a w σ u e x y) * (w⁻¹) ^ i := mul_le_mul_of_nonneg_left hpow hnn
    _ = Cb * (w⁻¹) ^ i * cp_be a w σ u e x y := by ring

/-- Splitting `(w⁻¹)^i · U^{-(n+1)}` with `n = k - i`. -/
lemma cp_split_pow {U w : ℝ} (hw : 0 < w) (hwU : w ≤ U) {k i : ℕ} (hik : i ≤ k) :
    (w⁻¹) ^ i * U ^ (-(((k - i : ℕ) : ℤ) + 1)) ≤ U⁻¹ * (w ^ k)⁻¹ := by
  have h1 := cp_zpow_split hw hwU (k - i)
  have hk' : w ^ k = w ^ i * w ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' hik]
  have hi0 : 0 ≤ (w⁻¹) ^ i := by positivity
  calc (w⁻¹) ^ i * U ^ (-(((k - i : ℕ) : ℤ) + 1)) ≤ (w⁻¹) ^ i * (U⁻¹ * (w ^ (k - i))⁻¹) :=
        mul_le_mul_of_nonneg_left h1 hi0
    _ = U⁻¹ * (w ^ k)⁻¹ := by
        rw [hk', mul_inv, inv_pow]; ring

/-- Bound of the Leibniz term: one term `be · ⟪G, J_U(v − V)⟫` of order `k ≤ 3`. -/
lemma cp_term_deriv {Cb Cj : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p)
    (hCj0 : 0 ≤ Cj) {U : ℝ} (hU : 0 < U) (V : Pos)
    (hCj : ∀ y : Pos, ∀ m : ℕ, m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v => mx_J U (v - V)) y‖ ≤ Cj * U ^ (-((m : ℤ) + 1)))
    {a w σ u : ℝ} (ha : 0 < a) (hw : 0 < w) (hwU : w ≤ U) (h0 : 0 ≤ u - σ) (h1 : u - σ ≤ a)
    (G : Pos) (e : cp_Lat) (x y : Pos) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun v => cp_be a w σ u e x v * inner ℝ G (mx_J U (v - V))) y‖ ≤
      32 * Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹) := by
  have hf := cp_be_contDiff a w σ u e x
  have hg := cp_inner_contDiff hU.ne' G V
  have hL := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hf hg y (n := k) (by exact_mod_cast le_top)
  have hX0 : 0 ≤ Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹) := by
    have := mx_be_pos (cp_P a w σ u y + cp_c a w e x)
    have hb : 0 < cp_be a w σ u e x y := by rw [cp_be_eq]; exact this
    have hw' : 0 ≤ (w ^ k)⁻¹ := by positivity
    have hU' : 0 ≤ U⁻¹ := by positivity
    positivity
  have hterm : ∀ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖ ≤
      8 * (Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹)) := by
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    have hA := cp_be_deriv hCb0 hCb ha hw h0 h1 e x y i (by omega)
    have hF : ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖ ≤
        ‖G‖ * (Cj * U ^ (-(((k - i : ℕ) : ℤ) + 1))) := by
      have hfun : (fun v => inner ℝ G (mx_J U (v - V))) =
          (innerSL ℝ G) ∘ (fun v => mx_J U (v - V)) := rfl
      have hfc : ContDiffAt ℝ (⊤ : ℕ∞) (fun v => mx_J U (v - V)) y :=
        ((mx_J_contDiff hU.ne').comp (contDiff_id.sub contDiff_const)).contDiffAt
      rw [hfun]
      have hc := ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ G) hfc
        (n := k - i) (by simp)
      rw [innerSL_apply_norm (𝕜 := ℝ) G] at hc
      exact hc.trans (mul_le_mul_of_nonneg_left (hCj y (k - i) (by omega)) (norm_nonneg _))
    have hchoose : (k.choose i : ℝ) ≤ 8 := by
      have : k.choose i ≤ 2 ^ k := Nat.choose_le_two_pow k i
      have h8 : (2 : ℕ) ^ k ≤ 8 := by
        calc (2 : ℕ) ^ k ≤ 2 ^ 3 := Nat.pow_le_pow_right (by norm_num) hk
          _ = 8 := by norm_num
      exact_mod_cast this.trans h8
    have hsplit := cp_split_pow hw hwU hik
    have hbe : 0 ≤ cp_be a w σ u e x y := (mx_be_pos _).le
    have hAF : ‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ *
        ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖ ≤
        (Cb * (w⁻¹) ^ i * cp_be a w σ u e x y) * (‖G‖ * (Cj * U ^ (-(((k - i : ℕ) : ℤ) + 1)))) :=
      mul_le_mul hA hF (norm_nonneg _) (by positivity)
    have hK : 0 ≤ Cb * Cj * ‖G‖ * cp_be a w σ u e x y := by positivity
    have hmain : (Cb * (w⁻¹) ^ i * cp_be a w σ u e x y) * (‖G‖ * (Cj * U ^ (-(((k - i : ℕ) : ℤ) + 1)))) =
        (Cb * Cj * ‖G‖ * cp_be a w σ u e x y) * ((w⁻¹) ^ i * U ^ (-(((k - i : ℕ) : ℤ) + 1))) := by
      ring
    have hfin := mul_le_mul_of_nonneg_left hsplit hK
    calc (k.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖
        = (k.choose i : ℝ) * (‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖) := by ring
      _ ≤ 8 * (‖iteratedFDeriv ℝ i (fun v => cp_be a w σ u e x v) y‖ *
          ‖iteratedFDeriv ℝ (k - i) (fun v => inner ℝ G (mx_J U (v - V))) y‖) :=
          mul_le_mul_of_nonneg_right hchoose (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      _ ≤ 8 * ((Cb * Cj * ‖G‖ * cp_be a w σ u e x y) * (U⁻¹ * (w ^ k)⁻¹)) := by
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [← hmain] at hfin
          exact hAF.trans (hmain ▸ hfin)
  have hk4 : (k : ℝ) + 1 ≤ 4 := by
    have : (k : ℝ) ≤ 3 := by exact_mod_cast hk
    linarith
  calc _ ≤ ∑ i ∈ Finset.range (k + 1), 8 * (Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹)) :=
        hL.trans (Finset.sum_le_sum hterm)
    _ = ((k : ℝ) + 1) * (8 * (Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹))) := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ 4 * (8 * (Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹))) :=
        mul_le_mul_of_nonneg_right hk4 (by linarith)
    _ = 32 * Cb * Cj * ‖G‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹) := by ring

lemma cp_slabfun_contDiff {ε U : ℝ} (hU : U ≠ 0) {a w σ u : ℝ} (𝒞 : Finset cp_Lat)
    (Xe Ve : cp_Lat → Pos) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => ∑ e ∈ 𝒞, cp_be a w σ u e x v *
      inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) :=
  ContDiff.sum fun e _ => (cp_be_contDiff a w σ u e x).mul (cp_inner_contDiff hU _ _)

/-- Bound of one slab: its velocity derivative of order `k ≤ 3`. -/
lemma cp_slab_deriv {Cb Cj Cp Λ : ℝ} (hCb0 : 0 ≤ Cb) (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p) (hCj0 : 0 ≤ Cj) {U : ℝ}
    (hCj : ∀ V y : Pos, ∀ m : ℕ, m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v => mx_J U (v - V)) y‖ ≤ Cj * U ^ (-((m : ℤ) + 1)))
    (hCp : ∀ p : Phase, ∀ 𝒞' : Finset cp_Lat, ∑ e ∈ 𝒞', mx_be (p - mx_pt e) ≤ Cp)
    (hΛ0 : 0 ≤ Λ) (hU : 0 < U) {a w σ u ε : ℝ} (ha : 0 < a) (hw : 0 < w) (hwU : w ≤ U)
    (h0 : 0 ≤ u - σ) (h1 : u - σ ≤ a) (𝒞 : Finset cp_Lat) (Xe Ve : cp_Lat → Pos) (x y : Pos)
    (hG : ∀ e ∈ 𝒞, ‖mx_G ε (x - Xe e)‖ ≤ Λ) (k : ℕ) (hk : k ≤ 3) :
    ‖iteratedFDeriv ℝ k (fun v => ∑ e ∈ 𝒞, cp_be a w σ u e x v *
      inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) y‖ ≤
      32 * Cb * Cj * Λ * Cp * (U⁻¹ * (w ^ k)⁻¹) := by
  have hfs : (fun v => ∑ e ∈ 𝒞, cp_be a w σ u e x v *
      inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) =
      ∑ e ∈ 𝒞, (fun v => cp_be a w σ u e x v * inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) := by
    funext v; simp [Finset.sum_apply]
  have hpos : 0 ≤ 32 * Cb * Cj * (U⁻¹ * (w ^ k)⁻¹) := by positivity
  rw [hfs, iteratedFDeriv_sum_apply (fun e _ =>
    (((cp_be_contDiff a w σ u e x).mul (cp_inner_contDiff hU.ne' _ _)).contDiffAt.of_le
      (by exact_mod_cast le_top)))]
  calc ‖∑ e ∈ 𝒞, iteratedFDeriv ℝ k (fun v => cp_be a w σ u e x v *
        inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) y‖
      ≤ ∑ e ∈ 𝒞, ‖iteratedFDeriv ℝ k (fun v => cp_be a w σ u e x v *
        inner ℝ (mx_G ε (x - Xe e)) (mx_J U (v - Ve e))) y‖ := norm_sum_le _ _
    _ ≤ ∑ e ∈ 𝒞, (32 * Cb * Cj * Λ * (U⁻¹ * (w ^ k)⁻¹)) * cp_be a w σ u e x y := by
        refine Finset.sum_le_sum fun e he => ?_
        refine (cp_term_deriv hCb0 hCb hCj0 hU (Ve e) (hCj (Ve e)) ha hw hwU h0 h1
          (mx_G ε (x - Xe e)) e x y k hk).trans ?_
        have hbe : 0 ≤ cp_be a w σ u e x y := (mx_be_pos _).le
        calc 32 * Cb * Cj * ‖mx_G ε (x - Xe e)‖ * cp_be a w σ u e x y * (U⁻¹ * (w ^ k)⁻¹)
            = (32 * Cb * Cj * (U⁻¹ * (w ^ k)⁻¹)) * (‖mx_G ε (x - Xe e)‖ * cp_be a w σ u e x y) := by
              ring
          _ ≤ (32 * Cb * Cj * (U⁻¹ * (w ^ k)⁻¹)) * (Λ * cp_be a w σ u e x y) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hG e he) hbe) hpos
          _ = (32 * Cb * Cj * Λ * (U⁻¹ * (w ^ k)⁻¹)) * cp_be a w σ u e x y := by ring
    _ = (32 * Cb * Cj * Λ * (U⁻¹ * (w ^ k)⁻¹)) * ∑ e ∈ 𝒞, cp_be a w σ u e x y := by
        rw [Finset.mul_sum]
    _ ≤ (32 * Cb * Cj * Λ * (U⁻¹ * (w ^ k)⁻¹)) * Cp := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hCp (((a * w)⁻¹ • (x - (u - σ) • y), w⁻¹ • y)) 𝒞
    _ = 32 * Cb * Cj * Λ * Cp * (U⁻¹ * (w ^ k)⁻¹) := by ring

/-- At each time at most one slab is active. -/
lemma cp_card_le_one {ε U w : ℝ} {M : Finset ℕ} {σ σ' a : ℕ → ℝ}
    (hS : cp_Slabs ε U w M σ σ' a) (u : ℝ) :
    (M.filter (fun m => u ∈ Ico (σ m) (σ' m))).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro m hm m' hm'
  rw [Finset.mem_filter] at hm hm'
  by_contra hne
  have hd := hS.disj m hm.1 m' hm'.1 hne
  obtain ⟨hm1, hm2⟩ := hm.2
  obtain ⟨hm1', hm2'⟩ := hm'.2
  have hlt : max (σ m) (σ m') < min (σ' m) (σ' m') :=
    lt_of_le_of_lt (max_le hm1 hm1') (lt_min hm2 hm2')
  obtain ⟨y, hy1, hy2⟩ : ∃ y : ℝ, y ∈ Ioo (σ m) (σ' m) ∧ y ∈ Ioo (σ m') (σ' m') := by
    refine ⟨(max (σ m) (σ m') + min (σ' m) (σ' m')) / 2, ?_, ?_⟩ <;> simp only [mem_Ioo] <;>
      constructor <;> linarith [le_max_left (σ m) (σ m'), min_le_left (σ' m) (σ' m'),
        le_max_right (σ m) (σ m'), min_le_right (σ' m) (σ' m')]
  exact Set.disjoint_left.1 hd hy1 hy2

/-- `mx_G` is bounded by a logarithm of the size of its argument. -/
lemma cp_G_le {ε : ℝ} (hε : 0 < ε) (y : Pos) (R : ℝ) (hy : ‖y‖ ≤ R) :
    ‖mx_G ε y‖ ≤ Real.log (2 + R / ε) := by
  refine (mx_G_norm hε y).trans ?_
  apply Real.log_le_log (add_pos_of_pos_of_nonneg one_pos (div_nonneg (Real.sqrt_nonneg _) hε.le))
  have h1 : √(ε ^ 2 + ‖y‖ ^ 2) / ε ≤ (ε + ‖y‖) / ε :=
    div_le_div_of_nonneg_right (mx_rho_le hε y) hε.le
  have h2 : (ε + ‖y‖) / ε = 1 + ‖y‖ / ε := by field_simp
  have h3 : ‖y‖ / ε ≤ R / ε := div_le_div_of_nonneg_right hy hε.le
  linarith

/-- **Pointwise bounds of the test function** (`t1`, `t2`, `t3` of the plan): for `k ≤ 3`,
`‖D_v^k g‖ ≤ C s² log(2 + 2R/ε) / (U w^k)`, uniformly in `v`, when `|x| ≤ R` and all sources
`|X m e u| ≤ R` of the boxes of the active slab. The constant `C` is absolute. -/
theorem cp_g_deriv : ∃ C : ℝ, ∀ (ε U w s : ℝ) (M : Finset ℕ) (σ σ' a : ℕ → ℝ)
    (𝒞 : ℕ → Finset cp_Lat) (X V : ℕ → cp_Lat → ℝ → Pos), cp_Slabs ε U w M σ σ' a →
    ∀ (u R : ℝ) (x v : Pos) (k : ℕ), k ≤ 3 → ‖x‖ ≤ R → (∀ m ∈ M, ∀ e ∈ 𝒞 m, ‖X m e u‖ ≤ R) →
      ‖iteratedFDeriv ℝ k (cp_g ε U s w M σ σ' a 𝒞 X V u x) v‖ ≤
        C * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * (w ^ k)⁻¹) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  obtain ⟨Cj, hCj0, hCj⟩ := cp_J_const
  obtain ⟨Cp, hCp⟩ := mx_be_pack
  refine ⟨32 * Cb * Cj * max Cp 0, fun ε U w s M σ σ' a 𝒞 X V hS u R x v k hk hx hXb => ?_⟩
  obtain ⟨hε, hw, hwU, hU⟩ := hS.pos
  have hR0 : 0 ≤ R := (norm_nonneg x).trans hx
  have hΛ0 : 0 ≤ Real.log (2 + 2 * R / ε) := by
    apply Real.log_nonneg
    have : 0 ≤ 2 * R / ε := by positivity
    linarith
  have hCpm : ∀ p : Phase, ∀ 𝒞' : Finset cp_Lat, ∑ e ∈ 𝒞', mx_be (p - mx_pt e) ≤ max Cp 0 :=
    fun p 𝒞' => (hCp p 𝒞').trans (le_max_left _ _)
  have hCjU : ∀ V' y : Pos, ∀ m : ℕ, m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun v => mx_J U (v - V')) y‖ ≤ Cj * U ^ (-((m : ℤ) + 1)) :=
    fun V' y m hm => cp_J_bound hCj0 hCj hU V' y m hm
  have hslab : ∀ m ∈ M.filter (fun m => u ∈ Ico (σ m) (σ' m)), ∀ z : Pos,
      ‖iteratedFDeriv ℝ k (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
        inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) z‖ ≤
        32 * Cb * Cj * Real.log (2 + 2 * R / ε) * max Cp 0 * (U⁻¹ * (w ^ k)⁻¹) := by
    intro m hm z
    rw [Finset.mem_filter, mem_Ico] at hm
    have hmM : m ∈ M := hm.1
    have hu2 : u < σ' m := hm.2.2
    have hsl := hS.slab m hmM
    have h0 : 0 ≤ u - σ m := by linarith [hm.2.1]
    have h1 : u - σ m ≤ a m := by linarith [hsl.2.1]
    have hG : ∀ e ∈ 𝒞 m, ‖mx_G ε (x - X m e u)‖ ≤ Real.log (2 + 2 * R / ε) :=
      fun e he => cp_G_le hε _ (2 * R) (le_trans (norm_sub_le _ _) (by linarith [hXb m hmM e he]))
    exact cp_slab_deriv hCb0 hCb hCj0 hCjU hCpm hΛ0 hU hsl.2.2 hw hwU h0 h1 (𝒞 m)
      (fun e => X m e u) (fun e => V m e u) x z hG k hk
  have hfun : cp_g ε U s w M σ σ' a 𝒞 X V u x = fun v => s ^ 2 * ∑ m ∈ M.filter
      (fun m => u ∈ Ico (σ m) (σ' m)), ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
        inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u)) := rfl
  rw [hfun]
  set S := M.filter (fun m => u ∈ Ico (σ m) (σ' m)) with hSdef
  have hcd : ∀ m ∈ S, ContDiff ℝ (⊤ : ℕ∞) (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
      inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) :=
    fun m _ => cp_slabfun_contDiff hU.ne' (𝒞 m) (fun e => X m e u) (fun e => V m e u) x
  have hsumcd : ContDiff ℝ (⊤ : ℕ∞) (fun v => ∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
      inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) := ContDiff.sum hcd
  have hsm : (fun v => s ^ 2 * ∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
      inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) =
      (s ^ 2) • (fun v => ∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
        inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) := by
    funext v; simp only [Pi.smul_apply, smul_eq_mul]
  have hfs2 : (fun v => ∑ m ∈ S, ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
      inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) =
      ∑ m ∈ S, (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
        inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) := by
    funext v; simp [Finset.sum_apply]
  rw [hsm, iteratedFDeriv_const_smul_apply (hsumcd.contDiffAt.of_le (by exact_mod_cast le_top)),
    norm_smul, Real.norm_of_nonneg (sq_nonneg s), hfs2,
    iteratedFDeriv_sum_apply (fun m hm => ((hcd m hm).contDiffAt.of_le (by exact_mod_cast le_top)))]
  set B : ℝ := 32 * Cb * Cj * Real.log (2 + 2 * R / ε) * max Cp 0 * (U⁻¹ * (w ^ k)⁻¹) with hB
  have hBnn : 0 ≤ B := by
    rw [hB]
    have : 0 ≤ U⁻¹ * (w ^ k)⁻¹ := by positivity
    have : 0 ≤ max Cp 0 := le_max_right _ _
    positivity
  have hsum_le : ‖∑ m ∈ S, iteratedFDeriv ℝ k (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
      inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) v‖ ≤ B := by
    refine (norm_sum_le _ _).trans ?_
    calc ∑ m ∈ S, ‖iteratedFDeriv ℝ k (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
          inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) v‖
        ≤ ∑ m ∈ S, B := Finset.sum_le_sum fun m hm => hslab m hm v
      _ = (S.card : ℝ) * B := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 1 * B := mul_le_mul_of_nonneg_right (by exact_mod_cast cp_card_le_one hS u) hBnn
      _ = B := one_mul _
  calc s ^ 2 * ‖∑ m ∈ S, iteratedFDeriv ℝ k (fun v => ∑ e ∈ 𝒞 m, cp_be (a m) w (σ m) u e x v *
          inner ℝ (mx_G ε (x - X m e u)) (mx_J U (v - V m e u))) v‖
      ≤ s ^ 2 * B := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg s)
    _ = 32 * Cb * Cj * max Cp 0 * s ^ 2 * Real.log (2 + 2 * R / ε) * (U⁻¹ * (w ^ k)⁻¹) := by
        rw [hB]; ring

end ChaosF.Proofs
