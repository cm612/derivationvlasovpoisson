module

public import ChaosF.Section3.Proofs.CpHessB
public import ChaosF.Section3.Proofs.CpHessA

/-! # Part F, Section 3: second velocity derivatives of the three pieces at `v₀` (FILE CpHessC)

Bounds `‖D²_v P_i(v₀)‖` for the pieces `P2` and `P3` of `cp_b1` (prefix `cp_`); the bound for
`P1` is not in this file yet. `P2` is a term of `ch_h1` with constant vector `DG(x-X)(v₀-Xd)`;
`P3` uses the Leibniz rule (`norm_iteratedFDeriv_mul_le`) with the velocity derivatives of the
weight (`cp_be_deriv`) and of `mx_J` (`cp_J_bound`). -/

@[expose] public section

namespace ChaosF.Proofs

open ContinuousLinearMap Filter Topology

lemma cp_zpow_eq (U : ℝ) (m : ℕ) : U ^ (-((m : ℤ) + 1)) = (U ^ (m + 1))⁻¹ := by
  rw [← zpow_natCast, ← zpow_neg]
  congr 1

/-- A fixed vector pairs with a smooth map: the iterated derivatives are bounded by `‖G‖`. -/
lemma cp_inner_iter {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Pos}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (G : Pos) (y : E) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun v => inner ℝ G (g v)) y‖ ≤ ‖G‖ * ‖iteratedFDeriv ℝ i g y‖ := by
  have hfun : (fun v => inner ℝ G (g v)) = (innerSL ℝ G) ∘ g := by
    funext v
    simp
  rw [hfun]
  have h := (innerSL ℝ G).norm_iteratedFDeriv_comp_left (hg.contDiffAt (x := y)) (n := i)
    (by exact_mod_cast le_top)
  rw [innerSL_apply_norm] at h
  exact h

/-- The derivative of `K z = fderiv F z W` is controlled by the next derivative of `F`. -/
lemma cp_fderiv_apply_iter {F : Pos → Pos} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (W z : Pos) (i : ℕ) :
    ‖iteratedFDeriv ℝ i (fun y => fderiv ℝ F y W) z‖ ≤ ‖W‖ * ‖iteratedFDeriv ℝ (i + 1) F z‖ := by
  have hd : ContDiffAt ℝ (⊤ : ℕ∞) (fderiv ℝ F) z :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).contDiffAt
  have hL : ‖ContinuousLinearMap.apply ℝ Pos W‖ ≤ ‖W‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun T => ?_
    simpa [mul_comm] using T.le_opNorm W
  have h := (ContinuousLinearMap.apply ℝ Pos W).norm_iteratedFDeriv_comp_left hd (n := i)
    (by exact_mod_cast le_top)
  rw [norm_iteratedFDeriv_fderiv] at h
  have hfun : (fun y => fderiv ℝ F y W) = (ContinuousLinearMap.apply ℝ Pos W) ∘ fderiv ℝ F := rfl
  rw [hfun]
  exact h.trans (mul_le_mul_of_nonneg_right hL (norm_nonneg _))

/-- Derivatives of the velocity-gradient of the weight, with the parameter shift. -/
lemma cp_Phi_iter {Cb : ℝ} (hCb : ∀ p : Phase, ∀ m : ℕ, m ≤ 4 →
    ‖iteratedFDeriv ℝ m mx_be p‖ ≤ Cb * mx_be p) (hCb0 : 0 ≤ Cb)
    {a w σ u : ℝ} (ha : 0 < a) (hw : 0 < w) (h0 : 0 ≤ u - σ) (h1 : u - σ ≤ a)
    (e : cp_Lat) (x y : Pos) (i : ℕ) (hi : i ≤ 3) :
    ‖iteratedFDeriv ℝ i (fun v => fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x)) y‖ ≤
      Cb * (w⁻¹) ^ i * mx_be (cp_P a w σ u y + cp_c a w e x) := by
  have hfun : (fun v => fderiv ℝ mx_be (cp_P a w σ u v + cp_c a w e x)) =
      (fun z => fderiv ℝ mx_be (z + cp_c a w e x)) ∘ (cp_P a w σ u) := rfl
  have hcont : ContDiff ℝ (⊤ : ℕ∞) (fun z : Phase => fderiv ℝ mx_be (z + cp_c a w e x)) :=
    (mx_be_contDiff.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).comp (contDiff_id.add contDiff_const)
  rw [hfun, ContinuousLinearMap.iteratedFDeriv_comp_right _ hcont y (by exact_mod_cast le_top)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hP := cp_P_norm ha hw h0 h1
  have hpow : ‖cp_P a w σ u‖ ^ i ≤ (w⁻¹) ^ i := pow_le_pow_left₀ (norm_nonneg _) hP i
  have hb : ‖iteratedFDeriv ℝ i (fun z : Phase => fderiv ℝ mx_be (z + cp_c a w e x))
      (cp_P a w σ u y)‖ ≤ Cb * mx_be (cp_P a w σ u y + cp_c a w e x) := by
    rw [iteratedFDeriv_comp_add_right, norm_iteratedFDeriv_fderiv]
    exact hCb _ (i + 1) (by omega)
  have hnn : 0 ≤ Cb * mx_be (cp_P a w σ u y + cp_c a w e x) :=
    mul_nonneg hCb0 (mx_be_pos _).le
  calc ‖iteratedFDeriv ℝ i (fun z : Phase => fderiv ℝ mx_be (z + cp_c a w e x))
        (cp_P a w σ u y)‖ * ‖cp_P a w σ u‖ ^ i
      ≤ (Cb * mx_be (cp_P a w σ u y + cp_c a w e x)) * ‖cp_P a w σ u‖ ^ i :=
        mul_le_mul_of_nonneg_right hb (by positivity)
    _ ≤ (Cb * mx_be (cp_P a w σ u y + cp_c a w e x)) * (w⁻¹) ^ i :=
        mul_le_mul_of_nonneg_left hpow hnn
    _ = Cb * (w⁻¹) ^ i * mx_be (cp_P a w σ u y + cp_c a w e x) := by ring

/-- The shift `v ↦ v - v₀` has first derivative of norm at most one. -/
lemma cp_sub_one (v₀ x : Pos) : ‖iteratedFDeriv ℝ 1 (fun v : Pos => v - v₀) x‖ ≤ 1 := by
  have h1 := iteratedFDeriv_sub_const_apply (𝕜 := ℝ) (f := fun v : Pos => v) (i := 1) (x := x)
    le_rfl v₀
  rw [show (fun v : Pos => v - v₀) = fun y => (fun v : Pos => v) y - v₀ from rfl, h1,
    norm_iteratedFDeriv_one]
  simpa using ContinuousLinearMap.norm_id_le

/-- The shift `v ↦ v - v₀` has vanishing second derivative. -/
lemma cp_sub_two (v₀ x : Pos) : iteratedFDeriv ℝ 2 (fun v : Pos => v - v₀) x = 0 := by
  have h2 := iteratedFDeriv_sub_const_apply (𝕜 := ℝ) (f := fun v : Pos => v) (i := 2) (x := x)
    (by norm_num) v₀
  have hfd : fderiv ℝ (fun v : Pos => v) = fun _ => ContinuousLinearMap.id ℝ Pos :=
    funext fun _ => fderiv_id
  have h3 := norm_iteratedFDeriv_fderiv (𝕜 := ℝ) (n := 1) (f := fun v : Pos => v) (x := x)
  rw [hfd, iteratedFDeriv_const_of_ne one_ne_zero] at h3
  have h4 : iteratedFDeriv ℝ 2 (fun v : Pos => v) x = 0 := by
    simpa using h3.symm
  rw [show (fun v : Pos => v - v₀) = fun y => (fun v : Pos => v) y - v₀ from rfl, h2, h4]

/-- The lifted shift `f v = (v - v₀, 0)` in the phase space. -/
lemma cp_f_one (v₀ x : Pos) :
    ‖iteratedFDeriv ℝ 1 (fun v : Pos => ((v - v₀, (0 : Pos)) : Phase)) x‖ ≤
      ‖ContinuousLinearMap.inl ℝ Pos Pos‖ := by
  have hfun : (fun v : Pos => ((v - v₀, (0 : Pos)) : Phase)) =
      (ContinuousLinearMap.inl ℝ Pos Pos) ∘ (fun v : Pos => v - v₀) := by
    funext v
    simp
  rw [hfun]
  have h := (ContinuousLinearMap.inl ℝ Pos Pos).norm_iteratedFDeriv_comp_left
    (f := fun v : Pos => v - v₀)
    ((contDiff_id.sub contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => v - v₀)).contDiffAt
      (x := x)) (n := 1) (by exact_mod_cast le_top)
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (cp_sub_one v₀ x))

lemma cp_f_two (v₀ x : Pos) :
    iteratedFDeriv ℝ 2 (fun v : Pos => ((v - v₀, (0 : Pos)) : Phase)) x = 0 := by
  have hfun : (fun v : Pos => ((v - v₀, (0 : Pos)) : Phase)) =
      (ContinuousLinearMap.inl ℝ Pos Pos) ∘ (fun v : Pos => v - v₀) := by
    funext v
    simp
  rw [hfun]
  have h := (ContinuousLinearMap.inl ℝ Pos Pos).norm_iteratedFDeriv_comp_left
    (f := fun v : Pos => v - v₀)
    ((contDiff_id.sub contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => v - v₀)).contDiffAt
      (x := x)) (n := 2) (by simp)
  rw [cp_sub_two v₀ x, norm_zero, mul_zero] at h
  exact norm_le_zero_iff.mp h

/-- Inequality used for the second derivative of `P1`. -/
lemma cp_inv_P1 {a w U : ℝ} (ha : 0 < a) (hw : 0 < w) (hwU : w ≤ U) :
    (a * w)⁻¹ * ((U ^ 2)⁻¹ + w⁻¹ * U⁻¹) ≤ 2 / (a * U * w ^ 2) := by
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have e : (a * w)⁻¹ * ((U ^ 2)⁻¹ + w⁻¹ * U⁻¹) = (a * w * U ^ 2)⁻¹ + (a * w ^ 2 * U)⁻¹ := by
    field_simp
  have h1 : (a * w * U ^ 2)⁻¹ ≤ (a * w ^ 2 * U)⁻¹ := by
    apply inv_anti₀ (by positivity)
    have : w * U ≤ U * U := by nlinarith
    nlinarith [mul_pos ha hw, mul_pos ha hU]
  have e2 : 2 / (a * U * w ^ 2) = (a * w ^ 2 * U)⁻¹ + (a * w ^ 2 * U)⁻¹ := by
    field_simp
    ring
  rw [e, e2]
  linarith

/-- `(U^4)⁻¹ + 2 w⁻¹ (U^3)⁻¹ + w⁻² (U^2)⁻¹ ≤ 4 /(U² w²)`. -/
lemma cp_inv_P3 {w U : ℝ} (hw : 0 < w) (hwU : w ≤ U) :
    (U ^ 4)⁻¹ + 2 * w⁻¹ * (U ^ 3)⁻¹ + (w⁻¹) ^ 2 * (U ^ 2)⁻¹ ≤ 4 / (U ^ 2 * w ^ 2) := by
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have h1 : (U ^ 4)⁻¹ ≤ (U ^ 2 * w ^ 2)⁻¹ := by
    apply inv_anti₀ (by positivity)
    have : w ^ 2 ≤ U ^ 2 := pow_le_pow_left₀ hw.le hwU 2
    nlinarith [pow_pos hU 2]
  have h2 : w⁻¹ * (U ^ 3)⁻¹ ≤ (U ^ 2 * w ^ 2)⁻¹ := by
    rw [← mul_inv]
    apply inv_anti₀ (by positivity)
    have h' : U ^ 2 * w ^ 2 ≤ w * U ^ 3 := by
      have := mul_le_mul_of_nonneg_left hwU (by positivity : (0:ℝ) ≤ w * U ^ 2)
      nlinarith
    linarith
  have h3 : (w⁻¹) ^ 2 * (U ^ 2)⁻¹ = (U ^ 2 * w ^ 2)⁻¹ := by
    rw [mul_inv, inv_pow]
    ring
  have h4 : 4 / (U ^ 2 * w ^ 2) = (U ^ 2 * w ^ 2)⁻¹ + (U ^ 2 * w ^ 2)⁻¹ +
      (U ^ 2 * w ^ 2)⁻¹ + (U ^ 2 * w ^ 2)⁻¹ := by
    ring
  rw [h4, h3]
  linarith

/-- Second velocity derivative of `P2`: a term of `ch_h1` with constant vector `DG(x-X)(v₀-Xd)`. -/
theorem cp_b2_P2 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U a w σ u : ℝ) (e : cp_Lat) (x X V Xd v₀ : Pos),
    0 < a → 0 < w → w ≤ U → 0 ≤ u - σ → u - σ ≤ a →
    ‖iteratedFDeriv ℝ 2 (cp_P2 ε U a w σ u e x X V Xd v₀) v₀‖ ≤
      C * ‖fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)‖ * cp_be a w σ u e x v₀ / (U * w ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := ch_h1
  refine ⟨C, hC0, fun ε U a w σ u e x X V Xd v₀ ha hw hwU h0 h1 => ?_⟩
  have hU : 0 < U := lt_of_lt_of_le hw hwU
  have hfun : cp_P2 ε U a w σ u e x X V Xd v₀ = fun v => mx_be (cp_P a w σ u v + cp_c a w e x) *
      inner ℝ (fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)) (mx_J U (v - V)) := by
    funext v
    unfold cp_P2
    rw [cp_be_eq]
  have h := hC U w (cp_P a w σ u) (cp_c a w e x) (fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)) V v₀ 2
    hw hwU (cp_P_norm ha hw h0 h1) (by norm_num)
  rw [hfun]
  refine h.trans ?_
  rw [cp_be_eq]
  have hρ : U ≤ ch_rho U V v₀ := by
    unfold ch_rho
    exact (Real.le_sqrt hU.le (by positivity)).2 (by nlinarith [sq_nonneg ‖v₀ - V‖])
  have hnum : 0 ≤ C * ‖fderiv ℝ (mx_G ε) (x - X) (v₀ - Xd)‖ *
      mx_be (cp_P a w σ u v₀ + cp_c a w e x) :=
    mul_nonneg (mul_nonneg hC0 (norm_nonneg _)) (mx_be_pos _).le
  exact div_le_div_of_nonneg_left hnum (by positivity) (mul_le_mul_of_nonneg_right hρ (sq_nonneg w))

/-- Second velocity derivative of `P3` at `v₀`. -/
theorem cp_b2_P3 : ∃ C : ℝ, 0 ≤ C ∧ ∀ (ε U a w σ u : ℝ) (e : cp_Lat) (x X V Vd v₀ : Pos),
    0 < a → 0 < w → w ≤ U → 0 ≤ u - σ → u - σ ≤ a → 0 < ε → U ≠ 0 →
    ‖iteratedFDeriv ℝ 2 (cp_P3 ε U a w σ u e x X V Vd) v₀‖ ≤
      C * ‖mx_G ε (x - X)‖ * ‖Vd‖ * cp_be a w σ u e x v₀ / (U ^ 2 * w ^ 2) := by
  obtain ⟨Cb, hCb0, hCb⟩ := cp_be_const
  obtain ⟨Cj, hCj0, hCj⟩ := cp_J_const
  refine ⟨4 * Cb * Cj, mul_nonneg (mul_nonneg (by norm_num) hCb0) hCj0,
    fun ε U a w σ u e x X V Vd v₀ ha hw hwU h0 h1 hε hU0 => ?_⟩
  have hUp : 0 < U := lt_of_lt_of_le hw hwU
  have hF : ContDiff ℝ (⊤ : ℕ∞) (mx_J U) := mx_J_contDiff hU0
  have hK : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => fderiv ℝ (mx_J U) y Vd) :=
    (hF.fderiv_right (m := (⊤ : ℕ∞)) (by simp)).clm_apply contDiff_const
  have hf3c : ContDiff ℝ (⊤ : ℕ∞) (fun v : Pos => inner ℝ (mx_G ε (x - X))
      (fderiv ℝ (mx_J U) (v - V) Vd)) :=
    ContDiff.inner ℝ contDiff_const (hK.comp (contDiff_id.sub contDiff_const))
  have hf3 : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i (fun v : Pos => inner ℝ (mx_G ε (x - X))
      (fderiv ℝ (mx_J U) (v - V) Vd)) v₀‖ ≤
        ‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ (i + 1 + 1))⁻¹)) := by
    intro i hi
    have hsh : iteratedFDeriv ℝ i (fun v : Pos => inner ℝ (mx_G ε (x - X))
        (fderiv ℝ (mx_J U) (v - V) Vd)) v₀ =
        iteratedFDeriv ℝ i (fun z : Pos => inner ℝ (mx_G ε (x - X))
          (fderiv ℝ (mx_J U) z Vd)) (v₀ - V) :=
      iteratedFDeriv_comp_sub (f := fun z : Pos => inner ℝ (mx_G ε (x - X))
        (fderiv ℝ (mx_J U) z Vd)) i V v₀
    have hJ := cp_J_bound hCj0 hCj hUp V v₀ (i + 1) (by omega)
    rw [iteratedFDeriv_comp_sub, cp_zpow_eq] at hJ
    rw [hsh]
    calc _ ≤ ‖mx_G ε (x - X)‖ * ‖iteratedFDeriv ℝ i (fun y : Pos => fderiv ℝ (mx_J U) y Vd)
          (v₀ - V)‖ := cp_inner_iter hK _ _ i
      _ ≤ ‖mx_G ε (x - X)‖ * (‖Vd‖ * ‖iteratedFDeriv ℝ (i + 1) (mx_J U) (v₀ - V)‖) :=
          mul_le_mul_of_nonneg_left (cp_fderiv_apply_iter hF Vd _ i) (norm_nonneg _)
      _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
          exact hJ
  have hB := cp_be_contDiff a w σ u e x
  have hLeib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) hB hf3c v₀ (n := 2) (by simp)
  have hcp : cp_P3 ε U a w σ u e x X V Vd = fun v => (-1 : ℝ) • (cp_be a w σ u e x v *
      inner ℝ (mx_G ε (x - X)) (fderiv ℝ (mx_J U) (v - V) Vd)) := by
    funext v
    simp [cp_P3]
  have hsm : ContDiffAt ℝ (⊤ : ℕ∞) (fun v : Pos => cp_be a w σ u e x v *
      inner ℝ (mx_G ε (x - X)) (fderiv ℝ (mx_J U) (v - V) Vd)) v₀ :=
    (hB.mul hf3c).contDiffAt
  rw [hcp, iteratedFDeriv_const_smul_apply' (hsm.of_le (by simp)), norm_smul, norm_neg, norm_one,
    one_mul]
  have hBd := fun i (hi : i ≤ 4) => cp_be_deriv hCb0 hCb ha hw h0 h1 e x v₀ i hi
  have hB0 := hBd 0 (by norm_num)
  have hB1 := hBd 1 (by norm_num)
  have hB2 := hBd 2 (by norm_num)
  have hf0 := hf3 0 (by norm_num)
  have hf1 := hf3 1 (by norm_num)
  have hf2 := hf3 2 le_rfl
  have c0 : ((Nat.choose 2 0 : ℕ) : ℝ) = 1 := by norm_num
  have c1 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
  have c2 : ((Nat.choose 2 2 : ℕ) : ℝ) = 1 := by norm_num
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, c0, c1, c2,
    zero_add] at hLeib
  have hf0' : ‖iteratedFDeriv ℝ 0 (fun v : Pos => inner ℝ (mx_G ε (x - X))
      (fderiv ℝ (mx_J U) (v - V) Vd)) v₀‖ ≤ ‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 2)⁻¹)) :=
    hf3 0 (by norm_num)
  have hf1' : ‖iteratedFDeriv ℝ 1 (fun v : Pos => inner ℝ (mx_G ε (x - X))
      (fderiv ℝ (mx_J U) (v - V) Vd)) v₀‖ ≤ ‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 3)⁻¹)) :=
    hf3 1 (by norm_num)
  have hf2' : ‖iteratedFDeriv ℝ 2 (fun v : Pos => inner ℝ (mx_G ε (x - X))
      (fderiv ℝ (mx_J U) (v - V) Vd)) v₀‖ ≤ ‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 4)⁻¹)) :=
    hf3 2 le_rfl
  have hbe0 : 0 ≤ cp_be a w σ u e x v₀ := by
    rw [cp_be_eq]
    exact (mx_be_pos _).le
  have hX : 0 ≤ ‖mx_G ε (x - X)‖ := norm_nonneg _
  have hY : 0 ≤ ‖Vd‖ := norm_nonneg _
  have t0 := mul_le_mul hB0 hf2' (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCb0 (by norm_num)) hbe0)
  have t1 := mul_le_mul hB1 hf1' (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCb0 (by positivity)) hbe0)
  have t2 := mul_le_mul hB2 hf0' (norm_nonneg _)
    (mul_nonneg (mul_nonneg hCb0 (by positivity)) hbe0)
  refine le_trans hLeib ?_
  have key := cp_inv_P3 hw hwU
  have hpos : 0 ≤ Cb * Cj * ‖mx_G ε (x - X)‖ * ‖Vd‖ * cp_be a w σ u e x v₀ :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hCb0 hCj0) hX) hY) hbe0
  have le2 := mul_le_mul_of_nonneg_left key hpos
  have eq1 : (Cb * Cj * ‖mx_G ε (x - X)‖ * ‖Vd‖ * cp_be a w σ u e x v₀) *
      ((U ^ 4)⁻¹ + 2 * w⁻¹ * (U ^ 3)⁻¹ + (w⁻¹) ^ 2 * (U ^ 2)⁻¹) = 0 + 0 + 0 +
      ((Cb * (w⁻¹) ^ 0 * cp_be a w σ u e x v₀) * (‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 4)⁻¹))) +
      2 * ((Cb * w⁻¹ ^ 1 * cp_be a w σ u e x v₀) * (‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 3)⁻¹)))) +
      ((Cb * w⁻¹ ^ 2 * cp_be a w σ u e x v₀) * (‖mx_G ε (x - X)‖ * (‖Vd‖ * (Cj * (U ^ 2)⁻¹))))) := by
    ring
  have eq2 : (4 * Cb * Cj * ‖mx_G ε (x - X)‖ * ‖Vd‖ * cp_be a w σ u e x v₀) / (U ^ 2 * w ^ 2) =
      (Cb * Cj * ‖mx_G ε (x - X)‖ * ‖Vd‖ * cp_be a w σ u e x v₀) * (4 / (U ^ 2 * w ^ 2)) := by
    ring
  rw [eq2]
  linarith [t0, t1, t2, le2, eq1]

end ChaosF.Proofs
