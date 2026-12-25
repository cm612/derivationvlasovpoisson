module

public import ChaosF.Section3.Proofs.WbDefs

/-! # Part F: the calculus of one transported bump (prefix `wb_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work MeasureTheory Set Finset Filter Topology
open Classical

section Affine

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {w : Pos → ℝ} {K r : ℝ}

theorem wb_aff_smooth (hw : wb_Window w K) (a : Pos) (L : E →L[ℝ] Pos) : ContDiff ℝ (⊤ : ℕ∞) (fun y => w (a + L y)) :=
  hw.smooth.comp (contDiff_const.add L.contDiff)

/-- A window composed with an affine map of slope `r`. -/
theorem wb_aff_bound (hw : wb_Window w K) (hK : 0 ≤ K) (a : Pos) (L : E →L[ℝ] Pos) (hL : ‖L‖ ≤ r) (j : ℕ) (hj : j ≤ 3) (y : E) :
    ‖iteratedFDeriv ℝ j (fun y => w (a + L y)) y‖ ≤ K * wb_beta (a + L y) * r ^ j := by
  have hs : ContDiff ℝ (⊤ : ℕ∞) (fun z => w (a + z)) := hw.smooth.comp (contDiff_const.add contDiff_id)
  have e : (fun y => w (a + L y)) = (fun z => w (a + z)) ∘ L := rfl
  rw [e, L.iteratedFDeriv_comp_right hs y (by exact_mod_cast le_top), iteratedFDeriv_comp_add_left]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  rw [prod_const, card_univ, Fintype.card_fin]
  exact mul_le_mul (hw.bound j hj _) (pow_le_pow_left₀ (norm_nonneg _) hL j) (pow_nonneg (norm_nonneg _) _)
    (mul_nonneg hK (Real.exp_pos _).le)

/-- The product of two such functions, or the second one alone. -/
theorem wb_piece_bound (hw : wb_Window w K) (hK : 0 ≤ K) (a b : Pos) (L M : E →L[ℝ] Pos) (spatial : Prop) (hr : 0 ≤ r)
    (hL : spatial → ‖L‖ ≤ r) (hM : ‖M‖ ≤ r) (j : ℕ) (hj : j ≤ 3) (y : E) :
    ‖iteratedFDeriv ℝ j (fun y => (if spatial then w (a + L y) else 1) * w (b + M y)) y‖ ≤
      (8 * K ^ 2 + K) * r ^ j * ((if spatial then wb_beta (a + L y) else 1) * wb_beta (b + M y)) := by
  have hb : 0 < wb_beta (b + M y) := Real.exp_pos _
  by_cases hs : spatial
  · simp only [ite_eq_left hs]
    have ha : 0 < wb_beta (a + L y) := Real.exp_pos _
    refine (norm_iteratedFDeriv_mul_le (wb_aff_smooth hw a L) (wb_aff_smooth hw b M) y (n := j) (by exact_mod_cast le_top)).trans ?_
    have h1 : ∀ i ∈ range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => w (a + L y)) y‖ *
        ‖iteratedFDeriv ℝ (j - i) (fun y => w (b + M y)) y‖ ≤
        (j.choose i : ℝ) * (K ^ 2 * r ^ j * (wb_beta (a + L y) * wb_beta (b + M y))) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.1 (mem_range.1 hi)
      have h2 := wb_aff_bound hw hK a L (hL hs) i (hij.trans hj) y
      have h3 := wb_aff_bound hw hK b M hM (j - i) ((Nat.sub_le _ _).trans hj) y
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ((mul_le_mul h2 h3 (norm_nonneg _) (by positivity)).trans (le_of_eq ?_)) (Nat.cast_nonneg _)
      have : r ^ j = r ^ i * r ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hij]
      rw [this]; ring
    refine (sum_le_sum h1).trans ?_
    rw [← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose]
    have h8 : ((2 ^ j : ℕ) : ℝ) ≤ 8 := by
      have : 2 ^ j ≤ 2 ^ 3 := Nat.pow_le_pow_right two_pos hj
      exact_mod_cast this
    have h0 : 0 ≤ r ^ j * (wb_beta (a + L y) * wb_beta (b + M y)) := by positivity
    have h9 : 0 ≤ K * (r ^ j * (wb_beta (a + L y) * wb_beta (b + M y))) := mul_nonneg hK h0
    calc ((2 ^ j : ℕ) : ℝ) * (K ^ 2 * r ^ j * (wb_beta (a + L y) * wb_beta (b + M y)))
        ≤ 8 * (K ^ 2 * r ^ j * (wb_beta (a + L y) * wb_beta (b + M y))) := mul_le_mul_of_nonneg_right h8 (by
          have := mul_nonneg (sq_nonneg K) h0; linarith)
      _ ≤ _ := by linarith
  · simp only [ite_eq_right hs, one_mul]
    refine (wb_aff_bound hw hK b M hM j hj y).trans ?_
    have : 0 ≤ 8 * K ^ 2 * (r ^ j * wb_beta (b + M y)) := by positivity
    linarith

end Affine

section Val

variable {n : ℕ} {w : Pos → ℝ} {K : ℝ} (ℓ V : ℝ) (c : Fin n → Phase) (spatial : Prop)

/-- The summand as a function of `(u,z)`. -/
theorem wb_val_smooth (hw : wb_Window w K) (α : Fin n) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => wb_val w ℓ V c spatial α p.1 p.2) := by
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => w (V⁻¹ • (p.2.2 - (c α).2))) :=
    hw.smooth.comp ((contDiff_snd.snd.sub contDiff_const).const_smul V⁻¹)
  by_cases hs : spatial
  · have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Phase => w ((2 * ℓ)⁻¹ • (p.2.1 - p.1 • p.2.2 - (c α).1))) :=
      hw.smooth.comp (((contDiff_snd.fst.sub (contDiff_fst.smul contDiff_snd.snd)).sub contDiff_const).const_smul (2 * ℓ)⁻¹)
    have e : (fun p : ℝ × Phase => wb_val w ℓ V c spatial α p.1 p.2) = fun p =>
        w ((2 * ℓ)⁻¹ • (p.2.1 - p.1 • p.2.2 - (c α).1)) * w (V⁻¹ • (p.2.2 - (c α).2)) := by
      funext p; unfold wb_val; rw [ite_eq_left hs]
    rw [e]; exact h1.mul h2
  · have e : (fun p : ℝ × Phase => wb_val w ℓ V c spatial α p.1 p.2) = fun p => w (V⁻¹ • (p.2.2 - (c α).2)) := by
      funext p; unfold wb_val; rw [ite_eq_right hs, one_mul]
    rw [e]; exact h2

attribute [local irreducible] wb_val in
theorem wb_val_smooth_z (hw : wb_Window w K) (α : Fin n) (u : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (fun z => wb_val w ℓ V c spatial α u z) :=
  ContDiff.comp (g := fun p : ℝ × Phase => wb_val w ℓ V c spatial α p.1 p.2) (f := fun z : Phase => (u, z))
    (wb_val_smooth ℓ V c spatial hw α) (contDiff_const.prodMk contDiff_id)

attribute [local irreducible] wb_val in
theorem wb_val_smooth_v (hw : wb_Window w K) (α : Fin n) (u : ℝ) (x : Pos) :
    ContDiff ℝ (⊤ : ℕ∞) (fun v => wb_val w ℓ V c spatial α u (x, v)) :=
  ContDiff.comp (g := fun z : Phase => wb_val w ℓ V c spatial α u z) (f := fun v : Pos => (x, v))
    (wb_val_smooth_z ℓ V c spatial hw α u) (contDiff_const.prodMk contDiff_id)

theorem wb_val_eq (α : Fin n) (u : ℝ) (x : Pos) :
    (fun v => wb_val w ℓ V c spatial α u (x, v)) = fun v =>
      (if spatial then w ((2 * ℓ)⁻¹ • (x - (c α).1) + ((-((2 * ℓ)⁻¹ * u)) • ContinuousLinearMap.id ℝ Pos) v) else 1) *
        w (-(V⁻¹ • (c α).2) + (V⁻¹ • ContinuousLinearMap.id ℝ Pos) v) := by
  funext v
  have e1 : (2 * ℓ)⁻¹ • (x - u • v - (c α).1) = (2 * ℓ)⁻¹ • (x - (c α).1) + ((-((2 * ℓ)⁻¹ * u)) • ContinuousLinearMap.id ℝ Pos) v := by
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply]; module
  have e2 : V⁻¹ • (v - (c α).2) = -(V⁻¹ • (c α).2) + (V⁻¹ • ContinuousLinearMap.id ℝ Pos) v := by
    simp only [_root_.smul_apply, ContinuousLinearMap.id_apply]; module
  unfold wb_val
  simp only [e1, e2]

/-- The velocity derivatives of one summand. -/
theorem wb_val_deriv (hw : wb_Window w K) (hK : 0 ≤ K) (hℓ : 0 < ℓ) (hV : 0 < V) (α : Fin n) (u : ℝ) (hu : 0 ≤ u)
    (hus : spatial → u ≤ 2 * ℓ / V) (j : ℕ) (hj : j ≤ 3) (x v : Pos) :
    ‖iteratedFDeriv ℝ j (fun v => wb_val w ℓ V c spatial α u (x, v)) v‖ ≤
      (8 * K ^ 2 + K) / V ^ j * wb_val wb_beta ℓ V c spatial α u (x, v) := by
  have hn : ∀ a : ℝ, ‖a • ContinuousLinearMap.id ℝ Pos‖ ≤ |a| := fun a => by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  have h := wb_piece_bound (r := V⁻¹) hw hK ((2 * ℓ)⁻¹ • (x - (c α).1)) (-(V⁻¹ • (c α).2))
    ((-((2 * ℓ)⁻¹ * u)) • ContinuousLinearMap.id ℝ Pos) (V⁻¹ • ContinuousLinearMap.id ℝ Pos) spatial (inv_nonneg.2 hV.le)
    (fun hs => by
      refine (hn _).trans ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg (by positivity) hu)]
      calc (2 * ℓ)⁻¹ * u ≤ (2 * ℓ)⁻¹ * (2 * ℓ / V) := mul_le_mul_of_nonneg_left (hus hs) (by positivity)
        _ = V⁻¹ := by field_simp)
    ((hn _).trans (le_of_eq (abs_of_nonneg (inv_nonneg.2 hV.le)))) j hj v
  rw [wb_val_eq]
  refine h.trans (le_of_eq ?_)
  rw [inv_pow, ← div_eq_mul_inv]
  congr 1
  exact (congrFun (wb_val_eq (w := wb_beta) ℓ V c spatial α u x) v).symm

/-- The derivatives in the rescaled increments of position and velocity. -/
theorem wb_val_joint (hw : wb_Window w K) (hK : 0 ≤ K) (hℓ : 0 < ℓ) (hV : 0 < V) (_hs : spatial) (α : Fin n) (u : ℝ) (hu : 0 ≤ u)
    (hus : u ≤ 2 * ℓ / V) (x v : Pos) (p : Phase) :
    ‖iteratedFDeriv ℝ 2 (fun p : Phase => wb_val w ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2)) p‖ ≤
      (8 * K ^ 2 + K) * 2 ^ 2 * wb_val wb_beta ℓ V c spatial α u (x + (2 * ℓ) • p.1, v + V • p.2) := by
  set κ : ℝ := (2 * ℓ)⁻¹ * u * V with hκ
  set a : Pos := (2 * ℓ)⁻¹ • (x - u • v - (c α).1) with ha
  set b : Pos := V⁻¹ • (v - (c α).2) with hb
  set L : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos - κ • ContinuousLinearMap.snd ℝ Pos Pos with hL
  set M : Phase →L[ℝ] Pos := ContinuousLinearMap.snd ℝ Pos Pos with hM
  have h2ℓ : (2 * ℓ) ≠ 0 := by positivity
  have hVne : V ≠ 0 := hV.ne'
  have e1 : ∀ q : Phase, (2 * ℓ)⁻¹ • (x + (2 * ℓ) • q.1 - u • (v + V • q.2) - (c α).1) = a + L q := by
    intro q
    have : L q = q.1 - κ • q.2 := rfl
    rw [this, ha, hκ]
    have h3 : (2 * ℓ)⁻¹ • ((2 * ℓ) • q.1) = q.1 := inv_smul_smul₀ h2ℓ _
    conv_rhs => arg 2; arg 1; rw [← h3]
    module
  have e2 : ∀ q : Phase, V⁻¹ • (v + V • q.2 - (c α).2) = b + M q := by
    intro q
    have : M q = q.2 := rfl
    rw [this, hb]
    have h3 : V⁻¹ • (V • q.2) = q.2 := inv_smul_smul₀ hVne _
    conv_rhs => arg 2; rw [← h3]
    module
  have eq : ∀ (w : Pos → ℝ) (q : Phase), wb_val w ℓ V c spatial α u (x + (2 * ℓ) • q.1, v + V • q.2) =
      (if spatial then w (a + L q) else 1) * w (b + M q) := by
    intro w q
    unfold wb_val
    simp only [e1 q, e2 q]
  have hκ0 : 0 ≤ κ := by rw [hκ]; positivity
  have hκ1 : κ ≤ 1 := by
    rw [hκ]
    calc (2 * ℓ)⁻¹ * u * V ≤ (2 * ℓ)⁻¹ * (2 * ℓ / V) * V :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hus (by positivity)) hV.le
      _ = 1 := by field_simp
  have hMn : ‖M‖ ≤ 2 := (ContinuousLinearMap.norm_snd_le ℝ Pos Pos).trans one_le_two
  have hLn : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) (fun q => ?_)
    have : L q = q.1 - κ • q.2 := rfl
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hκ0, two_mul]
    exact add_le_add (norm_fst_le q) ((mul_le_of_le_one_left (norm_nonneg _) hκ1).trans (norm_snd_le q))
  have h := wb_piece_bound (r := 2) hw hK a b L M spatial zero_le_two (fun _ => hLn) hMn 2 (by norm_num) p
  rw [eq wb_beta p]
  simp only [eq w]
  exact h

end Val

/-- The Hessian of a product of two affine compositions. -/
theorem wb_hess_prod {w : Pos → ℝ} {K : ℝ} (hw : wb_Window w K) (a b v : Pos) (p q : ℝ) :
    fderiv ℝ (fun v => fderiv ℝ (fun v => w (a + p • v) * w (b + q • v)) v) v =
      (q * q) • (w (a + p • v) • fderiv ℝ (fderiv ℝ w) (b + q • v)) +
      (p * q) • ((fderiv ℝ w (a + p • v)).smulRight (fderiv ℝ w (b + q • v)) +
        (fderiv ℝ w (b + q • v)).smulRight (fderiv ℝ w (a + p • v))) +
      (p * p) • (w (b + q • v) • fderiv ℝ (fderiv ℝ w) (a + p • v)) := by
  have hd : Differentiable ℝ w := hw.smooth.differentiable (by simp)
  have hd' : Differentiable ℝ (fderiv ℝ w) := (contDiff_infty_iff_fderiv.1 hw.smooth).2.differentiable (by simp)
  have haff : ∀ (a : Pos) (p : ℝ) (v : Pos), HasFDerivAt (fun v => a + p • v) (p • ContinuousLinearMap.id ℝ Pos) v :=
    fun a p v => ((hasFDerivAt_id v).const_smul p).const_add a
  have h1 : ∀ (a : Pos) (p : ℝ) (v : Pos), HasFDerivAt (fun v => w (a + p • v)) (p • fderiv ℝ w (a + p • v)) v := by
    intro a p v
    refine ((hd _).hasFDerivAt.comp v (haff a p v)).congr_fderiv ?_
    ext y; simp
  have h2 : ∀ (a : Pos) (p : ℝ) (v : Pos), HasFDerivAt (fun v => p • fderiv ℝ w (a + p • v))
      ((p * p) • fderiv ℝ (fderiv ℝ w) (a + p • v)) v := by
    intro a p v
    refine (((hd' _).hasFDerivAt.comp v (haff a p v)).const_smul p).congr_fderiv ?_
    ext y z; simp [mul_assoc]
  have e : (fun v => fderiv ℝ (fun v => w (a + p • v) * w (b + q • v)) v) = fun v =>
      w (a + p • v) • (q • fderiv ℝ w (b + q • v)) + w (b + q • v) • (p • fderiv ℝ w (a + p • v)) := by
    funext v
    exact ((h1 a p v).mul (h1 b q v)).fderiv
  rw [e]
  refine ((((h1 a p v).smul (h2 b q v)).add ((h1 b q v).smul (h2 a p v))).fderiv).trans ?_
  ext y z
  simp
  ring

/-- The velocity Hessian of one summand, and the joint derivative of `v`-derivatives of a smooth function. -/
theorem wb_iter_cont {F : ℝ × Phase → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (i : ℕ) :
    ContDiff ℝ 1 (fun p : ℝ × Phase => iteratedFDeriv ℝ i (fun z => F (p.1, z)) p.2) := by
  have e : (fun p : ℝ × Phase => iteratedFDeriv ℝ i (fun z => F (p.1, z)) p.2) = fun p : ℝ × Phase =>
      (iteratedFDeriv ℝ i F p).compContinuousLinearMap (fun _ => ContinuousLinearMap.inr ℝ ℝ Phase) := by
    funext p
    have h1 : (fun z => F (p.1, z)) = (fun q => F ((p.1, 0) + q)) ∘ (ContinuousLinearMap.inr ℝ ℝ Phase) := by
      funext z; simp
    have hs : ContDiff ℝ (⊤ : ℕ∞) (fun q => F ((p.1, 0) + q)) := hF.comp (contDiff_const.add contDiff_id)
    rw [h1, (ContinuousLinearMap.inr ℝ ℝ Phase).iteratedFDeriv_comp_right hs p.2 (by exact_mod_cast le_top),
      iteratedFDeriv_comp_add_left]
    simp
  rw [e]
  have h2 : ContDiff ℝ 1 (iteratedFDeriv ℝ i F) := hF.iteratedFDeriv_right (by exact_mod_cast le_top)
  exact (ContinuousMultilinearMap.compContinuousLinearMapL (F := ℝ) (fun _ : Fin i => ContinuousLinearMap.inr ℝ ℝ Phase)).contDiff.comp h2

end ChaosF.Proofs
