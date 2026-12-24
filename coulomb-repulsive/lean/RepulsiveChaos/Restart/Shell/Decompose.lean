module
public import RepulsiveChaos.Restart.Shell.Defs

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- The unscaled radial profile `y ↦ χ ‖y‖` is `C²` (constant near `0`). -/
theorem radial_base_contDiff {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ContDiff ℝ 2 (fun y : Pos => χ ‖y‖) := by
  rw [contDiff_iff_contDiffAt]
  intro y
  by_cases hy : y = 0
  · subst hy
    have hconst : (fun y : Pos => χ ‖y‖) =ᶠ[nhds (0:Pos)] fun _ => (1:ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0:Pos) one_pos] with z hz
      rw [mem_ball_zero_iff] at hz
      exact hχ.inner _ hz.le
    exact (contDiffAt_const).congr_of_eventuallyEq hconst
  · have h1 : ContDiffAt ℝ 2 χ (‖y‖) := (hχ.smooth.contDiffAt).of_le (by norm_cast)
    exact h1.comp y (contDiffAt_norm ℝ hy)

/-- The unscaled profile has compact support in the closed ball of radius `2`. -/
theorem radial_base_compactSupport {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    HasCompactSupport (fun y : Pos => χ ‖y‖) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0:Pos) 2) ?_
  intro y hy
  rw [mem_closedBall_zero_iff, not_le] at hy
  exact hχ.outer _ hy.le

/-- Radial plateau profile: smooth, with derivative bounds `C/ρⁿ`, `n ≤ 2` (RD2). -/
theorem radial_profile_bounds {χ : ℝ → ℝ} (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos,
        ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ C/ρ^n := by
  have hg := radial_base_contDiff hχ
  have hgs := radial_base_compactSupport hχ
  have hbd : ∀ n : ℕ, n ≤ 2 → ∃ M : ℝ, ∀ x : Pos, ‖iteratedFDeriv ℝ n (fun y : Pos => χ ‖y‖) x‖ ≤ M := by
    intro n hn
    have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    exact (hg.continuous_iteratedFDeriv hn').bounded_above_of_compact_support (hgs.iteratedFDeriv n)
  choose! M hM using hbd
  set C : ℝ := 1 + |M 0| + |M 1| + |M 2| with hC_def
  have hC : 0 < C := by
    have := abs_nonneg (M 0); have := abs_nonneg (M 1); have := abs_nonneg (M 2)
    rw [hC_def]; linarith
  refine ⟨C, hC, fun ρ hρ => ?_⟩
  set L : Pos →L[ℝ] Pos := (ρ⁻¹ : ℝ) • ContinuousLinearMap.id ℝ Pos with hL_def
  have hfeq : (fun x : Pos => χ (‖x‖/ρ)) = (fun y : Pos => χ ‖y‖) ∘ L := by
    funext x
    simp [Function.comp, hL_def, norm_smul, abs_of_pos hρ, div_eq_inv_mul]
  have hLn : ‖L‖ ≤ ρ⁻¹ := by
    rw [hL_def]
    refine (norm_smul_le (ρ⁻¹ : ℝ) (ContinuousLinearMap.id ℝ Pos)).trans ?_
    rw [Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Pos)
    have hi : 0 ≤ ρ⁻¹ := (inv_pos.2 hρ).le
    nlinarith
  have hL2 : ContDiff ℝ 2 (fun y : Pos => χ ‖y‖) := hg
  refine ⟨?_, fun n hn x => ?_⟩
  · rw [hfeq]; exact hg.comp L.contDiff
  · have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
    rw [hfeq, ContinuousLinearMap.iteratedFDeriv_comp_right L hg x hn']
    have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDeriv ℝ n (fun y : Pos => χ ‖y‖) (L x)) (fun _ : Fin n => L)
    have hMn : ‖iteratedFDeriv ℝ n (fun y : Pos => χ ‖y‖) (L x)‖ ≤ C := by
      have := hM n hn (L x)
      have h0 : |M 0| ≤ |M 0| + |M 1| + |M 2| := by linarith [abs_nonneg (M 1), abs_nonneg (M 2)]
      interval_cases n
      · have := le_abs_self (M 0); have := abs_nonneg (M 1); have := abs_nonneg (M 2); linarith
      · have := le_abs_self (M 1); have := abs_nonneg (M 0); have := abs_nonneg (M 2); linarith
      · have := le_abs_self (M 2); have := abs_nonneg (M 0); have := abs_nonneg (M 1); linarith
    calc ‖(iteratedFDeriv ℝ n (fun y : Pos => χ ‖y‖) (L x)).compContinuousLinearMap (fun _ : Fin n => L)‖
        ≤ ‖iteratedFDeriv ℝ n (fun y : Pos => χ ‖y‖) (L x)‖ * ∏ _i : Fin n, ‖L‖ := h1
      _ ≤ C * (ρ⁻¹)^n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul hMn (pow_le_pow_left₀ (norm_nonneg _) hLn n) (by positivity) (le_trans (norm_nonneg _) hMn)
      _ = C/ρ^n := by rw [inv_pow, div_eq_mul_inv]

/-- Scaling inequality for iterated derivatives of a function homogeneous of degree `p` on `x ≠ 0`:
`μ^p ‖Dⁿ F x‖ ≤ μⁿ ‖Dⁿ F (μ x)‖` for `μ > 0`. -/
theorem homog_scale_ineq {F : Pos → Pos} {p : ℝ} (hF : ContDiffOn ℝ 2 F {x : Pos | x ≠ 0})
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ x : Pos, x ≠ 0 → F (μ • x) = μ^p • F x)
    (μ : ℝ) (hμ : 0 < μ) (n : ℕ) (hn : n ≤ 2) (x : Pos) (hx : x ≠ 0) :
    μ^p * ‖iteratedFDeriv ℝ n F x‖ ≤ μ^n * ‖iteratedFDeriv ℝ n F (μ • x)‖ := by
  set s : Set Pos := {x : Pos | x ≠ 0} with hs_def
  have hopen : IsOpen s := isOpen_ne
  have hu : UniqueDiffOn ℝ s := hopen.uniqueDiffOn
  have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  have hF' : ContDiffOn ℝ (n : WithTop ℕ∞) F s := hF.of_le hn'
  set g : Pos →L[ℝ] Pos := μ • ContinuousLinearMap.id ℝ Pos with hg_def
  have hg : ∀ y, g y = μ • y := fun y => by simp [g]
  have hpre : g ⁻¹' s = s := by
    ext y; simp only [Set.mem_preimage, hs_def, Set.mem_ofPred_eq, hg, ne_eq, smul_eq_zero, hμ.ne', false_or]
  have hx' : x ∈ s := hx
  have hgx : g x ∈ s := by
    show g x ∈ s
    rw [hg]; exact smul_ne_zero hμ.ne' hx
  have hEq : EqOn (F ∘ g) (fun y => μ^p • F y) s := by
    intro y hy
    simp only [Function.comp_apply, hg]
    exact hhom μ hμ y hy
  have hL : iteratedFDerivWithin ℝ n (F ∘ g) s x = μ^p • iteratedFDerivWithin ℝ n F s x := by
    rw [iteratedFDerivWithin_congr hEq hx' n]
    exact iteratedFDerivWithin_const_smul_apply (a := μ^p) (hF'.contDiffWithinAt hx') hu hx'
  have hR := ContinuousLinearMap.iteratedFDerivWithin_comp_right g hF' hu
    (by rw [hpre]; exact hu) hgx (le_refl (n : WithTop ℕ∞))
  rw [hpre] at hR
  have hgn : ‖g‖ ≤ μ := by
    refine (norm_smul_le (μ : ℝ) (ContinuousLinearMap.id ℝ Pos)).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos hμ]
    have := ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := Pos)
    nlinarith
  have h1 : ‖iteratedFDerivWithin ℝ n (F ∘ g) s x‖ = μ^p * ‖iteratedFDerivWithin ℝ n F s x‖ := by
    rw [hL, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hμ.le p)]
  have h2 : ‖iteratedFDerivWithin ℝ n (F ∘ g) s x‖ ≤ ‖iteratedFDerivWithin ℝ n F s (g x)‖ * μ^n := by
    rw [hR]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le
      (iteratedFDerivWithin ℝ n F s (g x)) (fun _ : Fin n => g)).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hgn n) (norm_nonneg _)
  have hxeq : iteratedFDerivWithin ℝ n F s x = iteratedFDeriv ℝ n F x :=
    iteratedFDerivWithin_of_isOpen n hopen hx'
  have hgxeq : iteratedFDerivWithin ℝ n F s (g x) = iteratedFDeriv ℝ n F (g x) :=
    iteratedFDerivWithin_of_isOpen n hopen hgx
  rw [hxeq] at h1
  rw [hgxeq, hg] at h2
  rw [h1] at h2
  calc μ^p * ‖iteratedFDeriv ℝ n F x‖ ≤ ‖iteratedFDeriv ℝ n F (μ • x)‖ * μ^n := h2
    _ = μ^n * ‖iteratedFDeriv ℝ n F (μ • x)‖ := mul_comm _ _

/-- Bound on the iterated derivatives of a function homogeneous of degree `p` on `x ≠ 0`,
reduced to the unit sphere by compactness. -/
theorem homog_bound {F : Pos → Pos} {p : ℝ} (hF : ContDiffOn ℝ 2 F {x : Pos | x ≠ 0})
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ x : Pos, x ≠ 0 → F (μ • x) = μ^p • F x) (n : ℕ) (hn : n ≤ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Pos, x ≠ 0 → ‖iteratedFDeriv ℝ n F x‖ ≤ C * ‖x‖^(p - n) := by
  set s : Set Pos := {x : Pos | x ≠ 0} with hs_def
  have hopen : IsOpen s := isOpen_ne
  have hn' : (n : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hn
  have hcont : ContinuousOn (fun x => iteratedFDeriv ℝ n F x) s :=
    (hF.continuousOn_iteratedFDerivWithin hn' hopen.uniqueDiffOn).congr
      (fun x hx => (iteratedFDerivWithin_of_isOpen n hopen hx).symm)
  have hsub : Metric.sphere (0 : Pos) 1 ⊆ s := by
    intro x hx hx0
    simp only [mem_sphere_zero_iff_norm] at hx
    rw [hx0, norm_zero] at hx
    exact zero_ne_one hx
  obtain ⟨M, hM⟩ := (isCompact_sphere (0 : Pos) 1).exists_bound_of_continuousOn (hcont.mono hsub)
  refine ⟨|M| + 1, by positivity, fun x hx => ?_⟩
  have hr0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hμ : 0 < ‖x‖⁻¹ := inv_pos.mpr hr0
  have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Pos) 1 := by
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos hμ, inv_mul_cancel₀ hr0.ne']
  have hyM : ‖iteratedFDeriv ℝ n F (‖x‖⁻¹ • x)‖ ≤ M := hM (‖x‖⁻¹ • x) hy
  have key := homog_scale_ineq hF hhom ‖x‖⁻¹ hμ n hn x hx
  have hBnd : (‖x‖⁻¹)^p * ‖iteratedFDeriv ℝ n F x‖ ≤ (‖x‖⁻¹)^n * M :=
    key.trans (mul_le_mul_of_nonneg_left hyM (pow_nonneg hμ.le n))
  have hrp : 0 < ‖x‖^p := Real.rpow_pos_of_pos hr0 p
  have hinv : (‖x‖⁻¹)^p = (‖x‖^p)⁻¹ := Real.inv_rpow hr0.le p
  have hinv' : (‖x‖⁻¹)^n = (‖x‖^n)⁻¹ := inv_pow _ _
  rw [hinv, hinv'] at hBnd
  have h3 : ‖iteratedFDeriv ℝ n F x‖ ≤ ‖x‖^p * (‖x‖^n)⁻¹ * M := by
    calc ‖iteratedFDeriv ℝ n F x‖ = ‖x‖^p * ((‖x‖^p)⁻¹ * ‖iteratedFDeriv ℝ n F x‖) := by
          rw [← mul_assoc, mul_inv_cancel₀ hrp.ne', one_mul]
      _ ≤ ‖x‖^p * ((‖x‖^n)⁻¹ * M) := mul_le_mul_of_nonneg_left hBnd hrp.le
      _ = ‖x‖^p * (‖x‖^n)⁻¹ * M := by ring
  have hnn : 0 ≤ ‖x‖^p * (‖x‖^n)⁻¹ := mul_nonneg hrp.le (inv_nonneg.mpr (pow_nonneg hr0.le n))
  have e : ‖x‖^(p - (n:ℝ)) = ‖x‖^p * (‖x‖^n)⁻¹ := by
    rw [Real.rpow_sub hr0, Real.rpow_natCast, div_eq_mul_inv]
  calc ‖iteratedFDeriv ℝ n F x‖ ≤ ‖x‖^p * (‖x‖^n)⁻¹ * M := h3
    _ ≤ ‖x‖^p * (‖x‖^n)⁻¹ * (|M| + 1) :=
        mul_le_mul_of_nonneg_left (by linarith [le_abs_self M]) hnn
    _ = (|M| + 1) * ‖x‖^(p - (n:ℝ)) := by rw [e]; ring

/-- Uniform-in-`n` version of `homog_bound` for `n ≤ 2`. -/
theorem homog_bound_unif {F : Pos → Pos} {p : ℝ} (hF : ContDiffOn ℝ 2 F {x : Pos | x ≠ 0})
    (hhom : ∀ μ : ℝ, 0 < μ → ∀ x : Pos, x ≠ 0 → F (μ • x) = μ^p • F x) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, x ≠ 0 →
      ‖iteratedFDeriv ℝ n F x‖ ≤ C * ‖x‖^(p - n) := by
  obtain ⟨C0, h0, b0⟩ := homog_bound hF hhom 0 (by norm_num)
  obtain ⟨C1, h1, b1⟩ := homog_bound hF hhom 1 (by norm_num)
  obtain ⟨C2, h2, b2⟩ := homog_bound hF hhom 2 le_rfl
  refine ⟨C0 + C1 + C2, by linarith, fun n hn x hx => ?_⟩
  have hr : 0 ≤ ‖x‖^(p - (n:ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
  interval_cases n
  · exact (b0 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  · exact (b1 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hr)
  · exact (b2 x hx).trans (mul_le_mul_of_nonneg_right (by linarith) hr)

/-- Transfer of iterated derivatives across an open set where two functions agree. -/
theorem iteratedFDeriv_eq_of_agree {f g : Pos → Pos} {U : Set Pos} (hU : IsOpen U)
    (hfg : ∀ y ∈ U, f y = g y) {x : Pos} (hx : x ∈ U) (n : ℕ) :
    iteratedFDeriv ℝ n f x = iteratedFDeriv ℝ n g x := by
  have hev : f =ᶠ[nhds x] g := by
    filter_upwards [hU.mem_nhds hx] with y hy using hfg y hy
  exact (Filter.EventuallyEq.iteratedFDeriv ℝ hev n).self_of_nhds

/-- Unit-scale inner branch as a globally homogeneous map on `x ≠ 0`. -/
noncomputable def unitInnerForce (σ : ℝ) (x : Pos) : Pos := (‖x‖ ^ (-σ)) • x

/-- Unit-scale outer branch (the Coulomb kernel) as a globally homogeneous map on `x ≠ 0`. -/
noncomputable def unitOuterForce (x : Pos) : Pos := ((‖x‖ ^ 3)⁻¹) • x

theorem unitInner_contDiffOn (σ : ℝ) : ContDiffOn ℝ 2 (unitInnerForce σ) {x : Pos | x ≠ 0} := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx'
  exact ((contDiffAt_norm ℝ hx').rpow_const_of_ne hn |>.smul contDiffAt_id).contDiffWithinAt

theorem unitInner_homog (σ : ℝ) : ∀ μ : ℝ, 0 < μ → ∀ x : Pos, x ≠ 0 →
    unitInnerForce σ (μ • x) = μ^(1-σ) • unitInnerForce σ x := by
  intro μ hμ x _
  have e : μ^(1-σ) = μ^(-σ) * μ := by
    rw [show (1:ℝ)-σ = -σ + 1 by ring, Real.rpow_add hμ, Real.rpow_one]
  unfold unitInnerForce
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hμ, Real.mul_rpow hμ.le (norm_nonneg _), e, smul_smul, smul_smul]
  congr 1
  ring

theorem unitOuter_contDiffOn : ContDiffOn ℝ 2 unitOuterForce {x : Pos | x ≠ 0} := by
  intro x hx
  have hx' : x ≠ 0 := hx
  have hn : ‖x‖ ^ 3 ≠ 0 := pow_ne_zero 3 (norm_ne_zero_iff.mpr hx')
  exact (((contDiffAt_norm ℝ hx').pow 3).inv hn |>.smul contDiffAt_id).contDiffWithinAt

theorem unitOuter_homog : ∀ μ : ℝ, 0 < μ → ∀ x : Pos, x ≠ 0 →
    unitOuterForce (μ • x) = μ^(-2:ℝ) • unitOuterForce x := by
  intro μ hμ x _
  unfold unitOuterForce
  rw [show (-2:ℝ) = -((2:ℕ):ℝ) by norm_num, Real.rpow_neg hμ.le, Real.rpow_natCast, norm_smul,
    Real.norm_eq_abs, abs_of_pos hμ, mul_pow, smul_smul, smul_smul]
  congr 1
  field_simp

theorem coreForce_one_inner (σ : ℝ) (y : Pos) (h0 : 0 < ‖y‖) (h1 : ‖y‖ < 1) :
    coreForce 1 σ y = unitInnerForce σ y := by
  rw [coreForce, ite_eq_right (norm_pos_iff.mp h0), if_neg (not_le.mpr h1)]
  simp [unitInnerForce]

theorem coreForce_one_outer (σ : ℝ) (y : Pos) (h : 1 < ‖y‖) :
    coreForce 1 σ y = unitOuterForce y := by
  rw [coreForce, if_neg (norm_pos_iff.mp (lt_trans zero_lt_one h)), if_pos h.le]
  simp [CoulombCutoff.coulombKernel, unitOuterForce]

/-- (RD4a) Unit-scale inner branch: smooth on `0 < |x| < 1` with `|∂ⁿ| ≤ C |x|^{1-σ-n}`, `n ≤ 2`
(`radial_deriv`-type formula of `core_inner_derivative_proof`: `x ↦ c |x|^{-σ} x`; differentiate twice by `HasFDerivAt` of `‖x‖^p`). -/
theorem coreForce_unit_inner_bounds (σ : ℝ) (h0 : 0 < σ) (h1 : σ < 1) :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 2 (coreForce 1 σ) {x : Pos | 0 < ‖x‖ ∧ ‖x‖ < 1} ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, 0 < ‖x‖ → ‖x‖ < 1 →
        ‖iteratedFDeriv ℝ n (coreForce 1 σ) x‖ ≤ C*‖x‖^((1:ℝ)-σ-n) := by
  obtain ⟨C, hC, hbd⟩ := homog_bound_unif (p := 1-σ) (unitInner_contDiffOn σ) (unitInner_homog σ)
  have hU : IsOpen {x : Pos | 0 < ‖x‖ ∧ ‖x‖ < 1} :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  refine ⟨C, hC, ?_, fun n hn x hx0 hx1 => ?_⟩
  · exact ((unitInner_contDiffOn σ).mono (by intro y hy; exact norm_pos_iff.mp hy.1)).congr
      (fun y hy => coreForce_one_inner σ y hy.1 hy.2)
  · rw [iteratedFDeriv_eq_of_agree hU (fun y hy => coreForce_one_inner σ y hy.1 hy.2) ⟨hx0, hx1⟩ n]
    exact hbd n hn x (norm_pos_iff.mp hx0)

/-- (RD4b) Unit-scale outer branch: `x ↦ x/|x|³` is smooth on `|x| > 1` with `|∂ⁿ| ≤ C |x|^{-2-n}`. -/
theorem coreForce_unit_outer_bounds (σ : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ContDiffOn ℝ 2 (coreForce 1 σ) {x : Pos | 1 < ‖x‖} ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, 1 < ‖x‖ →
        ‖iteratedFDeriv ℝ n (coreForce 1 σ) x‖ ≤ C*‖x‖^(-(2:ℝ)-n) := by
  obtain ⟨C, hC, hbd⟩ := homog_bound_unif (p := -2) unitOuter_contDiffOn unitOuter_homog
  have hU : IsOpen {x : Pos | 1 < ‖x‖} := isOpen_lt continuous_const continuous_norm
  refine ⟨C, hC, ?_, fun n hn x hx => ?_⟩
  · exact (unitOuter_contDiffOn.mono (by intro y hy; exact norm_pos_iff.mp (lt_trans zero_lt_one hy))).congr
      (fun y hy => coreForce_one_outer σ y hy)
  · rw [iteratedFDeriv_eq_of_agree hU (fun y hy => coreForce_one_outer σ y hy) hx n]
    exact hbd n hn x (norm_pos_iff.mp (lt_trans zero_lt_one hx))

/-- (RD6) Exact identity `nearForce = Σ_{j ≤ M} nearPiece j` (`pc_decomp` with `τ = R`, `2R = 2^M ε`; `χ(|x|/R) = 0` for `|x| ≥ 2R`). -/
theorem nearForce_pieces {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {δ σ : ℝ} {N M m : ℕ} {ε : ℝ}
    (hd : DyadicData δ N M m ε) (x : Pos) :
    nearForce χ δ σ N x = ∑ j ∈ Finset.range (M+1), nearPiece χ δ σ N ε j x := by
  have hpos : (0:ℝ) < (2:ℝ)^M * ε := by have := hd.eps_pos; positivity
  have hRpos : 0 < radiusR δ N := by linarith [hd.top]
  have hM : 2 * radiusR δ N ≤ (2:ℝ)^M * ε := by rw [hd.top]
  have hPC : PCRadial χ := ⟨hχ.smooth, hχ.range, hχ.inner, hχ.outer⟩
  have hgs : ∀ y : Pos, 2 * radiusR δ N ≤ ‖y‖ → χ (‖y‖/radiusR δ N) = 0 := by
    intro y hy
    apply hχ.outer
    exact (le_div_iff₀ hRpos).mpr hy
  have key := pc_decomp hPC hd.eps_pos hM (fun y => χ (‖y‖/radiusR δ N)) (fun y hy => hgs y hy)
    (coreForce (coreRadius δ N) σ) x
  simp only [nearForce, radialForce, nearPiece]
  exact key

end RepulsiveChaos
