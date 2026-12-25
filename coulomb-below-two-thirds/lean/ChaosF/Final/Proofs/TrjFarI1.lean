module

public import ChaosF.Setting.Basic
public import ChaosF.Section2.Proofs.ExtNorms

/-! # Part F, `trj_far`: time modulus of the mean field (prefix `tri_`)

`E f s x - E f t x = ∫ (ρ_s - ρ_t)(y) K(x - y) dy`, and `|ρ_s(y) - ρ_t(y)| ≤ C |s-t| e^{-c‖y‖/2}`
from the transport equation `∂_t f = -∇_z f · (v, E)` (`ChaosData.equation`) with the density
bounds of `ChaosData.density_derivatives` and the bound on `E`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- Constant of the time derivative bound `|∂_t f| ≤ K e^{-(c/2)(‖y‖+‖v‖)}`. -/
noncomputable def triK (Cf cf : ℝ) : ℝ := Cf * (2 / cf + Cf)

/-- `∫ e^{-(c/2)‖v‖} dv`. -/
noncomputable def triI2 (cf : ℝ) : ℝ := ∫ v : ChaosF.Pos, Real.exp (-((cf / 2) * ‖v‖))

/-- `∫ e^{-(c/2)‖y‖} dy`. -/
noncomputable def triI3 (cf : ℝ) : ℝ := ∫ y : ChaosF.Pos, Real.exp (-((cf / 2) * ‖y‖))

/-- `∫ g₁` with `g₁(z) = 1{‖z‖ ≤ 1} ‖z‖⁻²`. -/
noncomputable def triI1 : ℝ := ∫ z : ChaosF.Pos, (if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0)

lemma tri_mem {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {u : ℝ} (hu : u ∈ Icc 0 T) : u ∈ ChaosF.paddedWindow T pad :=
  ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.pad_pos]⟩

lemma tri_hasDeriv {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {u : ℝ} (hu : u ∈ ChaosF.paddedWindow T pad) (z : ChaosF.Phase) :
    HasDerivAt (fun s => f s z) (-(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1)) u := by
  have hopen : IsOpen (ChaosF.paddedWindow T pad ×ˢ (univ : Set ChaosF.Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hdiff : DifferentiableAt ℝ (fun p : ℝ × ChaosF.Phase => f p.1 p.2) (u, z) :=
    (hf.smooth.contDiffAt (hopen.mem_nhds ⟨hu, mem_univ z⟩)).differentiableAt (by simp)
  have hline : HasDerivAt (fun s => f s z)
      (fderiv ℝ (fun p : ℝ × ChaosF.Phase => f p.1 p.2) (u, z) (1, 0)) u := by
    have hg : HasDerivAt (fun s : ℝ => (s, z)) ((1 : ℝ), (0 : ChaosF.Phase)) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u z)
    exact hdiff.hasFDerivAt.comp_hasDerivAt u hg
  have hgz : HasFDerivAt (fun w : ChaosF.Phase => (u, w))
      ((0 : ChaosF.Phase →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ChaosF.Phase)) z :=
    (hasFDerivAt_const u z).prodMk (hasFDerivAt_id z)
  have hcomp := hdiff.hasFDerivAt.comp z hgz
  have hkey : ∀ w : ChaosF.Phase, fderiv ℝ (f u) z w =
      fderiv ℝ (fun p : ℝ × ChaosF.Phase => f p.1 p.2) (u, z) (0, w) := by
    intro w
    have h1 : fderiv ℝ (f u) z =
        fderiv ℝ ((fun p : ℝ × ChaosF.Phase => f p.1 p.2) ∘ fun w : ChaosF.Phase => (u, w)) z := rfl
    rw [h1, hcomp.fderiv]
    simp
  have hsplit : ((1 : ℝ), (z.2, ChaosF.E f u z.1)) =
      ((1 : ℝ), (0 : ChaosF.Phase)) + ((0 : ℝ), (z.2, ChaosF.E f u z.1)) := by
    simp
  have heq := hf.equation u hu z
  rw [hsplit, map_add, ← hkey] at heq
  have hval : fderiv ℝ (fun p : ℝ × ChaosF.Phase => f p.1 p.2) (u, z) (1, 0) =
      -(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1) := by
    linarith
  rw [hval] at hline
  exact hline

lemma tri_deriv_bd {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {u : ℝ} (hu : u ∈ ChaosF.paddedWindow T pad) (z : ChaosF.Phase) :
    ‖(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1)‖ ≤
      Cf * Real.exp (-cf * (‖z.1‖ + ‖z.2‖)) * (‖z.2‖ + Cf) := by
  have hE : ‖ChaosF.E f u z.1‖ ≤ Cf := by
    have h := hf.field_score_derivatives u hu (z.1, z.2) 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero] at h
    exact le_trans (le_add_of_nonneg_right (norm_nonneg _)) h
  have h1 := hf.density_derivatives u hu z 1 (by norm_num)
  rw [norm_iteratedFDeriv_one] at h1
  have hp : ‖((z.2, ChaosF.E f u z.1) : ChaosF.Phase)‖ ≤ ‖z.2‖ + Cf := by
    rw [Prod.norm_def]
    show max ‖z.2‖ ‖ChaosF.E f u z.1‖ ≤ ‖z.2‖ + Cf
    exact max_le (le_add_of_nonneg_right hf.C_pos.le) (hE.trans (le_add_of_nonneg_left (norm_nonneg _)))
  calc ‖(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1)‖
      ≤ ‖fderiv ℝ (f u) z‖ * ‖((z.2, ChaosF.E f u z.1) : ChaosF.Phase)‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ (Cf * Real.exp (-cf * (‖z.1‖ + ‖z.2‖))) * (‖z.2‖ + Cf) :=
        mul_le_mul h1 hp (norm_nonneg _) (by have := hf.C_pos; positivity)
    _ = Cf * Real.exp (-cf * (‖z.1‖ + ‖z.2‖)) * (‖z.2‖ + Cf) := rfl

lemma tri_deriv_decay {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {u : ℝ} (hu : u ∈ ChaosF.paddedWindow T pad) (z : ChaosF.Phase) :
    ‖(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1)‖ ≤
      triK Cf cf * Real.exp (-((cf / 2) * (‖z.1‖ + ‖z.2‖))) := by
  have hc := hf.c_pos
  have hC := hf.C_pos
  refine (tri_deriv_bd hf hu z).trans ?_
  set s : ℝ := ‖z.1‖ + ‖z.2‖ with hs
  have hs0 : 0 ≤ s := by positivity
  have hx : (cf / 2) * s ≤ Real.exp ((cf / 2) * s) := by
    linarith [Real.add_one_le_exp ((cf / 2) * s)]
  have hsx : s * Real.exp (-((cf / 2) * s)) ≤ 2 / cf := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    have e1 : 2 / cf * ((cf / 2) * s) = s := by field_simp
    calc s = 2 / cf * ((cf / 2) * s) := e1.symm
      _ ≤ 2 / cf * Real.exp ((cf / 2) * s) := mul_le_mul_of_nonneg_left hx (by positivity)
  set E₁ : ℝ := Real.exp (-((cf / 2) * s)) with hE₁
  have hE₁0 : 0 ≤ E₁ := (Real.exp_pos _).le
  have hE₁le : E₁ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  have hE2 : Real.exp (-cf * s) = E₁ * E₁ := by
    rw [hE₁, ← Real.exp_add]; ring_nf
  have hsE : (s + Cf) * E₁ ≤ 2 / cf + Cf := by
    have h1 : Cf * E₁ ≤ Cf := mul_le_of_le_one_right hC.le hE₁le
    have h2 := add_le_add hsx h1
    linarith [show (s + Cf) * E₁ = s * E₁ + Cf * E₁ by ring]
  have hvs : ‖z.2‖ + Cf ≤ s + Cf := by linarith [norm_nonneg z.1]
  calc Cf * Real.exp (-cf * s) * (‖z.2‖ + Cf)
      ≤ Cf * Real.exp (-cf * s) * (s + Cf) :=
        mul_le_mul_of_nonneg_left hvs (by positivity)
    _ = Cf * E₁ * ((s + Cf) * E₁) := by rw [hE2]; ring
    _ ≤ Cf * E₁ * (2 / cf + Cf) := mul_le_mul_of_nonneg_left hsE (by positivity)
    _ = triK Cf cf * E₁ := by unfold triK; ring

lemma tri_time_pt {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (z : ChaosF.Phase) :
    ‖f s z - f t z‖ ≤ triK Cf cf * Real.exp (-((cf / 2) * (‖z.1‖ + ‖z.2‖))) * |s - t| := by
  have key := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u => f u z) (f' := fun u => -(fderiv ℝ (f u) z) (z.2, ChaosF.E f u z.1))
    (s := Icc 0 T) (x := t) (y := s)
    (C := triK Cf cf * Real.exp (-((cf / 2) * (‖z.1‖ + ‖z.2‖))))
    (fun x hx => (tri_hasDeriv hf (tri_mem hf hx) z).hasDerivWithinAt)
    (fun x hx => by rw [norm_neg]; exact tri_deriv_decay hf (tri_mem hf hx) z)
    (convex_Icc 0 T) ht hs
  rw [Real.norm_eq_abs] at key
  exact key

lemma tri_normK (z : ChaosF.Pos) :
    ‖CoulombCutoff.coulombKernel 1 z‖ ≤ (if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0) + 1 := by
  by_cases hz : z = 0
  · subst hz; simp [CoulombCutoff.coulombKernel]
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz
  have hK : ‖CoulombCutoff.coulombKernel 1 z‖ = (‖z‖ ^ 2)⁻¹ := by
    unfold CoulombCutoff.coulombKernel
    rw [norm_smul, one_mul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    field_simp
  rw [hK]
  by_cases h1 : ‖z‖ ≤ 1
  · rw [if_pos h1]; linarith
  · rw [if_neg h1]
    have h2 : 1 ≤ ‖z‖ ^ 2 := by nlinarith [not_le.1 h1]
    have h3 := inv_le_one_of_one_le₀ h2
    linarith

lemma tri_kint (g : ChaosF.Pos → ℝ) (hg : Integrable g) (A : ℝ) (hA : ∀ y, |g y| ≤ A)
    (x : ChaosF.Pos) :
    Integrable (fun y => g y • CoulombCutoff.coulombKernel 1 (x - y)) := by
  have hKm : Measurable (fun z : ChaosF.Pos => CoulombCutoff.coulombKernel 1 z) := by
    unfold CoulombCutoff.coulombKernel
    exact (measurable_const.mul (measurable_norm.pow_const 3).inv).smul measurable_id
  refine Integrable.mono' ((((RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left x).const_mul A).add hg.norm)
    (hg.1.smul (hKm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun y => ?_)
  have hA' : ‖g y‖ ≤ A := by rw [Real.norm_eq_abs] at *; exact hA y
  have hw := tri_normK (x - y)
  have hG0 : 0 ≤ (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) := by split_ifs <;> positivity
  rw [norm_smul]
  calc ‖g y‖ * ‖CoulombCutoff.coulombKernel 1 (x - y)‖
      ≤ ‖g y‖ * ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + 1) :=
        mul_le_mul_of_nonneg_left hw (norm_nonneg _)
    _ = ‖g y‖ * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + ‖g y‖ := by ring
    _ ≤ A * (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + ‖g y‖ := by
        nlinarith [mul_le_mul_of_nonneg_right hA' hG0]

lemma tri_rho_diff {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (y : ChaosF.Pos) :
    ‖(∫ v, f s (y, v)) - ∫ v, f t (y, v)‖ ≤
      triK Cf cf * triI2 cf * |s - t| * Real.exp (-((cf / 2) * ‖y‖)) := by
  have hc := hf.c_pos
  have hint : ∀ r ∈ Icc 0 T, Integrable (fun v => f r (y, v)) := fun r hr =>
    (RepulsiveChaos.repulsive_density_bounds hf.toRepulsive (tri_mem hf hr)).2.2.1 y
  rw [← integral_sub (hint s hs) (hint t ht)]
  have hg : Integrable (fun v : ChaosF.Pos =>
      (triK Cf cf * |s - t| * Real.exp (-((cf / 2) * ‖y‖))) * Real.exp (-((cf / 2) * ‖v‖))) :=
    (CoulombCutoff.integrable_exp_neg_const_mul_norm (half_pos hc)).const_mul _
  refine (norm_integral_le_of_norm_le hg (Filter.Eventually.of_forall fun v => ?_)).trans
    (le_of_eq ?_)
  · have h := tri_time_pt hf hs ht (y, v)
    dsimp only at h
    refine (h.trans (le_of_eq ?_))
    rw [show -((cf / 2) * (‖y‖ + ‖v‖)) = -((cf / 2) * ‖y‖) + -((cf / 2) * ‖v‖) by ring,
      Real.exp_add]
    ring
  · rw [integral_const_mul]
    unfold triI2
    ring

lemma triK_nonneg {Cf cf : ℝ} (hC : 0 < Cf) (hc : 0 < cf) : 0 ≤ triK Cf cf := by
  unfold triK; positivity

lemma triI2_nonneg (cf : ℝ) : 0 ≤ triI2 cf :=
  integral_nonneg fun v => (Real.exp_pos _).le

lemma tri_E_eq {f : ℝ → ChaosF.Phase → ℝ} (t : ℝ) (x : ChaosF.Pos) :
    ChaosF.E f t x = ∫ y : ChaosF.Pos, (∫ v, f t (y, v)) • CoulombCutoff.coulombKernel 1 (x - y) :=
  rfl

lemma tri_E_diff {T pad Cf cf : ℝ} {f : ℝ → ChaosF.Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T) (x : ChaosF.Pos) :
    ‖ChaosF.E f s x - ChaosF.E f t x‖ ≤ triK Cf cf * triI2 cf * (triI1 + triI3 cf) * |s - t| := by
  have hc := hf.c_pos
  have hC := hf.C_pos
  have hrint : ∀ r ∈ Icc 0 T, Integrable (fun y : ChaosF.Pos => ∫ v, f r (y, v)) := fun r hr =>
    (hf.probability r (tri_mem hf hr)).1.integral_prod_left
  have hρb : ∀ r ∈ Icc 0 T, ∀ y : ChaosF.Pos,
      |∫ v, f r (y, v)| ≤ Cf * ∫ v : ChaosF.Pos, Real.exp (-(cf * ‖v‖)) := by
    intro r hr y
    have h := (RepulsiveChaos.repulsive_density_bounds hf.toRepulsive (tri_mem hf hr)).2.2.2 y
    rw [abs_of_nonneg (show 0 ≤ ∫ v, f r (y, v) from h.1)]
    exact h.2
  have hI : ∀ r ∈ Icc 0 T, ∀ x : ChaosF.Pos,
      Integrable (fun y : ChaosF.Pos => (∫ v, f r (y, v)) • CoulombCutoff.coulombKernel 1 (x - y)) :=
    fun r hr x => tri_kint _ (hrint r hr) (Cf * ∫ v : ChaosF.Pos, Real.exp (-(cf * ‖v‖))) (fun y => hρb r hr y) x
  rw [tri_E_eq s x, tri_E_eq t x, ← integral_sub (hI s hs x) (hI t ht x)]
  have hexp : Integrable (fun y : ChaosF.Pos => Real.exp (-((cf / 2) * ‖y‖))) :=
    CoulombCutoff.integrable_exp_neg_const_mul_norm (half_pos hc)
  have hΦ : Integrable (fun y : ChaosF.Pos => (triK Cf cf * triI2 cf * |s - t|) *
      ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + Real.exp (-((cf / 2) * ‖y‖)))) :=
    ((((RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left x).add hexp).const_mul _)
  have hK0 := triK_nonneg hC hc
  have hI20 := triI2_nonneg cf
  have ha : 0 ≤ triK Cf cf * triI2 cf * |s - t| := mul_nonneg (mul_nonneg hK0 hI20) (abs_nonneg _)
  refine (norm_integral_le_of_norm_le hΦ (Filter.Eventually.of_forall fun y => ?_)).trans
    (le_of_eq ?_)
  · rw [← sub_smul, norm_smul]
    have hr := tri_rho_diff hf hs ht y
    have hw := tri_normK (x - y)
    have hG0 : 0 ≤ (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) := by split_ifs <;> positivity
    have he0 : 0 ≤ Real.exp (-((cf / 2) * ‖y‖)) := (Real.exp_pos _).le
    have he1 : Real.exp (-((cf / 2) * ‖y‖)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg y])
    calc ‖(∫ v, f s (y, v)) - ∫ v, f t (y, v)‖ * ‖CoulombCutoff.coulombKernel 1 (x - y)‖
        ≤ (triK Cf cf * triI2 cf * |s - t| * Real.exp (-((cf / 2) * ‖y‖))) *
            ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + 1) :=
          mul_le_mul hr hw (norm_nonneg _) (mul_nonneg ha he0)
      _ ≤ (triK Cf cf * triI2 cf * |s - t|) *
            ((if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) + Real.exp (-((cf / 2) * ‖y‖))) := by
          have hfin : 0 ≤ (triK Cf cf * triI2 cf * |s - t|) *
              (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) * (1 - Real.exp (-((cf / 2) * ‖y‖))) :=
            mul_nonneg (mul_nonneg ha hG0) (by linarith)
          nlinarith [hfin]
  · have hG : ∫ y : ChaosF.Pos, (if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0) = triI1 := by
      unfold triI1
      exact integral_sub_left_eq_self (fun z : ChaosF.Pos => if ‖z‖ ≤ 1 then (‖z‖ ^ 2)⁻¹ else 0) volume x
    rw [integral_const_mul, integral_add ((RepulsiveChaos.integrable_inv_sq_ball 1).comp_sub_left x) hexp,
      hG]
    unfold triI3
    ring

theorem tri_E_time (T pad Cf cf : ℝ) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → ChaosF.Phase → ℝ,
    ChaosData T pad Cf cf f → ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x : ChaosF.Pos,
      ‖ChaosF.E f s x - ChaosF.E f t x‖ ≤ C * |s - t| := by
  refine ⟨|triK Cf cf * triI2 cf * (triI1 + triI3 cf)| + 1, by positivity, fun f hf s hs t ht x => ?_⟩
  have h := tri_E_diff hf hs ht x
  have h2 : triK Cf cf * triI2 cf * (triI1 + triI3 cf) * |s - t| ≤
      (|triK Cf cf * triI2 cf * (triI1 + triI3 cf)| + 1) * |s - t| :=
    mul_le_mul_of_nonneg_right (by linarith [le_abs_self (triK Cf cf * triI2 cf * (triI1 + triI3 cf))])
      (abs_nonneg _)
  calc ‖ChaosF.E f s x - ChaosF.E f t x‖ ≤ triK Cf cf * triI2 cf * (triI1 + triI3 cf) * |s - t| := h
    _ ≤ _ := h2

end ChaosF.Proofs
