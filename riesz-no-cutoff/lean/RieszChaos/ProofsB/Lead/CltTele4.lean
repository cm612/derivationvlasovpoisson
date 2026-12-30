module

public import RieszChaos.ProofsB.Lead.CltTele3

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators

namespace RieszChaos.ProofsB

universe u

variable {X : Type u} [MeasurableSpace X]

/-- Coordinate integration for complex-valued bounded measurable functions. -/
lemma clt_coord_eqC {n : ℕ} {μ : Measure X} [IsProbabilityMeasure μ] (k : Fin (n + 1))
    (F : (Fin (n + 1) → X) → ℂ) (hF : Measurable F) {C : ℝ} (hC : ∀ Z, ‖F Z‖ ≤ C) :
    ∫ Z, F Z ∂(Measure.pi fun _ : Fin (n + 1) => μ) =
      ∫ Z, (∫ x, F (Function.update Z k x) ∂μ) ∂(Measure.pi fun _ : Fin (n + 1) => μ) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hP
  set Q := Measure.pi fun _ : Fin n => μ with hQ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) k
  have hmp : MeasurePreserving e P (μ.prod Q) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k
  let c : (Fin n → X) → ℂ := fun rest =>
    ∫ x, F (Fin.insertNth (α := fun _ : Fin (n + 1) => X) k x rest) ∂μ
  have hsymm : ∀ p : X × (Fin n → X),
      e.symm p = Fin.insertNth (α := fun _ : Fin (n + 1) => X) k p.1 p.2 := fun p => rfl
  have hL : ∫ Z, F Z ∂P = ∫ rest, c rest ∂Q := by
    have h1 := hmp.integral_comp' (fun p => F (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1, integral_prod_symm]
    · rfl
    · exact clt_cint_bdd (hF.comp e.symm.measurable) (C := C) (fun p => hC _)
  have hR : ∫ Z, (∫ x, F (Function.update Z k x) ∂μ) ∂P = ∫ rest, c rest ∂Q := by
    let G : (Fin (n + 1) → X) → ℂ := fun Z => ∫ x, F (Function.update Z k x) ∂μ
    have h1 := hmp.integral_comp' (fun p => G (e.symm p))
    simp only [MeasurableEquiv.symm_apply_apply] at h1
    rw [h1]
    have hGc : ∀ p : X × (Fin n → X), G (e.symm p) = c p.2 := by
      intro p
      simp only [G, c, hsymm, Fin.update_insertNth]
    simp only [hGc]
    rw [integral_fun_snd]
    simp
  rw [hL, hR]

/-- A real function with values bounded by `C` has integral bounded by `C` on a probability space. -/
lemma clt_inner_bdd {ν : Measure X} [IsProbabilityMeasure ν] {f : X → ℝ} {C : ℝ}
    (hb : ∀ x, |f x| ≤ C) : |∫ x, f x ∂ν| ≤ C := by
  have h := norm_integral_le_of_norm_le_const (μ := ν) (f := f) (C := C)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.norm_eq_abs] at h
  simpa using h

section Step

variable {n : ℕ}

lemma cltS_nonneg (c : ℝ) (Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : 0 ≤ cltS c Vk k Z := by
  unfold cltS; split_ifs <;> norm_num

lemma cltS_le_one (c : ℝ) (Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : cltS c Vk k Z ≤ 1 := by
  unfold cltS; split_ifs <;> norm_num

lemma cltS_sq (c : ℝ) (Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (Z : Fin (n + 1) → X) : cltS c Vk k Z * cltS c Vk k Z = cltS c Vk k Z := by
  unfold cltS; split_ifs <;> norm_num

/-- The stopped conditional variance is at most `c`. -/
lemma cltVp_le {c : ℝ} (hc : 0 ≤ c) {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVnn : ∀ k Z, 0 ≤ Vk k Z) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    cltVp c Vk k Z ≤ c := by
  have hstop := (cltStop hc hVnn ((k : ℕ) + 1) k.isLt Z).1
  have hQ := cltPS_succ (cltVp c Vk) k Z
  have hnn : 0 ≤ cltPS (cltVp c Vk) (k : ℕ) Z :=
    cltPS_nonneg (fun j Z => mul_nonneg (cltS_nonneg c Vk j Z) (hVnn j Z)) _ Z
  have hV : cltVp c Vk k Z = cltS c Vk k Z * Vk k Z := rfl
  linarith

/-- Factorisation of one step of the stopped product. -/
lemma cltWf_succ (c t : ℝ) (Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (k : Fin (n + 1))
    (W : Fin (n + 1) → X) :
    cltWf c t Xf Vk ((k : ℕ) + 1) W = cltWf c t Xf Vk (k : ℕ) W *
      (Complex.exp (Complex.I * ((t * cltXp c Xf Vk k W : ℝ) : ℂ))
        * ((Real.exp (t ^ 2 * cltVp c Vk k W / 2) : ℝ) : ℂ)) := by
  unfold cltWf
  rw [cltPS_succ (cltXp c Xf Vk) k W, cltPS_succ (cltVp c Vk) k W]
  have h1 : t * (cltPS (cltXp c Xf Vk) (k : ℕ) W + cltXp c Xf Vk k W)
      = t * cltPS (cltXp c Xf Vk) (k : ℕ) W + t * cltXp c Xf Vk k W := by ring
  have h2 : t ^ 2 * (cltPS (cltVp c Vk) (k : ℕ) W + cltVp c Vk k W) / 2
      = t ^ 2 * cltPS (cltVp c Vk) (k : ℕ) W / 2 + t ^ 2 * cltVp c Vk k W / 2 := by ring
  rw [h1, h2, Complex.ofReal_add, mul_add, Complex.exp_add, Real.exp_add]
  push_cast
  ring

lemma clt_step {c t : ℝ} (hc : 0 ≤ c) {μ : Measure X} [IsProbabilityMeasure μ]
    {Xf Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hXm : ∀ k, Measurable (Xf k)) {CX : ℝ} (hCX0 : 0 ≤ CX) (hXb : ∀ k Z, |Xf k Z| ≤ CX)
    (hVm : ∀ k, Measurable (Vk k)) {CV : ℝ} (hVb : ∀ k Z, |Vk k Z| ≤ CV)
    (hVeq : ∀ k Z, Vk k Z = ∫ x, Xf k (Function.update Z k x) ^ 2 ∂μ)
    (hXc : ∀ k Z, ∫ x, Xf k (Function.update Z k x) ∂μ = 0)
    (hXlow : ∀ k j Z x, k < j → Xf k (Function.update Z j x) = Xf k Z)
    (hVlow : ∀ k j Z x, k ≤ j → Vk k (Function.update Z j x) = Vk k Z)
    (k : Fin (n + 1)) :
    ‖(∫ Z, cltWf c t Xf Vk ((k : ℕ) + 1) Z ∂(Measure.pi fun _ : Fin (n + 1) => μ))
        - ∫ Z, cltWf c t Xf Vk (k : ℕ) Z ∂(Measure.pi fun _ : Fin (n + 1) => μ)‖
      ≤ Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
        (t ^ 4 / 2 * ∫ Z, Vk k Z ^ 2 ∂(Measure.pi fun _ : Fin (n + 1) => μ)
          + 4 * |t| ^ 3 * ∫ Z, |Xf k Z| ^ 3 ∂(Measure.pi fun _ : Fin (n + 1) => μ)) := by
  set P := Measure.pi fun _ : Fin (n + 1) => μ with hPdef
  have hVnn : ∀ k Z, 0 ≤ Vk k Z := fun k Z => by
    rw [hVeq]; exact integral_nonneg fun x => sq_nonneg _
  have hSm : ∀ k, Measurable (cltS c Vk k) := fun k => by
    unfold cltS
    exact Measurable.ite (measurableSet_le (cltPS_meas _ hVm _) measurable_const)
      measurable_const measurable_const
  have hXpm : ∀ j, Measurable (cltXp c Xf Vk j) := fun j => (hSm j).mul (hXm j)
  have hVpm : ∀ j, Measurable (cltVp c Vk j) := fun j => (hSm j).mul (hVm j)
  have hWm : ∀ m, Measurable (cltWf c t Xf Vk m) := fun m => by
    unfold cltWf
    refine Measurable.mul ?_ ?_
    · exact Complex.measurable_exp.comp
        (Complex.measurable_ofReal.comp (measurable_const.mul (cltPS_meas _ hXpm m))
          |>.const_mul Complex.I)
    · exact Complex.measurable_ofReal.comp
        (Real.measurable_exp.comp ((measurable_const.mul (cltPS_meas _ hVpm m)).div_const 2))
  have hW : ∀ m, m ≤ n + 1 → ∀ Z, ‖cltWf c t Xf Vk m Z‖ ≤ Real.exp (t ^ 2 * c / 2) :=
    fun m hm Z => cltWf_norm hc t hVnn m hm Z
  have hk1 : (k : ℕ) + 1 ≤ n + 1 := k.isLt
  have hk0 : (k : ℕ) ≤ n + 1 := by omega
  have hA : Integrable (fun Z => cltWf c t Xf Vk ((k : ℕ) + 1) Z) P :=
    clt_cint_bdd (hWm _) (hW _ hk1)
  have hB : Integrable (fun Z => cltWf c t Xf Vk (k : ℕ) Z) P :=
    clt_cint_bdd (hWm _) (hW _ hk0)
  rw [← integral_sub hA hB]
  have hAB : Measurable (fun Z => cltWf c t Xf Vk ((k : ℕ) + 1) Z - cltWf c t Xf Vk (k : ℕ) Z) :=
    (hWm _).sub (hWm _)
  have hABb : ∀ Z, ‖cltWf c t Xf Vk ((k : ℕ) + 1) Z - cltWf c t Xf Vk (k : ℕ) Z‖
      ≤ Real.exp (t ^ 2 * c / 2) + Real.exp (t ^ 2 * c / 2) := fun Z =>
    (norm_sub_le _ _).trans (add_le_add (hW _ hk1 Z) (hW _ hk0 Z))
  rw [clt_coord_eqC k _ hAB hABb]
  -- the stopped variance and the inner variance integrals
  have hXpS : ∀ Z, |cltXp c Xf Vk k Z| ≤ CX := fun Z => by
    unfold cltXp
    rw [abs_mul, abs_of_nonneg (cltS_nonneg c Vk k Z)]
    have := cltS_le_one c Vk k Z
    have := hXb k Z
    nlinarith [abs_nonneg (Xf k Z), cltS_nonneg c Vk k Z]
  set T : (Fin (n + 1) → X) → ℝ := fun Z => ∫ x, |cltXp c Xf Vk k (Function.update Z k x)| ^ 3 ∂μ
    with hTdef
  have hTm : Measurable T := by
    have hF : Measurable (fun p : (Fin (n + 1) → X) × X =>
        |cltXp c Xf Vk k (Function.update p.1 k p.2)| ^ 3) :=
      ((continuous_abs.measurable.comp ((hXpm k).comp measurable_update')).pow_const 3)
    exact clt_meas_param hF
  have hTb : ∀ Z, |T Z| ≤ CX ^ 3 := fun Z => by
    apply clt_inner_bdd
    intro x
    rw [abs_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hXpS _) 3
  have hTnn : ∀ Z, 0 ≤ T Z := fun Z => integral_nonneg fun x => by positivity
  have hV2 : Integrable (fun Z => Vk k Z ^ 2) P := by
    refine clt_integrable_bdd ((hVm k).pow_const 2) (C := CV ^ 2) (fun Z => ?_)
    have := pow_le_pow_left₀ (abs_nonneg (Vk k Z)) (hVb k Z) 2
    rw [sq_abs] at this
    rw [abs_of_nonneg (sq_nonneg _)]
    exact this
  have hTi : Integrable T P := clt_integrable_bdd hTm hTb
  have hgi : Integrable (fun Z => Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
      (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z)) P :=
    ((hV2.const_mul (t ^ 4 / 2)).add (hTi.const_mul (4 * |t| ^ 3))).const_mul _
  -- pointwise bound on the inner integral
  have hpt : ∀ Z, ‖∫ x, (cltWf c t Xf Vk ((k : ℕ) + 1) (Function.update Z k x)
        - cltWf c t Xf Vk (k : ℕ) (Function.update Z k x)) ∂μ‖
      ≤ Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
        (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z) := by
    intro Z
    -- the integrand factorises
    have hfac : ∀ x, cltWf c t Xf Vk ((k : ℕ) + 1) (Function.update Z k x)
        - cltWf c t Xf Vk (k : ℕ) (Function.update Z k x)
        = cltWf c t Xf Vk (k : ℕ) Z * (Complex.exp (Complex.I
            * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ))
            * ((Real.exp (t ^ 2 * cltVp c Vk k Z / 2) : ℝ) : ℂ) - 1) := by
      intro x
      rw [cltWf_succ, cltWf_indep c t hVlow hXlow k Z x,
        cltVp_indep c hVlow k k le_rfl Z x]
      ring
    simp_rw [hfac]
    rw [integral_const_mul]
    -- the inner integral of the exponential
    have hYeq : ∀ x, cltXp c Xf Vk k (Function.update Z k x)
        = cltS c Vk k Z * Xf k (Function.update Z k x) := fun x => by
      unfold cltXp
      rw [cltS_indep c hVlow k k le_rfl Z x]
    have hYm : Measurable (fun x => cltXp c Xf Vk k (Function.update Z k x)) :=
      (hXpm k).comp (measurable_update' (a := k) |>.comp (measurable_const.prodMk measurable_id))
    have hYb : ∀ x, |cltXp c Xf Vk k (Function.update Z k x)| ≤ CX := fun x => hXpS _
    have hY0 : ∫ x, cltXp c Xf Vk k (Function.update Z k x) ∂μ = 0 := by
      simp_rw [hYeq]
      rw [integral_const_mul, hXc k Z, mul_zero]
    have hYs : ∫ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2 ∂μ = cltVp c Vk k Z := by
      have hsq : ∀ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2
          = (cltS c Vk k Z * cltS c Vk k Z) * Xf k (Function.update Z k x) ^ 2 := fun x => by
        rw [hYeq]; ring
      simp_rw [hsq]
      rw [integral_const_mul, ← hVeq k Z, cltS_sq]
      rfl
    have hEm : Measurable (fun x => Complex.exp (Complex.I
        * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ))) :=
      Complex.measurable_exp.comp
        (measurable_const.mul (Complex.measurable_ofReal.comp (measurable_const.mul hYm)))
    have hEi : Integrable (fun x => Complex.exp (Complex.I
        * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ))) μ := by
      refine clt_cint_bdd hEm (C := 1) (fun x => ?_)
      rw [Complex.norm_exp]
      simp
    have hint_eq : ∫ x, (Complex.exp (Complex.I
        * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ))
        * ((Real.exp (t ^ 2 * cltVp c Vk k Z / 2) : ℝ) : ℂ) - 1) ∂μ
        = (∫ x, Complex.exp (Complex.I
          * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ)) ∂μ)
          * ((Real.exp (t ^ 2 * cltVp c Vk k Z / 2) : ℝ) : ℂ) - 1 := by
      rw [integral_sub (hEi.mul_const _) (integrable_const _), integral_mul_const, integral_const]
      simp
    rw [hint_eq]
    have hfib : ‖(∫ x, Complex.exp (Complex.I
          * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ)) ∂μ)
          * ((Real.exp (t ^ 2 * (∫ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2 ∂μ) / 2) : ℝ) : ℂ)
          - 1‖
        ≤ 2 * Real.exp (t ^ 2 * (∫ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2 ∂μ) / 2)
            * (t ^ 2 * (∫ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2 ∂μ) / 2) ^ 2
          + 4 * Real.exp (t ^ 2 * (∫ x, cltXp c Xf Vk k (Function.update Z k x) ^ 2 ∂μ) / 2)
            * |t| ^ 3 * ∫ x, |cltXp c Xf Vk k (Function.update Z k x)| ^ 3 ∂μ :=
      clt_fiber hYm hCX0 hYb hY0 t
    rw [hYs] at hfib
    obtain ⟨a, ha⟩ : ∃ a, a = t ^ 2 * cltVp c Vk k Z / 2 := ⟨_, rfl⟩
    rw [← ha] at hfib
    have hTZ : ∫ x, |cltXp c Xf Vk k (Function.update Z k x)| ^ 3 ∂μ = T Z := rfl
    rw [hTZ] at hfib
    have hVp0 : 0 ≤ cltVp c Vk k Z := mul_nonneg (cltS_nonneg c Vk k Z) (hVnn k Z)
    have hVpV : cltVp c Vk k Z ≤ Vk k Z := by
      unfold cltVp
      exact mul_le_of_le_one_left (hVnn k Z) (cltS_le_one c Vk k Z)
    have hVpc : cltVp c Vk k Z ≤ c := cltVp_le hc hVnn k Z
    have ha0 : 0 ≤ a := by rw [ha]; positivity
    have hac : a ≤ t ^ 2 * c / 2 := by
      rw [ha]
      apply div_le_div_of_nonneg_right _ (by norm_num)
      exact mul_le_mul_of_nonneg_left hVpc (sq_nonneg t)
    have hexpa : Real.exp a ≤ Real.exp (t ^ 2 * c / 2) := Real.exp_le_exp.mpr hac
    have ha2 : a ^ 2 ≤ t ^ 4 / 4 * Vk k Z ^ 2 := by
      have hsq : cltVp c Vk k Z ^ 2 ≤ Vk k Z ^ 2 := pow_le_pow_left₀ hVp0 hVpV 2
      rw [ha]
      calc (t ^ 2 * cltVp c Vk k Z / 2) ^ 2 = t ^ 4 / 4 * cltVp c Vk k Z ^ 2 := by ring
        _ ≤ t ^ 4 / 4 * Vk k Z ^ 2 := mul_le_mul_of_nonneg_left hsq (by positivity)
    have hB0 := hW (k : ℕ) hk0 Z
    have hTnZ : 0 ≤ T Z := hTnn Z
    have hEc : 0 ≤ Real.exp (t ^ 2 * c / 2) := (Real.exp_pos _).le
    have hin : 2 * Real.exp a * a ^ 2 + 4 * Real.exp a * |t| ^ 3 * T Z
        ≤ Real.exp (t ^ 2 * c / 2) * (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z) := by
      have h1 : 2 * Real.exp a * a ^ 2 ≤ 2 * Real.exp (t ^ 2 * c / 2) * a ^ 2 := by
        have := mul_le_mul_of_nonneg_right hexpa (sq_nonneg a)
        nlinarith
      have h2 : 2 * Real.exp (t ^ 2 * c / 2) * a ^ 2
          ≤ 2 * Real.exp (t ^ 2 * c / 2) * (t ^ 4 / 4 * Vk k Z ^ 2) :=
        mul_le_mul_of_nonneg_left ha2 (by positivity)
      have h3 : 4 * Real.exp a * |t| ^ 3 * T Z ≤ 4 * Real.exp (t ^ 2 * c / 2) * |t| ^ 3 * T Z := by
        have := mul_le_mul_of_nonneg_right hexpa (mul_nonneg (by positivity : (0:ℝ) ≤ 4 * |t| ^ 3) hTnZ)
        nlinarith
      have e : Real.exp (t ^ 2 * c / 2) * (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z)
          = 2 * Real.exp (t ^ 2 * c / 2) * (t ^ 4 / 4 * Vk k Z ^ 2)
            + 4 * Real.exp (t ^ 2 * c / 2) * |t| ^ 3 * T Z := by ring
      rw [e]
      linarith
    rw [norm_mul, ← ha]
    calc ‖cltWf c t Xf Vk (k : ℕ) Z‖ * ‖(∫ x, Complex.exp (Complex.I
          * ((t * cltXp c Xf Vk k (Function.update Z k x) : ℝ) : ℂ)) ∂μ)
          * ((Real.exp a : ℝ) : ℂ) - 1‖
        ≤ Real.exp (t ^ 2 * c / 2) * (2 * Real.exp a * a ^ 2 + 4 * Real.exp a * |t| ^ 3 * T Z) :=
          mul_le_mul hB0 hfib (norm_nonneg _) hEc
      _ ≤ Real.exp (t ^ 2 * c / 2) * (Real.exp (t ^ 2 * c / 2)
            * (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z)) :=
          mul_le_mul_of_nonneg_left hin hEc
      _ = Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2)
            * (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z) := by ring
  -- integrate over the remaining coordinates
  have hTX : ∫ Z, |cltXp c Xf Vk k Z| ^ 3 ∂P ≤ ∫ Z, |Xf k Z| ^ 3 ∂P := by
    have hXle : ∀ Z, |cltXp c Xf Vk k Z| ≤ |Xf k Z| := fun Z => by
      unfold cltXp
      rw [abs_mul, abs_of_nonneg (cltS_nonneg c Vk k Z)]
      exact mul_le_of_le_one_left (abs_nonneg _) (cltS_le_one c Vk k Z)
    have hi1 : Integrable (fun Z => |cltXp c Xf Vk k Z| ^ 3) P := by
      refine clt_integrable_bdd ((continuous_abs.measurable.comp (hXpm k)).pow_const 3)
        (C := CX ^ 3) (fun Z => ?_)
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hXpS Z) 3
    have hi2 : Integrable (fun Z => |Xf k Z| ^ 3) P := by
      refine clt_integrable_bdd ((continuous_abs.measurable.comp (hXm k)).pow_const 3)
        (C := CX ^ 3) (fun Z => ?_)
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hXb k Z) 3
    exact integral_mono hi1 hi2 (fun Z => pow_le_pow_left₀ (abs_nonneg _) (hXle Z) 3)
  have hTeq : ∫ Z, T Z ∂P = ∫ Z, |cltXp c Xf Vk k Z| ^ 3 ∂P := by
    refine (clt_coord_eq k (fun Z => |cltXp c Xf Vk k Z| ^ 3) ?_ (C := CX ^ 3) ?_).symm
    · exact (continuous_abs.measurable.comp (hXpm k)).pow_const 3
    · intro Z
      rw [abs_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hXpS Z) 3
  -- the final estimate
  calc ‖∫ Z, ∫ x, (cltWf c t Xf Vk ((k : ℕ) + 1) (Function.update Z k x)
        - cltWf c t Xf Vk (k : ℕ) (Function.update Z k x)) ∂μ ∂P‖
      ≤ ∫ Z, Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
          (t ^ 4 / 2 * Vk k Z ^ 2 + 4 * |t| ^ 3 * T Z) ∂P :=
        norm_integral_le_of_norm_le hgi (ae_of_all _ hpt)
    _ = Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
          (t ^ 4 / 2 * ∫ Z, Vk k Z ^ 2 ∂P + 4 * |t| ^ 3 * ∫ Z, T Z ∂P) := by
        rw [integral_const_mul, integral_add (hV2.const_mul _) (hTi.const_mul _),
          integral_const_mul, integral_const_mul]
    _ ≤ Real.exp (t ^ 2 * c / 2) * Real.exp (t ^ 2 * c / 2) *
          (t ^ 4 / 2 * ∫ Z, Vk k Z ^ 2 ∂P + 4 * |t| ^ 3 * ∫ Z, |Xf k Z| ^ 3 ∂P) := by
        rw [hTeq]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine add_le_add le_rfl ?_
        exact mul_le_mul_of_nonneg_left hTX (by positivity)

end Step

end RieszChaos.ProofsB
