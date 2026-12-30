module

public import RieszChaos.ProofsB.Lead.CltMain1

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

section Pointwise

variable {n : ℕ}

lemma clt_ps_full (F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ) (Z : Fin (n + 1) → X) :
    cltPS F (n + 1) Z = ∑ j : Fin (n + 1), F j Z := by
  unfold cltPS
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [Fin.is_lt j]

lemma clt_ps_le_sum {F : Fin (n + 1) → (Fin (n + 1) → X) → ℝ} (hF : ∀ j Z, 0 ≤ F j Z)
    (m : ℕ) (Z : Fin (n + 1) → X) : cltPS F m Z ≤ ∑ j : Fin (n + 1), F j Z := by
  unfold cltPS
  refine Finset.sum_le_sum fun j _ => ?_
  split_ifs
  · exact le_refl _
  · exact hF j Z

lemma clt_vk_nonneg {μ : Measure X} (H : X → X → ℝ) (k : Fin (n + 1)) (Z : Fin (n + 1) → X) :
    0 ≤ cltVk μ H k Z :=
  integral_nonneg fun x => sq_nonneg _

lemma clt_S_one {c : ℝ} {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVnn : ∀ k Z, 0 ≤ Vk k Z) (k : Fin (n + 1)) (Z : Fin (n + 1) → X)
    (h : ∑ j : Fin (n + 1), Vk j Z ≤ c) : cltS c Vk k Z = 1 := by
  unfold cltS
  rw [if_pos]
  exact le_trans (clt_ps_le_sum hVnn _ Z) h

lemma clt_S_meas {c : ℝ} {Vk : Fin (n + 1) → (Fin (n + 1) → X) → ℝ}
    (hVm : ∀ k, Measurable (Vk k)) (k : Fin (n + 1)) : Measurable (cltS c Vk k) := by
  unfold cltS
  exact Measurable.ite (measurableSet_le (cltPS_meas _ hVm _) measurable_const)
    measurable_const measurable_const

/-- Pointwise: the exponential of the full pair statistic and of its stopped version. -/
lemma clt_pw_full {μ : Measure X} [IsProbabilityMeasure μ] {H : X → X → ℝ} {v : ℝ} (t : ℝ)
    (Z : Fin (n + 1) → X) :
    ‖Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ))
        - Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
            cltXp (v / 2 + 1) (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ))‖
      ≤ 2 * (∑ k : Fin (n + 1), cltVk μ H k Z - v / 2) ^ 2 := by
  set Vt := ∑ k : Fin (n + 1), cltVk μ H k Z with hVt
  by_cases h : Vt ≤ v / 2 + 1
  · have hS : ∀ k : Fin (n + 1), cltXp (v / 2 + 1) (cltXk H) (cltVk μ H) k Z = cltXk H k Z := by
      intro k
      unfold cltXp
      rw [clt_S_one (c := v / 2 + 1) (fun k Z => clt_vk_nonneg (μ := μ) H k Z) k Z h, one_mul]
    simp only [hS, sub_self, norm_zero]
    positivity
  · push_neg at h
    have hn : ∀ x : ℝ, ‖Complex.exp (Complex.I * ((x : ℝ) : ℂ))‖ = 1 := fun x => by
      rw [Complex.norm_exp]
      simp
    have h1 := norm_sub_le (Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1), cltXk H k Z : ℝ) : ℂ)))
      (Complex.exp (Complex.I * ((t * ∑ k : Fin (n + 1),
            cltXp (v / 2 + 1) (cltXk H) (cltVk μ H) k Z : ℝ) : ℂ)))
    rw [hn, hn] at h1
    have hsq : 1 ≤ (Vt - v / 2) ^ 2 := by
      have : 1 ≤ Vt - v / 2 := by linarith
      nlinarith
    linarith

end Pointwise

/-- `e^{-x}` is `1`-Lipschitz on `[0, ∞)`. -/
lemma clt_exp_neg_lip {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have key : ∀ x y : ℝ, 0 ≤ x → x ≤ y →
      0 ≤ Real.exp (-x) - Real.exp (-y) ∧ Real.exp (-x) - Real.exp (-y) ≤ y - x := by
    intro x y hx hxy
    have h1 : Real.exp (-y) = Real.exp (-x) * Real.exp (x - y) := by
      rw [← Real.exp_add]; ring_nf
    have h2 : 1 + (x - y) ≤ Real.exp (x - y) := by linarith [Real.add_one_le_exp (x - y)]
    have hex : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hpos : 0 < Real.exp (-x) := Real.exp_pos _
    constructor
    · have : Real.exp (-y) ≤ Real.exp (-x) := Real.exp_le_exp.mpr (by linarith)
      linarith
    · rw [h1]
      nlinarith
  rcases le_total a b with h | h
  · obtain ⟨h1, h2⟩ := key a b ha h
    rw [abs_of_nonneg h1, abs_of_nonpos (show a - b ≤ 0 by linarith)]
    linarith
  · obtain ⟨h1, h2⟩ := key b a hb h
    rw [abs_sub_comm (Real.exp (-a)), abs_of_nonneg h1,
      abs_of_nonneg (show (0 : ℝ) ≤ a - b by linarith)]
    exact h2

/-- Abstract comparison: the exponential of the stopped sum against its limit, through the
telescoping product `W` and the stopped variance `Q`. -/
lemma clt_exp_lip_abs {Y : Type u} [MeasurableSpace Y] {P : Measure Y} [IsProbabilityMeasure P]
    {E W : Y → ℂ} {Q : Y → ℝ} {t v K : ℝ} (hv : 0 ≤ v) (hK : 0 ≤ K)
    (hE : Measurable E) (hEb : ∀ y, ‖E y‖ ≤ 1)
    (hW : Measurable W) (hWb : ∀ y, ‖W y‖ ≤ K)
    (hQm : Measurable Q) (hQ0 : ∀ y, 0 ≤ Q y) (hQc : ∀ y, Q y ≤ v / 2 + 1)
    (hWE : ∀ y, W y * ((Real.exp (-(t ^ 2 * Q y / 2)) : ℝ) : ℂ) = E y) :
    ‖(∫ y, E y ∂P) - ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ)‖
      ≤ K * (t ^ 2 / 2 * ∫ y, |Q y - v / 2| ∂P) + ‖(∫ y, W y ∂P) - 1‖ := by
  set ev : ℂ := ((Real.exp (-(t ^ 2 * v / 4)) : ℝ) : ℂ) with hev
  set d : Y → ℂ := fun y => ((Real.exp (-(t ^ 2 * Q y / 2)) : ℝ) : ℂ) - ev with hd
  have hdm : Measurable d := by
    refine Measurable.sub ?_ measurable_const
    exact Complex.measurable_ofReal.comp (Real.measurable_exp.comp
      (((measurable_const.mul hQm).div_const 2).neg))
  have hsplit_pt : ∀ y, E y = W y * d y + ev * (W y - 1) + ev := by
    intro y
    simp only [hd]
    linear_combination (-1 : ℂ) * hWE y
  have hdb : ∀ y, ‖d y‖ ≤ t ^ 2 / 2 * |Q y - v / 2| := by
    intro y
    have hlip := clt_exp_neg_lip (a := t ^ 2 * Q y / 2) (b := t ^ 2 * v / 4)
      (by have := hQ0 y; positivity) (by positivity)
    have e1 : ‖d y‖ = |Real.exp (-(t ^ 2 * Q y / 2)) - Real.exp (-(t ^ 2 * v / 4))| := by
      simp only [hd, hev]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have e2 : |t ^ 2 * Q y / 2 - t ^ 2 * v / 4| = t ^ 2 / 2 * |Q y - v / 2| := by
      rw [show t ^ 2 * Q y / 2 - t ^ 2 * v / 4 = t ^ 2 / 2 * (Q y - v / 2) by ring,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ t ^ 2 / 2)]
    rw [e1]
    linarith [hlip, e2]
  have hWd : ∀ y, ‖W y * d y‖ ≤ K * (t ^ 2 / 2 * |Q y - v / 2|) := by
    intro y
    rw [norm_mul]
    exact mul_le_mul (hWb y) (hdb y) (norm_nonneg _) hK
  have hQb : ∀ y, |Q y - v / 2| ≤ v / 2 + 1 := fun y =>
    abs_le.mpr ⟨by linarith [hQ0 y], by linarith [hQc y]⟩
  have hQint : Integrable (fun y => |Q y - v / 2|) P :=
    clt_integrable_bdd (continuous_abs.measurable.comp (hQm.sub measurable_const))
      (fun y => by rw [abs_abs]; exact hQb y)
  have hWdm : Measurable (fun y => W y * d y) := hW.mul hdm
  have hWdi : Integrable (fun y => W y * d y) P :=
    clt_cint_bdd hWdm (C := K * (t ^ 2 / 2 * (v / 2 + 1))) (fun y => (hWd y).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hQb y) (by positivity)) hK))
  have hWi : Integrable W P := clt_cint_bdd hW hWb
  have hEi : Integrable E P := clt_cint_bdd hE hEb
  have hBi : Integrable (fun y => ev * (W y - 1)) P := (hWi.sub (integrable_const 1)).const_mul ev
  have hA : Integrable (fun y => W y * d y + ev * (W y - 1)) P := hWdi.add hBi
  have hev1 : ‖ev‖ ≤ 1 := by
    rw [hev, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg t])
  have hint : (∫ y, E y ∂P) - ev
      = (∫ y, W y * d y ∂P) + ev * ((∫ y, W y ∂P) - 1) := by
    simp_rw [hsplit_pt]
    rw [integral_add hA (integrable_const ev), integral_add hWdi hBi, integral_const_mul,
      integral_sub hWi (integrable_const 1), integral_const]
    simp
  have hgi : Integrable (fun y => K * (t ^ 2 / 2 * |Q y - v / 2|)) P :=
    (hQint.const_mul (t ^ 2 / 2)).const_mul K
  calc ‖(∫ y, E y ∂P) - ev‖
      = ‖(∫ y, W y * d y ∂P) + ev * ((∫ y, W y ∂P) - 1)‖ := by rw [hint]
    _ ≤ ‖∫ y, W y * d y ∂P‖ + ‖ev‖ * ‖(∫ y, W y ∂P) - 1‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul]
    _ ≤ K * (t ^ 2 / 2 * ∫ y, |Q y - v / 2| ∂P) + ‖(∫ y, W y ∂P) - 1‖ := by
        apply add_le_add _ (mul_le_of_le_one_left (norm_nonneg _) hev1)
        calc ‖∫ y, W y * d y ∂P‖ ≤ ∫ y, K * (t ^ 2 / 2 * |Q y - v / 2|) ∂P :=
              norm_integral_le_of_norm_le hgi (ae_of_all _ hWd)
          _ = K * (t ^ 2 / 2 * ∫ y, |Q y - v / 2| ∂P) := by
              rw [integral_const_mul, integral_const_mul]

end RieszChaos.ProofsB
