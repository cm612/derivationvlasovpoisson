module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Analysis.SpecialFunctions.Exp

/-! Tensorization of a one-coordinate exponential moment bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory

private lemma arr_weighted_exp_integrable {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsFiniteMeasure μ] (l c : ℝ) {F : α → ℝ} (hF : Measurable F)
    {M : ℝ} (hm : ∀ x, |F x| ≤ M) :
    Integrable (fun x => Real.exp (l * F x + c)) μ := by
  apply Integrable.of_bound (measurable_const.mul hF |>.add_const c |>.exp).aestronglyMeasurable
    (Real.exp (|l| * M + c))
  refine ae_of_all _ fun x => ?_
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have hb : l * F x ≤ |l| * M := calc
    _ ≤ |l * F x| := le_abs_self _
    _ = |l| * |F x| := abs_mul _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left (hm x) (abs_nonneg l)
  exact Real.exp_le_exp.mpr (add_le_add hb le_rfl)

theorem arr_weighted_product {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : α → ℝ) (l V : ℝ)
    (hone : ∀ F : α → ℝ, Measurable F → (∃ M, ∀ x, |F x| ≤ M) →
      (∀ x y, F x - F y ≤ G x + G y) →
      (∫ x, Real.exp (l * F x) ∂μ) ≤ Real.exp (l * (∫ x, F x ∂μ) + V))
    (N : ℕ) (F : (Fin N → α) → ℝ) (hF : Measurable F) (hm : ∃ M, ∀ x, |F x| ≤ M)
    (hr : ∀ x y k, (∀ i, i ≠ k → x i = y i) → F x - F y ≤ G (x k) + G (y k)) :
    let ν := Measure.pi (fun _ : Fin N => μ)
    (∫ x, Real.exp (l * F x) ∂ν) ≤ Real.exp (l * (∫ x, F x ∂ν) + N * V) := by
  induction N with
  | zero =>
    let x₀ : Fin 0 → α := Fin.elim0
    have h : F = fun _ => F x₀ := funext fun x => congrArg F (Subsingleton.elim x x₀)
    rw [h]
    simp only [integral_const, probReal_univ, smul_eq_mul, one_mul, Nat.cast_zero, zero_mul, add_zero, le_refl]
  | succ n ih =>
    let ν := Measure.pi (fun _ : Fin n => μ)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => α) 0
    let J (p : α × (Fin n → α)) := F (e.symm p)
    let A (y : Fin n → α) := ∫ x, J (x, y) ∂μ
    obtain ⟨M, hm⟩ := hm
    have hj : Measurable J := hF.comp e.symm.measurable
    have hb (p) : |J p| ≤ M := hm _
    have hs (y : Fin n → α) : Measurable (fun x => J (x, y)) :=
      hj.comp (measurable_id.prodMk measurable_const)
    have ha : Measurable A := hj.stronglyMeasurable.integral_prod_left'.measurable
    have hab (y : Fin n → α) : |A y| ≤ M := by
      have hbound : ∀ᵐ x ∂μ, ‖J (x, y)‖ ≤ M :=
        ae_of_all _ fun x => by simpa only [Real.norm_eq_abs] using hb (x, y)
      simpa only [A, Real.norm_eq_abs, probReal_univ, mul_one] using
        norm_integral_le_of_norm_le_const hbound
    have hint (y : Fin n → α) : Integrable (fun x => J (x, y)) μ :=
      Integrable.of_bound (hs y).aestronglyMeasurable M (ae_of_all _ fun x => hb (x, y))
    have hmp : MeasurePreserving e (Measure.pi (fun _ : Fin (n + 1) => μ)) (μ.prod ν) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) 0
    have hmean : (∫ p, F p ∂Measure.pi (fun _ : Fin (n + 1) => μ)) = ∫ y, A y ∂ν := by
      rw [← (hmp.symm e).integral_comp e.symm.measurableEmbedding]
      exact integral_prod_symm J (Integrable.of_bound hj.aestronglyMeasurable M (ae_of_all _ hb))
    have hA (y z : Fin n → α) (k : Fin n) (h : ∀ i, i ≠ k → y i = z i) :
        A y - A z ≤ G (y k) + G (z k) := by
      change (∫ x, J (x, y) ∂μ) - (∫ x, J (x, z) ∂μ) ≤ _
      rw [← integral_sub (hint y) (hint z)]
      calc
        _ ≤ ∫ _ : α, (G (y k) + G (z k)) ∂μ := by
          refine integral_mono ((hint y).sub (hint z)) (integrable_const _) fun x => ?_
          have hrest : ∀ i, i ≠ (0 : Fin (n + 1)).succAbove k →
              e.symm (x, y) i = e.symm (x, z) i := by
            intro i hi
            by_cases hi₀ : i = 0
            · subst i
              simp [e]
            · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi₀
              have hne : j ≠ k := fun hEq => hi (congrArg ((0 : Fin (n + 1)).succAbove) hEq)
              simpa [e] using h j hne
          simpa [J, e] using hr (e.symm (x, y)) (e.symm (x, z)) ((0 : Fin (n + 1)).succAbove k) hrest
        _ = _ := by simp
    have hslice (y : Fin n → α) : (∫ x, Real.exp (l * J (x, y)) ∂μ) ≤
        Real.exp (l * A y + V) := by
      apply hone _ (hs y) ⟨M, fun x => hb (x, y)⟩
      intro x z
      have hrest (i : Fin (n + 1)) (hi : i ≠ 0) : e.symm (x, y) i = e.symm (z, y) i := by
        obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [e]
      simpa [J, e] using hr (e.symm (x, y)) (e.symm (z, y)) 0 hrest
    change (∫ p, Real.exp (l * F p) ∂Measure.pi (fun _ : Fin (n + 1) => μ)) ≤ _
    rw [hmean, ← (hmp.symm e).integral_comp e.symm.measurableEmbedding]
    have hexp : Integrable (fun p => Real.exp (l * J p)) (μ.prod ν) := by
      simpa only [add_zero] using arr_weighted_exp_integrable (μ.prod ν) l 0 hj hb
    rw [integral_prod_symm _ hexp]
    calc
      _ ≤ ∫ y, Real.exp (l * A y + V) ∂ν :=
        integral_mono hexp.integral_prod_right (arr_weighted_exp_integrable ν l V ha hab) hslice
      _ = Real.exp V * ∫ y, Real.exp (l * A y) ∂ν := by
        simp_rw [add_comm (l * A _) V, Real.exp_add, integral_const_mul]
      _ ≤ Real.exp V * Real.exp (l * (∫ y, A y ∂ν) + n * V) :=
        mul_le_mul_of_nonneg_left (ih A ha ⟨M, hab⟩ hA) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, Nat.cast_succ]; congr 1; ring

end ChaosF.Proofs
