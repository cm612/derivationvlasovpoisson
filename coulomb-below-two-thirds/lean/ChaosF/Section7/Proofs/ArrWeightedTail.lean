module

public import Mathlib.Probability.Moments.Basic

/-! # Upper tails from a restricted Laplace bound -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory ProbabilityTheory
open scoped ENNReal

private theorem arr_weighted_exp_integrable {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (F : α → ℝ) (hF : Measurable F)
    {M s : ℝ} (hm : ∀ x, |F x| ≤ M) (hs : 0 ≤ s) :
    Integrable (fun x => Real.exp (s*F x)) μ := by
  refine Integrable.of_bound (hF.const_mul s).exp.aestronglyMeasurable
    (Real.exp (s*M)) (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm x)) hs

private theorem arr_weighted_tail_zero {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (F : α → ℝ)
    (hF : Measurable F) {M : ℝ} (hm : ∀ x, |F x| ≤ M)
    (hl : (∫ x, Real.exp (F x) ∂μ) ≤ Real.exp (∫ x, F x ∂μ)) :
    μ {x | (∫ y, F y ∂μ) < F x} = 0 := by
  let m := ∫ y, F y ∂μ
  let Y := fun x => F x-m
  have hFi : Integrable F μ := Integrable.of_bound hF.aestronglyMeasurable M
    (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hm x)
  have hYi : Integrable Y μ := hFi.sub (integrable_const m)
  have hYm : (∫ x, Y x ∂μ) = 0 := by
    dsimp [Y]
    rw [integral_sub hFi (integrable_const m), integral_const, probReal_univ, one_smul]
    exact sub_self m
  have heq (x : α) : Real.exp (Y x) = Real.exp (-m)*Real.exp (F x) := by
    rw [← Real.exp_add, show -m + F x = Y x by dsimp [Y]; ring]
  have heI : Integrable (fun x => Real.exp (Y x)) μ := by
    simp_rw [heq]
    have hi := arr_weighted_exp_integrable μ F hF hm zero_le_one
    simp only [one_mul] at hi
    exact hi.const_mul _
  have hel : (∫ x, Real.exp (Y x) ∂μ) ≤ 1 := by
    simp_rw [heq]
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hl (Real.exp_nonneg _)).trans_eq (by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
  let D := fun x => Real.exp (Y x) - (Y x+1)
  have hD : Integrable D μ := heI.sub (hYi.add (integrable_const 1))
  have hD₀ : 0 ≤ᵐ[μ] D := Filter.Eventually.of_forall fun x =>
    sub_nonneg.mpr (Real.add_one_le_exp (Y x))
  have hDint : (∫ x, D x ∂μ) = 0 := by
    have hdn : 0 ≤ ∫ x, D x ∂μ := integral_nonneg_of_ae hD₀
    have hd' : (∫ x, D x ∂μ) = (∫ x, Real.exp (Y x) ∂μ) - 1 := by
      dsimp [D]
      have hi : Integrable (fun x => Y x+1) μ := hYi.add (integrable_const 1)
      rw [integral_sub heI hi,
        integral_add (f := Y) (g := fun _ => 1) hYi (integrable_const 1),
        hYm, integral_const, probReal_univ, one_smul, zero_add]
    exact le_antisymm (hd'.trans_le (sub_nonpos.mpr hel)) hdn
  have hae := (integral_eq_zero_iff_of_nonneg_ae hD₀ hD).mp hDint
  have hnull : ∀ᵐ x ∂μ, ¬ m < F x := by
    filter_upwards [hae] with x hx
    intro hx'
    have hlt := Real.add_one_lt_exp (sub_pos.mpr hx' : 0 < Y x).ne'
    change Real.exp (Y x) - (Y x+1) = 0 at hx
    linarith
  simpa only [not_not] using ae_iff.mp hnull

theorem arr_weighted_tail {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (F : α → ℝ) (hF : Measurable F)
    (hm : ∃ M, ∀ x, |F x| ≤ M) {B V t : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) (ht : 1 ≤ t)
    (hl : ∀ s : ℝ, 0 ≤ s → 2*s*B ≤ 1 →
      (∫ x, Real.exp (s * F x) ∂μ) ≤ Real.exp (s * (∫ x, F x ∂μ) + 8*s^2*V)) :
    μ {x | (∫ y, F y ∂μ) + 16 * (Real.sqrt (t*V) + t*B) < F x} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  obtain ⟨M,hM⟩ := hm
  let D := Real.sqrt (t*V) + t*B
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hsqrt : 0 ≤ Real.sqrt (t*V) := Real.sqrt_nonneg _
  have hD : 0 ≤ D := add_nonneg hsqrt (mul_nonneg ht₀.le hB)
  rcases hD.eq_or_lt with hD₀ | hDpos
  · have hB₀ : B = 0 := by dsimp [D] at hD₀; nlinarith
    have hTV : Real.sqrt (t*V)^2 = t*V := Real.sq_sqrt (mul_nonneg ht₀.le hV)
    have hz : Real.sqrt (t*V) = 0 := by simpa [D,hB₀] using hD₀.symm
    rw [hz, zero_pow (by norm_num)] at hTV
    have hV₀ : V = 0 := (mul_eq_zero.mp hTV.symm).resolve_left ht₀.ne'
    have hone : (∫ x, Real.exp (F x) ∂μ) ≤ Real.exp (∫ x, F x ∂μ) := by
      simpa [hB₀,hV₀] using hl 1 zero_le_one (by simp [hB₀])
    change μ {x | (∫ y, F y ∂μ) + 16*D < F x} ≤ _
    rw [← hD₀, mul_zero, add_zero, arr_weighted_tail_zero μ F hF hM hone]
    exact zero_le
  · let s := t/(4*D)
    have hs : 0 ≤ s := div_nonneg ht₀.le (by positivity)
    have hDB : t*B ≤ D := le_add_of_nonneg_left hsqrt
    have hcap : 2*s*B ≤ 1 := by
      dsimp [s]
      rw [show 2*(t/(4*D))*B = (2*(t*B))/(4*D) by ring]
      exact (div_le_one (by positivity)).mpr (by linarith)
    have hSD : s*D = t/4 := by dsimp [s]; field_simp [hDpos.ne']
    have hTV : t*V ≤ D^2 := calc
      _ = Real.sqrt (t*V)^2 := (Real.sq_sqrt (mul_nonneg ht₀.le hV)).symm
      _ ≤ _ := pow_le_pow_left₀ hsqrt (le_add_of_nonneg_right (mul_nonneg ht₀.le hB)) 2
    have hv : 8*s^2*V ≤ t/2 := by
      dsimp [s]
      rw [show 8*(t/(4*D))^2*V = (8*t^2*V)/(4*D)^2 by ring]
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith only [mul_le_mul_of_nonneg_left hTV ht₀.le]
    let c := (∫ y, F y ∂μ) + 16*D
    have hmarkov := measure_ge_le_exp_mul_mgf (μ := μ) (X := F) c hs
      (arr_weighted_exp_integrable μ F hF hM hs)
    change μ {x | c < F x} ≤ _
    refine (measure_mono (show {x | c < F x} ⊆ {x | c ≤ F x} from fun x hx => (show c < F x from hx).le)).trans ?_
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ _)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ _ := hmarkov
      _ ≤ Real.exp (-s*c) * Real.exp (s * (∫ y, F y ∂μ) + 8*s^2*V) :=
        mul_le_mul_of_nonneg_left (hl s hs hcap) (Real.exp_nonneg _)
      _ ≤ Real.exp (-t) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        dsimp [c]
        nlinarith only [hSD,hv,ht₀]
      _ ≤ _ := by linarith [Real.exp_nonneg (-t)]

end ChaosF.Proofs
