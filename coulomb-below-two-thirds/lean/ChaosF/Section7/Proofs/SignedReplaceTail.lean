module

public import ChaosF.Section7.Proofs.SignedReplaceBernstein

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ProbabilityTheory

/-- Upper tail for a bounded measurable function of independent sources,
using a replacement envelope and its integrated second moment. -/
theorem signed_replace_tail {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (D : α → ℝ) (hD : Measurable D)
    (b : ℝ) (hb : 0 ≤ b) (hbox : ∀ z, 0 ≤ D z ∧ D z ≤ b)
    {n : ℕ} (f : (Fin n → α) → ℝ) (hf : Measurable f)
    (A : ℝ) (hA : ∀ Z, |f Z| ≤ A)
    (hrep : ∀ (i : Fin n) Z Z', (∀ j, j ≠ i → Z j = Z' j) →
      |f Z-f Z'| ≤ D (Z i) + D (Z' i))
    (V t : ℝ) (hV : 0 < V) (ht : 0 < t) (hvar : (n:ℝ)*(4*∫ z, D z^2 ∂μ) ≤ V) :
    let ν := Measure.pi fun _ : Fin n => μ
    ν {Z | Real.sqrt (2*V*t)+(2*b)*t/3 ≤ f Z-∫ Z', f Z' ∂ν} ≤
      ENNReal.ofReal (Real.exp (-t)) := by
  let ν := Measure.pi fun _ : Fin n => μ
  let c := ∫ Z, f Z ∂ν
  let X := fun Z => f Z-c
  let r := Real.sqrt (2*V*t)
  let B := 2*b
  let k := B/3
  let W := V+k*r
  let l := r/W
  let s := r+B*t/3
  have hr : 0 < r := Real.sqrt_pos.2 (by positivity)
  have hr2 : r^2 = 2*V*t := Real.sq_sqrt (by positivity)
  have hk : 0 ≤ k := by dsimp [k,B]; positivity
  have hW : 0 < W := by dsimp [W]; positivity
  have hl : 0 ≤ l := div_nonneg hr.le hW.le
  have he : 1-l*B/3 = V/W := by
    apply (eq_div_iff hW.ne').2
    change (1-(r/W)*B/3)*W = V
    field_simp [hW.ne']
    dsimp [W,k]
    ring
  have hpos : 0 < 1-l*B/3 := by rw [he]; positivity
  have hl3 : l*B < 3 := by linarith
  let K := l^2/(2*(1-l*B/3))
  have hK : 0 ≤ K := by unfold K; positivity
  have hX : Measurable X := hf.sub measurable_const
  have hi : Integrable (fun Z => Real.exp (l*X Z)) ν := by
    apply Integrable.of_bound (Real.continuous_exp.measurable.comp
      (measurable_const.mul hX)).aestronglyMeasurable (Real.exp (l*(A-c)))
    apply ae_of_all
    intro Z
    change ‖Real.exp (l*(f Z-c))‖ ≤ _
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact mul_le_mul_of_nonneg_left (sub_le_sub_right ((le_abs_self _).trans (hA Z)) _) hl
  have hchern := measure_ge_le_exp_mul_mgf (μ:=ν) (X:=X) s hl hi
  have hmgf : mgf X ν l ≤ Real.exp (K*V) :=
    (signed_replace_mgf μ D hD b hb hbox l hl hl3 f hf A hA hrep).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hvar hK))
  have hid : -l*s+K*V= -t := by
    dsimp [s,K]
    rw [he]
    dsimp only [l]
    field_simp [hW.ne',hV.ne']
    dsimp [W,k]
    nlinarith only [hr2,congrArg (fun x:ℝ=>B*r*x) hr2,congrArg (fun x:ℝ=>V*x) hr2]
  change ν {Z | s ≤ X Z} ≤ _
  rw [←ENNReal.ofReal_toReal (measure_ne_top ν _)]
  apply ENNReal.ofReal_le_ofReal
  exact hchern.trans ((mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le).trans_eq
    (by rw [←Real.exp_add,hid]))

end ChaosF.S7
