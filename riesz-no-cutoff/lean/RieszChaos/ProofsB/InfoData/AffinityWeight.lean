module
public import RieszChaos.Information.FixedDefs
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

@[expose] public section
namespace RieszChaos.ProofsB
open scoped InnerProductSpace

/-- The exact logarithmic derivative of the fixed weight along
a Newtonian trajectory. The streaming component is bounded
because x·v is divided by 1+|x|²+|v|². -/
noncomputable def w1_fixedW_rate (z : Phase) (A : Pos) : ℝ :=
  -8*(inner ℝ (position z) (velocity z)+inner ℝ (velocity z) (A))/(1+phaseNormSq z)

theorem w1_fixedW_rate_bound (z : Phase) (A : Pos) :
    |w1_fixedW_rate z A|≤8*(1+‖A‖) := by
  let x := position z
  let v := velocity z
  let d := 1+‖x‖^2+‖v‖^2
  have hd : 0<d := by unfold d; positivity
  have h₁ : ‖x‖*‖v‖≤d := by unfold d; nlinarith [sq_nonneg (‖x‖-‖v‖)]
  have h₂ : ‖v‖≤d := by unfold d; nlinarith [sq_nonneg (‖v‖-1)]
  have h₃ : |inner ℝ (x) (v)+inner ℝ (v) (A)|≤d*(1+‖A‖) := by
    calc
      _ ≤ |inner ℝ (x) (v)|+|inner ℝ (v) (A)| := abs_add_le _ _
      _ ≤ ‖x‖*‖v‖+‖v‖*‖A‖ := add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
      _ ≤ d+d*‖A‖ := add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))
      _ = _ := by ring
  have he : 1+phaseNormSq z=d := by unfold d x v phaseNormSq position velocity; ring
  unfold w1_fixedW_rate
  rw [he]
  change |(-8:ℝ)*(inner ℝ (x) (v)+inner ℝ (v) (A))/d|≤_
  rw [abs_div,abs_mul,abs_of_pos hd,show |(-8:ℝ)|=8 by norm_num]
  exact (div_le_iff₀ hd).2 (by nlinarith only [h₃])

/-- Differentiation of W along any path with its actual Newtonian
velocity (v,A). No bound on the velocity is required. -/
theorem w1_fixedW_hasDerivAt (Z : ℝ→Phase) (t : ℝ) (A : Pos)
    (hZ : HasDerivAt Z (velocity (Z t),A) t) :
    HasDerivAt (fun s=>fixedW (Z s)) (fixedW (Z t)*w1_fixedW_rate (Z t) A) t := by
  let d := fun s=>1+‖(Z s).1‖^2+‖(Z s).2‖^2
  have hd : 0<d t := by unfold d; positivity
  have hdd : HasDerivAt d
      (2*inner ℝ (position (Z t)) (velocity (Z t))+2*inner ℝ (velocity (Z t)) (A)) t := by
    have hx : HasDerivAt (fun s=>(Z s).1) (velocity (Z t)) t :=
      (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hZ
    have hv : HasDerivAt (fun s=>(Z s).2) A t :=
      (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t hZ
    exact (hx.norm_sq.const_add 1).add hv.norm_sq
  have H := ((hdd.pow 4).inv (ne_of_gt (pow_pos hd 4))).const_mul (6/Real.pi^3)
  have he : (fun s=>fixedW (Z s))=fun s=>(6/Real.pi^3)*(d s^4)⁻¹ := by
    funext s
    rw [fixedW_eq_rpow]
    have hp : 0≤d s := by unfold d; positivity
    have he : 1+phaseNormSq (Z s)=d s := by unfold d phaseNormSq; ring
    rw [he]
    rw [show (-4:ℝ)=-(4:ℕ) by norm_num,Real.rpow_neg hp,Real.rpow_natCast]
  rw [he]
  refine H.congr_deriv ?_
  have hW : fixedW (Z t)=(6/Real.pi^3)*(d t^4)⁻¹ := congrFun he t
  rw [hW]
  unfold w1_fixedW_rate
  have he : 1+phaseNormSq (Z t)=d t := by unfold d phaseNormSq; ring
  rw [he]
  change _ = (6/Real.pi^3)*(d t^4)⁻¹*
    (-8*(inner ℝ (position (Z t)) (velocity (Z t))+inner ℝ (velocity (Z t)) (A))/d t)
  simp only [Pi.pow_apply]
  field_simp [hd.ne'] <;> ring

end RieszChaos.ProofsB
