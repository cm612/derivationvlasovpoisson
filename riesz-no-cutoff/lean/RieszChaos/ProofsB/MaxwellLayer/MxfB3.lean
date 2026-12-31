module

public import RieszChaos.ProofsB.MaxwellLayer.MxfB2
public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs

/-! # Part B: the coefficient `c` is smooth with polynomially bounded derivatives (`mxf_c_regular`)

`c = -∇ log ρ₀ + β E_0`. The gradient is the Riesz dual of the first derivative, so its `n`-th
derivative is controlled by the `(n+1)`-th derivative of `log ρ₀`; the field `E_0` has bounded
derivatives of all orders by `MxfB2`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace RieszChaos

namespace ProofsB.Mxw

/-- The exponent `2` is admissible for the Riesz kernel. -/
theorem mxf_b_isRieszExponent_two : IsRieszExponent 2 := ⟨by norm_num, by norm_num⟩

/-- The smoothness of the density `ρ₀`, read off from `f_0(x, 0)`. -/
theorem mxf_rho_contDiff {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) : ContDiff ℝ (⊤ : ℕ∞) ρ₀ := by
  have hc : 0 < (β / (2 * Real.pi)) ^ (3 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos h.hβ (mul_pos two_pos Real.pi_pos)) _
  have hf0 : ContDiff ℝ (⊤ : ℕ∞) (f 0) :=
    h.schwartz.contDiff 0 ⟨le_rfl, by linarith [h.hT]⟩
  have hfun : ρ₀ = fun x : Pos => f 0 (x, 0) / ((β / (2 * Real.pi)) ^ (3 / 2 : ℝ)) := by
    funext x
    rw [h.initial x 0]
    simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, Real.exp_zero, mul_one]
    field_simp
  rw [hfun]
  exact (hf0.comp (contDiff_id.prodMk contDiff_const)).div_const _

/-- The gradient of a smooth function is smooth, as the composition of the Riesz dual with the
derivative. -/
theorem mxf_gradient_contDiff {g : Pos → ℝ} (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => gradient g x) := by
  have hd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ g) := hg.fderiv_right (m := (⊤ : ℕ∞)) (by simp)
  have he : ContDiff ℝ (⊤ : ℕ∞) (InnerProductSpace.toDual ℝ Pos).symm :=
    (InnerProductSpace.toDual ℝ Pos).symm.toContinuousLinearEquiv.contDiff
  exact he.comp hd

/-- The norm of the `n`-th derivative of the gradient is the norm of the `(n+1)`-th derivative. -/
theorem mxf_gradient_iteratedFDeriv_norm (g : Pos → ℝ) (n : ℕ) (x : Pos) :
    ‖iteratedFDeriv ℝ n (fun y : Pos => gradient g y) x‖ =
      ‖iteratedFDeriv ℝ (n + 1) g x‖ := by
  have hfun : (fun y : Pos => gradient g y) =
      (InnerProductSpace.toDual ℝ Pos).symm ∘ fderiv ℝ g := rfl
  rw [hfun, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left]
  exact norm_iteratedFDeriv_fderiv

/-- The coefficient `c = -∇ log ρ₀ + β E_0` is smooth with polynomially bounded derivatives of
every order (TeX 2185–2190, `StepC` input). -/
theorem mxf_c_regular {β T : ℝ} {ρ₀ : Pos → ℝ} {f : ℝ → Phase → ℝ}
    (h : MaxwellProfile β ρ₀ T f) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x +
        β • rieszField 2 f 0 x) ∧
      ∀ n : ℕ, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ x : Pos,
        ‖iteratedFDeriv ℝ n (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x +
          β • rieszField 2 f 0 x) x‖ ≤ C * (1 + ‖x‖) ^ k := by
  have hB : MxfPath 2 T f :=
    { hT := h.hT
      classical := h.classical
      schwartz := h.schwartz
      contDiff_two := fun t ht => (h.schwartz.contDiff t ht).of_le (by simp)
      rapid_decay_two := fun n _ k => h.schwartz.bound n k }
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [h.hT]⟩
  have hL : ContDiff ℝ (⊤ : ℕ∞) (fun y : Pos => Real.log (ρ₀ y)) :=
    (mxf_rho_contDiff h).log (fun y => (h.density_pos y).ne')
  have hG : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => gradient (fun y : Pos => Real.log (ρ₀ y)) x) :=
    mxf_gradient_contDiff hL
  have hE : ∀ N : ℕ, ContDiff ℝ (N : WithTop ℕ∞) (fun x : Pos => rieszField 2 f 0 x) :=
    fun N => mxf_contDiff_rieszField_gen mxf_b_isRieszExponent_two hB h0 N
  have hEinf : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => rieszField 2 f 0 x) := contDiff_infty.mpr hE
  have hF : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x +
      β • rieszField 2 f 0 x) := (hG.neg).add (hEinf.const_smul β)
  have hGn : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x) :=
    fun n => (hG.neg).of_le (by simp)
  have hEsn : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (fun x : Pos => β • rieszField 2 f 0 x) :=
    fun n => (hEinf.const_smul β).of_le (by simp)
  have hEn : ∀ n : ℕ, ContDiff ℝ (n : WithTop ℕ∞) (fun x : Pos => rieszField 2 f 0 x) := hE
  refine ⟨hF, fun n => ?_⟩
  obtain ⟨K, hK0, hK⟩ := mxf_exists_rieszFieldIter_bound_gen mxf_b_isRieszExponent_two hB n
  obtain ⟨k, C, hC0, hC⟩ := h.log_density (n + 1) (Nat.succ_pos n)
  refine ⟨k, C + |β| * K, add_nonneg hC0 (mul_nonneg (abs_nonneg β) hK0), fun x => ?_⟩
  have key : iteratedFDeriv ℝ n (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x +
      β • rieszField 2 f 0 x) x =
      -iteratedFDeriv ℝ n (fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) x +
        β • iteratedFDeriv ℝ n (fun y : Pos => rieszField 2 f 0 y) x := by
    have h1 : (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x +
        β • rieszField 2 f 0 x) = (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x) +
        (fun x : Pos => β • rieszField 2 f 0 x) := rfl
    rw [h1, iteratedFDeriv_add_apply (hGn n).contDiffAt (hEsn n).contDiffAt,
      show (fun x : Pos => -gradient (fun y : Pos => Real.log (ρ₀ y)) x) =
        -(fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) from rfl,
      iteratedFDeriv_neg_apply,
      show (fun x : Pos => β • rieszField 2 f 0 x) = β • (fun y : Pos => rieszField 2 f 0 y) from rfl,
      iteratedFDeriv_const_smul_apply (hEn n).contDiffAt]
  have hp : (1 : ℝ) ≤ (1 + ‖x‖) ^ k := one_le_pow₀ (by linarith [norm_nonneg x])
  have hg : ‖iteratedFDeriv ℝ n (fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) x‖ ≤
      C * (1 + ‖x‖) ^ k :=
    (mxf_gradient_iteratedFDeriv_norm _ n x).trans_le (hC x)
  have he : ‖iteratedFDeriv ℝ n (fun y : Pos => rieszField 2 f 0 y) x‖ ≤ K := hK 0 h0 x
  rw [key]
  calc ‖-iteratedFDeriv ℝ n (fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) x +
        β • iteratedFDeriv ℝ n (fun y : Pos => rieszField 2 f 0 y) x‖
      ≤ ‖iteratedFDeriv ℝ n (fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) x‖ +
          |β| * ‖iteratedFDeriv ℝ n (fun y : Pos => rieszField 2 f 0 y) x‖ := by
        calc _ ≤ ‖-iteratedFDeriv ℝ n (fun y : Pos => gradient (fun z : Pos => Real.log (ρ₀ z)) y) x‖ +
              ‖β • iteratedFDeriv ℝ n (fun y : Pos => rieszField 2 f 0 y) x‖ := norm_add_le _ _
          _ = _ := by rw [norm_neg, norm_smul, Real.norm_eq_abs]
    _ ≤ C * (1 + ‖x‖) ^ k + |β| * K := add_le_add hg (mul_le_mul_of_nonneg_left he (abs_nonneg _))
    _ ≤ (C + |β| * K) * (1 + ‖x‖) ^ k := by
        rw [add_mul]
        have := mul_le_mul_of_nonneg_left hp (mul_nonneg (abs_nonneg β) hK0)
        linarith


end ProofsB.Mxw

end RieszChaos
