module
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory CoulombCutoff Set

/-- Use reflection of the already integrable weighted defect. The unweighted
defect need not itself be integrable; the symmetric difference cancels it
before integrating. -/
theorem mean_bias_bound_proof {ε q CΔ CK ℓ : ℝ} (hε : 0 < ε) (hℓ : 0 ≤ ℓ) (Kε Δ : Pos → Pos) (ρ : Pos → ℝ)
    (hΔint : Integrable (fun u => ‖Δ u‖ * ‖u‖)) (hΔs : ∀ u, ε < ‖u‖ → Δ u = 0) (hΔodd : ∀ u, Δ (-u) = -Δ u)
    (hΔm : ∫ u, ‖Δ u‖ * ‖u‖ ≤ CΔ * ε ^ 2) (hρ : LipschitzWith (Real.toNNReal ℓ) ρ)
    (hKint : ∀ x, Integrable (fun u => ρ (x - u) • Kε u)) (hΔint' : ∀ x, Integrable (fun u => ρ (x - u) • Δ u))
    (hK : ∀ x, ‖∫ u, ρ (x - u) • Kε u‖ ≤ CK) (x : Pos) :
    ‖(∫ u, ρ (x - u) • (Kε u + Δ u)) - (1 - q) • ∫ u, ρ (x - u) • Kε u‖ ≤ |q| * CK + CΔ * ε ^ 2 * ℓ := by
  let f (u : Pos) := ρ (x-u) • Δ u
  let g (u : Pos) := ((ρ (x-u)-ρ (x+u))/2) • Δ u
  have hf : Integrable f volume := hΔint' x
  have hfn : Integrable (fun u=>f (-u)) volume :=
    hf.comp_neg
  have hreflect : ∫ u,f (-u)=∫ u,f u := integral_neg_eq_self f volume
  have hgEq : g=fun u=>(1/2:ℝ) • (f u+f (-u)) := by
    funext u
    simp only [f,g,sub_neg_eq_add,hΔodd,smul_neg]
    module
  have hg : Integrable g volume := by
    rw [hgEq]
    exact (hf.add hfn).smul (1/2:ℝ)
  have hig : ∫ u,g u=∫ u,f u := by
    rw [hgEq,integral_smul,integral_add hf hfn,hreflect]
    module
  have hpoint (u : Pos) : ‖g u‖≤ℓ*(‖Δ u‖*‖u‖) := by
    have hρu : |ρ (x-u)-ρ (x+u)|≤2*ℓ*‖u‖ := by
      have hh := hρ.norm_sub_le (x-u) (x+u)
      rw [Real.norm_eq_abs,Real.coe_toNNReal _ hℓ,
        show (x-u)-(x+u)=(-2:ℝ) • u by module,norm_smul,Real.norm_eq_abs] at hh
      norm_num at hh
      linarith
    dsimp [g]
    rw [norm_smul,Real.norm_eq_abs,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    calc _≤(2*ℓ*‖u‖/2)*‖Δ u‖ := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hρu (by norm_num)) (norm_nonneg _)
      _=_ := by ring
  have hΔ : ‖∫ u,f u‖≤CΔ*ε^2*ℓ := by
    rw [←hig]
    calc _≤∫ u,‖g u‖ := norm_integral_le_integral_norm _
      _≤∫ u,ℓ*(‖Δ u‖*‖u‖) :=
        integral_mono hg.norm (hΔint.const_mul ℓ) hpoint
      _=ℓ*∫ u,‖Δ u‖*‖u‖ := integral_const_mul _ _
      _≤_ := by nlinarith [mul_le_mul_of_nonneg_left hΔm hℓ]
  let I := ∫ u,ρ (x-u) • Kε u
  have hsplit : (∫ u,ρ (x-u) • (Kε u+Δ u))-(1-q) • I=q • I+∫ u,f u := by
    simp_rw [smul_add]
    rw [integral_add (hKint x) hf]
    change I+(∫ u,f u)-(1-q) • I=_
    module
  change ‖(∫ u,ρ (x-u) • (Kε u+Δ u))-(1-q) • I‖≤_
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  exact add_le_add (mul_le_mul_of_nonneg_left (hK x) (abs_nonneg _)) hΔ

end ChaosF.Proofs
