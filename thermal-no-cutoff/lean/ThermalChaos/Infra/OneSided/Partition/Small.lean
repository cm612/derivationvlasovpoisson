module
public import ThermalChaos.Infra.OneSided.Partition.Lower
public import ThermalChaos.Infra.OneSided.ExponentialFinal
public import ThermalChaos.Infra.OneSided.Martingale

@[expose] public section
namespace ThermalChaos.OneSidedProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- B. Small `s`: `log E e^{-s BG} ≤ C s²` for `0 ≤ s ≤ s₀` (`s₀ = c/b`, `C = C_os · v`). -/
theorem oj_small (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ s₀ C : ℝ, 0 < s₀ ∧ 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s → s ≤ s₀ →
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤ C * s ^ 2 := by
  obtain ⟨C₁, b, v, -, hb, hv, hk⟩ := oj_kernelData_green g hg Cρ hC
  obtain ⟨c, Cos, hc, hCos, h4c, hlarge⟩ := one_sided_exponential_proof 1 le_rfl
  refine ⟨c / b, Cos * v, div_pos hc hb, mul_pos hCos hv, ?_⟩
  intro ρ hρ N hN s hs hsb
  haveI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hkρ := hk ρ hρ
  have hlam : |(-s)| * b ≤ c := by
    rw [abs_neg, abs_of_nonneg hs]
    exact (le_div_iff₀ hb).mp hsb
  have hsmall : 4 * |(-s)| * b ≤ 1 := by nlinarith
  have hrest := negative_restriction_proof (mu g ρ) _ b v hkρ N N (by omega) le_rfl (-s) 1
    (by linarith) le_rfl hsmall
  have hL := hlarge (Position g) (mu g ρ) _ b v hkρ N N (by omega) le_rfl (-s) hlam
  rw [hrest, Measure.restrict_univ] at hL
  have hfun : (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X)) =
      fun X => Real.exp (-s * Bkernel (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) N X) :=
    funext fun X => by rw [oj_BG_shift g ρ N C₁ b v hkρ X]
  have hint := (oj_integrable_lower g hg Cρ hC ρ hρ N hN s hs).1
  have hJ := (oj_integrable_lower g hg Cρ hC ρ hρ N hN s hs).2
  rw [hfun] at hint hJ ⊢
  have hnn : 0 ≤ᵐ[Measure.pi fun _ : Fin N => mu g ρ]
      (fun X : Fin N → Position g => Real.exp (-s * Bkernel (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) N X)) :=
    ae_of_all _ fun X => (Real.exp_pos _).le
  have hconv := MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn
  rw [← hconv, ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le] at hL
  have hpos : 0 < ∫ X : Fin N → Position g, Real.exp (-s * Bkernel (mu g ρ) (fun x y : Position g => green g (x.val - y.val) + C₁) N X) ∂(Measure.pi fun _ => mu g ρ) := by
    linarith
  rw [Real.log_le_iff_le_exp hpos]
  have e : Cos * (-s) ^ 2 * v = Cos * v * s ^ 2 := by ring
  rw [e] at hL
  exact hL

end ThermalChaos.OneSidedProofs
