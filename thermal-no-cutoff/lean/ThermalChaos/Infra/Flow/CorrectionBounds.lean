module
public import ThermalChaos.Infra.Flow.Correction
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Infra.Flow.Potential

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem B_correction_proof (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ X : Fin N → Position g,
      B g ρ X = BG g ρ X - q N*(∑ i, potential g ρ (X i).val) +
        (1/2:ℝ)*(∫ x, potential g ρ x.val ∂mu g ρ) ∧
      |B g ρ X - BG g ρ X| ≤ C := by
  obtain ⟨U,hU,hUb⟩ := fe_potential_sup g hg Cρ hC
  refine ⟨3*U/2,by positivity,?_⟩
  intro ρ hρ N hN X
  have he := fe_B_identity g hg Cρ hC ρ hρ N hN X
  refine ⟨he,?_⟩
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  have hm : |∫ x,potential g ρ x.val ∂mu g ρ|≤U := by
    rw [←Real.norm_eq_abs]
    have hh := norm_integral_le_of_norm_le_const (μ:=mu g ρ) (f:=fun x=>potential g ρ x.val) (C:=U)
      (ae_of_all _ fun x=>by simpa only [Real.norm_eq_abs] using hUb ρ hρ x.val)
    simpa [Measure.real] using hh
  have hsum : |∑ i,potential g ρ (X i).val|≤(N:ℝ)*U := by
    calc
      _≤∑ i,|potential g ρ (X i).val| := Finset.abs_sum_le_sum_abs _ _
      _≤∑ _i : Fin N,U := Finset.sum_le_sum fun i _=>hUb ρ hρ (X i).val
      _=_ := by simp
  have hN' : 0<(N:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hN)
  have hq : q N*(N:ℝ)=1 := by unfold q; field_simp
  rw [he]
  have hab : |BG g ρ X-q N*(∑ i,potential g ρ (X i).val)+1/2*(∫ x,potential g ρ x.val ∂mu g ρ)-BG g ρ X|=
      |(-q N)*(∑ i,potential g ρ (X i).val)+1/2*(∫ x,potential g ρ x.val ∂mu g ρ)| := by congr 1;ring
  rw [hab]
  refine (abs_add_le _ _).trans ?_
  have hq0 : 0≤q N := inv_nonneg.mpr hN'.le
  rw [abs_mul,abs_neg,abs_of_nonneg hq0,abs_mul,abs_of_nonneg (by norm_num : 0≤(1:ℝ)/2)]
  calc
    _≤q N*((N:ℝ)*U)+1/2*U := add_le_add (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hN'.le)) (mul_le_mul_of_nonneg_left hm (by norm_num))
    _=3*U/2 := by rw [←mul_assoc,hq];ring

end ThermalChaos.FlowProofs
