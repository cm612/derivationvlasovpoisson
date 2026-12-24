module
public import ThermalChaos.Paths.Force.CenteredRow

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem forceKernel_row_meas (g : Geometry) (d : ℝ) (x : Position g) :
    Measurable (forceKernel g d x) := by
  unfold forceKernel
  exact Measurable.ite (measurableSet_le measurable_const (rowDistance_meas g x))
    ((FlowProofs.fe_gradient_meas _).comp (measurable_const.sub measurable_subtype_coe)) measurable_const

theorem forceKernel_moments (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hCρ : 0<Cρ) :
    ∃ C : ℝ,0<C ∧ ∀ ρ,probabilityDensity g Cρ ρ→∀ d>0,d≤1→∀ x : Position g,
      Integrable (forceKernel g d x) (mu g ρ) ∧
      Integrable (fun y=>‖forceKernel g d x y‖^2) (mu g ρ) ∧
      (∫ y,‖forceKernel g d x y‖ ∂mu g ρ)≤C ∧
      (∫ y,‖forceKernel g d x y‖^2 ∂mu g ρ)≤C/d := by
  obtain ⟨K,hK,hkb⟩ := forceKernel_A_bound g hg
  obtain ⟨B,hB,hb⟩ := Aterm_moments g hg Cρ hCρ
  let C := K*(1+B)+2*K^2*(1+B)
  have hC : 0<C := by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro ρ hρ d hd hd1 x
  letI := EquilibriumProofs.mu_probability_proof g Cρ ρ hρ
  let F := forceKernel g d x
  obtain ⟨D,hD,hDb⟩ := forceKernel_bound g hg d hd
  have hF := forceKernel_row_meas g d x
  have hmem : MemLp F 2 (mu g ρ) := MemLp.of_bound hF.aestronglyMeasurable D (ae_of_all _ (hDb x))
  have hI := hmem.integrable (by norm_num)
  have hI2 : Integrable (fun y=>‖F y‖^2) (mu g ρ) := (memLp_two_iff_integrable_sq_norm hF.aestronglyMeasurable).mp hmem
  obtain ⟨hA,hA2,h1,h2⟩ := hb ρ hρ d hd x
  refine ⟨hI,hI2,?_,?_⟩
  · have he (y : Position g) : ‖F y‖≤K*(1+Aterm g d x y) := hkb d hd x y
    have hdom : Integrable (fun y=>K*(1+Aterm g d x y)) (mu g ρ) :=
      ((integrable_const _).add hA).const_mul _
    calc
      _≤∫ y,K*(1+Aterm g d x y) ∂mu g ρ := integral_mono hI.norm hdom he
      _=K*(1+∫ y,Aterm g d x y ∂mu g ρ) := by
        rw [integral_const_mul,integral_add (integrable_const _) hA,integral_const];simp
      _≤K*(1+B) := by gcongr
      _≤C := by unfold C;exact le_add_of_nonneg_right (by positivity)
  · have he (y : Position g) : ‖F y‖^2≤2*K^2*(1+(Aterm g d x y)^2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hkb d hd x y) 2
      have hA' := Aterm_nonneg g d x y
      have hv : (1+Aterm g d x y)^2≤2*(1+(Aterm g d x y)^2) := by nlinarith [sq_nonneg (Aterm g d x y-1)]
      rw [mul_pow] at hh
      exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hv (sq_nonneg K)])
    have hdom : Integrable (fun y=>2*K^2*(1+(Aterm g d x y)^2)) (mu g ρ) :=
      ((integrable_const _).add hA2).const_mul _
    calc
      _≤∫ y,2*K^2*(1+(Aterm g d x y)^2) ∂mu g ρ := integral_mono hI2 hdom he
      _=2*K^2*(1+∫ y,(Aterm g d x y)^2 ∂mu g ρ) := by
        rw [integral_const_mul,integral_add (integrable_const _) hA2,integral_const];simp
      _≤2*K^2*(1+B/d) := by gcongr
      _≤C/d := by
        apply (le_div_iff₀ hd).mpr
        unfold C
        field_simp
        nlinarith [mul_nonneg (sub_nonneg.mpr hd1) (sq_nonneg K),mul_pos hK (add_pos zero_lt_one hB)]

end ThermalChaos.PathsProofs
