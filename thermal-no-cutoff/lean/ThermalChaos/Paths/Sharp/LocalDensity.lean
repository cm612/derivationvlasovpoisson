module
public import ThermalChaos.Setting.Equilibrium.Canonical
public import ThermalChaos.Paths.Force.Radial

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem sharp_W_upper (g : Geometry) (R : ℝ) (hR : 0<R) :
    ∃ W₀ : ℝ, 0≤W₀ ∧ ∀ x : Pos, ‖x‖≤R→W g x≤W₀ := by
  cases g with
  | torus => exact ⟨0,le_rfl,fun x _=>le_rfl⟩
  | trap w =>
    refine ⟨w^2*R^2/2,by positivity,?_⟩
    intro x hx
    unfold W
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hx 2) (sq_nonneg _)) (by norm_num)

theorem canonical_lower_on_ball (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ R : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hR : 0<R) :
    ∃ c : ℝ,0<c ∧ ∀ ρ : Position g→ℝ,probabilityDensity g Cρ ρ→∀ x : Pos,‖x‖≤R→
      c≤canonicalRho g s β ρ x := by
  obtain ⟨U₀,hU₀,hsh⟩ := EquilibriumProofs.ea_shape_bounds g hg s β Cρ hβ hCρ
  obtain ⟨W₀,hW₀,hW⟩ := sharp_W_upper g R hR
  let Z := ∫ x : Position g,Real.exp (-β*W g x.val) ∂positionMeasure g
  have hI := EquilibriumProofs.ec_expW_integrable g hg β hβ
  have hZ : 0<Z := EquilibriumProofs.integral_pos_of_pos_fun g _ (fun x=>Real.exp_pos _) hI
  let K := Real.exp (β*U₀)*Z
  have hK : 0<K := by unfold K;positivity
  let c := Real.exp (-β*U₀-β*W₀)/K
  have hc : 0<c := by unfold c;positivity
  refine ⟨c,hc,?_⟩
  intro ρ hρ x hx
  obtain ⟨hint,hpos⟩ := EquilibriumProofs.thermalNorm_facts_proof g hg s β Cρ hβ hCρ ρ hρ
  have hnorm : thermalNorm g s β ρ≤K := by
    unfold thermalNorm K Z
    rw [←integral_const_mul]
    apply integral_mono hint (hI.const_mul _)
    intro y
    have h := (hsh ρ hρ y.val).2
    rw [show β*U₀-β*W g y.val=β*U₀+(-β*W g y.val) by ring,Real.exp_add] at h
    exact h
  have hshape : Real.exp (-β*U₀-β*W₀)≤thermalShape g s β ρ x := by
    apply le_trans _ (hsh ρ hρ x).1
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_left (hW x hx) hβ.le]
  unfold canonicalRho
  rw [le_div_iff₀ hpos]
  calc
    _≤c*K := mul_le_mul_of_nonneg_left hnorm hc.le
    _=Real.exp (-β*U₀-β*W₀) := by unfold c;field_simp
    _≤_ := hshape

theorem rho_lower_ae_ball (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ R : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hR : 0<R) :
    ∃ c : ℝ,0<c ∧ ∀ ρ : Position g→ℝ,Equilibrium g s β Cρ ρ→
      ∀ᵐ x ∂positionMeasure g,‖x.val‖≤R→c≤ρ x := by
  obtain ⟨c,hc,h⟩ := canonical_lower_on_ball g hg s β Cρ R hβ hCρ hR
  refine ⟨c,hc,?_⟩
  intro ρ hρ
  filter_upwards [hρ.gibbs] with x hx
  rw [hx]
  exact h ρ hρ.density x.val

theorem mu_lower_on_ball (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ R : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hR : 0<R) :
    ∃ c : ℝ,0<c ∧ ∀ ρ : Position g→ℝ,Equilibrium g s β Cρ ρ→∀ S : Set (Position g),
      MeasurableSet S→(∀ x∈S,‖x.val‖≤R)→ENNReal.ofReal c * positionMeasure g S≤mu g ρ S := by
  obtain ⟨c,hc,h⟩ := rho_lower_ae_ball g hg s β Cρ R hβ hCρ hR
  refine ⟨c,hc,?_⟩
  intro ρ hρ S hS hb
  rw [mu,withDensity_apply _ hS]
  rw [←Measure.restrict_apply_univ (μ:=positionMeasure g) (s:=S),←lintegral_const]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (h ρ hρ),ae_restrict_mem hS] with x hx hxS
  exact ENNReal.ofReal_le_ofReal (hx (hb x hxS))

end ThermalChaos.PathsProofs
