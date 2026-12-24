module
public import RepulsiveChaos.Stress.Setting

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- (GM1d-type) Domination of densities on a subset: a measure with density `g ≤ c0 f` on `F ⊆ S` and mass scaled by `c⁻¹`,
where `c0 ≤ c`, is dominated by the density `f` on `S`. -/
theorem withDensity_dominated {α : Type*} [MeasurableSpace α] (μ : Measure α) {F S : Set α} (hF : MeasurableSet F)
    (hS : MeasurableSet S) (hFS : F ⊆ S) (g f : α → ℝ≥0∞) {c0 : ℝ≥0∞}
    (hc0 : c0 ≠ 0) (hc0' : c0 ≠ ⊤) (hgf : ∀ x ∈ F, g x ≤ c0 * f x) (m : Measure α) (c : ℝ≥0∞) (hc : c0 ≤ c)
    (hm : m = c⁻¹ • (μ.restrict F).withDensity g) :
    m ≤ (μ.restrict S).withDensity f := by
  subst hm
  have hc0pos : 0 < c0 := pos_iff_ne_zero.2 hc0
  have hcpos : 0 < c := lt_of_lt_of_le hc0pos hc
  have hk : c⁻¹ * c0 ≤ 1 := by
    rcases eq_or_ne c ⊤ with htop | htop
    · simp [htop]
    · calc c⁻¹ * c0 ≤ c⁻¹ * c := by gcongr
        _ = 1 := ENNReal.inv_mul_cancel hcpos.ne' htop
  have hae : ∀ᵐ x ∂(μ.restrict F), g x ≤ c0 * f x := (ae_restrict_mem hF).mono fun x hx => hgf x hx
  refine Measure.le_iff.2 fun A hA => ?_
  rw [smul_apply, withDensity_apply _ hA, withDensity_apply _ hA, smul_eq_mul]
  have h1 : ∫⁻ a in A, g a ∂(μ.restrict F) ≤ c0 * ∫⁻ a in A, f a ∂(μ.restrict F) := by
    rw [← lintegral_const_mul' c0 f hc0']
    exact lintegral_mono_ae (ae_restrict_of_ae hae)
  have hmono : (μ.restrict F).restrict A ≤ (μ.restrict S).restrict A :=
    Measure.restrict_mono (le_refl A) (Measure.restrict_mono hFS le_rfl)
  have h2 : ∫⁻ a in A, f a ∂(μ.restrict F) ≤ ∫⁻ a in A, f a ∂(μ.restrict S) :=
    lintegral_mono' hmono le_rfl
  calc c⁻¹ * ∫⁻ a in A, g a ∂(μ.restrict F)
      ≤ c⁻¹ * (c0 * ∫⁻ a in A, f a ∂(μ.restrict F)) := by gcongr
    _ = (c⁻¹ * c0) * ∫⁻ a in A, f a ∂(μ.restrict F) := (mul_assoc _ _ _).symm
    _ ≤ 1 * ∫⁻ a in A, f a ∂(μ.restrict F) := by gcongr
    _ = ∫⁻ a in A, f a ∂(μ.restrict F) := one_mul _
    _ ≤ ∫⁻ a in A, f a ∂(μ.restrict S) := h2

end RepulsiveChaos
