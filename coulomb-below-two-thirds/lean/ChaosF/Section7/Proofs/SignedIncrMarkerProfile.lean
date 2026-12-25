module
public import ChaosF.Section7.Proofs.MarkerMeasurable
public import ChaosF.Section7.Proofs.SignedIncrMarkerConvolution
public import ChaosF.Section7.Proofs.SignedIncrMarkerTranslate

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped ContDiff

/-- The translated-path marker is a convolution of a measurable
bounded supremum profile and the reflected smooth bump. -/
theorem signed_incr_marker_profile (Em : ℝ → ℝ) (X : ℝ → Pos)
    (R : ℝ) (ωm : ℝ → ℝ) (ψ : Pos → ℝ) (a b : ℝ) (hab : a ≤ b)
    (hωm : Continuous ωm) (hωm₀ : ∀ u,0 ≤ ωm u ∧ ωm u ≤ 1)
    (hEm : ∀ t,0 ≤ Em t ∧ Em t ≤ 1)
    (hψ : ContDiff ℝ 2 ψ) (hψ₀ : ∀ z,1<‖z‖ → ψ z=0)
    (C : ℝ) (hC : ∀ x, ∀ j ≤ (2:ℕ), ‖iteratedFDeriv ℝ j (fun z => ψ (-z)) x‖ ≤ C) :
    let M := fun x => PartF.Level1.markerW Em (fun t => X t+R • x) R ωm ψ a b
    ContDiffOn ℝ 2 M (Metric.ball (0:Pos) 3) ∧
      ∀ x ∈ Metric.ball (0:Pos) 3, ∀ j  ≤  (2:ℕ),
        ‖iteratedFDeriv ℝ j M x‖ ≤ C*volume.real (Metric.closedBall (0:Pos) 4) := by
  let f (t : Icc a b) (z : Pos) := Em t*ωm (R⁻¹*‖X t+R • z‖)
  let m := fun z => ⨆ t,f t z
  have hfc (t : Icc a b) : Continuous (f t) :=
    continuous_const.mul (hωm.comp (continuous_const.mul
      (continuous_const.add (continuous_id.const_smul R)).norm))
  have hf₀ (t : Icc a b) (z : Pos) : 0 ≤ f t z ∧ f t z ≤ 1 :=
    mul_unit_bounds (hEm t) (hωm₀ _)
  have hb (z : Pos) : BddAbove (range fun t => f t z) :=
    ⟨1,by rintro _ ⟨t,rfl⟩; exact (hf₀ t z).2⟩
  have hm : Measurable m := (lsc_ciSup_real f hfc hb).measurable
  have hmb (z : Pos) : |m z|  ≤  1 := by
    have h₀ : 0 ≤ m z := (hf₀ ⟨a,le_rfl,hab⟩ z).1.trans (le_ciSup (hb z) ⟨a,le_rfl,hab⟩)
    rw [abs_of_nonneg h₀]
    letI : Nonempty (Icc a b) := ⟨⟨a,le_rfl,hab⟩⟩
    exact ciSup_le (fun t => (hf₀ t z).2)
  let ψ' := fun x : Pos => ψ (-x)
  have hs : ContDiff ℝ 2 ψ' := hψ.comp contDiff_id.neg
  have hψ' (x : Pos) (hx : 1<‖x‖) : ψ' x=0 := hψ₀ _ (by rwa [norm_neg])
  have hh := signed_incr_marker_convolution ψ' m hs hψ' C hC hm hmb
  have he : (fun x => PartF.Level1.markerW Em (fun t => X t+R • x) R ωm ψ a b) =
      fun x => ∫ z,m z*ψ' (x-z) := by
    funext x
    rw [signed_incr_marker_translate Em X R ωm ψ a b x]
    simp [ψ',m,f,neg_sub]
  simpa only [he] using hh

end ChaosF.S7
