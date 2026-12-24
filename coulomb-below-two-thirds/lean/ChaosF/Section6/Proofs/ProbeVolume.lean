module
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal NNReal

/-- A near-identity map need only be anti-Lipschitz on the relevant domain,
not differentiable: Hausdorff measure equals volume on a finite product of reals. -/
theorem probe_volume_inverse_lip {ι : Type*} [Fintype ι] (S Q : Set (ι → ℝ)) (f : (ι → ℝ) → (ι → ℝ))
    (K : ℝ≥0) (hanti : ∀ x ∈ S, ∀ y ∈ S, dist x y ≤ (K:ℝ)*dist (f x) (f y)) :
    volume (S ∩ f ⁻¹' Q)  ≤  (K:ℝ≥0∞)^(Fintype.card ι) * volume Q := by
  classical
  have hinj : InjOn f S := by
    intro x hx y hy hxy
    exact dist_eq_zero.mp (le_antisymm ((hanti x hx y hy).trans (by simp [hxy])) dist_nonneg)
  let g := Function.invFunOn f S
  have hleft : LeftInvOn g f S := hinj.leftInvOn_invFunOn
  have hright : ∀ z ∈ f '' S, g z ∈ S ∧ f (g z)=z := by
    rintro z ⟨x,hx,rfl⟩
    rw [hleft hx]
    exact ⟨hx,rfl⟩
  have hlip : LipschitzOnWith K g (f '' S ∩ Q) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    have h := hanti (g x) (hright x hx.1).1 (g y) (hright y hy.1).1
    rwa [(hright x hx.1).2,(hright y hy.1).2] at h
  have hsub : S ∩ f ⁻¹' Q ⊆ g '' (f '' S ∩ Q) := by
    intro x hx
    exact ⟨f x,⟨⟨x,hx.1,rfl⟩,hx.2⟩,hleft hx.1⟩
  have hh := hlip.hausdorffMeasure_image_le (d := (Fintype.card ι : ℝ)) (by positivity)
  rw [hausdorffMeasure_pi_real,ENNReal.rpow_natCast] at hh
  have hmono : volume (f '' S ∩ Q) ≤ volume Q := measure_mono inter_subset_right
  exact (measure_mono hsub).trans (hh.trans (by gcongr))

end ChaosF.Proofs
