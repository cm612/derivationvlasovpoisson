module

public import CoulombCutoff.Long.S2Law.VPLongUnique

/-!
# Solution bounds on `[-1, T+1]` for rev3 data: the statement and its proof (R3.2.1)

Holds `VPBoundsLong` and `vp_bounds_long` (rev3 L514-540; node B.2.9), moved here from
`Long/S2Law/Bounds.lean` (which re-exports them) so that the reference density
(`Long/S2Law/ReferenceDensity.lean`, imported by `Bounds.lean` through `Conventions`) can use the
flow bounds. The proof is assembled from `VPLongUnique` (`vpLong_field_uniform`, uniform by
uniqueness of classical solutions) and `VPLongChain` (`vpLong_regularity_chain`). See
`Bounds.lean` for the description and the deviations from the paper.

Main declarations: `VPBoundsLong`, `vp_bounds_long`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
/-- The regularity and decay bounds of rev3 R3.2.1 (L514-540; B.2.9) on `[-1, T+1]` for a solution
`f` with characteristics `φ` and reference weight `W` (`W_t = W ∘ φ_{0,t}`). -/
structure VPBoundsLong (ω : ℝ) (W : Phase → ℝ) (n : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (T C α : ℝ) : Prop where
  /-- Exponent `α ∈ (0, 1)`. -/
  alpha_mem : α ∈ Set.Ioo (0 : ℝ) 1
  /-- `|E_t| ≤ C`. -/
  field_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ C
  /-- `E_t ∈ C²`. -/
  field_contDiff : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (selfField ω f t)
  /-- `|∇E_t| ≤ C`. -/
  fderiv_field_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ C
  /-- `|∇²E_t| ≤ C`. -/
  hess_field_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
    ‖iteratedFDeriv ℝ 2 (selfField ω f t) x‖ ≤ C
  /-- Bounded spatial density. -/
  density_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x, spatialDensity f t x ≤ C
  /-- `ρ_{f_t}` is `α`-Hölder. -/
  density_holder : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
    HolderWith (Real.toNNReal C) (Real.toNNReal α) (spatialDensity f t)
  /-- `∇ρ_{f_t}` is bounded (`ρ_{f_t} ∈ C¹`). -/
  density_grad_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 1 (spatialDensity f t) ∧
    ∀ x, ‖fderiv ℝ (spatialDensity f t) x‖ ≤ C
  /-- The flow is `C²` with bounded first and second derivatives. -/
  flow_bounds : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
    ContDiff ℝ 2 (φ s t) ∧ ∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C
  /-- The first derivatives of the flow are `α`-Hölder. -/
  flow_holder : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
    HolderWith (Real.toNNReal C) (Real.toNNReal α) (fderiv ℝ (φ s t))
  /-- `f_t ≤ C W_t`. -/
  f_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, f t z ≤ C * W (φ 0 t z)
  /-- `|∇f_t| ≤ C W_t`. -/
  grad_f_le : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * W (φ 0 t z)
  /-- Weighted spatial `C^α` bound on `∇f_t`: for `|x - x'| ≤ 1`,
  `|∇f_t(x, v) - ∇f_t(x', v)| ≤ C |x - x'|^α ⟨v⟩^{-n}`. -/
  grad_f_holder : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x x' v : Pos, ‖x - x'‖ ≤ 1 →
    ‖fderiv ℝ (f t) (x, v) - fderiv ℝ (f t) (x', v)‖ ≤ C * ‖x - x'‖ ^ α * angleBr v ^ (-n)

/-- **Solution bounds on `[-1, T+1]`** (rev3 R3.2.1, L514-540; B.2.9): for every sign `ω`, `T > 0`
and datum of `eq:data` there are `C` and `α ∈ (0, 1)` such that every classical solution `f` with
`f 0 = f_in` and every family `φ` of its characteristics satisfy `VPBoundsLong`. -/
theorem vp_bounds_long :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ C α : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f →
      f 0 = fin → ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
        VPBoundsLong ω W n f φ T C α := by
  intro ω hω T hT W n fin hD
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CE, hCE⟩ := vpLong_field_uniform hω' T hD
  obtain ⟨C, α, hα, hch⟩ := vpLong_regularity_chain hω' hT hD CE
  refine ⟨C, α, fun f hf hf0 φ hφ => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ :=
    hch f φ hf hf0 hφ (hCE f hf hf0)
  exact ⟨hα, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩

end CoulombCutoff
