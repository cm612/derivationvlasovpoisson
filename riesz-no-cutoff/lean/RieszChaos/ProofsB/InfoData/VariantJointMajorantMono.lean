module
public import RieszChaos.ProofsB.InfoData.VariantJointPicardReg
public import RieszChaos.ProofsB.InfoData.PerturbPicardMajorants

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped Interval
namespace W1VariantJointPicard
variable {J ell : ℕ} {T R K A α ρ : ℝ} {χ : ℝ→ℝ} {s : Set (ParameterSpace ell)} (P : W1VariantJointPicard J ell T R K A α ρ χ s)

theorem density_bound_mono {n j : ℕ} {a b : ℝ→ℝ} (h : P.DensityBound n j a)
    (hab : ∀ t∈Icc 0 T,a t≤b t) : P.DensityBound n j b :=
  fun t q hq=>(h t q hq).trans (hab _ (P.clamp_abs_mem t))

theorem path_bound_mono {n j : ℕ} {a b : ℝ→ℝ} (h : P.PathBound n j a)
    (hab : ∀ t∈Icc 0 T,a t≤b t) : P.PathBound n j b :=
  fun t ht σ hσ r hr q hq=>(h t ht σ hσ r hr q hq).trans (hab t ht)

end W1VariantJointPicard
end RieszChaos.ProofsB
