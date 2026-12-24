module

public import RieszChaos.Proofs.BeStaticL
public import RieszChaos.Proofs.Centring

/-!
# Static-error data: centred truncated kernels and their moment bounds (FILE 3)

For a probability `μ` on `X` and the truncated kernels `K^s = Ks`, `K^b = Kf - Ks`, the
second-point centred kernels `L^s = Ks - ∫Ks` and `L^b = Kb - ∫Kb` are bounded in `L¹` and `L²`
with the row and column bounds of FILE 2.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Second-point centring of a vector kernel. -/
noncomputable def bsCen (μ : Measure X) (K : X → X → Pos) (x z : X) :
    Pos :=
  K x z - ∫ z', K x z' ∂μ

/-- Vector Jensen: `‖∫ F‖² ≤ ∫ ‖F‖²` on a probability space. -/
theorem bs_norm_integral_sq_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → Pos} (hF : Integrable F P)
    (hF2 : Integrable (fun ω => ‖F ω‖ ^ 2) P) :
    ‖∫ ω, F ω ∂P‖ ^ 2 ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P := by
  have h1 : ‖∫ ω, F ω ∂P‖ ≤ ∫ ω, ‖F ω‖ ∂P := norm_integral_le_integral_norm F
  have hn : Integrable (fun ω => ‖F ω‖) P := hF.norm
  have h2 := bs_sq_integral_le hn hF2
  have h3 : 0 ≤ ‖∫ ω, F ω ∂P‖ := norm_nonneg _
  have h4 : 0 ≤ ∫ ω, ‖F ω‖ ∂P := integral_nonneg fun ω => norm_nonneg _
  calc ‖∫ ω, F ω ∂P‖ ^ 2 ≤ (∫ ω, ‖F ω‖ ∂P) ^ 2 := pow_le_pow_left₀ h3 h1 2
    _ ≤ ∫ ω, ‖F ω‖ ^ 2 ∂P := h2


/-- Standing data for the static error at truncation level `δ`: kernels on `X`, the row and column
bounds of FILE 2 (for `Ks`), the velocity-gradient kernel `g` of a centred `Q`, and the two
integration-by-parts identities `hI1` (with `P0` the pairing `∫∫ Q·T`, not the composition)
and `hI2` (with `QT = ∫ Q T` the composition kernel). -/
structure BsData (μ : Measure X) [IsProbabilityMeasure μ] (δ : ℝ) where
  g : X → X → Pos
  Kf : X → X → Pos
  Ks : X → X → Pos
  E : X → Pos
  QT : X → X → ℝ
  P0 : ℝ
  Cg : ℝ
  Cq : ℝ
  Ce : ℝ
  A : ℝ
  B : ℝ
  hδ0 : 0 < δ
  hδ1 : δ ≤ 1
  hCg0 : 0 ≤ Cg
  hCq0 : 0 ≤ Cq
  hA0 : 0 ≤ A
  hB0 : 0 ≤ B
  hgB : ∀ x y, ‖g x y‖ ≤ Cg
  hQTB : ∀ x y, |QT x y| ≤ Cq
  hEB : ∀ x, ‖E x‖ ≤ Ce
  hmeas_g : Measurable (fun p : X × X => g p.1 p.2)
  hmeas_Kf : Measurable (fun p : X × X => Kf p.1 p.2)
  hmeas_Ks : Measurable (fun p : X × X => Ks p.1 p.2)
  hmeas_E : Measurable E
  hmeas_QT : Measurable (fun p : X × X => QT p.1 p.2)
  hg_cent : ∀ x, ∫ y, g x y ∂μ = 0
  hKf_row : ∀ x, Integrable (fun z => Kf x z) μ
  hKs_row : ∀ x, Integrable (fun z => Ks x z) μ
  hKs_col : ∀ z, Integrable (fun x => Ks x z) μ
  hKs_prod : Integrable (fun p : X × X => Ks p.1 p.2) (μ.prod μ)
  hKb_row : ∀ x, Integrable (fun z => ‖Kf x z - Ks x z‖ ^ 2) μ
  hKb_col : ∀ z, Integrable (fun x => ‖Kf x z - Ks x z‖ ^ 2) μ
  hKb_prod : Integrable (fun p : X × X => ‖Kf p.1 p.2 - Ks p.1 p.2‖ ^ 2) (μ.prod μ)
  hKbv_prod : Integrable (fun p : X × X => Kf p.1 p.2 - Ks p.1 p.2) (μ.prod μ)
  hE_def : ∀ x, E x = ∫ z, Kf x z ∂μ
  hrow_s : ∀ x, ∫ z, ‖Ks x z‖ ∂μ ≤ A * δ
  hcol_s : ∀ z, ∫ x, ‖Ks x z‖ ∂μ ≤ A * δ
  hrow_b : ∀ x, ∫ z, ‖Kf x z - Ks x z‖ ^ 2 ∂μ ≤ B / δ
  hcol_b : ∀ z, ∫ x, ‖Kf x z - Ks x z‖ ^ 2 ∂μ ≤ B / δ
  hP0B : |P0| ≤ Cq
  hQT_c1 : ∀ x, ∫ y, QT x y ∂μ = 0
  hQT_c2 : ∀ y, ∫ x, QT x y ∂μ = 0
  hI1 : ∫ q, inner ℝ (g q.1 q.2) (Kf q.1 q.2) ∂(μ.prod μ) = -P0
  hI2 : ∀ z z', ∫ w, inner ℝ (g w z) (Kf w z' - E w) ∂μ = -QT z z'

end RieszChaos.Proofs
