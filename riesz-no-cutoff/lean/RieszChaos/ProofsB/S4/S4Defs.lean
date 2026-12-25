module

public import RieszChaos.ProofsB.S4.S4GoodDefs
public import Mathlib.Analysis.Calculus.ContDiff.FaaDiBruno
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Scaled coordinates and the `eq:links` derivative package (job S4)

Definitions for the `eq:links` estimates of TeX 1377–1432.  The coordinates
`(X, hV) / b'` are implemented by the linear maps `scalePhase` and
`unscalePhase`.  The scaled regularised force is
`Q̃(Y, W) = (h / b') Q_l(b' Y, (b' / h) W)`, and the integrated update due to a
single summand is the phase increment `scaledSummandUpdate`.

The derivative hypotheses of S1 (`PredictionScaledForceDerivInput`) and of the
input paths (`ScaledPathDerivInput`) are stated in exactly the scaled
coordinates in which `eq:links` is written.  The good-event predicate and the
majorant `M^l`, `H^l` are imported from `S4GoodDefs` (copied verbatim from the
S3 job).
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff

namespace RieszChaos

/-! ## Scaled phase coordinates `(X, hV) / b` -/

/-- Scaling `(x, v) ↦ (x / b, h v / b)` of TeX 1377. -/
noncomputable def scalePhase (b h : ℝ) (z : Phase) : Phase :=
  ((b⁻¹ : ℝ) • z.1, ((h / b : ℝ)) • z.2)

/-- Inverse scaling `(x, v) ↦ (b x, (b / h) v)`. -/
noncomputable def unscalePhase (b h : ℝ) (z : Phase) : Phase :=
  (b • z.1, ((b / h : ℝ)) • z.2)

lemma scalePhase_apply (b h : ℝ) (z : Phase) :
    scalePhase b h z = ((b⁻¹ : ℝ) • z.1, ((h / b : ℝ)) • z.2) := rfl

lemma unscalePhase_apply (b h : ℝ) (z : Phase) :
    unscalePhase b h z = (b • z.1, ((b / h : ℝ)) • z.2) := rfl

lemma scalePhase_unscalePhase {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (z : Phase) :
    scalePhase b h (unscalePhase b h z) = z := by
  rcases z with ⟨x, v⟩
  apply Prod.ext
  · ext i
    simp [scalePhase, unscalePhase, smul_smul, inv_mul_cancel₀ hb]
  · ext i
    simp only [scalePhase, unscalePhase, smul_smul]
    field_simp [hb, hh]
    simp

lemma unscalePhase_scalePhase {b h : ℝ} (hb : b ≠ 0) (hh : h ≠ 0) (z : Phase) :
    unscalePhase b h (scalePhase b h z) = z := by
  rcases z with ⟨x, v⟩
  apply Prod.ext
  · ext i
    simp [scalePhase, unscalePhase, smul_smul, mul_inv_cancel₀ hb]
  · ext i
    simp only [scalePhase, unscalePhase, smul_smul]
    field_simp [hb, hh]
    simp

@[simp] lemma scalePhase_zero (b h : ℝ) : scalePhase b h (0 : Phase) = 0 := by
  ext i <;> simp [scalePhase]

@[simp] lemma unscalePhase_zero (b h : ℝ) : unscalePhase b h (0 : Phase) = 0 := by
  ext i <;> simp [unscalePhase]

lemma scalePhase_sub (b h : ℝ) (z z' : Phase) :
    scalePhase b h (z - z') = scalePhase b h z - scalePhase b h z' := by
  rcases z with ⟨x, v⟩; rcases z' with ⟨x', v'⟩
  ext i <;> simp [scalePhase, sub_eq_add_neg, smul_add, smul_neg]

lemma scalePhase_smul (b h : ℝ) (c : ℝ) (z : Phase) :
    scalePhase b h (c • z) = c • scalePhase b h z := by
  rcases z with ⟨x, v⟩
  apply Prod.ext <;> ext i <;> simp [scalePhase, smul_smul, mul_comm]

lemma unscalePhase_sub (b h : ℝ) (z z' : Phase) :
    unscalePhase b h (z - z') = unscalePhase b h z - unscalePhase b h z' := by
  rcases z with ⟨x, v⟩; rcases z' with ⟨x', v'⟩
  ext i <;> simp [unscalePhase, sub_eq_add_neg, smul_add, smul_neg]

lemma continuous_scalePhase (b h : ℝ) : Continuous (scalePhase b h) := by
  unfold scalePhase
  fun_prop

lemma continuous_unscalePhase (b h : ℝ) : Continuous (unscalePhase b h) := by
  unfold unscalePhase
  fun_prop

/-! ## Scaled paths, scaled relative paths and the scaled force -/

/-- The path `z ↦ S_{b,h}(γ(r, S_{b,h}⁻¹ z))` in the scaled coordinates. -/
noncomputable def scaledPath (b h : ℝ) (γ : ℝ → Phase → Phase) (r : ℝ) : Phase → Phase :=
  fun z => scalePhase b h (γ r (unscalePhase b h z))

/-- The scaled relative phase of two paths as a function of the scaled initial pair. -/
noncomputable def scaledRelativePath (b h : ℝ) (γ₁ γ₂ : ℝ → Phase → Phase) (r : ℝ)
    (w : Phase × Phase) : Phase :=
  scaledPath b h γ₁ r w.1 - scaledPath b h γ₂ r w.2

/-- The scaled regularised force `Q̃ = (h / b) • Q_l(b • Y, (b / h) • W)`. -/
noncomputable def scaledPredictionQ (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (p : Phase) : Pos :=
  ((h / b : ℝ)) • predictionQ α χ row N lval (b • p.1) (((b / h : ℝ)) • p.2)

/-- The majorant `M^l` evaluated at a scaled relative phase. -/
noncomputable def predictionMScaled (row : ScalesRow) (N : ℕ) (lval b h : ℝ)
    (p : Phase) : ℝ :=
  predictionM row N lval (b • p.1) (((b / h : ℝ)) • p.2)

/-- The row quantity `H^l` for a pair of initial phases (independent paths). -/
noncomputable def predictionHAt (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (z₁ z₂ : Phase) : ℝ :=
  (signH row N / (N : ℝ)) *
    ∫ u in (0 : ℝ)..(signH row N),
      predictionM row N lval
        (position (independentRel Φ s u z₁ z₂))
        (velocity (independentRel Φ s u z₁ z₂))

lemma predictionH_eq_predictionHAt (row : ScalesRow) (N : ℕ) (lval : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i k : Fin N) (Z : Config N) :
    predictionH row N lval Φ s i k Z =
      predictionHAt row N lval Φ s (Z i) (Z k) := by
  rfl

/-! ## The integrated update due to one summand in scaled coordinates -/

/-- Scaled velocity increment due to one summand in the update, as a function of
the scaled initial pair `w = (z₁, z₂)`. -/
noncomputable def scaledVelocitySummand (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (γ₁ γ₂ : ℝ → Phase → Phase) (u : ℝ) (w : Phase × Phase) : Pos :=
  ((N : ℝ)⁻¹) • ∫ r in (0 : ℝ)..u,
    scaledPredictionQ α χ row N lval b h (scaledRelativePath b h γ₁ γ₂ r w)

/-- Scaled integrated update (both phase components) due to one summand. -/
noncomputable def scaledSummandUpdate (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (lval b h : ℝ) (γ₁ γ₂ : ℝ → Phase → Phase) (u : ℝ) (w : Phase × Phase) : Phase :=
  ( ((h)⁻¹ : ℝ) • ∫ r in (0 : ℝ)..u,
      scaledVelocitySummand α χ row N lval b h γ₁ γ₂ r w,
    scaledVelocitySummand α χ row N lval b h γ₁ γ₂ u w )

/-! ## Derivative inputs -/

/-- Pointwise scaled derivative bounds for the regularised force `Q_l`
(the higher-order content of S1 used by `eq:links`).  For every `1 ≤ k ≤ j`,
the `k`-th derivative of `Q̃ = (h/b') Q_l(b' ·, (b'/h) ·)` is bounded by
`C_k (b'/l)^{k-1} h M^l`. -/
structure PredictionScaledForceDerivInput
    (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (lval : ℝ) (j : ℕ) where
  /-- Constants `C_k`. -/
  C : ℕ → ℝ
  C_nonneg : ∀ k, 0 ≤ C k
  /-- The scaled derivative bounds. -/
  deriv : ∀ k, 1 ≤ k → k ≤ j → ∀ p : Phase,
    ‖iteratedFDeriv ℝ k
        (fun q : Phase =>
          scaledPredictionQ α χ row N lval (signBPrime row N) (signH row N) q) p‖ ≤
      C k * (signBPrime row N / lval) ^ (k - 1) *
        signH row N * predictionMScaled row N lval (signBPrime row N) (signH row N) p

/-- Scaled derivative bounds for an input path family `γ : ℝ → Phase → Phase`.
First derivatives are `O(1)`, each further derivative costs `b'/l`. -/
structure ScaledPathDerivInput
    (b h lval : ℝ) (γ : ℝ → Phase → Phase) (j : ℕ) where
  /-- Constants `D_m`. -/
  D : ℕ → ℝ
  D_nonneg : ∀ m, 0 ≤ D m
  /-- Smoothness in the scaled initial phase on `[0, h]`. -/
  contDiff : ∀ r ∈ Set.Icc (0 : ℝ) h, ContDiff ℝ (j : ℕ∞) (scaledPath b h γ r)
  /-- The derivative bounds. -/
  deriv : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ m, 1 ≤ m → m ≤ j → ∀ z : Phase,
    ‖iteratedFDeriv ℝ m (scaledPath b h γ r) z‖ ≤
      D m * (b / lval) ^ (m - 1)

/-- The explicit Faà di Bruno constant multiplying `(b'/l)^{j-1} H^l`. -/
noncomputable def predictionLinkConstant
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ}
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j) : ℝ :=
  ∑ cpart : OrderedFinpartition j,
    hQ.C cpart.length *
      ∏ m : Fin cpart.length,
        (h₁.D (cpart.partSize m) + h₂.D (cpart.partSize m))

lemma predictionLinkConstant_nonneg
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ} {lval : ℝ} {j : ℕ}
    {γ₁ γ₂ : ℝ → Phase → Phase}
    (hQ : PredictionScaledForceDerivInput α χ row N lval j)
    (h₁ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₁ j)
    (h₂ : ScaledPathDerivInput (signBPrime row N) (signH row N) lval γ₂ j) :
    0 ≤ predictionLinkConstant hQ h₁ h₂ := by
  unfold predictionLinkConstant
  refine Finset.sum_nonneg ?_
  intro part _
  refine mul_nonneg (hQ.C_nonneg _) ?_
  refine Finset.prod_nonneg ?_
  intro m _
  exact add_nonneg (h₁.D_nonneg (part.partSize m)) (h₂.D_nonneg (part.partSize m))

/-- Comparability of the majorant `M^l` along the actual relative path with the
majorant along the independent relative path (the neighbourhood statement
following `eq:links`, TeX 1432–1435). -/
def MajorantComparable
    (row : ScalesRow) (N : ℕ) (lval b h K : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (γ₁ γ₂ : ℝ → Phase → Phase) (s : ℝ)
    (w₀ : Phase × Phase) : Prop :=
  ∀ r ∈ Set.Icc (0 : ℝ) h,
    predictionMScaled row N lval b h (scaledRelativePath b h γ₁ γ₂ r w₀) ≤
      K * predictionMAt row N lval Φ s r
        (unscalePhase b h w₀.1) (unscalePhase b h w₀.2)

end RieszChaos
