import VPFPChaos.Hierarchy.EnergyStatic
import VPFPChaos.Hierarchy.MollifyLim
import VPFPChaos.Hierarchy.PowIncrement
import VPFPChaos.Infra.Dynkin.Taylor

open CoulombCutoff MeasureTheory Filter Topology Metric Set Function VPFPChaos.Dynkin
open scoped NNReal ENNReal
namespace VPFPChaos.Hierarchy
variable {k : ℕ}

/-- The transport field `T(z) = (v_i, b_i(z))_i`. -/
noncomputable def Tfield (b : (Fin k → Phase) → Fin k → Pos) (z : Fin k → Phase) : Fin k → Phase :=
  fun i => ((z i).2, b z i)

/-- The right-hand side of the weak inequality tested with `y ↦ φ_δ(z - y)`. -/
noncomputable def Fdel (σ : ℝ) (b : (Fin k → Phase) → Fin k → Pos) (Wf : (Fin k → Phase) → ℝ) (δ : ℝ) (hδ : 0 < δ)
    (f : (Fin k → Phase) → ℝ) (J : Fin k → (Fin k → Phase) → Pos) (z : Fin k → Phase) : ℝ :=
  (∫ y, (genK σ (fun y' : Fin k → Phase => mollifier δ hδ (z - y')) y (b y) - Wf y * mollifier δ hδ (z - y)) * f y)
    + ∑ i : Fin k, ∫ y, inner ℝ (J i y)
        (gradient (fun v => mollifier δ hδ (z - Function.update y i ((y i).1, v))) (y i).2)

/-- **The identity for `F_δ`**. -/
theorem Fdel_eq (σ : ℝ) {Lb : ℝ≥0} (b : (Fin k → Phase) → Fin k → Pos) (hb : LipschitzWith Lb b)
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) {CW : ℝ} (hW0 : ∀ z, 0 ≤ Wf z) (hWb : ∀ z, Wf z ≤ CW)
    (δ : ℝ) (hδ : 0 < δ) {f : (Fin k → Phase) → ℝ} (hfm : Measurable f) {Cg : ℝ} (hfb : ∀ z, |f z| ≤ Cg)
    {𝒦 : Set (Fin k → Phase)} (h𝒦 : IsCompact 𝒦) (hfs : ∀ z, z ∉ 𝒦 → f z = 0)
    {J : Fin k → (Fin k → Phase) → Pos} (hJ : ∀ i, LocallyIntegrable (J i)) (z : Fin k → Phase) :
    Fdel σ b Wf δ hδ f J z =
      (σ * (∑ i, Laplacian.laplacian (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)
          - (∑ i, (inner ℝ (z i).2 (gradient (fun x => mollConv (mollifier δ hδ) f (update z i (x, (z i).2))) (z i).1)
              + inner ℝ (b z i) (gradient (fun v => mollConv (mollifier δ hδ) f (update z i ((z i).1, v))) (z i).2)))
          - (∑ i, ∑ j : Fin 3, fderiv ℝ (fun y => inner ℝ (mollConv (mollifier δ hδ) (J i) y)
              (EuclideanSpace.basisFun (Fin 3) ℝ j)) z (Pi.single i (0, EuclideanSpace.basisFun (Fin 3) ℝ j))))
        - commK δ hδ (Tfield b) f z - mollConv (mollifier δ hδ) (fun y => Wf y * f y) z := by sorry

/-- **The energy inequality for the mollified density** (`δ` fixed). -/
theorem energy_moll (σ : ℝ) (hσ : 0 < σ) (b : (Fin k → Phase) → Fin k → Pos) {Lb : ℝ≥0}
    (hb : LipschitzWith Lb b) (hbx : ∀ z z' : Fin k → Phase, (∀ i, (z i).1 = (z' i).1) → b z = b z')
    (Wf : (Fin k → Phase) → ℝ) (hWm : Measurable Wf) (hW0 : ∀ z, 0 ≤ Wf z) {CW : ℝ} (hWb : ∀ z, Wf z ≤ CW)
    (J : ℝ → Fin k → (Fin k → Phase) → Pos) (hJ : ∀ i, Measurable fun q : ℝ × (Fin k → Phase) => J q.1 i q.2)
    (g : ℝ → (Fin k → Phase) → ℝ) (hg : Measurable fun q : ℝ × (Fin k → Phase) => g q.1 q.2)
    (hg0 : ∀ t z, 0 ≤ g t z) {T : ℝ} (hT : 0 ≤ T) {Cg : ℝ} (𝒦 : Set (Fin k → Phase)) (h𝒦 : IsCompact 𝒦)
    (hgb : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, g t z ≤ Cg) (hgs : ∀ t ∈ Icc (0 : ℝ) T, ∀ z, z ∉ 𝒦 → g t z = 0)
    (w : ℝ → (Fin k → Phase) → ℝ) (hw : ContDiff ℝ 2 fun q : ℝ × (Fin k → Phase) => w q.1 q.2) (hw0 : ∀ t z, 0 < w t z)
    (hJp : ∀ i, ∃ CJ : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ∫⁻ z, (‖J t i z‖₊ : ℝ≥0∞) ^ (256 : ℝ) ≤ ENNReal.ofReal CJ)
    (HI : ∀ ψ : (Fin k → Phase) → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ → HasCompactSupport ψ → (∀ z, 0 ≤ ψ z) →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T →
        ∫ z, ψ z * g t z ≤ (∫ z, ψ z * g s z)
          + ∫ u in s..t, ((∫ z, (genK σ ψ z (b z) - Wf z * ψ z) * g u z)
            + ∑ i : Fin k, ∫ z, inner ℝ (J u i z)
                (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)))
    (δ : ℝ) (hδ : 0 < δ) (s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (htT : t ≤ T) :
      ∫ z, mollConv (mollifier δ hδ) (g t) z ^ (256 : ℕ) * w t z
        ≤ (∫ z, mollConv (mollifier δ hδ) (g s) z ^ (256 : ℕ) * w s z)
        + ∫ u in s..t, ((∫ z, mollConv (mollifier δ hδ) (g u) z ^ (256 : ℕ) * w u z *
            ((fderiv ℝ (fun r : ℝ => w r z) u 1 + (∑ i : Fin k,
                (inner ℝ (z i).2 (gradient (fun x => w u (Function.update z i (x, (z i).2))) (z i).1)
                + inner ℝ (b z i) (gradient (fun v => w u (Function.update z i ((z i).1, v))) (z i).2)
                + σ * Laplacian.laplacian (fun v => w u (Function.update z i ((z i).1, v))) (z i).2))) / w u z
              + (256 / 2) * ∑ i : Fin k, ‖gradient (fun v => Real.log (w u (Function.update z i ((z i).1, v)))) (z i).2‖ ^ 2))
          + (256 * 255 / (2 * σ) + 256 / 2) * ∑ i : Fin k,
              (∫ z, mollConv (mollifier δ hδ) (g u) z ^ (254 : ℕ) * ‖mollConv (mollifier δ hδ) (J u i) z‖ ^ 2 * w u z)
          - ∫ z, 256 * mollConv (mollifier δ hδ) (g u) z ^ (255 : ℕ) * w u z *
              (commK δ hδ (Tfield b) (g u) z + mollConv (mollifier δ hδ) (fun y => Wf y * g u y) z)) := by sorry
end VPFPChaos.Hierarchy
