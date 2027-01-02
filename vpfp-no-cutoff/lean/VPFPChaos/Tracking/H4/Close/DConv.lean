module

public import VPFPChaos.Tracking.H4.Close.DUnif

/-!
# Conversions between the H2 and H3 interface objects

`trkH2_IsSolN` and `trkH3_IsSolN` have the same fields, the mollifier hypotheses agree, and the H2 and
H3 marginals `trkH2_hk`, `trkH3_hk` coincide. These conversions let the H3 bounds (`trkH4d_uniform_D`)
be applied to the H2 objects.

Main declarations: `trkH4d_isSol_toH3`, `trkH4d_mollifier_toH3`, `trkH4d_hk_toH3`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open scoped NNReal
open VPFPChaos.Tracking.Interface

/-- The H2 solution predicate is the H3 one. -/
lemma trkH4d_isSol_toH3 {N : ℕ} {ν : ℝ} {n : ℕ} {T : ℝ} {z0 : Config n} {w : Fin n → C(ℝ≥0, Pos)}
    {Z : ℝ → Config n} (h : trkH2_IsSolN N ν T z0 w Z) : trkH3_IsSolN N ν T z0 w Z :=
  ⟨h.continuousOn, h.noCollision, h.position, h.velocity⟩

/-- The H2 mollifier hypothesis is the H3 one. -/
lemma trkH4d_mollifier_toH3 {φ : Pos → ℝ} (h : trkH2_Mollifier φ) : trkH3_Mollifier φ :=
  ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- The H2 marginal is the H3 marginal. -/
lemma trkH4d_hk_toH3 {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos} {n k : ℕ}
    (hk : k ≤ n) {α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} {mfun : ℝ → ℝ}
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {Z : Config n × Noise n → ℝ → Config n} {t s : ℝ} :
    trkH3_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s := rfl

end VPFPChaos.Tracking.H4.Close
