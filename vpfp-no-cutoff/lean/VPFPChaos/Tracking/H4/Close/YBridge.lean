module

public import VPFPChaos.Tracking.Interface.H4
public import VPFPChaos.Tracking.Interface.H2

/-!
# Bridge between the H4 interface objects and the H2 objects

The H4 interface repeats the H2 definitions. This file records the identifications used by the
energy step: the marginal, the force, the mollifier, the solution predicate and the backward
predicate of H4 are those of H2.

Main declarations: `trkH4y_hk_eq_H2`, `trkH4y_mollifier_toH2`, `trkH4y_isSol_toH2`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set Filter
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The H4 marginal is the H2 marginal. -/
theorem trkH4y_hk_eq_H2 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (k : ℕ) (hk : k ≤ n) (α : ℝ)
    (u : ℝ → Phase → ℝ) (Gfun : ℝ → Phase → Pos) (mfun : ℝ → ℝ)
    (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos))
    (Z : Config n × Noise n → ℝ → Config n) (t s : ℝ) :
    trkH4_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s
      = trkH2_hk φ m N b M0 T E k hk α u Gfun mfun fIn W Z t s := rfl

/-- The H4 mollifier is an H2 mollifier. -/
theorem trkH4y_mollifier_toH2 {φ : Pos → ℝ} (h : trkH4_Mollifier φ) : trkH2_Mollifier φ :=
  ⟨h.nonneg, h.radial, h.contDiff, h.support, h.integral⟩

/-- The H4 force is the H2 force. -/
theorem trkH4y_forceN_eq (N : ℕ) {n : ℕ} (z : Config n) (i : Fin n) :
    trkH4_forceN N z i = trkH2_forceN N z i := rfl

/-- An H4 solution is an H2 solution. -/
theorem trkH4y_isSol_toH2 {N : ℕ} {ν : ℝ} {n : ℕ} {T : ℝ} {z0 : Config n}
    {w : Fin n → C(ℝ≥0, Pos)} {Z : ℝ → Config n} (h : trkH4_IsSolN N ν T z0 w Z) :
    trkH2_IsSolN N ν T z0 w Z :=
  ⟨h.continuousOn, h.noCollision, h.position, h.velocity⟩

end VPFPChaos.Tracking.H4.Close
