module

public import VPFPChaos.Tracking.BackwardRefData

/-!
# Definitions of the Kolmogorov backward core

`trkCK_U`: the backward test `U s z = ∫ J_a(y, (Φ^w_{s,t} z).1) dW(w)` of a `RefData` datum.
`trkCK_Lop`: the generator `L_s g (z) = v·∇_x g + E(s,x)·∇_v g + ν Δ_v g`, in the form of the
pde field of `trkP3_BackwardCore`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.Core

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.S2 VPFPChaos.Tracking.Interface VPFPChaos.Tracking.P3
open scoped NNReal ENNReal

/-- The backward test `U s z = ∫ J_a(y, (Φ^w_{s,t} z).1) dW(w)`. -/
noncomputable def trkCK_U {T C₀ ν : ℝ} {E : ℝ → Pos → Pos} (hField : trkS2_FieldData T C₀ E)
    (hT : 0 ≤ T) (hν0 : 0 ≤ ν) (φ : Pos → ℝ) (a : ℝ) (y : Pos) (jc : Fin 3)
    (W : Measure C(ℝ≥0, Pos)) (t s : ℝ) (z : Phase) : ℝ :=
  ∫ w : C(ℝ≥0, Pos), trkP3_Ja φ a y (trkS2_flowMap hField hT hν0 w s t z).1 jc ∂W

/-- The generator `L_s g (z) = v·∇_x g + E(s,x)·∇_v g + ν Δ_v g`. -/
noncomputable def trkCK_Lop (E : ℝ → Pos → Pos) (ν s : ℝ) (g : Phase → ℝ) (z : Phase) : ℝ :=
  inner ℝ z.2 (gradient (fun x => g (x, z.2)) z.1)
    + inner ℝ (E s z.1) (gradient (fun v => g (z.1, v)) z.2)
    + ν * Laplacian.laplacian (fun v => g (z.1, v)) z.2

end VPFPChaos.Tracking.Core
