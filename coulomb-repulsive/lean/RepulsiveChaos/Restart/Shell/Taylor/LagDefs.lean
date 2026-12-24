module

public import RepulsiveChaos.Restart.Shell.Defs

/-! Auxiliary definitions for the fixed-lag Taylor split of ST11: the row function `rowR`, the
first-order displacement `flowLin` of the reference point, and the first variation `lagLin` of the
centred score in its first mark at one lag. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology

/-- Row function of the shell kernel: `z ↦ ∫ pairScore(s; z, w) dμ_s(w)`. -/
noncomputable def rowR (f : ℝ → Phase → ℝ) (K : Pos → Pos) (s : ℝ) (z : Phase) : ℝ :=
  ∫ w, pairScore f K s z w ∂markLaw f s

/-- First-order displacement of the reference point at lag `u` (`s = t + u`). -/
noncomputable def flowLin (N : ℕ) (φ : ℝ → ℝ → Phase → Phase) (t u : ℝ) (z e : Phase) : Phase :=
  fderiv ℝ (φ (t+u) t) z (stepUnscale N e)

/-- First variation in the first mark of the centred score at lag `u`. -/
noncomputable def lagLin (f : ℝ → Phase → ℝ) (K : Pos → Pos) (N : ℕ) (φ : ℝ → ℝ → Phase → Phase)
    (t u : ℝ) (z z' e : Phase) : ℝ :=
  let p := φ (t+u) t z
  let q := φ (t+u) t z'
  let d := flowLin N φ t u z e
  inner ℝ (fderiv ℝ (score f (t+u)) p d) (K (p.1-q.1)) +
    inner ℝ (score f (t+u) p - score f (t+u) q) (fderiv ℝ K (p.1-q.1) d.1) -
    fderiv ℝ (rowR f K (t+u)) p d

end RepulsiveChaos
