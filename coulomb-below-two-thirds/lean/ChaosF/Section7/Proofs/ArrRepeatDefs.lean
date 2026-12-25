module

public import ChaosF.Section7.Proofs.SignedPhysicalOccupation
public import ChaosF.Section7.RestartDefs

/-! # Positive envelopes for a source repeated in the past and the matrix -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical S6 S7
open scoped ENNReal

variable {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)

noncomputable def arr_rep_tw (x z : Phase) : ℝ :=
  min 1 (charge N * scTau N * ∫ t in Icc F.α F.θ,
    ((scRf N + ‖(F.E.φ t (L.I.from' b) x - F.E.φ t (L.I.from' b) z).1‖) ^ 3)⁻¹)

def arr_rep_speed {n : ℕ} (R : ℝ) (w : Fin (n+2) → Phase) : Prop :=
  ‖(F.E.φ F.α (L.I.from' b) (w 0) - F.E.φ F.α (L.I.from' b) (w 1)).2‖ ≤ R

noncomputable def arr_rep_weight (j : Fin 3) (w : Fin 3 → Phase) : ℝ :=
  if arr_rep_speed F L b (n:=1) (4*logScale N^2) w ∧
      L.I.near F.E b (w 0) (w 2) ∧
      (∀ t ∈ Icc F.α F.θ, ‖(F.E.φ t (L.I.from' b) (w j) -
        F.E.φ t (L.I.from' b) (w 2)).1‖ ≤ (N:ℝ)^6)
  then L.I.pb F.E b (w 0) (w 2) * arr_rep_tw F L b (w j) (w 2)
  else 0

noncomputable def arr_rep_majorant (j : Fin 3) (G J : Finset ℝ) (w : Fin 3 → Phase) :
    ℝ≥0∞ :=
  let s := L.I.from' b
  (∑ r∈G, ENNReal.ofReal (32*charge N/r^2) *
    signedOcc F.E.φ s L.I.a (L.I.b+L.I.h) (w 0) (4*r) (w 2)) *
  (∑ v∈J, ENNReal.ofReal (8*charge N*scTau N/v^3) *
    signedOcc F.E.φ s F.α (F.θ+scTau N) (w j) (8*v) (w 2))

structure arr_RepSetup (F : Pred) {N : ℕ} (L : Restart N) (b : Bool) (pad Cf cf : ℝ) : Prop where
  env : F.E.Good pad Cf cf
  padded : L.I.from' b ∈ paddedWindow F.E.T pad
  start : F.α ≤ L.I.a
  order : L.I.a ≤ L.I.b
  short : L.I.b - L.I.a ≤ L.I.h
  finish : L.I.b + L.I.h ≤ F.θ + scTau N
  inside : Icc F.α (F.θ+scTau N) ⊆ paddedWindow F.E.T pad
  small : Cf*((F.θ+scTau N)-F.α)^2 ≤ 1/4
  hpos : 0 < L.I.h

end ChaosF.Proofs
