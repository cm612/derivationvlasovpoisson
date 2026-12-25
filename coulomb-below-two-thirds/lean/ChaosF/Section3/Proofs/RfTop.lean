module

public import ChaosF.Section3.Proofs.RfRow
public import ChaosF.Section3.Proofs.RfQ
public import ChaosF.Section3.Proofs.RfSlab
public import ChaosF.Section3.Proofs.RfBox
public import ChaosF.Section3.Proofs.RfVel
public import ChaosF.Section3.Proofs.CpTubes
public import ChaosF.Section3.Proofs.CpCap

/-! # Part F, Section 3: the assembly of `weighted_tubes` (FILE RfTop, prefix `rf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The statement of `weighted_tubes` (Section3/Mixed.lean), from the two estimates of the fixed-time theory and `rf_pairs`. -/
theorem weighted_tubes_final (hS : Work.SignedUnif) (hF : Work.FixedUnif) (hpairs : rf_pairsStmt)
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) :
    ∃ m : ℕ, ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∃ C K' : ℝ, 0 < C ∧ 0 < K' ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → D.Ready T pad Cf cf m₀ m₁ K CR f →
      ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t → ∀ (r : Bool) (g : ℝ), IsLevel N g → cStar ≤ g → ∀ l : ℕ, let U := 2 ^ l * (Uc N r g / 2)
        U ≤ (N : ℝ) ^ 5 → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
          (∀ e, 0 ≤ ω e ∧ (∃ z : Phase, ‖z‖ ≤ (N : ℝ) ^ m ∧ (τ e).path = fun u => (z.1 + u • z.2, z.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc eH N ∧
            (τ e).len = thetaR N r g / max 1 U ∧ (τ e).B = K' * (thetaR N r g * sc eW N / Jr N r g) ∧ (τ e).U = U) ∧
          ∑ e, ω e ≤ C * logScale N ^ m * (D.k * (charge N / D.ε) * sc (Tr r g * eP) N / min 1 U) ∧
          ∀ j, D.kind j = .primary → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ H.entry D j →
            H.shellImpulse D U t₁ t₂ j ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, (τ e).Hit D.φ D.t₀ K' u (D.γ 0 j)), ω e :=
  weighted_tubes_of ζ hζ T pad Cf cf m₀ m₁ (capacity_of hS ζ hζ T pad Cf cf m₀ m₁ 10) (rf_row_final hpairs) hS hF
    rf_slab_piece rf_box_piece rf_vel_piece rf_q_piece

end ChaosF.Proofs

