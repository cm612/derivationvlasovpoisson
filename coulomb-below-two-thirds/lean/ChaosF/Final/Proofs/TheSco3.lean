module

public import ChaosF.Final.Proofs.TheSco7
public import ChaosF.Final.Proofs.TheSco5
public import ChaosF.Final.Proofs.TheRbd3

/-! # Thermal score, lemmas S3 (parametric integrals) and S4 (bounds of the Hessian formula)

S3 `tsc_intC`: a parametric integral over a compact interval of `C^n` integrands with jointly continuous bounded
`z`-derivatives is `C^n` with bounded `z`-derivatives.
S4 `tsc_R_bound`: `R_t(w) = D(h ∘ φ_{0,t})(w) + γ · tsc_scoT f φ t w` is `C^3` in `w` with derivatives of order `≤ 3`
bounded uniformly in `t ∈ (-1/2, 3/2)`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- The right-hand side of S2 as a function of `w`. -/
noncomputable def tsc_R (g : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (γ : ℝ) (t : ℝ)
    (w : Phase) : Phase →L[ℝ] ℝ :=
  fderiv ℝ (fun u : Phase => Real.log (g (φ 0 t u)) + γ / 2 * ‖(φ 0 t u).2‖ ^ 2) w + γ • tsc_scoT f φ t w

/-- S3 (parametric integral): `C^n` integrands with jointly continuous, uniformly bounded `z`-derivatives. -/
theorem tsc_intC {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    (G : ℝ → Phase → W) (a b : ℝ) {n : ℕ}
    (hC : ∀ s ∈ uIcc a b, ContDiff ℝ n (G s))
    (hJ : ∀ j ≤ n, ContinuousOn (fun p : ℝ × Phase => iteratedFDeriv ℝ j (G p.1) p.2) (uIcc a b ×ˢ univ))
    (hB : ∀ j ≤ n, ∃ B : ℝ, ∀ s ∈ uIcc a b, ∀ z : Phase, ‖iteratedFDeriv ℝ j (G s) z‖ ≤ B) :
    ContDiff ℝ n (fun z : Phase => ∫ s in a..b, G s z) ∧
      ∀ j ≤ n, ∃ B : ℝ, ∀ z : Phase, ‖iteratedFDeriv ℝ j (fun z : Phase => ∫ s in a..b, G s z) z‖ ≤ B :=
  prc5_intC n W G a b hC hJ hB

/-- S4 (bounds of the Hessian formula): `tsc_R` is `C^3` and its derivatives of order `≤ 3` are bounded
uniformly in `t ∈ paddedWindow 1 (1/2)` and `w`. Uses MS of order 4 (`the_ladder`), joint regularity
(`the_joint`), and the bounds on `h = log g + γ|v|²/2` of orders `1..4`. -/
theorem tsc_R_bound {g : Phase → ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} (hS : TheSetup g f φ)
    (γ : ℝ)
    (hg : ∀ j : ℕ, 1 ≤ j → j ≤ 4 → ∃ B : ℝ, ∀ z : Phase,
      ‖iteratedFDeriv ℝ j (fun w : Phase => Real.log (g w) + γ / 2 * ‖w.2‖ ^ 2) z‖ ≤ B) :
    (∀ t ∈ paddedWindow 1 (1 / 2), ContDiff ℝ 3 (fun w : Phase => tsc_R g f φ γ t w)) ∧
      ∃ C : ℝ, ∀ t ∈ paddedWindow 1 (1 / 2), ∀ w : Phase, ∀ j ≤ 3,
        ‖iteratedFDeriv ℝ j (fun u : Phase => tsc_R g f φ γ t u) w‖ ≤ C := by
  obtain ⟨C₁, hA⟩ := trb_A_bound hS γ hg
  obtain ⟨C₂, hT1⟩ := trb_T1_bound hS
  obtain ⟨C₃, hT2⟩ := trb_T2_bound hS
  obtain ⟨C₄, hR⟩ := trb_R1_bound hS
  have hI : ∀ t ∈ paddedWindow 1 (1 / 2), t ∈ I2 := fun t ht => by
    have ht' : -(1 / 2 : ℝ) < t ∧ t < 1 + 1 / 2 := ht
    exact ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
  have key : ∀ t ∈ paddedWindow 1 (1 / 2), ContDiff ℝ 3 (fun w : Phase => tsc_R g f φ γ t w) ∧
      ∀ w : Phase, ∀ j ≤ 3, ‖iteratedFDeriv ℝ j (fun u : Phase => tsc_R g f φ γ t u) w‖ ≤
        |C₁| + |γ| * (|C₂| + |C₃| + |C₄|) := by
    intro t ht
    obtain ⟨hA1, hA2⟩ := hA t (hI t ht)
    obtain ⟨hT1a, hT1b⟩ := hT1 t (hI t ht)
    obtain ⟨hT2a, hT2b⟩ := hT2 t (hI t ht)
    obtain ⟨hRa, hRb⟩ := hR t ht
    exact trb_assemble (A := fun w : Phase => fderiv ℝ (fun u : Phase =>
        (Real.log (g (φ 0 t u)) + γ / 2 * ‖(φ 0 t u).2‖ ^ 2)) w)
      (B₁ := fun w : Phase => (innerSL ℝ (E f t w.1) : Pos →L[ℝ] ℝ).comp (ContinuousLinearMap.fst ℝ Pos Pos))
      (B₂ := fun w : Phase => (innerSL ℝ (E f 0 (φ 0 t w).1) : Pos →L[ℝ] ℝ).comp
        (fderiv ℝ (fun u : Phase => (φ 0 t u).1) w))
      (B₃ := fun w : Phase => ∫ s in (0 : ℝ)..t,
        (innerSL ℝ (deriv (fun r : ℝ => E f r (φ s t w).1) s) : Pos →L[ℝ] ℝ).comp
          (fderiv ℝ (fun u : Phase => (φ s t u).1) w))
      γ hA1 hT1a hT2a hRa hA2 hT1b hT2b hRb
  exact ⟨fun t ht => (key t ht).1, |C₁| + |γ| * (|C₂| + |C₃| + |C₄|), fun t ht w j hj => (key t ht).2 w j hj⟩

end ChaosF.Proofs
