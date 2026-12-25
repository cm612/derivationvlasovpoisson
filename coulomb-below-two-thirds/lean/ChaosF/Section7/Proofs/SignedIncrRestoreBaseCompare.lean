module

public import ChaosF.Section7.Proofs.SignedIncrRestoreMarker
public import ChaosF.Section7.Proofs.SignedIncrSplit
public import ChaosF.Section6.Proofs.RestorePosition
public import ChaosF.Section6.Proofs.RestoreMultiplier

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6
open scoped NNReal

/-- Restoration changes the clipped predictor by a radius times the
restored row and the multiplier by the same row at its multiplier scale.
The marker and score themselves do not change. -/
theorem signed_restore_base_compare {F : Pred} {N n : ℕ}
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (L : Restart N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    (A : ℝ) (hA : 8 ≤ A) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (hNA : NonAdj F L.I.a A Zh M)
    (e : Fin n) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos)
    (hEm : ∀ t, L.Em t ∈ Icc (0:ℝ) 1)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N)
    (Lφ Lχ : ℝ≥0) (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ)
    (t : ℝ) (ht : t ∈ Icc L.I.a F.θ) :
    let s := L.I.a
    let i := (M e).1
    let j := (M e).2
    let Z₁ := shift Zh (freeze M C₁ e (glue M ξ ω))
    let Z₂ := shift Zh (freeze M C₂ e (glue M ξ ω))
    let w (Z : Config N) := F.mult s Z i j*F.mark s Z L.Em i j
    let W := ∑ k ∈ signedRestoreChanged M C₁ C₂ e,
      (F.Bw s Zh (Icc F.α F.θ) i k+F.Bw s Zh (Icc F.α F.θ) j k)
    ‖(F.dz s Z₁ i j t).1-(F.dz s Z₂ i j t).1‖ ≤ (3000*max 0 (Bs 1)+728)*scRf N*W ∧
    |w Z₁-w Z₂| ≤ ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))*gz 2 N)*W := by
  let s := L.I.a
  let η₁ := freeze M C₁ e (glue M ξ ω)
  let η₂ := freeze M C₂ e (glue M ξ ω)
  let Z₁ := shift Zh η₁
  let Z₂ := shift Zh η₂
  let U := signedRestoreChanged M C₁ C₂ e
  let i := (M e).1
  let j := (M e).2
  have hη₁ : ∀ k, ‖η₁ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₁ ω e
  have hη₂ : ∀ k, ‖η₂ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₂ ω e
  obtain ⟨hi₁,hj₁⟩ := signed_restore_freeze_ends M hM C₁ e (glue M ξ ω)
  obtain ⟨hi₂,hj₂⟩ := signed_restore_freeze_ends M hM C₂ e (glue M ξ ω)
  have hi : η₁ i=η₂ i := hi₁.trans hi₂.symm
  have hj : η₁ j=η₂ j := hj₁.trans hj₂.symm
  have hU k (hk : k ∉ U) : η₁ k=η₂ k :=
    signed_restore_freeze_eq_off_changed M C₁ C₂ hC e (glue M ξ ω) k hk
  have hmark := signed_restore_marker_freeze P Bs T pad Cf cf L h hP A hA Zh M hM hNA
    e C₁ C₂ hC ξ ω L.Em hR hexp
  have hm : F.mark s Z₂ L.Em i j ∈ Icc (0:ℝ) 1 := ChaosF.Proofs.pi_mark_unit s Z₂ hP L.Em hEm i j
  refine ⟨restore_predictor_relative s Zh η₁ η₂ P Bs T pad Cf cf h hexp hη₁ hη₂
    i j U hi hj hU hR hτ t ht,?_⟩
  change |F.mult s Z₁ i j*F.mark s Z₁ L.Em i j-F.mult s Z₂ i j*F.mark s Z₂ L.Em i j| ≤ _
  rw [show F.mark s Z₁ L.Em i j=F.mark s Z₂ L.Em i j from hmark, ←sub_mul, abs_mul, abs_of_nonneg hm.1]
  exact (mul_le_of_le_one_right (abs_nonneg _) hm.2).trans
    (restore_mult_price s Zh η₁ η₂ P Bs T pad Cf cf h hP hφ hχ hexp hη₁ hη₂ i j U
      hi hj hU hR hτ hRf hRv hVU)

end ChaosF.S7
