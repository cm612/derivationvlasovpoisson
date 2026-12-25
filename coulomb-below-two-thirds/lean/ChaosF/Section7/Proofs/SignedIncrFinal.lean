module
public import ChaosF.Section7.Proofs.SignedIncrAbsolute
public import ChaosF.Section7.Proofs.SignedIncrSigned
public import ChaosF.Section7.Proofs.SignedIncrVariance
public import ChaosF.Section7.Proofs.SignedIncrPointwiseActual

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6

/-- All four bounds for the exact matching increment, with one
constant and one logarithmic power. -/
theorem incr_mean_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (_hχ : RadialCutoff χ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0 < C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N), N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl * logScale N ^ ml) → ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C * logScale N ^ m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C * logScale N ^ m) Zh S M → ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)), ∀ e ∈ C₁, ∀ ω : Fin n → Pos × Pos, let Λ := C' * logScale N ^ m'; let D₀ := dpair F L χ Zh M e
        ∫ x, |Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e| ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / scRf N ^ 2 * D₀) ∧
        |∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw L.I.a Zh M e)| ≤ Λ * (charge N / scRf N ^ 2 * D₀ * (gz 4 N * (scRho N / scRf N) ^ 2 + D₀ / scRf N)) ∧
        ∫ x, Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ^ 2 ∂(F.pairLaw L.I.a Zh M e) ≤ Λ * (charge N / F.E.ε N ^ 2 * (charge N / scRf N ^ 2) * D₀ ^ 2) ∧
        ∀ ω, |Xinc F L χ Zh M ξ C₁ ω e| ≤ Λ * sStar2 F.E N := by
  obtain ⟨Ca,hCa,Na,ha⟩ := signed_incr_absolute_proof P hP Bs T pad Cf cf χ A C m Cl ml
  obtain ⟨Cs,hCs,ms,Ns,hs⟩ := signed_incr_signed_proof P hP Bs T pad Cf cf χ A hA C m Cl ml
  obtain ⟨Cv,hCv,Nv,hv⟩ := signed_incr_variance_proof P hP Bs T pad Cf cf χ A C m Cl ml
  obtain ⟨Cp,hCp,Np,hp⟩ := signed_incr_pointwise_proof P hP Bs T pad Cf cf χ A C m Cl ml
  let C' := Ca+Cs+Cv+Cp
  let m' := max 1 ms
  have hC' : 0<C' := by unfold C'; linarith
  refine ⟨C',hC',m',max Na (max Ns (max Nv Np)),?_⟩
  intro F N L hN h ho Zh S hS n M hM ξ C₁ e he ω
  dsimp only
  let d := dpair F L χ Zh M e
  let q := charge N
  let R := scRf N
  let ε := F.E.ε N
  let z := logScale N
  have hd : 0 ≤ d := signed_dpair_nonneg F L χ Zh M e
  have hz : 1 ≤ z := RepulsiveChaos.StepRest.step_logScale_one_le h.two
  have hq : 0 ≤ q := by unfold q charge; positivity
  have hz₁ : z ≤ z^m' := by
    simpa only [pow_one] using pow_le_pow_right₀ hz (le_max_left 1 ms)
  have hzₛ : z^ms ≤ z^m' := pow_le_pow_right₀ hz (le_max_right 1 ms)
  have hzp : 1 ≤ z^m' := one_le_pow₀ hz
  have hA' : Ca*z ≤ C'*z^m' := mul_le_mul (by unfold C'; linarith) hz₁ (by linarith) hC'.le
  have hS' : Cs*z^ms ≤ C'*z^m' := mul_le_mul (by unfold C'; linarith) hzₛ (by positivity) hC'.le
  have hV' : Cv*z ≤ C'*z^m' := mul_le_mul (by unfold C'; linarith) hz₁ (by linarith) hC'.le
  have hP' : Cp ≤ C'*z^m' := (by unfold C'; linarith : Cp ≤ C').trans <|
    le_mul_of_one_le_right hC'.le hzp
  refine ⟨?_,?_,?_,fun ω' => ?_⟩
  · exact (ha F N L (by omega) h ho Zh S hS n M hM ξ C₁ e ω).trans
      (mul_le_mul_of_nonneg_right hA' (by change 0 ≤ q/R^2*d; positivity))
  · exact (hs F N L (by omega) h ho Zh S hS n M hM ξ C₁ e ω).trans
      (mul_le_mul_of_nonneg_right hS' (by
        change 0 ≤ q/R^2*d*(gz 4 N*(scRho N/R)^2+d/R)
        have hgz : 0 ≤ gz 4 N := Real.rpow_nonneg (Nat.cast_nonneg N) _
        have hR₀ : 0 ≤ R := Real.rpow_nonneg (Nat.cast_nonneg N) _
        exact mul_nonneg (mul_nonneg (div_nonneg hq (sq_nonneg R)) hd)
          (add_nonneg (mul_nonneg hgz (sq_nonneg _)) (div_nonneg hd hR₀))))
  · exact (hv F N L (by omega) h ho Zh S hS n M hM ξ C₁ e ω).trans
      (mul_le_mul_of_nonneg_right hV' (by change 0 ≤ q/ε^2*(q/R^2)*d^2; positivity))
  · exact (hp F N L (by omega) h ho Zh S hS n M hM ξ C₁ e ω').trans
      (mul_le_mul_of_nonneg_right hP' (by
        unfold sStar2
        exact div_nonneg hq (Real.rpow_nonneg (Nat.cast_nonneg N) _)))

end ChaosF.S7
