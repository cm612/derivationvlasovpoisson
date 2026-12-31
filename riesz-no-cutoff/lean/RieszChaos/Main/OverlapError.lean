module

public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import RieszChaos.Infra.Asymptotics

/-! # The error term of `theo:overlap`

Kept apart from the statement of the theorem, so that proofs can use it. -/

@[expose] public section

namespace RieszChaos

/-- The time-dependent factor `N^{-ω} + τ N^ω`, with
`ω = coulombOmega = 19/400`, in the bound `eq:overlap` of `theo:overlap`
(`Coulomb-subcritical-rev1.tex`, TeX 225–233).  Here `τ = t - s ≥ 0` is the
time gap; the full bound is `C * (N : ℝ)^ε * overlapError N (t - s)`. -/
noncomputable def overlapError (N : ℕ) (τ : ℝ) : ℝ :=
  (N : ℝ) ^ (-coulombOmega) + τ * (N : ℝ) ^ coulombOmega

/-- With the `Real.rpow` convention at zero (`0^x = 0` for `x ≠ 0`), the
factor `overlapError N τ` of `eq:overlap` (`theo:overlap`, TeX 225–233)
vanishes at `N = 0`. -/
lemma overlapError_zero (τ : ℝ) : overlapError 0 τ = 0 := by
  unfold overlapError
  have hω : coulombOmega ≠ 0 := ne_of_gt coulombOmega_pos
  have hω' : -coulombOmega ≠ 0 := neg_ne_zero.mpr hω
  simp [Real.zero_rpow hω', Real.zero_rpow hω]

/-- For `N ≥ 1` and `τ ≥ 0`, the factor `overlapError N τ` of `eq:overlap`
(`theo:overlap`, TeX 225–233) is nonnegative. -/
lemma overlapError_nonneg {N : ℕ} (hN : 1 ≤ N) {τ : ℝ} (hτ : 0 ≤ τ) :
    0 ≤ overlapError N τ := by
  unfold overlapError
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have h₁ : 0 ≤ (N : ℝ) ^ (-coulombOmega) := Real.rpow_nonneg hNpos.le _
  have h₂ : 0 ≤ (N : ℝ) ^ coulombOmega := Real.rpow_nonneg hNpos.le _
  exact add_nonneg h₁ (mul_nonneg hτ h₂)

/-- At `N = 0` the full right-hand side `N^ε * overlapError N τ` of
`eq:overlap` (`theo:overlap`, TeX 225–233) vanishes for `ε > 0` under the
`Real.rpow` convention `0^ε = 0`. -/
lemma overlapBound_zero (ε : ℝ) (hε : 0 < ε) (τ : ℝ) :
    ((0 : ℕ) : ℝ) ^ ε * overlapError 0 τ = 0 := by
  have hε0 : ((0 : ℕ) : ℝ) ^ ε = 0 := by
    simpa using Real.zero_rpow (ne_of_gt hε)
  rw [hε0, zero_mul]

/-- At `N = 0`, the two laws appearing in `theorem_overlap` (`theo:overlap`,
TeX 225–233) are both the unique Dirac law on the one-point space `Config 0`:
the empty product `productLaw f t 0` and the pushforward `particleLaw S (f s)
(t - s)`.  Hence their paper total-variation distance vanishes, showing that
the `N = 0` instance of the theorem is automatic and the intended `N → ∞`
content is unchanged. -/
lemma tvDistPaper_particleLaw_productLaw_zero
    (S : ℝ → Config 0 → Config 0) (hS : IsRieszParticleFlow 2 S)
    (f : ℝ → Phase → ℝ) (s t : ℝ) :
    tvDistPaper (particleLaw S (f s) (t - s)) (productLaw f t 0) = 0 := by
  let x : Config 0 := fun i => Fin.elim0 i
  have hpart : particleLaw S (f s) (t - s) = MeasureTheory.Measure.dirac x := by
    unfold particleLaw pushforwardLaw initialProductLaw productMeasure
    rw [MeasureTheory.Measure.pi_of_empty (fun _ : Fin 0 => oneParticleMeasure (f s)) x,
      MeasureTheory.Measure.map_dirac' (hS.measurable (t - s))]
    congr 1
    exact Subsingleton.elim _ _
  have hprod : productLaw f t 0 = MeasureTheory.Measure.dirac x := by
    unfold productLaw productMeasure
    exact MeasureTheory.Measure.pi_of_empty (fun _ : Fin 0 => oneParticleMeasure (f t)) x
  rw [hpart, hprod, tvDistPaper_self]

end RieszChaos
