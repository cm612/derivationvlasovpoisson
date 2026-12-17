module

public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Infra.VP.Bounds
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Infra.Probability.Superadditivity
public import CoulombCutoff.Infra.Probability.Pinsker

/-!
# Auxiliary facts for the return from `g` to `f` (rev3 §2.3, step 6; node B.1.8)

* `vp_mass_eq_one_of_isLongDatum`: mass conservation `∫ f_t = 1` for a datum of `eq:data`
  (same proof as `vp_mass_eq_one`, which does not use the short-datum hypotheses beyond `∫ f_in = 1`);
* `tv_of_conditioned`: the abstract conditioning argument behind `tv_of_likelihood` (rev3
  L746-754): an exchangeable probability law `P` on `Fin N → Phase` with
  `P|_A ≤ e^M π` on a symmetric event `A` of mass `≥ 1 - δ`, `π = ν^{⊗N}`, has `k`-marginals within
  `C₁ (δ + √(k (M + 2δ)/N))` of `ν^{⊗k}` in `tvDist`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Mass conservation for a datum of `eq:data` (B.1.8). -/
theorem vp_mass_eq_one_of_isLongDatum {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {W : Phase → ℝ} {n : ℝ}
    {fin : Phase → ℝ} (hfin : IsLongDatum W n fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ) : ∫ z, f t z = 1 := by
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hcont : ∀ a b, Continuous (φ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf hφ).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, φ b a (φ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ b a b z, hφ.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := φ 0 t, invFun := φ t 0, left_inv := hinv 0 t, right_inv := hinv t 0,
      continuous_toFun := hcont 0 t, continuous_invFun := hcont t 0 }
  calc ∫ z, f t z = ∫ z, fin (φ 0 t z) := by
        congr 1; funext z; rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
    _ = ∫ z, fin z :=
        (IsVlasovCharacteristic.measurePreserving_of_classical hω hf hφ 0 t).integral_comp
          e.measurableEmbedding fin
    _ = 1 := hfin.integral_eq_one

/-- The initial law of a datum of `eq:data` is a probability measure (B.1.8). -/
theorem initialLaw_isProb_of_isLongDatum {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) (N : ℕ) : IsProbabilityMeasure (initialLaw fin N) := by
  have h1 : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal h.integrable
        (Filter.Eventually.of_forall fun z => h.nonneg z), h.integral_eq_one]
    simp
  unfold initialLaw
  infer_instance

/-- `f_t dz` is a probability measure when `f_t ≥ 0` is integrable of mass one (B.1.8). -/
theorem isProbabilityMeasure_vlasovMeasure_of_nonneg {g : ℝ → Phase → ℝ} {t : ℝ}
    (hnn : ∀ z, 0 ≤ g t z) (hI : Integrable (g t)) (hint : ∫ z, g t z = 1) :
    IsProbabilityMeasure (vlasovMeasure g t) := by
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (Filter.Eventually.of_forall hnn), hint]
  simp

/-- **Conditioning, superadditivity, Pinsker** (rev3 L746-754; B.1.8, G39; risk M). Informal proof:
`P_A = P(A)^{-1} P|_A` is exchangeable (`A` symmetric), `P_A ≪ π` with `dP_A/dπ ≤ e^M/P(A)`, so
`KL(P_A ‖ π) ≤ M - log P(A) ≤ M + 2δ` for `δ ≤ 1/2`; `klDiv_marginal_mul_le` on `⌊N/k⌋ ≥ N/(2k)`
blocks and `tvDist_le_sqrt_klDiv` give `tvDist(P_A^{(k)}, ν^{⊗k}) ≤ 2 √(k (M+2δ)/N)`; finally
`tvDist(P^{(k)}, P_A^{(k)}) ≤ 2δ/(1-δ) ≤ 4δ`; for `δ > 1/2` use `tvDist ≤ 2 ≤ 4δ`. -/
theorem tv_of_conditioned :
    ∃ C₁ : ℝ, ∀ (ν : Measure Phase) [IsProbabilityMeasure ν] (N : ℕ)
      (P : Measure (Config N)) [IsProbabilityMeasure P]
      (_ : ∀ σ : Equiv.Perm (Fin N), P.map (fun Z i => Z (σ i)) = P)
      (A : Set (Config N)), MeasurableSet A →
      (∀ σ : Equiv.Perm (Fin N), (fun (Z : Config N) i => Z (σ i)) ⁻¹' A = A) →
      ∀ M δ : ℝ, 0 ≤ M → 0 ≤ δ →
      P.restrict A ≤ ENNReal.ofReal (Real.exp M) • Measure.pi (fun _ : Fin N => ν) →
      P Aᶜ ≤ ENNReal.ofReal δ →
      ∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k →
        tvDist (P.map (fun Z (i : Fin k) => Z (Fin.castLE hk i)))
            (Measure.pi (fun _ : Fin k => ν)) ≤
          C₁ * (δ + Real.sqrt (k * (M + 2 * δ) / N)) := by
  sorry

end CoulombCutoff
