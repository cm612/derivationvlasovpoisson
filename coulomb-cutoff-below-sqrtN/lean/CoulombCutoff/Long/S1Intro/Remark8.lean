module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S1Intro.Visits

/-!
# Remark 8 of rev3: symmetric non-i.i.d. initial laws

Realises Remark 8 of rev3 (L777-787; node B.1.14): "Let the initial law have a symmetric density
`R_N` relative to `f_in^{⊗N}` with `‖R_N‖_{L^r(f_in^{⊗N})} ≤ N^c` for some fixed `r > 1`, `c > 0`.
Then Theorems 1 and 3 still hold with constants depending also on `r, c`. Indeed Hölder transfers
any polynomial order of probability by starting with a higher order. For the new likelihood one
adds `log R_N` at the initial point, whose two tails beyond `u > 0` under the new law are bounded
by `e^{-u}` and `N^{cr} e^{-(r-1)u}`. The same conditioning argument gives `eq:tv`." Theorem 4 is
not claimed.

Lean form:
* `densityLaw fin N R = R · f_in^{⊗N}` (`initialLaw` with density `R`); `IsSymmetricDensity`:
  `R ≥ 0` measurable, invariant under permutations of the labels, `∫ R d f_in^{⊗N} = 1` (a
  probability law), `‖R‖_{L^r(f_in^{⊗N})} ≤ N^c` (`eLpNorm`);
* `Remark8Statement`: with `ℙ` replaced by `densityLaw` (for all `N ≥ 2` and `R = R_N` as above,
  the constants depending on `r, c`): (1) `eq:max` and `eq:likelihood` hold with probability
  `≥ 1 - C N^{-D}`, the likelihood being `log(F_N^R/f_t^{⊗N})(Z(t)) = log R_N(Z_0) + logRatio`, since
  `F_N^R(t, Z) = R_N(Φ_{-t} Z) F_N(t, Z)`; (2) `eq:tv` for the marginals of the law of `Z(t)` under
  the new initial law; (3) `eq:visitlaw` with probability `≥ 1 - C N^{-D}`, with `h₀` depending only on
  `‖∇E‖_∞` as in `VisitsStatement` (chosen first, before `r, c` and everything else).

Reading: `r` is the Hölder exponent of the hypothesis (not the Sobolev `r`); the clause
`0 < R_N(Z₀)` is part of the good event (junk value of `log 0`); `C` depends on `r, c` and the
dependencies of Theorem 1, chosen before `f`, `N`, `R_N`, `K_ε`, `Φ`.

Main declarations: `densityLaw`, `IsSymmetricDensity`, `Remark8Statement`, `remark8_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The initial law with density `R` relative to `f_in^{⊗N}` (rev3 Remark 8; B.1.14). -/
noncomputable def densityLaw (fin : Phase → ℝ) (N : ℕ) (R : Config N → ℝ) : Measure (Config N) :=
  (initialLaw fin N).withDensity (fun Z => ENNReal.ofReal (R Z))

/-- `R` is a symmetric probability density relative to `f_in^{⊗N}` with
`‖R‖_{L^r(f_in^{⊗N})} ≤ N^c` (rev3 L777-780; B.1.14). -/
def IsSymmetricDensity (fin : Phase → ℝ) (N : ℕ) (r c : ℝ) (R : Config N → ℝ) : Prop :=
  Measurable R ∧ (∀ Z, 0 ≤ R Z) ∧ (∀ σ : Equiv.Perm (Fin N), ∀ Z, R (fun i => Z (σ i)) = R Z) ∧
    ∫ Z, R Z ∂(initialLaw fin N) = 1 ∧
    eLpNorm R (ENNReal.ofReal r) (initialLaw fin N) ≤ ENNReal.ofReal ((N : ℝ) ^ c)

/-- **Remark 8** (rev3 L777-787; B.1.14): Theorems 1 (`eq:max`, `eq:likelihood`, `eq:tv`) and 3
under a symmetric initial law with an `L^r` density. -/
def Remark8Statement : Prop :=
  ∀ G : ℝ, ∃ h₀ : ℝ, 0 < h₀ ∧
  ∀ r c : ℝ, 1 < r → 0 < c →
  ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c' : ℝ, 0 < c' →
  ∀ C₀ D ν : ℝ, 0 < D → 0 < ν →
  ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin →
  ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c') →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ R : Config N → ℝ, IsSymmetricDensity fin N r c R →
        densityLaw fin N R {Z₀ | ¬ ((∀ i, ∀ t ∈ Set.Icc (0 : ℝ) T,
              phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i)) ≤ C * etaScale β N) ∧
            0 < R Z₀ ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, 0 < jointDensity Φ fin t (Φ t Z₀) ∧
              0 < ∏ i, f t (Φ t Z₀ i) ∧
              |logRatio Φ f fin t Z₀ + Real.log (R Z₀)| ≤ C * (N : ℝ) ^ (alphaBeta β + ν))} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-D)) ∧
        (∀ k : ℕ, ∀ hk : k ≤ N, 1 ≤ k → ∀ t ∈ Set.Icc (0 : ℝ) T,
          tvDist (((densityLaw fin N R).map (Φ t)).map (fun Z i => Z (Fin.castLE hk i)))
              (productLaw f t k) ≤
            C * Real.sqrt k * (N : ℝ) ^ (-bBeta β + ν)) ∧
        ((∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
          densityLaw fin N R {Z₀ | ∃ a b : ℝ, 0 ≤ a ∧ a ≤ b ∧ b ≤ T ∧ b - a ≤ h₀ ∧
              C * (N : ℝ) ^ (-deltaBeta β + ν) <
                |(pairEncounterCount Φ (cutoffScale β N) (Set.Icc a b) Z₀ : ℝ) /
                    ((N : ℝ) ^ 2 * cutoffScale β N ^ 2) - collisionRate f (Set.Icc a b)|} ≤
            ENNReal.ofReal (C * (N : ℝ) ^ (-D)))

/-- rev3 Remark 8 (L777-787; B.1.14). Route: Hölder against Theorem 1 and 3 with a higher order of
probability, tails of `log R_N`, the conditioning argument for `eq:tv`. -/
theorem remark8_holds : Remark8Statement := by
  sorry

end CoulombCutoff
