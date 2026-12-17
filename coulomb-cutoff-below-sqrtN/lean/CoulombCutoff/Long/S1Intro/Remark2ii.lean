module

public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Short.S2Log.Defs
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Remark 2(ii) of rev3: entropy bound when `W = f_in`

Realises Remark 2(ii) of rev3 (L230-237; node B.1.3): "When `W = f_in` we also obtain
`sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≲ N^{α_β + ν}`, where `Ent(P | Q) := ∫ log(dP/dQ) dP` when
`P ≪ Q` and `+∞` otherwise." Mathlib's `InformationTheory.klDiv` is this quantity for probability
measures (`+∞` unless `P ≪ Q`), so `Ent(F_N(t) | f_t^{⊗N}) = klDiv (law of Z(t)) (f_t dz)^{⊗N}`.
The following sentence ("in general the entropy estimate holds with `f_t` replaced by a positive
density `g_t` at `L¹` distance `O(1/N)`") is the entropy clause of the deduction relative to `g`
(B.2.12, `long_deduction`) and is not repeated here.

Reading: "`W = f_in`" is `IsLongDatum fin n fin` (so `f_in` is a positive `C²` density, the reference
density is the datum itself, and `g_t = f_t`, L566); `C` depends on `ω, T, β, c, C₀, ν, n` and the
datum, chosen before `f`, `N`, `K_ε`, `Φ`; hypotheses of Theorem 1 as in `LongMainStatement`
(`β ≤ 67/120 ∨ DispersionHyp`, D17), `N ≥ 2` (D6).

Main declarations: `remark2ii_entropy`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Remark 2(ii)** (rev3 L230-233; B.1.3): `sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≤ C N^{α_β + ν}`
when `W = f_in`. -/
theorem remark2ii_entropy :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ, 0 < c →
    ∀ C₀ ν : ℝ, 0 < ν → ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum fin n fin → ∃ C : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
            (Measure.pi (fun _ : Fin N => vlasovMeasure f t)) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (alphaBeta β + ν)) := by
  sorry

end CoulombCutoff
