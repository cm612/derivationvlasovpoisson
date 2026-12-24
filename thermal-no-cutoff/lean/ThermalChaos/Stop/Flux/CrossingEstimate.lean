module

public import ThermalChaos.Stop.Flux.CrossingPoint
public import ThermalChaos.Stop.Shared.ExitMarkov
public import ThermalChaos.Setting.GeometryProofs

/-! Gate E2b, block A.  `crossing_estimate` (A8a, frozen statement in `Stop/Flux.lean`, TeX L638-651): the
Markov + Tonelli assembly `exit_markov_of` with `ψ = annulusSpeed`, the deterministic crossing `crossing_det`
(a close encounter at scale `b` forces annulus speed `≥ b` before its time) and the spatial bound
`annulus_pointwise`; the time weight is the one of `twoPairs_exit_of`. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Measurability of the annulus speed on configurations (for `exit_markov_of`). -/
theorem annulusSpeed_measurable (g : Geometry) (N : ℕ) (b : ℝ) :
    Measurable (annulusSpeed g b : Config g N → ℝ≥0∞) := by
  have hV (k : Fin N) : Measurable (fun Y : Config g N => (Y k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  unfold annulusSpeed
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
  unfold cr_ann_term
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.setOf_and]
    exact (measurableSet_le measurable_const (pairDist_config_measurable g N i j)).inter
      (measurableSet_le (pairDist_config_measurable g N i j) measurable_const)
  · exact ENNReal.measurable_ofReal.comp (((hV i).sub (hV j)).norm)

/-- `crossing_estimate` (A8a, frozen statement in `Stop/Flux.lean`), assembled from `exit_markov_of`,
`crossing_det`, `annulus_pointwise`. -/
theorem crossing_estimate_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
      ∀ b : ℝ, 0 < b → b ≤ q N →
        initialLaw g β ρ N (closeEncounter g s a ρ M A T N b) ≤
          ENNReal.ofReal (timeWeight C M A T * ((N:ℝ)^2 * b^2 + N * b)) := by
  have ha : 0 < a := hrow.1
  have ha' : a < 1/16 := hrow.2.1
  obtain ⟨C₁, hC₁, N₁, hP⟩ := annulus_pointwise g hg s β Cρ a hβ hCρ hrow
  refine ⟨C₁ + 3 * β, by linarith, N₁, fun T hT ρ heq N hN hN2 M hM b hb hbq => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hρ := heq.density
  have hτ := (stopTime_facts g hg s Cρ a hCρ ha ha' ρ hρ N hN2 A hA).2.2.2.1 M
  have h1 := exit_markov_of g hg s β Cρ a hCρ hβ ha ha' ρ heq N hN2 M A T hA
    (fun _ => annulusSpeed g b) ((annulusSpeed_measurable g N b).comp measurable_snd)
    (closeEncounter g s a ρ M A T N b) (ENNReal.ofReal b) hτ
    (fun Z hZ => crossing_det g hg s a ρ N hN2 M A T b hb hbq Z hZ)
  have hW1 : 0 ≤ Real.exp (A * T) := (Real.exp_pos _).le
  have hW2 : 1 ≤ Real.exp (A * T) := Real.one_le_exp (mul_nonneg hA hT)
  have he12 : Real.exp (3 * β * M * Real.exp (A * T)) ≤
      Real.exp ((C₁ + 3 * β) * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hM0 hW1) hC₁.le])
  have hKle : ∀ t : ℝ, 0 ≤ t → t ≤ T → β * (M + Kfun M A t) ≤ 3 * β * M * Real.exp (A * T) := by
    intro t ht0 htT
    have hexp : Real.exp (A * t) ≤ Real.exp (A * T) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left htT hA)
    have hKt : Kfun M A t ≤ 2 * M * Real.exp (A * T) := by
      unfold Kfun
      have := mul_le_mul_of_nonneg_left hexp (by linarith : (0:ℝ) ≤ 2 * M)
      linarith
    have hMW : M ≤ M * Real.exp (A * T) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left hMW hβ.le, mul_le_mul_of_nonneg_left hKt hβ.le]
  have hq0 : (0:ℝ) < q N := by
    unfold q
    exact inv_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hpt' : ∀ t ∈ Icc (0:ℝ) T, stoppedExpect g s β a ρ M A N t (annulusSpeed g b) ≤
      ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
        ((N:ℝ)^2 * b^3 + N * b^2)) := by
    intro t ht
    refine (hP ρ heq N hN hN2 M A hM hA t ht.1 b hb hbq).trans (ENNReal.ofReal_le_ofReal ?_)
    have hex : Real.exp (β * (M + Kfun M A t)) ≤ Real.exp (3 * β * M * Real.exp (A * T)) :=
      Real.exp_le_exp.2 (hKle t ht.1 ht.2)
    have hpos : 0 ≤ (N:ℝ)^2 * b^3 + N * b^2 := by positivity
    calc C₁ * Real.exp (β * (M + Kfun M A t)) * ((N:ℝ)^2 * b^3 + N * b^2)
        ≤ C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * ((N:ℝ)^2 * b^3 + N * b^2) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex hC₁.le) hpos
      _ = _ := rfl
  have hint : ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (annulusSpeed g b) ≤
      ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
        ((N:ℝ)^2 * b^3 + N * b^2)) * ENNReal.ofReal T := by
    calc ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (annulusSpeed g b)
        ≤ ∫⁻ _t in Icc 0 T, ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
            ((N:ℝ)^2 * b^3 + N * b^2)) := setLIntegral_mono measurable_const (fun t ht => hpt' t ht)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hpos : 0 ≤ C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * ((N:ℝ)^2 * b^3 + N * b^2) := by
    have : 0 ≤ (N:ℝ)^2 * b^3 + N * b^2 := by positivity
    exact mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) this
  -- cancel the factor `b` (the annulus speed integral is `b` times the closeEncounter weight)
  have hfin : ENNReal.ofReal b * initialLaw g β ρ N (closeEncounter g s a ρ M A T N b) ≤
      ENNReal.ofReal b * ENNReal.ofReal ((C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
        ((N:ℝ)^2 * b^2 + N * b)) * T) := by
    refine h1.trans (hint.trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_mul hpos, ← ENNReal.ofReal_mul hb.le]
    congr 1
    ring
  have hbinv : ENNReal.ofReal (1 / b) * ENNReal.ofReal b = 1 := by
    rw [← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hb.ne', ENNReal.ofReal_one]
  have hP' : initialLaw g β ρ N (closeEncounter g s a ρ M A T N b) ≤
      ENNReal.ofReal ((C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
        ((N:ℝ)^2 * b^2 + N * b)) * T) := by
    calc initialLaw g β ρ N (closeEncounter g s a ρ M A T N b)
        = ENNReal.ofReal (1 / b) * (ENNReal.ofReal b * initialLaw g β ρ N
            (closeEncounter g s a ρ M A T N b)) := by
          rw [← mul_assoc, hbinv, one_mul]
      _ ≤ ENNReal.ofReal (1 / b) * (ENNReal.ofReal b * ENNReal.ofReal ((C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
            ((N:ℝ)^2 * b^2 + N * b)) * T)) := mul_le_mul_of_nonneg_left hfin zero_le
      _ = ENNReal.ofReal ((C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
            ((N:ℝ)^2 * b^2 + N * b)) * T) := by
          rw [← mul_assoc, hbinv, one_mul]
  refine hP'.trans (ENNReal.ofReal_le_ofReal ?_)
  have htw : C₁ * T * Real.exp (3 * β * M * Real.exp (A * T)) ≤ timeWeight (C₁ + 3 * β) M A T := by
    unfold timeWeight
    have h1' : C₁ * T ≤ (C₁ + 3 * β) * (1 + T) := by nlinarith
    calc C₁ * T * Real.exp (3 * β * M * Real.exp (A * T))
        ≤ (C₁ + 3 * β) * (1 + T) * Real.exp (3 * β * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
      _ ≤ (C₁ + 3 * β) * (1 + T) * Real.exp ((C₁ + 3 * β) * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_left he12 (mul_nonneg (by linarith) (by linarith))
  have hnn : 0 ≤ (N:ℝ)^2 * b^2 + N * b := by positivity
  calc (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * ((N:ℝ)^2 * b^2 + N * b)) * T
      = (C₁ * T * Real.exp (3 * β * M * Real.exp (A * T))) * ((N:ℝ)^2 * b^2 + N * b) := by ring
    _ ≤ timeWeight (C₁ + 3 * β) M A T * ((N:ℝ)^2 * b^2 + N * b) :=
          mul_le_mul_of_nonneg_right htw hnn

end ThermalChaos.StopProofs
