module
public import ThermalChaos.Stop.Work
public import ThermalChaos.Stop.Definition
public import ThermalChaos.Stop.Shared.Arithmetic
public import ThermalChaos.Stop.Shared.ExitMarkov
public import ThermalChaos.Setting.GeometryProofs

/-! Gate E2b, ST-7.  `twoPairs_exit` (A9, TeX L652-662).  The two plan lemmas `twoPairs_det` (deterministic
crossing) and `twoPairs_pointwise` (spatial part) enter the assembly as explicit hypotheses (`twoPairs_exit_of`);
the measurability of the speed `twoPairSpeed` is proved here. -/

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

/-- Speed sum over the two close pairs (both within `3q`) of `A9`. -/
noncomputable def twoPairSpeed (g : Geometry) {N : ℕ} (Y : Config g N) : ℝ≥0∞ :=
  ∑ i, ∑ j ∈ Finset.Ioi i, ∑ k, ∑ l ∈ Finset.Ioi k,
    if (i ≠ k ∨ j ≠ l) ∧ pairDist g (configPos Y) i j ≤ 3 * q N ∧
        pairDist g (configPos Y) k l ≤ 3 * q N then
      ENNReal.ofReal (‖(Y i).2 - (Y j).2‖ + ‖(Y k).2 - (Y l).2‖) else 0

theorem dist_measurable_pos (g : Geometry) :
    Measurable (fun p : Pos × Pos => distance g p.1 p.2) := by
  have h := (GreenProofs.geometry_facts_proof).2.2.2.2.2.2.2.2.1
  exact (h g).measurable

/-- `pairDist` of a configuration is Borel (continuity of the distance). -/
theorem pairDist_config_measurable (g : Geometry) (N : ℕ) (i j : Fin N) :
    Measurable (fun Y : Config g N => pairDist g (configPos Y) i j) := by
  have hX (k : Fin N) : Measurable (fun Y : Config g N => (Y k).1.val) :=
    measurable_subtypeVal.comp ((measurable_fst).comp (measurable_pi_apply k))
  have hpair : Measurable (fun Y : Config g N => ((Y i).1.val, (Y j).1.val)) := (hX i).prodMk (hX j)
  unfold pairDist configPos
  exact Measurable.comp (g := fun p : Pos × Pos => distance g p.1 p.2)
    (f := fun Y : Config g N => ((Y i).1.val, (Y j).1.val)) (dist_measurable_pos g) hpair

/-- Measurability of the speed `twoPairSpeed` on configurations (for `exit_markov_of`). -/
theorem twoPairSpeed_measurable (g : Geometry) (N : ℕ) :
    Measurable (twoPairSpeed g : Config g N → ℝ≥0∞) := by
  have hV (k : Fin N) : Measurable (fun Y : Config g N => (Y k).2) :=
    measurable_snd.comp (measurable_pi_apply k)
  unfold twoPairSpeed
  refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ => ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · rw [Set.setOf_and, Set.setOf_and]
    exact (MeasurableSet.const _).inter ((measurableSet_le (pairDist_config_measurable g N i j)
      measurable_const).inter (measurableSet_le (pairDist_config_measurable g N k l) measurable_const))
  · exact ENNReal.measurable_ofReal.comp
      (((hV i).sub (hV j)).norm.add ((hV k).sub (hV l)).norm)

/-- `twoPairs_exit` (A9, frozen statement in `Stop/Flux.lean`), assembled from `exit_markov_of`.
Hypotheses: `hdet` is the plan lemma `twoPairs_det` (deterministic part, for every `ρ`, `N`, `M`, `A`, `T`),
`hpt` is the plan lemma `twoPairs_pointwise` (spatial part).  Both are open plan lemmas. -/
theorem twoPairs_exit_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 ≤ A)
    (hdet : ∀ (ρ : Position g → ℝ) (N : ℕ), 2 ≤ N → ∀ M A T : ℝ, ∀ Z ∈ exitEvent g s a ρ M A T N
        (fun _ Y => TwoClosePairs g (configPos Y)), ∃ t : ℝ, 0 ≤ t ∧ t ≤ T ∧
          ENNReal.ofReal t ≤ stopTime g s a ρ M A Z ∧
          ENNReal.ofReal (q N) ≤ ∫⁻ u in Icc 0 t, twoPairSpeed g (liveFlow g s u Z))
    (hpt : ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M A : ℝ, 1 ≤ M → 0 ≤ A → ∀ t : ℝ, 0 ≤ t →
        stoppedExpect g s β a ρ M A N t (twoPairSpeed g) ≤
          ENNReal.ofReal (C * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^4 * (q N)^6)) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ T : ℝ, 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M →
        initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) ≤
          ENNReal.ofReal (timeWeight C M A T * (N:ℝ)^4 * (q N)^5) := by
  obtain ⟨C₁, hC₁, N₁, hP⟩ := hpt
  refine ⟨C₁ + 3 * β, by linarith, N₁, fun T hT ρ heq N hN hN2 M hM => ?_⟩
  have hM0 : 0 ≤ M := by linarith
  have hτ := (stopTime_facts g hg s Cρ a hCρ hrow.1 hrow.2.1 ρ heq.density N hN2 A hA).2.2.2.1 M
  have h1 := exit_markov_of g hg s β Cρ a hCρ hβ hrow.1 hrow.2.1 ρ heq N hN2 M A T hA
    (fun _ => twoPairSpeed g) ((twoPairSpeed_measurable g N).comp measurable_snd)
    (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) (ENNReal.ofReal (q N)) hτ
    (fun Z hZ => hdet ρ N hN2 M A T Z hZ)
  have hq0 : (0:ℝ) < q N := by
    unfold q
    exact inv_pos.2 (by exact_mod_cast (by omega : 0 < N))
  have hqne : q N ≠ 0 := hq0.ne'
  have hW0 : 0 ≤ Real.exp (A * T) := (Real.exp_pos _).le
  have hW1 : 1 ≤ Real.exp (A * T) := Real.one_le_exp (mul_nonneg hA hT)
  have he12 : Real.exp (3 * β * M * Real.exp (A * T)) ≤
      Real.exp ((C₁ + 3 * β) * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by nlinarith [mul_nonneg (mul_nonneg hM0 hW0) hC₁.le])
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
  have hpos : 0 ≤ (N:ℝ)^4 * (q N)^6 := mul_nonneg (by positivity) (pow_nonneg hq0.le 6)
  have hpt' : ∀ t ∈ Icc (0:ℝ) T, stoppedExpect g s β a ρ M A N t (twoPairSpeed g) ≤
      ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6) := by
    intro t ht
    refine (hP ρ heq N hN hN2 M A hM hA t ht.1).trans (ENNReal.ofReal_le_ofReal ?_)
    have hex : Real.exp (β * (M + Kfun M A t)) ≤ Real.exp (3 * β * M * Real.exp (A * T)) :=
      Real.exp_le_exp.2 (hKle t ht.1 ht.2)
    have h1' := mul_le_mul_of_nonneg_left hex hC₁.le
    calc C₁ * Real.exp (β * (M + Kfun M A t)) * (N:ℝ)^4 * (q N)^6
        = (C₁ * Real.exp (β * (M + Kfun M A t))) * ((N:ℝ)^4 * (q N)^6) := by ring
      _ ≤ (C₁ * Real.exp (3 * β * M * Real.exp (A * T))) * ((N:ℝ)^4 * (q N)^6) :=
          mul_le_mul_of_nonneg_right h1' hpos
      _ = _ := by ring
  have hX : 0 ≤ C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6 :=
    mul_nonneg (mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) (by positivity))
      (pow_nonneg hq0.le 6)
  have hint : ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (twoPairSpeed g) ≤
      ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6) *
        ENNReal.ofReal T := by
    calc ∫⁻ t in Icc 0 T, stoppedExpect g s β a ρ M A N t (twoPairSpeed g)
        ≤ ∫⁻ _t in Icc 0 T, ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) *
            (N:ℝ)^4 * (q N)^6) := setLIntegral_mono measurable_const (fun t ht => hpt' t ht)
      _ = _ := by rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hfin : ENNReal.ofReal (q N) * initialLaw g β ρ N
      (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) ≤
      ENNReal.ofReal (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6 * T) :=
    h1.trans (hint.trans (le_of_eq (ENNReal.ofReal_mul hX).symm))
  have h1q : (0:ℝ) ≤ 1 / q N := by positivity
  have hqinv : ENNReal.ofReal (1 / q N) * ENNReal.ofReal (q N) = 1 := by
    rw [← ENNReal.ofReal_mul h1q, one_div_mul_cancel hqne, ENNReal.ofReal_one]
  have hP' : initialLaw g β ρ N
      (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y))) ≤
      ENNReal.ofReal (1 / q N * (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6 * T)) := by
    calc initialLaw g β ρ N (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)))
        = ENNReal.ofReal (1 / q N) * (ENNReal.ofReal (q N) * initialLaw g β ρ N
            (exitEvent g s a ρ M A T N (fun _ Y => TwoClosePairs g (configPos Y)))) := by
          rw [← mul_assoc, hqinv, one_mul]
      _ ≤ ENNReal.ofReal (1 / q N) * ENNReal.ofReal
            (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6 * T) :=
          by gcongr
      _ = _ := (ENNReal.ofReal_mul h1q).symm
  refine hP'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hq5 : 1 / q N * (C₁ * Real.exp (3 * β * M * Real.exp (A * T)) * (N:ℝ)^4 * (q N)^6 * T) =
      (C₁ * T * Real.exp (3 * β * M * Real.exp (A * T))) * (N:ℝ)^4 * (q N)^5 := by
    field_simp
  rw [hq5]
  have htw : C₁ * T * Real.exp (3 * β * M * Real.exp (A * T)) ≤
      timeWeight (C₁ + 3 * β) M A T := by
    unfold timeWeight
    have h1' : C₁ * T ≤ (C₁ + 3 * β) * (1 + T) := by nlinarith
    calc C₁ * T * Real.exp (3 * β * M * Real.exp (A * T))
        ≤ (C₁ + 3 * β) * (1 + T) * Real.exp (3 * β * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_right h1' (Real.exp_pos _).le
      _ ≤ (C₁ + 3 * β) * (1 + T) * Real.exp ((C₁ + 3 * β) * M * Real.exp (A * T)) :=
          mul_le_mul_of_nonneg_left he12 (mul_nonneg (by linarith) (by linarith))
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right htw (by positivity))
    (pow_nonneg hq0.le 5)

end ThermalChaos.StopProofs
