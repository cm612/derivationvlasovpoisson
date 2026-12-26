module

public import RieszChaos.ProofsB.E4Disc.ChainingOsc

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators
namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

/-- **Weighted terminal-supremum bound** via dyadic chaining: for a centred
increment family `g` with `g s = 0` and `L²` increment modulus
`A min(√Δ, Δ/√d)`, the weighted `L¹` norm of the supremum in `t` of the norm
of the centred sum is at most `√N · AL · A · D`. -/
theorem weighted_terminalSup_le {N : ℕ} (hN : 3 ≤ N) {μ : Measure X}
    [IsProbabilityMeasure μ]
    {L s A d : ℝ} (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A)
    (g : ℝ → X → X → Pos)
    (hg_meas : ∀ t, Measurable (Function.uncurry (g t)))
    (hg_cont : ∀ x y, ContinuousOn (fun t => g t x y) (Set.Icc s (s + L)))
    (hg_zero : ∀ x y, g s x y = 0)
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hg_bd : ∀ t x y, ‖g t x y‖ ≤ Mg)
    (hcent : ∀ t x, ∫ y, g t x y ∂μ = 0)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
      ∫ x : X, ∫ y : X, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤
        (A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    (hh_nonneg : ∀ x y, 0 ≤ h x y) {Mh AL : ℝ} (hMh0 : 0 ≤ Mh)
    (hh_bd : ∀ x y, h x y ≤ Mh) (hAL0 : 0 ≤ AL) (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
    {i k : Fin N} (hik : i ≠ k) (D : ℝ)
    (hD : ∀ K : ℕ,
      (∑ n ∈ Finset.range K,
        Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) ≤ D) :
    (∫⁻ W : Fin N → X,
        (sSup (Set.range fun t : Set.Icc s (s + L) =>
          ENNReal.ofReal
            ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)) *
          ENNReal.ofReal (h (W i) (W k)) ∂(Measure.pi fun _ : Fin N => μ)) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * D)) := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  let E : (Fin N → X) → ℝ → ℝ := fun W t =>
    ‖∑ j ∈ S, g t (W i) (W j)‖
  have hEmeas : ∀ t : ℝ, Measurable (fun W : Fin N → X => E W t) := by
    intro t
    have hsum : Measurable (fun W : Fin N → X => ∑ j ∈ S, g t (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using (hg_meas t).comp hp
    exact hsum.norm
  have hEzero : ∀ W : Fin N → X, E W s = 0 := by
    intro W
    simp only [E]
    have hzero : ∀ j ∈ S, g s (W i) (W j) = 0 := fun j _ => hg_zero _ _
    rw [Finset.sum_eq_zero hzero, norm_zero]
  have hEcont : ∀ W : Fin N → X, ContinuousOn (fun t => E W t) (Set.Icc s (s + L)) := by
    intro W
    have hsum : ContinuousOn (fun t : ℝ => ∑ j ∈ S, g t (W i) (W j))
        (Set.Icc s (s + L)) := by
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      exact hg_cont (W i) (W j)
    exact hsum.norm
  have htel : ∀ (W : Fin N → X) (t : ℝ), t ∈ Set.Icc s (s + L) →
      ENNReal.ofReal (E W t) ≤
        ⨆ K : ℕ, ENNReal.ofReal (∑ n ∈ Finset.range K, dyadOsc E L s n W) := by
    intro W t ht
    have h := dyad_telescope_bound E hL hEzero hEcont W t ht
    have habs : |E W t| = E W t := abs_of_nonneg (norm_nonneg _)
    rwa [habs] at h
  have hpt : ∀ (W : Fin N → X) (t : ℝ), t ∈ Set.Icc s (s + L) →
      ENNReal.ofReal (E W t) ≤
        ∑' n : ℕ, ENNReal.ofReal (dyadOsc E L s n W) := by
    intro W t ht
    refine (htel W t ht).trans ?_
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun K => ?_
    rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => dyadOsc_nonneg E L s n W)]
    exact le_iSup (fun i : ℕ => ∑ a ∈ Finset.range i,
      ENNReal.ofReal (dyadOsc E L s a W)) K
  have hsup : ∀ W : Fin N → X,
      sSup (Set.range fun t : Set.Icc s (s + L) => ENNReal.ofReal (E W t)) ≤
        ∑' n : ℕ, ENNReal.ofReal (dyadOsc E L s n W) := by
    intro W
    refine sSup_le ?_
    rintro y ⟨t, rfl⟩
    exact hpt W t.1 t.2
  -- measurability of the oscillation
  have hosc_meas : ∀ n : ℕ, AEMeasurable
      (fun W : Fin N → X => ENNReal.ofReal (dyadOsc E L s n W) *
        ENNReal.ofReal (h (W i) (W k))) ν := by
    intro n
    have h1 : AEMeasurable (dyadOsc E L s n) ν :=
      aemeasurable_dyadOsc (μ := ν) (E := E) (fun t => (hEmeas t).aemeasurable) L s n
    have h2 : AEMeasurable (fun W : Fin N → X => ENNReal.ofReal (dyadOsc E L s n W)) ν :=
      ENNReal.measurable_ofReal.comp_aemeasurable h1
    have h3 : Measurable (fun W : Fin N → X => ENNReal.ofReal (h (W i) (W k))) := by
      have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      exact ENNReal.measurable_ofReal.comp (hh.comp hp)
    exact h2.mul h3.aemeasurable
  -- main chain
  have hD0 : 0 ≤ D := by
    have h0 := hD 0
    simp only [Finset.range_zero, Finset.sum_empty] at h0
    exact h0
  have hc0 : 0 ≤ Real.sqrt (N : ℝ) * AL * A := by positivity
  let c : ℝ := Real.sqrt (N : ℝ) * AL * A
  calc (∫⁻ W : Fin N → X,
        (sSup (Set.range fun t : Set.Icc s (s + L) =>
          ENNReal.ofReal ‖∑ j ∈ S, g t.1 (W i) (W j)‖)) *
          ENNReal.ofReal (h (W i) (W k)) ∂ν)
      ≤ ∫⁻ W : Fin N → X,
          (∑' n : ℕ, ENNReal.ofReal (dyadOsc E L s n W)) *
            ENNReal.ofReal (h (W i) (W k)) ∂ν := by
        refine lintegral_mono fun W => ?_
        exact mul_le_mul_of_nonneg_right (hsup W) (by positivity)
    _ = ∫⁻ W : Fin N → X,
          ∑' n : ℕ, (ENNReal.ofReal (dyadOsc E L s n W) *
            ENNReal.ofReal (h (W i) (W k))) ∂ν := by
        congr 1
        funext W
        exact ENNReal.tsum_mul_right.symm
    _ = ∑' n : ℕ, ∫⁻ W : Fin N → X,
          ENNReal.ofReal (dyadOsc E L s n W) *
            ENNReal.ofReal (h (W i) (W k)) ∂ν :=
        lintegral_tsum hosc_meas
    _ ≤ ∑' n : ℕ, ENNReal.ofReal (Real.sqrt (N : ℝ) * AL *
          (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
            min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))) := by
        refine tsum_le_tsum (fun n => ?_)
        have h := weighted_dyadOsc_le (N := N) hN (μ := μ) hL hd hA g hg_meas
          hMg0 hg_bd hcent hinc h hh hh_nonneg hMh0 hh_bd hAL0 hrow hik n
        simpa [E, S, ν] using h
    _ ≤ ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * D)) := by
        rw [ENNReal.tsum_eq_iSup_nat]
        refine iSup_le fun K => ?_
        have hun_nonneg : ∀ n : ℕ, 0 ≤ Real.sqrt (2 * (2 : ℝ) ^ n) *
            min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d) := by
          intro n
          exact mul_nonneg (Real.sqrt_nonneg _) (le_min (Real.sqrt_nonneg _)
            (div_nonneg (dyadLen_pos hL n).le (Real.sqrt_nonneg d)))
        have hsum_eq : (∑ n ∈ Finset.range K, ENNReal.ofReal (Real.sqrt (N : ℝ) * AL *
              (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
                min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)))) =
            ENNReal.ofReal (c * ∑ n ∈ Finset.range K,
              (Real.sqrt (2 * (2 : ℝ) ^ n) *
                min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))) := by
          have hcongr : ∀ n ∈ Finset.range K,
              ENNReal.ofReal (Real.sqrt (N : ℝ) * AL *
                (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
                  min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))) =
              ENNReal.ofReal c * ENNReal.ofReal (Real.sqrt (2 * (2 : ℝ) ^ n) *
                  min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) := by
            intro n _
            have e : Real.sqrt (N : ℝ) * AL *
                (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
                  min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) =
                c * (Real.sqrt (2 * (2 : ℝ) ^ n) *
                  min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) := by
              simp only [c]; ring
            rw [e, ENNReal.ofReal_mul hc0]
          rw [Finset.sum_congr rfl hcongr, ← Finset.mul_sum,
            ← ENNReal.ofReal_sum_of_nonneg (fun n _ => hun_nonneg n),
            ← ENNReal.ofReal_mul hc0]
        rw [hsum_eq]
        apply ENNReal.ofReal_le_ofReal
        have hsum_le : (∑ n ∈ Finset.range K,
            (Real.sqrt (2 * (2 : ℝ) ^ n) *
              min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d))) ≤ D := hD K
        calc c * (∑ n ∈ Finset.range K,
              (Real.sqrt (2 * (2 : ℝ) ^ n) *
                min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)))
            ≤ c * D := mul_le_mul_of_nonneg_left hsum_le hc0
          _ = Real.sqrt (N : ℝ) * AL * (A * D) := by
              simp only [c]; ring

end RieszChaos.ProofsB.E4Disc
