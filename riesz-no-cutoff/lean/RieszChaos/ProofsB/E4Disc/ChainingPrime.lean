module

public import RieszChaos.ProofsB.E4Disc.ChainingTerminal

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

lemma iSup_ofReal_min_nat_eq {a : ℝ} (ha : 0 ≤ a) :
    (⨆ m : ℕ, ENNReal.ofReal (min a ((m : ℝ) + 1))) = ENNReal.ofReal a := by
  apply le_antisymm
  · refine iSup_le fun m => ENNReal.ofReal_le_ofReal ?_
    exact min_le_left _ _
  · obtain ⟨n, hn⟩ := exists_nat_gt a
    have hle : min a ((n : ℝ) + 1) = a := by
      apply min_eq_left
      have : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      linarith
    have h := le_iSup (fun m : ℕ => ENNReal.ofReal (min a ((m : ℝ) + 1))) n
    rwa [hle] at h

/-- **Weighted terminal-supremum bound, unbounded weight version.** The weight
`h` only needs to be nonnegative, measurable and have row `L¹` bound `AL`
(pointwise integrable in the second variable); no uniform bound is needed. -/
theorem weighted_terminalSup_le' {N : ℕ} (hN : 3 ≤ N) {μ : Measure X}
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
    (hh_nonneg : ∀ x y, 0 ≤ h x y)
    {AL : ℝ} (hAL0 : 0 ≤ AL)
    (hslice_int : ∀ x, Integrable (fun y : X => h x y) μ)
    (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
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
  have hEcont : ∀ W : Fin N → X, ContinuousOn (fun t => E W t) (Set.Icc s (s + L)) := by
    intro W
    have hsum : ContinuousOn (fun t : ℝ => ∑ j ∈ S, g t (W i) (W j))
        (Set.Icc s (s + L)) := by
      refine continuousOn_finsetSum _ (fun j _ => ?_)
      exact hg_cont (W i) (W j)
    exact hsum.norm
  -- measurability of the supremum in `t`
  have hEsup_meas : Measurable (fun W : Fin N → X =>
      sSup (Set.range fun t : Set.Icc s (s + L) => ENNReal.ofReal (E W t))) := by
    let F : Set.Icc s (s + L) → (Fin N → X) → ENNReal :=
      fun t W => ENNReal.ofReal (E W t.1)
    have hmeas : Measurable (⨆ t : Set.Icc s (s + L), F t) := by
      refine measurable_iSup_of_lowerSemicontinuous (f := fun t W => F t W)
        (fun t => ENNReal.measurable_ofReal.comp (hEmeas t.1)) (fun W => ?_)
      have hcomp : Continuous (fun t : Set.Icc s (s + L) => E W t.1) :=
        (hEcont W).domRestrict
      exact (ENNReal.continuous_ofReal.comp hcomp).lowerSemicontinuous
    have heq : (fun W : Fin N → X =>
        sSup (Set.range fun t : Set.Icc s (s + L) => ENNReal.ofReal (E W t))) =
        ⨆ t : Set.Icc s (s + L), F t := by
      funext W
      rw [sSup_range]
      simp [F]
    rw [heq]
    exact hmeas
  -- truncations of the weight
  let hm : ℕ → X → X → ℝ := fun m x y => min (h x y) ((m : ℝ) + 1)
  have hm_meas : ∀ m, Measurable (Function.uncurry (hm m)) := by
    intro m
    have hfun : Function.uncurry (hm m) =
        fun p : X × X => min (h p.1 p.2) ((m : ℝ) + 1) := rfl
    rw [hfun]
    exact hh.min measurable_const
  have hm_nonneg : ∀ m x y, 0 ≤ hm m x y := by
    intro m x y
    exact le_min (hh_nonneg x y) (by positivity)
  have hm_bd : ∀ m x y, hm m x y ≤ (m : ℝ) + 1 := by
    intro m x y
    exact min_le_right _ _
  have hm_row : ∀ m x, ∫ y : X, hm m x y ∂μ ≤ AL := by
    intro m x
    have hint : Integrable (fun y : X => hm m x y) μ := by
      have hmeasx : Measurable (fun y : X => hm m x y) := by
        have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
          measurable_const.prodMk measurable_id
        exact (hm_meas m).comp hp
      refine integrable_bdd_prob hmeasx (C := (m : ℝ) + 1) (fun y => ?_)
      rw [abs_of_nonneg (hm_nonneg m x y)]
      exact hm_bd m x y
    calc ∫ y : X, hm m x y ∂μ ≤ ∫ y : X, h x y ∂μ := by
          refine integral_mono hint (hslice_int x) (fun y => ?_)
          exact min_le_left _ _
      _ ≤ AL := hrow x
  -- apply the bounded bound to each truncation
  have hbound : ∀ m : ℕ,
      (∫⁻ W : Fin N → X,
        (sSup (Set.range fun t : Set.Icc s (s + L) =>
          ENNReal.ofReal
            ‖∑ j ∈ (Finset.univ.erase i).erase k, g t.1 (W i) (W j)‖)) *
          ENNReal.ofReal (hm m (W i) (W k)) ∂ν) ≤
        ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * D)) := by
    intro m
    have hres := weighted_terminalSup_le (N := N) hN (μ := μ) hL hd hA g hg_meas
      hg_cont hg_zero hMg0 hg_bd hcent hinc (hm m) (hm_meas m) (hm_nonneg m)
      (Mh := (m : ℝ) + 1) (by positivity) (hm_bd m) hAL0 (hm_row m) hik D hD
    simpa [E, S, ν] using hres
  -- monotone convergence in the truncation
  let Esup : (Fin N → X) → ENNReal := fun W =>
    sSup (Set.range fun t : Set.Icc s (s + L) => ENNReal.ofReal (E W t))
  let Fm : ℕ → (Fin N → X) → ENNReal := fun m W =>
    Esup W * ENNReal.ofReal (hm m (W i) (W k))
  have hFm_meas : ∀ m, AEMeasurable (Fm m) ν := by
    intro m
    have h1 : Measurable (fun W : Fin N → X =>
        ENNReal.ofReal (hm m (W i) (W k))) := by
      have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      exact ENNReal.measurable_ofReal.comp ((hm_meas m).comp hp)
    exact (hEsup_meas.mul h1).aemeasurable
  have hFm_mono : ∀ᵐ W ∂ν, Monotone (fun m : ℕ => Fm m W) := by
    refine Filter.Eventually.of_forall fun W m₁ m₂ hmle => ?_
    refine mul_le_mul_right ?_ (Esup W)
    apply ENNReal.ofReal_le_ofReal
    apply min_le_min_left
    have hle' : (m₁ : ℝ) ≤ (m₂ : ℝ) := by exact_mod_cast hmle
    linarith
  have hFsup_eq : (fun W : Fin N → X =>
        Esup W * ENNReal.ofReal (h (W i) (W k))) =
      ⨆ m : ℕ, Fm m := by
    funext W
    rw [iSup_apply]
    change Esup W * ENNReal.ofReal (h (W i) (W k)) =
      ⨆ m : ℕ, Esup W * ENNReal.ofReal (hm m (W i) (W k))
    rw [← ENNReal.mul_iSup]
    congr 1
    simp only [hm]
    exact (iSup_ofReal_min_nat_eq (hh_nonneg (W i) (W k))).symm
  have hfinal : (∫⁻ W : Fin N → X,
        Esup W * ENNReal.ofReal (h (W i) (W k)) ∂ν) ≤
      ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * D)) := by
    calc ∫⁻ W : Fin N → X, Esup W * ENNReal.ofReal (h (W i) (W k)) ∂ν
        = ∫⁻ W : Fin N → X, ⨆ m : ℕ, Fm m W ∂ν := by
            rw [hFsup_eq]
            congr 1
            funext W
            exact iSup_apply
      _ = ⨆ m : ℕ, ∫⁻ W : Fin N → X, Fm m W ∂ν :=
          lintegral_iSup' hFm_meas hFm_mono
      _ ≤ ENNReal.ofReal (Real.sqrt (N : ℝ) * AL * (A * D)) := iSup_le hbound
  simpa [Esup, E, S, ν] using hfinal

end RieszChaos.ProofsB.E4Disc
