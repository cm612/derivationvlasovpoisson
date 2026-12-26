module

public import RieszChaos.ProofsB.S5.Counterexample.CounterexampleFlow
public import RieszChaos.ProofsB.S5.Variation.S5InitialVariationResults

/-!
# A counterexample to the pure `C|Δ|` initial variation bound

Take `α = 3/2`, `N = 1`, `s = 0`, `i = j = 0` and the translated Gaussian
density `f(t,z) = gaussPos(x - t c) gaussPos(v)`, where `c` is chosen so that
`gaussFieldDeriv α 0 c ≠ 0`.  At the origin the initial Riesz field vanishes,
so `predictionDelta = 0`, while the time-translation defect at a small
`u ∈ (0,1)` is nonzero by the derivative computation for the flow.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal

namespace S5Counterexample

open RieszChaos RieszChaos.ProofsB RieszChaos.ProofsB.S10 RieszChaos.Geometry

/-- If a curve `g : ℝ → Pos` has `g 0 = 0` and right derivative `a ≠ 0`
on `[0,2]` at `0`, then it is nonzero at some `u ∈ (0,1)`. -/
lemma exists_pos_ne_zero_of_hasDerivWithinAt_Icc {g : ℝ → Pos} {a : Pos}
    (h : HasDerivWithinAt g a (Set.Icc 0 2) 0) (hg0 : g 0 = 0) (ha : a ≠ 0) :
    ∃ u : ℝ, 0 < u ∧ u < 1 ∧ g u ≠ 0 := by
  have htend : Tendsto (slope g 0) (𝓝[Set.Icc 0 2 \ {0}] 0) (𝓝 a) :=
    (hasDerivWithinAt_iff_tendsto_slope.mp h)
  have hev : {y : Pos | y ≠ 0} ∈ 𝓝 a := isOpen_ne.mem_nhds ha
  have hev' : ∀ᶠ u in 𝓝[Set.Icc 0 2 \ {0}] 0, slope g 0 u ≠ 0 :=
    htend.eventually hev
  change {u : ℝ | slope g 0 u ≠ 0} ∈ 𝓝[Set.Icc 0 2 \ {0}] 0 at hev'
  rw [Metric.mem_nhdsWithin_iff] at hev'
  obtain ⟨ε, hε, hball⟩ := hev'
  let u : ℝ := min (ε / 2) (1 / 2)
  have hu0 : 0 < u := by
    refine lt_min (by positivity) (by norm_num)
  have hu1 : u < 1 := by
    have hle : u ≤ 1 / 2 := min_le_right _ _
    linarith
  have huε : dist u 0 < ε := by
    have hle : u ≤ ε / 2 := min_le_left _ _
    rw [Real.dist_eq, sub_zero, abs_of_pos hu0]
    linarith
  have huIcc : u ∈ Set.Icc (0 : ℝ) 2 \ {0} := by
    constructor
    · constructor <;> linarith
    · simp [ne_of_gt hu0]
  have hslope : slope g 0 u ≠ 0 := hball ⟨huε, huIcc⟩
  have hgu : g u ≠ 0 := by
    intro hzero
    apply hslope
    rw [slope_def_module, hg0, hzero, sub_self, smul_zero]
  exact ⟨u, hu0, hu1, hgu⟩


lemma newtonAccel_one_zero (α : ℝ) (Z : Config 1) (k : Fin 1) :
    newtonAccel α 1 Z k = 0 := by
  unfold newtonAccel
  have hsum : (∑ j ∈ Finset.univ.erase k,
      rieszKernel α (position (Z k) - position (Z j))) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    exact absurd (Subsingleton.elim j k) (Finset.mem_erase.mp hj).1
  rw [hsum]
  simp

lemma signH_one_eq_one (row : ScalesRow) : signH row 1 = 1 := by
  simp [signH, lengthScale]

/-- Generic counterexample for every `1 < α < 2`. -/
theorem exists_counterexample_generic {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2) :
    ∃ (Φ : ℝ → ℝ → Phase → Phase) (f : ℝ → Phase → ℝ) (c : Pos) (u : ℝ),
      IsVlasovCharacteristicFamily α 1 f Φ ∧
      0 < u ∧ u < 1 ∧
      predictionDelta α f 0 1 (fun _ : Fin 1 => (0 : Phase)) 0 = 0 ∧
      independentTimeTranslationDefect α f Φ 1 0 u
        (fun _ : Fin 1 => (0 : Phase)) 0 ≠ 0 ∧
      ∀ C0 : ℝ,
        ¬ variationSize
            (backgroundVariation α (fun _ : ℝ => (0 : ℝ)) scalesRowCoulomb Φ 0 0 1
              (0 : Fin 1) (0 : Fin 1) 0 (0 : Fin 1) u
              (fun _ : Fin 1 => (0 : Phase))) u ≤
          C0 * ‖predictionDelta α f 0 1 (fun _ : Fin 1 => (0 : Phase)) 0‖ := by
  have hRiesz : IsRieszExponent α := ⟨hα1, by linarith⟩
  obtain ⟨c, hc⟩ : ∃ c : Pos, gaussFieldDeriv α 0 c ≠ 0 := by
    by_contra h
    push_neg at h
    exact gaussFieldDeriv_zero_ne α hα1 hα2 (ContinuousLinearMap.ext h)
  obtain ⟨Φ, hΦ⟩ := exists_gaussFlow_characteristic α hα1 hα2 c
  let f : ℝ → Phase → ℝ := gaussFlowDensity c
  let Z : Config 1 := fun _ => (0 : Phase)
  let k : Fin 1 := ⟨0, by norm_num⟩
  let ψ : ℝ → Phase := fun r => Φ r 0 (Z k)
  let hcurve : ℝ → Pos := fun u => position (ψ u) - u • c
  have hmem0 : (0 : ℝ) ∈ profileTimeInterval 1 := by
    simp [profileTimeInterval]
  have hψ0 : ψ 0 = Z k := hΦ.identity 0 hmem0 (Z k)
  have hhcurve0 : hcurve 0 = 0 := by
    simp [hcurve, hψ0, Z, position]
  -- the ODE derivative at 0 is zero
  have hval0 : vlasovField α f 0 (Φ 0 0 (Z k)) = (0 : Phase) := by
    have hself : Φ 0 0 (Z k) = Z k := hΦ.identity 0 hmem0 (Z k)
    rw [hself]
    have hZk : Z k = (0 : Phase) := rfl
    rw [hZk]
    simp [vlasovField, f, position, velocity, rieszField_gaussFlowDensity,
      gaussField_zero (α := α) hRiesz]
  have hψderiv_raw := hΦ.deriv 0 hmem0 0 hmem0 (Z k)
  have hval0' : vlasovField α (gaussFlowDensity c) 0 (Φ 0 0 (Z k)) = 0 := by
    simpa [f] using hval0
  have hψderiv : HasDerivWithinAt ψ (0 : Phase) (profileTimeInterval 1) 0 := by
    simpa [ψ, hval0'] using hψderiv_raw
  let posCLM : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
  have hxderiv : HasDerivWithinAt (fun r : ℝ => position (ψ r)) (0 : Pos)
      (profileTimeInterval 1) 0 := by
    have hcomp := posCLM.hasFDerivAt.comp_hasDerivWithinAt 0 hψderiv
    simpa [Function.comp_def, posCLM, position] using hcomp
  have hscal : HasDerivWithinAt (fun r : ℝ => r • c) c (profileTimeInterval 1) 0 := by
    have hid : HasDerivWithinAt (fun r : ℝ => r) (1 : ℝ) (profileTimeInterval 1) 0 :=
      hasDerivWithinAt_id (s := profileTimeInterval 1) (x := (0 : ℝ))
    simpa using hid.smul_const c
  have hcurvederiv : HasDerivWithinAt hcurve (-c) (profileTimeInterval 1) 0 := by
    have hstep : HasDerivWithinAt (fun u : ℝ => position (ψ u) - u • c)
        (0 - c) (profileTimeInterval 1) 0 := hxderiv.sub hscal
    have hval : (0 : Pos) - c = -c := zero_sub c
    rw [hval] at hstep
    exact hstep
  have hE0 := gaussField_hasFDerivAt hα1 hα2 (0 : Pos)
  have hE0' : HasFDerivAt (gaussField α) (gaussFieldDeriv α 0) (hcurve 0) := by
    rwa [hhcurve0]
  have hgderiv : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      ((gaussFieldDeriv α 0) (-c)) (profileTimeInterval 1) 0 :=
    hE0'.comp_hasDerivWithinAt 0 hcurvederiv
  have hgderiv' : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      (-(gaussFieldDeriv α 0 c)) (profileTimeInterval 1) 0 := by
    simpa [map_neg] using hgderiv
  have hg0 : (fun u : ℝ => gaussField α (hcurve u)) 0 = 0 := by
    simp [hhcurve0, gaussField_zero (α := α) hRiesz]
  have hnegc : (-(gaussFieldDeriv α 0 c) : Pos) ≠ 0 := neg_ne_zero.mpr hc
  have hgderiv2 : HasDerivWithinAt (fun u : ℝ => gaussField α (hcurve u))
      (-(gaussFieldDeriv α 0 c)) (Set.Icc 0 2) 0 := by
    have hset : profileTimeInterval 1 = Set.Icc 0 2 := by
      unfold profileTimeInterval
      norm_num
    rwa [hset] at hgderiv'
  obtain ⟨u, hu0, hu1, hgu⟩ :=
    exists_pos_ne_zero_of_hasDerivWithinAt_Icc
      (g := fun u : ℝ => gaussField α (hcurve u))
      (a := -(gaussFieldDeriv α 0 c)) hgderiv2 hg0 hnegc
  have hcurve_u : hcurve u = position (Φ u 0 (Z k)) - u • c := by
    simp [hcurve, ψ, zero_add]
  have hgu' : gaussField α (position (Φ u 0 (Z k)) - u • c) ≠ 0 := by
    rwa [← hcurve_u]
  -- the initial field vanishes at the origin of `Z`
  have hfield0 : rieszField α f 0 (position (Z k)) = 0 := by
    have hpos : position (Z k) = 0 := rfl
    rw [hpos, rieszField_gaussFlowDensity]
    have hsub : (0 : Pos) - (0 : ℝ) • c = 0 := by simp
    rw [hsub, gaussField_zero (α := α) hRiesz]
  have hDelta : predictionDelta α f 0 1 Z k = 0 := by
    unfold predictionDelta
    rw [newtonAccel_one_zero]
    simp [hfield0]
  -- the time-translation defect is nonzero at `u`
  have hdef : independentTimeTranslationDefect α f Φ 1 0 u Z k ≠ 0 := by
    intro hzero
    have hvelZ : velocity (Z k) = 0 := rfl
    have htan : (velocity (Z k), rieszField α f 0 (position (Z k))) = (0 : Phase) := by
      ext <;> simp [hvelZ, hfield0]
    have hdef_eq : independentTimeTranslationDefect α f Φ 1 0 u Z k =
        - vlasovField α f (0 + u) (independentPath Φ 0 u (Z k)) := by
      unfold independentTimeTranslationDefect
      rw [htan, map_zero, zero_sub, zero_add]
    rw [hdef_eq, neg_eq_zero] at hzero
    have hcomp : (vlasovField α f u (Φ u 0 (Z k))).2 = 0 := by
      have h2 := congrArg (fun p : Phase => p.2) hzero
      simpa [vlasovField, independentPath, zero_add] using h2
    have hrie : (vlasovField α f u (Φ u 0 (Z k))).2 =
        gaussField α (position (Φ u 0 (Z k)) - u • c) := by
      simp [vlasovField, position, rieszField_gaussFlowDensity, f]
    exact hgu' (by rw [← hrie]; exact hcomp)
  -- the obstruction theorem
  have hfail : ∀ C0 : ℝ,
      ¬ variationSize
          (backgroundVariation α (fun _ : ℝ => (0 : ℝ)) scalesRowCoulomb Φ 0 0 1
            k k 0 k u Z) u ≤
        C0 * ‖predictionDelta α f 0 1 Z k‖ := by
    intro C0
    exact not_initial_bound_of_delta_eq_zero_of_defect_ne_zero
      (α := α) (T := 1) (f := f) (χ := fun _ : ℝ => (0 : ℝ))
      (row := scalesRowCoulomb) (Φ := Φ) (n := 0) (s := 0) (N := 1)
      (i := k) (j := k) hΦ (by simp [Set.mem_Icc]) (by norm_num) hu0 hu1
      (k := k) (Z := Z) (C0 := C0) hDelta hdef
  refine ⟨Φ, f, c, u, hΦ, hu0, hu1, ?_, ?_, ?_⟩
  · simpa [Z, k] using hDelta
  · simpa [Z, k] using hdef
  · intro C0
    simpa [Z, k] using hfail C0


/-- At `α = 3/2`, `N = 1`, `s = 0`, `i = j = 0`, the pure `C|Δ|` initial
variation predicate `S5InitialVariationInput` fails for every pair of
constants. -/
theorem not_S5InitialVariationInput_three_halves :
    ∃ (Φ : ℝ → ℝ → Phase → Phase) (f : ℝ → Phase → ℝ) (u : ℝ),
      IsVlasovCharacteristicFamily (3 / 2 : ℝ) 1 f Φ ∧
      0 < u ∧ u < 1 ∧
      predictionDelta (3 / 2 : ℝ) f 0 1 (fun _ : Fin 1 => (0 : Phase)) 0 = 0 ∧
      independentTimeTranslationDefect (3 / 2 : ℝ) f Φ 1 0 u
        (fun _ : Fin 1 => (0 : Phase)) 0 ≠ 0 ∧
      ∀ C0 C0' : ℝ,
        ¬ S5InitialVariationInput (3 / 2 : ℝ) 1 f (fun _ : ℝ => (0 : ℝ))
            scalesRowCoulomb Φ 0 0 1 (0 : Fin 1) (0 : Fin 1)
            (fun _ : Fin 1 => (0 : Phase)) C0 C0' := by
  obtain ⟨Φ, f, c, u, hΦ, hu0, hu1, hDelta, hdef, hfail⟩ :=
    exists_counterexample_generic (α := (3 / 2 : ℝ)) (by norm_num) (by norm_num)
  refine ⟨Φ, f, u, hΦ, hu0, hu1, hDelta, hdef, fun C0 C0' hInput => ?_⟩
  have hsign : signH scalesRowCoulomb 1 = 1 := signH_one_eq_one _
  have hu_mem : u ∈ Set.Icc (0 : ℝ) (signH scalesRowCoulomb 1) := by
    rw [hsign]
    exact ⟨le_of_lt hu0, le_of_lt hu1⟩
  have htested := hInput.2 u hu_mem
  have heq_test :
      variationSize
          (testedVariation (3 / 2 : ℝ) (fun _ : ℝ => (0 : ℝ)) scalesRowCoulomb
            Φ 0 0 1 (0 : Fin 1) (0 : Fin 1) (0 : Fin 1) 0 u
            (fun _ : Fin 1 => (0 : Phase))) u =
        variationSize
          (backgroundVariation (3 / 2 : ℝ) (fun _ : ℝ => (0 : ℝ)) scalesRowCoulomb
            Φ 0 0 1 (0 : Fin 1) (0 : Fin 1) 0 (0 : Fin 1) u
            (fun _ : Fin 1 => (0 : Phase))) u := by
    rw [testedVariation_zero_eq, backgroundVariation_zero_eq]
  rw [heq_test] at htested
  exact hfail C0' htested

end S5Counterexample
