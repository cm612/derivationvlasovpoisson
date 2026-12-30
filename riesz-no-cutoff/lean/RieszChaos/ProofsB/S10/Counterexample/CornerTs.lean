module

public import RieszChaos.ProofsB.S10.Counterexample.CornerDerivative
public import RieszChaos.ProofsB.S10.Counterexample.CornerGaussian

/-!
# Failure of the `hTs` upper-corner identity

An off-strip modification of a characteristic family with nonzero unit
translation defect creates unequal one-sided derivatives at the upper
corner.  Thus `hTs` is independent of the characteristic-family axioms.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProductSpace NNReal Real BigOperators ContDiff

namespace RieszChaos

open RieszChaos.I1 RieszChaos.ProofsB RieszChaos.ProofsB.S10 S5Counterexample

/-! ## Failure of the `hTs` corner identity -/

theorem exists_hTs_hypothesis_failure
    {α T : ℝ} (hα1 : 1 < α) (hα2 : α < 2) (hT : 0 < T) :
    ∃ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (z0 : Phase),
      IsVlasovCharacteristicFamily α T f Φ ∧
      derivWithin (fun σ : ℝ => Φ (σ + 1) σ z0) (profileTimeInterval T) T = 0 ∧
      (vlasovField α f (T + 1) (Φ (T + 1) T z0) -
        (fderiv ℝ (fun y : Phase => Φ (T + 1) T y) z0)
          (vlasovField α f T z0)) ≠ 0 ∧
      ¬ (∀ z : Phase,
        derivWithin (fun σ : ℝ => Φ (σ + 1) σ z) (profileTimeInterval T) T =
          vlasovField α f (T + 1) (Φ (T + 1) T z) -
            (fderiv ℝ (fun y : Phase => Φ (T + 1) T y) z)
              (vlasovField α f T z)) := by
  obtain ⟨f0, Φ0, hΦ0char, hΦ0flow, hΦ0comp, hcontF0, hcontB0, hdef0⟩ :=
    exists_defect_at_one α hα1 hα2
  let f : ℝ → Phase → ℝ := fun t z => f0 (t - T) z
  let Φ : ℝ → ℝ → Phase → Phase := fun t s z => Φ0 (t - T) (s - T) z
  let z0 : Phase := 0
  have hdef_shift : independentTimeTranslationDefect α f Φ 1 T 1
      (fun _ : Fin 1 => (0 : Phase)) 0 ≠ 0 := by
    have hTsub : T - T = 0 := by ring
    have hT1sub : T + 1 - T = 1 := by ring
    simpa [independentTimeTranslationDefect, independentPath, f, Φ, vlasovField,
      rieszField, spatialDensity, hTsub, hT1sub] using hdef0
  let A : Phase → Phase := fun z =>
    vlasovField α f (T + 1) (Φ (T + 1) T z) -
      (fderiv ℝ (fun y : Phase => Φ (T + 1) T y) z) (vlasovField α f T z)
  have hdef_eq_A : independentTimeTranslationDefect α f Φ 1 T 1
      (fun _ : Fin 1 => (0 : Phase)) 0 = - A z0 := by
    simp [independentTimeTranslationDefect, independentPath, A, z0, vlasovField]
  have hA0 : A z0 ≠ 0 := by
    intro hzero
    apply hdef_shift
    rw [hdef_eq_A, hzero]
    simp
  -- shifted characteristic family
  have hΦchar : IsVlasovCharacteristicFamily α T f Φ := by
    refine
      { identity := fun s _ z => ?_
        composition := fun t _ s _ r _ z => ?_
        contDiffOn := ?_
        contDiffOn_backward := ?_
        deriv := ?_ }
    · exact hΦ0flow.self (s - T) z
    · exact (hΦ0comp (t - T) (s - T) (r - T) z).symm
    · have hshift : ContDiff ℝ 1 (fun p : ℝ × Phase => (p.1 - T, p.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      have hcomp := (hcontF0 (-T)).comp hshift
      convert hcomp.contDiffOn using 1
      funext p
      simp [Φ]
    · have hshift : ContDiff ℝ 1 (fun p : ℝ × Phase => (p.1 - T, p.2)) :=
        (contDiff_fst.sub contDiff_const).prodMk contDiff_snd
      have hcomp := (hcontB0 (-T)).comp hshift
      convert hcomp.contDiffOn using 1
      funext p
      simp [Φ]
    · intro t _ s _ z
      have hder0 : HasDerivAt (fun R : ℝ => Φ0 R (s - T) z)
          (vlasovField α f0 (t - T) (Φ0 (t - T) (s - T) z)) (t - T) :=
        hΦ0flow.deriv (s - T) z (t - T)
      have hsub : HasDerivAt (fun r : ℝ => r - T) 1 t := by
        simpa using (hasDerivAt_id t).sub_const T
      have hcomp := hder0.scomp t hsub
      have hval : vlasovField α f0 (t - T) (Φ0 (t - T) (s - T) z) =
          vlasovField α f t (Φ t s z) := rfl
      rw [hval] at hcomp
      have hcomp' : HasDerivAt (fun r : ℝ => Φ r s z)
          (vlasovField α f t (Φ t s z)) t := by
        simpa [Function.comp_def, f, Φ] using hcomp
      exact hcomp'.hasDerivWithinAt
  -- the off-strip modification
  let ePos : Pos := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  let e : Phase := (ePos, 0)
  have he0pos : ePos ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Pos => p (0 : Fin 3)) h
    simp [ePos, EuclideanSpace.single] at h0
  have he0 : e ≠ 0 := by
    intro h
    exact he0pos (by simpa using congrArg Prod.fst h)
  let Φbad : ℝ → ℝ → Phase → Phase := fun t s z =>
    if t ≤ T + 1 then Φ t s z
    else Φ (T + 1) T z + (t - (T + 1)) • (A z + e)
  have hΦbad_eq (t s : ℝ) (ht : t ≤ T + 1) (z : Phase) :
      Φbad t s z = Φ t s z := by
    simp [Φbad, ht]
  have hΦbad_char : IsVlasovCharacteristicFamily α T f Φbad := by
    refine
      { identity := fun s hs z => ?_
        composition := fun t ht s hs r hr z => ?_
        contDiffOn := ?_
        contDiffOn_backward := ?_
        deriv := ?_ }
    · have hsT : s ≤ T + 1 := hs.2
      rw [hΦbad_eq s s hsT z]
      exact hΦchar.identity s hs z
    · have htT : t ≤ T + 1 := ht.2
      have hsT : s ≤ T + 1 := hs.2
      have hrT : r ≤ T + 1 := hr.2
      calc Φbad t s (Φbad s r z) = Φ t s (Φbad s r z) :=
            hΦbad_eq t s htT (Φbad s r z)
        _ = Φ t s (Φ s r z) := by
            rw [hΦbad_eq s r hsT z]
        _ = Φ t r z := hΦchar.composition t ht s hs r hr z
        _ = Φbad t r z := (hΦbad_eq t r htT z).symm
    · refine hΦchar.contDiffOn.congr ?_
      intro p hp
      exact hΦbad_eq p.1 0 hp.1.2 p.2
    · refine hΦchar.contDiffOn_backward.congr ?_
      intro p hp
      have h0T : (0 : ℝ) ≤ T + 1 := by linarith [hp.1.1, hp.1.2]
      exact hΦbad_eq 0 p.1 h0T p.2
    · intro t ht s hs z
      have htT : t ≤ T + 1 := ht.2
      have hfun : Set.EqOn (fun r : ℝ => Φbad r s z)
          (fun r : ℝ => Φ r s z) (profileTimeInterval T) := by
        intro r hr
        exact hΦbad_eq r s hr.2 z
      have hder := (hΦchar.deriv t ht s hs z).congr hfun (hfun ht)
      have hval : Φbad t s z = Φ t s z := hΦbad_eq t s htT z
      simpa [hval] using hder
  -- left derivative at the corner
  have hleft : HasDerivWithinAt (fun σ : ℝ => Φbad (σ + 1) σ z0)
      (A z0) (Set.Icc 0 T) T := by
    have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
    have h1mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hraw := corner_hasDerivWithinAt_total_shifted_Icc
      hΦchar hTmem hT h1mem z0
    have hEq : Set.EqOn (fun σ : ℝ => Φbad (σ + 1) σ z0)
        (fun σ : ℝ => Φ (σ + 1) σ z0) (Set.Icc 0 T) := by
      intro σ hσ
      have hσ1 : σ + 1 ≤ T + 1 := by linarith [hσ.2]
      exact hΦbad_eq (σ + 1) σ hσ1 z0
    have h := hraw.congr hEq (hEq hTmem)
    simpa [A] using h
  -- right derivative at the corner
  have hright : HasDerivWithinAt (fun σ : ℝ => Φbad (σ + 1) σ z0)
      (A z0 + e) (Set.Icc T (T + 1)) T := by
    have haff : HasDerivAt
        (fun σ : ℝ => Φ (T + 1) T z0 + (σ - T) • (A z0 + e))
        (A z0 + e) T := by
      have h1 : HasDerivAt (fun σ : ℝ => σ - T) 1 T := by
        simpa using (hasDerivAt_id T).sub_const T
      have h2 : HasDerivAt (fun σ : ℝ => (σ - T) • (A z0 + e)) (A z0 + e) T := by
        simpa using h1.smul_const (A z0 + e)
      simpa using h2.const_add (Φ (T + 1) T z0)
    have hEq : Set.EqOn (fun σ : ℝ => Φbad (σ + 1) σ z0)
        (fun σ : ℝ => Φ (T + 1) T z0 + (σ - T) • (A z0 + e))
        (Set.Icc T (T + 1)) := by
      intro σ hσ
      have hσge : T ≤ σ := hσ.1
      by_cases hσeq : σ = T
      · rw [hσeq]
        simp [Φbad]
      · have hσgt : T < σ := lt_of_le_of_ne hσge (Ne.symm hσeq)
        have hnotle : ¬ σ + 1 ≤ T + 1 := by linarith
        simp [Φbad, hnotle]
    refine (haff.hasDerivWithinAt).congr ?_ ?_
    · intro σ hσ
      exact hEq hσ
    · exact hEq ⟨le_rfl, by linarith⟩
  -- non-differentiability at T from two different one-sided derivatives
  have hnotdiff : ¬ DifferentiableAt ℝ (fun σ : ℝ => Φbad (σ + 1) σ z0) T := by
    intro hd
    have hd' : HasDerivAt (fun σ : ℝ => Φbad (σ + 1) σ z0)
        (deriv (fun σ : ℝ => Φbad (σ + 1) σ z0) T) T := hd.hasDerivAt
    have hTmem : T ∈ Set.Icc (0 : ℝ) T := ⟨hT.le, le_rfl⟩
    have hTmem2 : T ∈ Set.Icc T (T + 1) := ⟨le_rfl, by linarith⟩
    have huniq_left : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) T) T :=
      (uniqueDiffOn_Icc hT) T hTmem
    have huniq_right : UniqueDiffWithinAt ℝ (Set.Icc T (T + 1)) T :=
      (uniqueDiffOn_Icc (by linarith : T < T + 1)) T hTmem2
    have hd_left : deriv (fun σ : ℝ => Φbad (σ + 1) σ z0) T = A z0 :=
      UniqueDiffWithinAt.eq_deriv (Set.Icc (0 : ℝ) T) huniq_left
        (hd'.hasDerivWithinAt (s := Set.Icc (0 : ℝ) T)) hleft
    have hd_right : deriv (fun σ : ℝ => Φbad (σ + 1) σ z0) T = A z0 + e :=
      UniqueDiffWithinAt.eq_deriv (Set.Icc T (T + 1)) huniq_right
        (hd'.hasDerivWithinAt (s := Set.Icc T (T + 1))) hright
    have hezero : e = 0 := by
      have h : A z0 + e = A z0 + (0 : Phase) := by
        simpa using (hd_left.symm.trans hd_right).symm
      exact add_left_cancel h
    exact he0 hezero
  have hderivWithin_zero :
      derivWithin (fun σ : ℝ => Φbad (σ + 1) σ z0) (profileTimeInterval T) T = 0 := by
    have hmem : profileTimeInterval T ∈ 𝓝 T := Icc_mem_nhds hT (by linarith)
    rw [derivWithin_of_mem_nhds hmem]
    exact deriv_zero_of_not_differentiableAt hnotdiff
  have hA_bad_eq : vlasovField α f (T + 1) (Φbad (T + 1) T z0) -
      (fderiv ℝ (fun y : Phase => Φbad (T + 1) T y) z0) (vlasovField α f T z0) =
      A z0 := by
    have h1 : Φbad (T + 1) T z0 = Φ (T + 1) T z0 :=
      hΦbad_eq (T + 1) T le_rfl z0
    have h2 : (fun y : Phase => Φbad (T + 1) T y) =
        fun y => Φ (T + 1) T y := by
      funext y
      exact hΦbad_eq (T + 1) T le_rfl y
    simp [A, h1, h2]
  refine ⟨f, Φbad, z0, hΦbad_char, hderivWithin_zero, ?_, ?_⟩
  · rw [hA_bad_eq]
    exact hA0
  · intro hall
    have h := hall z0
    rw [hderivWithin_zero, hA_bad_eq] at h
    exact hA0 h.symm


/-- The `hTs` counterexample at the admissible Riesz exponent `α = 3/2`. -/
theorem exists_hTs_hypothesis_failure_three_halves (T : ℝ) (hT : 0 < T) :
    ∃ (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (z0 : Phase),
      IsRieszExponent (3 / 2 : ℝ) ∧
      IsVlasovCharacteristicFamily (3 / 2 : ℝ) T f Φ ∧
      derivWithin (fun σ : ℝ => Φ (σ + 1) σ z0)
        (profileTimeInterval T) T = 0 ∧
      (vlasovField (3 / 2 : ℝ) f (T + 1) (Φ (T + 1) T z0) -
        (fderiv ℝ (fun y : Phase => Φ (T + 1) T y) z0)
          (vlasovField (3 / 2 : ℝ) f T z0)) ≠ 0 ∧
      ¬ (∀ z : Phase,
        derivWithin (fun σ : ℝ => Φ (σ + 1) σ z) (profileTimeInterval T) T =
          vlasovField (3 / 2 : ℝ) f (T + 1) (Φ (T + 1) T z) -
            (fderiv ℝ (fun y : Phase => Φ (T + 1) T y) z)
              (vlasovField (3 / 2 : ℝ) f T z)) := by
  obtain ⟨f, Φ, z0, hchar, hzero, hne, hnotall⟩ :=
    exists_hTs_hypothesis_failure (by norm_num : (1 : ℝ) < 3 / 2)
      (by norm_num : (3 / 2 : ℝ) < 2) hT
  exact ⟨f, Φ, z0, by norm_num [IsRieszExponent], hchar, hzero, hne, hnotall⟩

end RieszChaos
