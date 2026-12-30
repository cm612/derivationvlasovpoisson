module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadTerm1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Inc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

/-- `L²` bound for the second free-transport summand `freeQuadF2`: `-N`
times the repeated-pair sum against the field difference `E - E^a`, with the
`K3c` constant. -/
lemma physFreeQuad_f2
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (U : FreeQuadUniformData D T) {N : ℕ} {s t t' : ℝ}
    (I : FreeQuadInstance U N s t t') :
    Measurable (freeQuadF2 D N s t t') ∧
      Integrable (fun Z : Config N => (freeQuadF2 D N s t t' Z) ^ 2)
        (Measure.pi fun _ : Fin N => vlasovMeasure f s) ∧
      (∫ Z : Config N, (freeQuadF2 D N s t t' Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ≤
      (U.K3c * quadLog N ^ 4 * exactCoulombErrorFactor σ N * quadM σ N t t') ^ 2 := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hT0 : 0 < T0 := D.base.hT0
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hσ0 : 0 < σ := D.base.hσ0
  have hσ1 : σ ≤ 1 := by linarith [D.base.hσ]
  have hN2 : 2 ≤ N := I.hN2
  have hN1 : 1 ≤ N := by omega
  have hNpos : 0 < N := by omega
  have hs : s ∈ Set.Icc (0 : ℝ) T := I.hs
  have ht : t ∈ Set.Icc s T := I.ht
  have ht' : t' ∈ Set.Icc t T := I.ht'
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, le_trans hs.2 hT⟩
  have ht0 : t ∈ softTimeInterval T0 :=
    ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) := e4_prob0 D
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) := e4_phys_prob D hs0
  let μs : Measure Phase := vlasovMeasure f s
  let d : ℝ := softCutoffScale σ N
  let a : ℝ := exactTruncationScale N
  let m : ℝ := quadM σ N t t'
  let Llog : ℝ := quadLog N
  have hd0 : 0 < d := softCutoffScale_pos hNpos
  have ha0 : 0 < a := exactTruncationScale_pos hNpos
  have ha1 : a ≤ 1 := exactTruncationScale_le_one hN1
  have hd1 : d ≤ 1 := softCutoffScale_le_one hσ0 hN1
  have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hNne : (N : ℝ) ≠ 0 := by positivity
  have hlogN0 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg hNge
  have hLlog1 : 1 ≤ Llog := by dsimp [Llog, quadLog]; linarith
  have hLlog0 : 0 ≤ Llog := by linarith
  let Efac : ℝ := exactCoulombErrorFactor σ N
  have hm0 : 0 ≤ m := quadM_nonneg (sub_nonneg.mpr ht'.1)
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let Mg : ℝ := U.Mg σ N t t'
  have hMg0 : 0 ≤ Mg := U.Mg_nonneg (sub_nonneg.mpr ht'.1)
  let Rg : ℝ := U.Rg σ N t t'
  have hRg0 : 0 ≤ Rg := U.Rg_nonneg
  have hQg_bd : ∀ z z' : Phase, ‖g z z'‖ ≤ Mg := by
    intro z z'
    simpa only [g, Q, Mg] using I.hQg_bd z z'
  have hgm : Measurable (Function.uncurry g) := by
    simpa only [g, Q] using I.hgm
  have hIntG2 : Integrable (fun p : Phase × Phase => ‖g p.1 p.2‖ ^ 2)
      (μs.prod μs) := by
    simpa only [g, Q, μs] using I.hIntG2
  have hg_le : ∫ p : Phase × Phase, ‖g p.1 p.2‖ ^ 2 ∂(μs.prod μs) ≤ Rg := by
    simpa only [g, Q, μs, Rg] using I.hg_le
  have hcent : ∀ x : Phase, ∫ y : Phase, g x y ∂μs = 0 := by
    intro x
    simpa only [g, Q, μs] using I.hcent x
  have hρs : ∀ x : Pos, |spatialDensity f s x| ≤ U.Cρ := fun x => U.hρb s hs0 x
  let EfullPos : Phase → Pos := fun x => rieszField 2 f s (position x)
  let EregPos : Phase → Pos :=
    fun x => regularisedRieszField 2 χ a f s (position x)
  let Gδ : Phase → Pos := fun x => EfullPos x - EregPos x
  have hEregm : Measurable EregPos :=
    (m14_regField_measurable hf hs0 hχ ha0).comp measurable_fst
  have hEfullm : Measurable EfullPos :=
    (ecm1_field_measurable hf hs0).comp measurable_fst
  have hGδm : Measurable Gδ := hEfullm.sub hEregm
  let CGδ : ℝ := U.Cρ * tailBallK * a
  have hCGδ0 : 0 ≤ CGδ := by
    dsimp [CGδ]
    exact mul_nonneg (mul_nonneg U.hCρ0 tailBallK_nonneg) ha0.le
  have hGδ_bd : ∀ x : Phase, ‖Gδ x‖ ≤ CGδ := by
    intro x
    have h := norm_regularisedRieszField_sub_rieszField_le (χ := χ) hχ hf hs0
      ha0 U.hCρ0 hρs (position x)
    have htail : tailBallR a = a * tailBallK := tailBallR_eq a ha0
    rw [htail] at h
    have h' : ‖EfullPos x - EregPos x‖ ≤ U.Cρ * (a * tailBallK) := by
      dsimp [EfullPos, EregPos]
      rw [norm_sub_rev]
      exact h
    calc ‖Gδ x‖ ≤ U.Cρ * (a * tailBallK) := h'
      _ = CGδ := by dsimp [CGδ]; ring
  have hGδ_kernel_m : Measurable (Function.uncurry
      (fun x _ : Phase => Gδ x)) := by
    have h1 : Measurable (fun p : Phase × Phase => Gδ p.1) :=
      hGδm.comp measurable_fst
    have hfun : Function.uncurry (fun x _ : Phase => Gδ x) =
        fun p : Phase × Phase => Gδ p.1 := by
      funext p
      rfl
    rw [hfun]
    exact h1
  have hforceδ := forceRepeatedPairSum_oneVar_field_sq_le (N := N) hN2
    (μ := μs) g Gδ hgm hGδm hMg0 hCGδ0 hRg0 hQg_bd hGδ_bd hcent hIntG2 hg_le
  have hForceδ_meas : Measurable (fun W : Config N =>
      forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N W) :=
    measurable_forceRepeatedPairSum_e4 (N := N) hgm hGδ_kernel_m
  let f2 : Config N → ℝ := fun Z =>
    -((N : ℝ) * forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N Z)
  have hf2_meas : Measurable f2 := by
    dsimp [f2]
    exact (measurable_const.mul hForceδ_meas).neg
  have hForceδ_abs : ∀ W : Config N,
      |forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N W| ≤ Mg * CGδ := by
    intro W
    exact forceRepeatedPairSum_abs_le_e4 hMg0 hCGδ0 hQg_bd
      (fun x _ => hGδ_bd x) W
  have hf2_sq_int : Integrable (fun Z : Config N => f2 Z ^ 2)
      (Measure.pi fun _ : Fin N => μs) := by
    refine integrable_sq_of_abs_le hf2_meas
      (C := (N : ℝ) * (Mg * CGδ)) ?_ ?_
    · exact mul_nonneg (Nat.cast_nonneg N) (mul_nonneg hMg0 hCGδ0)
    · intro Z
      dsimp [f2]
      rw [abs_neg, abs_mul, abs_of_nonneg (Nat.cast_nonneg N)]
      exact mul_le_mul_of_nonneg_left (hForceδ_abs Z) (Nat.cast_nonneg N)
  let X3 : ℝ := 352 * (U.Cρ * tailBallK) ^ 2 * U.RgC
  have hX30 : 0 ≤ X3 := by
    dsimp [X3]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.RgC_nonneg
  have hf2_int_le :
      ∫ Z : Config N, f2 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) ≤
        (U.K3c * Llog ^ 4 * Efac * m) ^ 2 := by
    have hEq : (fun Z : Config N => f2 Z ^ 2) =
        fun Z : Config N =>
          (N : ℝ) ^ 2 *
            (forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N Z) ^ 2 := by
      funext Z
      dsimp [f2]
      ring
    have hval : ∫ Z : Config N, f2 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) =
        (N : ℝ) ^ 2 *
          ∫ Z : Config N,
            (forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N Z) ^ 2
              ∂(Measure.pi fun _ : Fin N => μs) := by
      rw [hEq, integral_const_mul]
    have hstep1 : (N : ℝ) ^ 2 *
          ∫ Z : Config N,
            (forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N Z) ^ 2
              ∂(Measure.pi fun _ : Fin N => μs) ≤
        (N : ℝ) ^ 2 *
          (4 * (((N : ℝ)⁻¹) ^ 2 * (80 * CGδ ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg))) :=
      mul_le_mul_of_nonneg_left hforceδ (sq_nonneg _)
    have hArith : (N : ℝ) ^ 2 *
          (4 * (((N : ℝ)⁻¹) ^ 2 * (80 * CGδ ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg))) =
        4 * (80 + 8 * (N : ℝ)) * CGδ ^ 2 * Rg := by
      field_simp
      ring
    have hlin : 4 * (80 + 8 * (N : ℝ)) * CGδ ^ 2 * Rg ≤
        4 * (88 * (N : ℝ)) * CGδ ^ 2 * Rg := by
      have hcoef : 80 + 8 * (N : ℝ) ≤ 88 * (N : ℝ) := by linarith [hNge]
      have hcoef4 : 4 * (80 + 8 * (N : ℝ)) ≤ 4 * (88 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoef (by norm_num)
      have hstep := mul_le_mul_of_nonneg_right hcoef4 (sq_nonneg CGδ)
      have hstep2 := mul_le_mul_of_nonneg_right hstep hRg0
      calc 4 * (80 + 8 * (N : ℝ)) * CGδ ^ 2 * Rg
          = (4 * (80 + 8 * (N : ℝ)) * CGδ ^ 2) * Rg := by ring
        _ ≤ (4 * (88 * (N : ℝ)) * CGδ ^ 2) * Rg := hstep2
        _ = 4 * (88 * (N : ℝ)) * CGδ ^ 2 * Rg := by ring
    have hscale_eq : 4 * (88 * (N : ℝ)) * CGδ ^ 2 * Rg =
        X3 * ((N : ℝ) * a ^ 2) * d ^ (-2 : ℝ) * m ^ 2 := by
      dsimp [X3, CGδ, Rg, FreeQuadUniformData.Rg, FreeQuadUniformData.RgC]
      ring
    have hcube := mul_exactTruncationScale_sq_eq σ hN1
    have hcube' : (N : ℝ) * a ^ 2 =
        (N : ℝ) ^ (-1 : ℝ) * a ^ (-1 : ℝ) := by
      simpa only [a] using hcube
    have hscale2 : X3 * ((N : ℝ) * a ^ 2) * d ^ (-2 : ℝ) * m ^ 2 =
        X3 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 := by
      rw [hcube']
      ring
    have hX3_le : X3 ≤ U.K3c ^ 2 := by
      have h2 : 0 ≤ X3 ^ 2 := sq_nonneg X3
      dsimp [X3, FreeQuadUniformData.K3c]
      linarith
    have hE_d := exactCoulombErrorFactor_sq_ge_first σ hN1
    have hcore : X3 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 ≤
        U.K3c ^ 2 * Efac ^ 2 * m ^ 2 := by
      have h1 : X3 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) ≤
          X3 * Efac ^ 2 := mul_le_mul_of_nonneg_left hE_d hX30
      have h2 : X3 * Efac ^ 2 ≤ U.K3c ^ 2 * Efac ^ 2 :=
        mul_le_mul_of_nonneg_right hX3_le (sq_nonneg Efac)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg m)
    have hlast : U.K3c ^ 2 * Efac ^ 2 * m ^ 2 ≤
        (U.K3c * Llog ^ 4 * Efac * m) ^ 2 := by
      have hL8 : 1 ≤ Llog ^ 8 := one_le_pow₀ hLlog1
      have hmono : U.K3c ^ 2 * Efac ^ 2 * m ^ 2 ≤
          U.K3c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hL8
          (mul_nonneg (mul_nonneg (sq_nonneg U.K3c) (sq_nonneg Efac)) (sq_nonneg m))
        have h' : U.K3c ^ 2 * Efac ^ 2 * m ^ 2 * 1 ≤
            U.K3c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h
        calc U.K3c ^ 2 * Efac ^ 2 * m ^ 2
            = U.K3c ^ 2 * Efac ^ 2 * m ^ 2 * 1 := by ring
          _ ≤ U.K3c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h'
          _ = U.K3c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by ring
      calc U.K3c ^ 2 * Efac ^ 2 * m ^ 2
          ≤ U.K3c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := hmono
        _ = (U.K3c * Llog ^ 4 * Efac * m) ^ 2 := by ring
    calc ∫ Z : Config N, f2 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs)
        = (N : ℝ) ^ 2 *
            ∫ Z : Config N,
              (forceRepeatedPairSum g (fun x _ : Phase => Gδ x) N Z) ^ 2
                ∂(Measure.pi fun _ : Fin N => μs) := hval
      _ ≤ (N : ℝ) ^ 2 *
            (4 * (((N : ℝ)⁻¹) ^ 2 * (80 * CGδ ^ 2 * Rg) +
              (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg) +
              (N : ℝ)⁻¹ * (4 * CGδ ^ 2 * Rg))) := hstep1
      _ = 4 * (80 + 8 * (N : ℝ)) * CGδ ^ 2 * Rg := hArith
      _ ≤ 4 * (88 * (N : ℝ)) * CGδ ^ 2 * Rg := hlin
      _ = X3 * ((N : ℝ) * a ^ 2) * d ^ (-2 : ℝ) * m ^ 2 := hscale_eq
      _ = X3 * ((N : ℝ) ^ (-1 : ℝ) * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 := hscale2
      _ ≤ U.K3c ^ 2 * Efac ^ 2 * m ^ 2 := hcore
      _ ≤ (U.K3c * Llog ^ 4 * Efac * m) ^ 2 := hlast
  have hF2eq : freeQuadF2 D N s t t' = f2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hF2eq]; exact hf2_meas
  · rw [hF2eq]; simpa only [μs] using hf2_sq_int
  · rw [hF2eq]; simpa only [μs, Llog, m, Efac] using hf2_int_le

end RieszChaos.ProofsB.E4Inc
