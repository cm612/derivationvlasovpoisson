module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadTerm2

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

/-- `L²` bound for the previously missing third summand `freeQuadF3`: the
repeated-pair sum against the one-variable regularised field kernel
`forceFieldKernel`, with the `K4c` constant.  The one-variable
`forceRepeatedPairSum_oneVar_field_sq_le` estimate applies directly because
`forceFieldKernel χ f a s x y` is independent of `y`. -/
lemma physFreeQuad_f3
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (U : FreeQuadUniformData D T) {N : ℕ} {s t t' : ℝ}
    (I : FreeQuadInstance U N s t t') :
    Measurable (freeQuadF3 D N s t t') ∧
      Integrable (fun Z : Config N => (freeQuadF3 D N s t t' Z) ^ 2)
        (Measure.pi fun _ : Fin N => vlasovMeasure f s) ∧
      (∫ Z : Config N, (freeQuadF3 D N s t t' Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ≤
      (U.K4c * quadLog N ^ 4 * exactCoulombErrorFactor σ N * quadM σ N t t') ^ 2 := by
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
  have hLlog1 : 1 ≤ Llog := by
    dsimp [Llog, quadLog]
    have := Real.log_nonneg hNge
    linarith
  let Efac : ℝ := exactCoulombErrorFactor σ N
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
  -- the one-variable regularised field
  let G4 : Phase → Pos := fun x => regularisedRieszField 2 χ a f s (position x)
  have hG4m : Measurable G4 :=
    (m14_regField_measurable hf hs0 hχ ha0).comp measurable_fst
  have hG4_bd : ∀ x : Phase, ‖G4 x‖ ≤ U.CEreg := by
    intro x
    exact U.hCEreg a s hs0 (position x)
  have hG4_kernel_m : Measurable (Function.uncurry (fun x _ : Phase => G4 x)) := by
    have h1 : Measurable (fun p : Phase × Phase => G4 p.1) :=
      hG4m.comp measurable_fst
    have hfun : Function.uncurry (fun x _ : Phase => G4 x) =
        fun p : Phase × Phase => G4 p.1 := by
      funext p
      rfl
    rw [hfun]
    exact h1
  have hForce4 := forceRepeatedPairSum_oneVar_field_sq_le (N := N) hN2
    (μ := μs) g G4 hgm hG4m hMg0 U.hCEreg0 hRg0 hQg_bd hG4_bd hcent hIntG2 hg_le
  have hForce4_meas : Measurable (fun W : Config N =>
      forceRepeatedPairSum g (fun x _ : Phase => G4 x) N W) :=
    measurable_forceRepeatedPairSum_e4 (N := N) hgm hG4_kernel_m
  let f3 : Config N → ℝ := fun Z =>
    - forceRepeatedPairSum g (fun x _ : Phase => G4 x) N Z
  have hf3_meas : Measurable f3 := by
    dsimp [f3]
    exact hForce4_meas.neg
  have hForce4_abs : ∀ W : Config N,
      |forceRepeatedPairSum g (fun x _ : Phase => G4 x) N W| ≤ Mg * U.CEreg := by
    intro W
    exact forceRepeatedPairSum_abs_le_e4 hMg0 U.hCEreg0 hQg_bd
      (fun x _ => hG4_bd x) W
  have hf3_sq_int : Integrable (fun Z : Config N => f3 Z ^ 2)
      (Measure.pi fun _ : Fin N => μs) := by
    refine integrable_sq_of_abs_le hf3_meas
      (C := Mg * U.CEreg) ?_ ?_
    · exact mul_nonneg hMg0 U.hCEreg0
    · intro Z
      dsimp [f3]
      rw [abs_neg]
      exact hForce4_abs Z
  let X4 : ℝ := 352 * U.CEreg ^ 2 * U.RgC
  have hX40 : 0 ≤ X4 := by
    dsimp [X4]
    exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg _)) U.RgC_nonneg
  have hf3_int_le :
      ∫ Z : Config N, f3 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) ≤
        (U.K4c * Llog ^ 4 * Efac * m) ^ 2 := by
    have hEq : (fun Z : Config N => f3 Z ^ 2) =
        fun Z : Config N =>
          (forceRepeatedPairSum g (fun x _ : Phase => G4 x) N Z) ^ 2 := by
      funext Z
      dsimp [f3]
      ring
    rw [hEq]
    have hstep1 : ∫ Z : Config N,
          (forceRepeatedPairSum g (fun x _ : Phase => G4 x) N Z) ^ 2
            ∂(Measure.pi fun _ : Fin N => μs) ≤
        4 * (((N : ℝ)⁻¹) ^ 2 * (80 * U.CEreg ^ 2 * Rg) +
          (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg) +
          (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg)) := hForce4
    have hArith : 4 * (((N : ℝ)⁻¹) ^ 2 * (80 * U.CEreg ^ 2 * Rg) +
          (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg) +
          (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg)) =
        4 * (80 + 8 * (N : ℝ)) * U.CEreg ^ 2 * Rg * ((N : ℝ)⁻¹) ^ 2 := by
      field_simp
      ring
    have hlin : 4 * (80 + 8 * (N : ℝ)) * U.CEreg ^ 2 * Rg * ((N : ℝ)⁻¹) ^ 2 ≤
        352 * U.CEreg ^ 2 * Rg * (N : ℝ)⁻¹ := by
      have hcoef : 80 + 8 * (N : ℝ) ≤ 88 * (N : ℝ) := by linarith [hNge]
      have hcoef4 : 4 * (80 + 8 * (N : ℝ)) ≤ 4 * (88 * (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hcoef (by norm_num)
      have hstep := mul_le_mul_of_nonneg_right hcoef4 (sq_nonneg U.CEreg)
      have hstep2 := mul_le_mul_of_nonneg_right hstep hRg0
      have hstep3 := mul_le_mul_of_nonneg_right hstep2 (sq_nonneg ((N : ℝ)⁻¹))
      calc 4 * (80 + 8 * (N : ℝ)) * U.CEreg ^ 2 * Rg * ((N : ℝ)⁻¹) ^ 2
          = (4 * (80 + 8 * (N : ℝ)) * U.CEreg ^ 2 * Rg) * ((N : ℝ)⁻¹) ^ 2 := by ring
        _ ≤ (4 * (88 * (N : ℝ)) * U.CEreg ^ 2 * Rg) * ((N : ℝ)⁻¹) ^ 2 := hstep3
        _ = 352 * U.CEreg ^ 2 * Rg * (N : ℝ)⁻¹ := by
            field_simp
            ring
    have hscale_eq : 352 * U.CEreg ^ 2 * Rg * (N : ℝ)⁻¹ =
        X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ)) * m ^ 2 := by
      dsimp [X4, Rg, FreeQuadUniformData.Rg, FreeQuadUniformData.RgC]
      ring
    have hNdinv_nn : 0 ≤ (N : ℝ)⁻¹ * d ^ (-2 : ℝ) :=
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)) (Real.rpow_nonneg hd0.le _)
    have ha_inv_ge1 : 1 ≤ a ^ (-1 : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos ha0 ha1 (by norm_num)
    have hA : (N : ℝ)⁻¹ * d ^ (-2 : ℝ) ≤
        (N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ) := by
      calc (N : ℝ)⁻¹ * d ^ (-2 : ℝ)
          = ((N : ℝ)⁻¹ * d ^ (-2 : ℝ)) * 1 := (mul_one _).symm
        _ ≤ ((N : ℝ)⁻¹ * d ^ (-2 : ℝ)) * a ^ (-1 : ℝ) :=
            mul_le_mul_of_nonneg_left ha_inv_ge1 hNdinv_nn
    have hscale2 : X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ)) * m ^ 2 ≤
        X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 := by
      have h1 := mul_le_mul_of_nonneg_left hA hX40
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg m)
    have hE_d : (N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ) ≤ Efac ^ 2 := by
      have h1 : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) :=
        (Real.rpow_neg_one (N : ℝ)).symm
      rw [h1]
      exact exactCoulombErrorFactor_sq_ge_first σ hN1
    have hX4_le : X4 ≤ U.K4c ^ 2 := by
      have h2 : 0 ≤ X4 ^ 2 := sq_nonneg X4
      dsimp [X4, FreeQuadUniformData.K4c]
      linarith
    have hcore : X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 ≤
        U.K4c ^ 2 * Efac ^ 2 * m ^ 2 := by
      have h1 : X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) ≤ X4 * Efac ^ 2 :=
        mul_le_mul_of_nonneg_left hE_d hX40
      have h2 : X4 * Efac ^ 2 ≤ U.K4c ^ 2 * Efac ^ 2 :=
        mul_le_mul_of_nonneg_right hX4_le (sq_nonneg Efac)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg m)
    have hlast : U.K4c ^ 2 * Efac ^ 2 * m ^ 2 ≤
        (U.K4c * Llog ^ 4 * Efac * m) ^ 2 := by
      have hL8 : 1 ≤ Llog ^ 8 := one_le_pow₀ hLlog1
      have hmono : U.K4c ^ 2 * Efac ^ 2 * m ^ 2 ≤
          U.K4c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hL8
          (mul_nonneg (mul_nonneg (sq_nonneg U.K4c) (sq_nonneg Efac)) (sq_nonneg m))
        have h' : U.K4c ^ 2 * Efac ^ 2 * m ^ 2 * 1 ≤
            U.K4c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h
        calc U.K4c ^ 2 * Efac ^ 2 * m ^ 2
            = U.K4c ^ 2 * Efac ^ 2 * m ^ 2 * 1 := by ring
          _ ≤ U.K4c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h'
          _ = U.K4c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by ring
      calc U.K4c ^ 2 * Efac ^ 2 * m ^ 2
          ≤ U.K4c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := hmono
        _ = (U.K4c * Llog ^ 4 * Efac * m) ^ 2 := by ring
    calc ∫ Z : Config N,
          (forceRepeatedPairSum g (fun x _ : Phase => G4 x) N Z) ^ 2
            ∂(Measure.pi fun _ : Fin N => μs)
        ≤ 4 * (((N : ℝ)⁻¹) ^ 2 * (80 * U.CEreg ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg) +
            (N : ℝ)⁻¹ * (4 * U.CEreg ^ 2 * Rg)) := hstep1
      _ = 4 * (80 + 8 * (N : ℝ)) * U.CEreg ^ 2 * Rg * ((N : ℝ)⁻¹) ^ 2 := hArith
      _ ≤ 352 * U.CEreg ^ 2 * Rg * (N : ℝ)⁻¹ := hlin
      _ = X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ)) * m ^ 2 := hscale_eq
      _ ≤ X4 * ((N : ℝ)⁻¹ * d ^ (-2 : ℝ) * a ^ (-1 : ℝ)) * m ^ 2 := hscale2
      _ ≤ U.K4c ^ 2 * Efac ^ 2 * m ^ 2 := hcore
      _ ≤ (U.K4c * Llog ^ 4 * Efac * m) ^ 2 := hlast
  have hF3eq : freeQuadF3 D N s t t' = f3 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hF3eq]; exact hf3_meas
  · rw [hF3eq]; simpa only [μs] using hf3_sq_int
  · rw [hF3eq]; simpa only [μs, Llog, m, Efac] using hf3_int_le

end RieszChaos.ProofsB.E4Inc
