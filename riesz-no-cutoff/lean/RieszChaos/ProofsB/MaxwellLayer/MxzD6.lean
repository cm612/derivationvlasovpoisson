module

public import RieszChaos.ProofsB.MaxwellLayer.MxzD5

/-! # The estimate `mxz_one`: the assembly of the steps -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw


/-- The estimate for one particle number and one time scale, from the steps. -/
theorem mxz_one (hs : MxzSplit) (hf : MxzSplitField) (ht : MxzTrunc) (h0 : StepProfile)
    (h3 : StepC) (h4 : StepVelocity) (h5 : StepEnergy') (h6 : StepMoments) (h7 : StepOverlap) :
    MxzOne := by
  intro β T ρ₀ f hM c a hc hcp ha hvel G hG ε hε
  have hβ : 0 < β := hM.hβ
  have hP : PolyProfile T f := h0 hM
  obtain ⟨Λ, hΛ, hΛ1, CΛ, hCΛ0, hΛbd⟩ := ht
  have hΛb : ∀ x, |deriv Λ x| ≤ CΛ := fun x => (hΛbd x).2.2
  have hΛL : ∀ x, |Λ x| ≤ CΛ * |x| := fun x => (hΛbd x).2.1
  have hΛC : ∀ x, |Λ x| ≤ CΛ := fun x => (hΛbd x).1
  obtain ⟨χ, hχ⟩ := exists_smoothCutoff
  have hc1 : ContDiff ℝ 1 c := hc.of_le (by simp)
  obtain ⟨C3, hC30, H3⟩ := h3 hP c hc1 (mxz_c_sum hcp)
  obtain ⟨C4, hC40, H4⟩ := h4 hP χ hχ
  obtain ⟨V, hV0, H7⟩ := h7 hP
  obtain ⟨hmom, CB, hCB0, HB⟩ := h6 hP χ hχ
  obtain ⟨C6, hC60, H6⟩ := hmom 1 le_rfl
  obtain ⟨C64, hC640, H64⟩ := hmom 64 (by norm_num)
  obtain ⟨k₁, C₁, hC₁, Hc⟩ := mxz_c_zero hcp
  obtain ⟨k₂, C₂, hC₂, Hab⟩ := ha.bound 0
  -- the constants
  have hK0 : 0 ≤ Real.exp (β * CΛ + G) := (Real.exp_pos _).le
  have hAC0 : 0 ≤ β * CΛ * (C6 + 1) / 2 + G := by
    have : 0 ≤ β * CΛ * (C6 + 1) := mul_nonneg (mul_nonneg hβ.le hCΛ0) (by linarith)
    linarith
  have hMX0 : 0 ≤ β * ((1 + CΛ) * ((C64 + CB) / 2)) :=
    mul_nonneg hβ.le (mul_nonneg (by linarith) (by linarith))
  have hD10 : 0 ≤ 2 * β * C4 := by
    have : 0 ≤ 2 * β := by linarith
    exact mul_nonneg this hC40
  have hD20 : 0 ≤ β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3 := by linarith
  have hCout0 : 0 ≤ 2 * Real.exp (β * CΛ + G) * (β * CΛ * (C6 + 1) / 2 + G) +
      Real.exp (β * CΛ + G) * (2 * β * C4 + (β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3) + V) +
        Real.exp (β * CΛ + G) * G := by
    have h1 : 0 ≤ 2 * β * C4 + (β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3) + V := by linarith
    have := mul_nonneg hK0 hAC0
    have := mul_nonneg hK0 h1
    have := mul_nonneg hK0 hG
    nlinarith
  refine ⟨2 * Real.exp (β * CΛ + G) * (β * CΛ * (C6 + 1) / 2 + G) +
      Real.exp (β * CΛ + G) * (2 * β * C4 + (β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3) + V) +
        Real.exp (β * CΛ + G) * G, hCout0, ?_⟩
  intro N S hS τ hN hτ1 hτN hrad hGood t ht0 htT htτ
  have hτpos : 0 < τ.1 := τ.2.1
  have h2τ : 2 * τ.1 ≤ T + 1 := τ.2.2
  set τv := τ.1 with hτv
  have hN0 : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hr : 0 < rad N τv := by
    unfold rad
    exact inv_pos.mpr (mul_pos hN0 (Real.sqrt_pos.mpr hτpos))
  have hrτ : rad N τv ≤ τv := by linarith
  have hτT : τv ≤ T + 1 := by linarith
  obtain ⟨hmeasW, htdW, -⟩ := h5 hP χ hχ N S hS τv (rad N τv) hr hrτ
  obtain ⟨P, hPm, hPT, hPb, hPMI, hPL⟩ := hGood
  obtain ⟨hradN, hτρ, hrinv⟩ := mxz_rad_facts hN hτpos
  have hρ0 : 0 ≤ τv ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hτpos.le _
  have hX0 : 0 ≤ (N : ℝ) ^ (coulombOmega + ε) := Real.rpow_nonneg hN0.le _
  have hu0 : 0 ≤ τv ^ 2 := by positivity
  have hu1 : τv ^ 2 ≤ 1 := by nlinarith
  have hs1' : Real.sqrt τv ≤ 1 := Real.sqrt_le_one.mpr hτ1
  -- the residual at one time
  have hResid : ∀ s ∈ Icc (0 : ℝ) t,
      Integrable (varSupResidualAt T f S (mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P) s)
        (productLaw f s N) ∧
      ∫ Z, |varSupResidualAt T f S (mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P) s Z|
        ∂productLaw f s N ≤
        2 * β * C4 * τv ^ (-(1 / 2 : ℝ)) + (β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3) +
          τv ^ 2 * (G * (N : ℝ) ^ (coulombOmega + ε)) := by
    intro s hsI
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsI.1, hsI.2.trans htT⟩
    have hsP : s ∈ profileTimeInterval T := ⟨hsT.1, by linarith [hsT.2]⟩
    have hs0 : 0 ≤ s := hsI.1
    have hsτ : s ∈ Icc (0 : ℝ) (2 * τv) := ⟨hsI.1, by linarith [hsI.2]⟩
    have hcont_a : Continuous (a τ s) := ((ha.each τ).smooth s hsP).continuous
    obtain ⟨hcb, hab⟩ := mxz_poly_common hC₁ hC₂ Hc (fun z => by
      have := Hab τ s hsP z
      rwa [norm_iteratedFDeriv_zero] at this)
    have hvelS := hvel τ s hsτ
    have hWcl : ∀ Z : Config N, Wclamp T f χ τv (rad N τv) N s Z =
        W f χ τv (rad N τv) N s Z := fun Z => mxe_clamp_eq T f χ τv (rad N τv) N hsP Z
    have hVE := H4 N hN s hsT τv (rad N τv) hr hrad hτT
    have hBE := H3 N hN s hsT
    have hWE := H64 N hN s hsT τv hτpos hτT hrτ
    have hBB := HB N hN s hsT τv (rad N τv) hr hrτ hτT
    have hW64 : Integrable (fun Z => Wclamp T f χ τv (rad N τv) N s Z ^ (2 * 64))
        (productLaw f s N) := by
      simp only [hWcl]
      exact hWE.1
    have hE64 : ∫ Z, Wclamp T f χ τv (rad N τv) N s Z ^ (2 * 64) ∂productLaw f s N ≤
        C64 * τv ^ 64 := by
      simp only [hWcl]
      exact hWE.2
    have hres := mxz_resid_at hP hβ hs hf h5 χ hχ hN hS hτpos hr hrτ Λ hΛ hCΛ0 hΛb hΛ1 c
      hc1.continuous (a τ s) hcont_a hcb hab P hPT hsT hvelS hu0 hs0 (hPMI s hsT).2
      (hPL s hsT) hVE.1 hVE.2 hBE.1 hBE.2 hW64 hE64 hBB.1 hBB.2
    obtain ⟨hint, hbd⟩ := hres
    refine ⟨hint, ?_⟩
    have hA1 : β * (C4 * ((N : ℝ) * rad N τv + τv ^ (-(1 / 2 : ℝ)))) =
        2 * β * C4 * τv ^ (-(1 / 2 : ℝ)) := by
      rw [hradN]
      ring
    have hA2 : β * ((1 + CΛ) * (((N : ℝ) * (C64 * τv ^ 64) + (CB * (rad N τv)⁻¹) / (N : ℝ)) / 2)) ≤
        β * ((1 + CΛ) * ((C64 + CB) / 2)) := by
      apply mul_le_mul_of_nonneg_left _ hβ.le
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      have e1 : (N : ℝ) * (C64 * τv ^ 64) ≤ C64 := by
        have h := mxz_N_tau_pow hN hτpos.le hτN
        have e : (N : ℝ) * (C64 * τv ^ 64) = C64 * ((N : ℝ) * τv ^ 64) := by ring
        rw [e]
        exact mul_le_of_le_one_right hC640 h
      have e2 : (CB * (rad N τv)⁻¹) / (N : ℝ) ≤ CB := by
        rw [hrinv]
        have e : CB * ((N : ℝ) * Real.sqrt τv) / (N : ℝ) = CB * Real.sqrt τv := by
          field_simp
        rw [e]
        exact mul_le_of_le_one_right hCB0 hs1'
      linarith
    have hA3 : s * C3 ≤ C3 := mul_le_of_le_one_left hC30 (by linarith [hsI.2, htτ, hτ1])
    linarith [hbd, hA1, hA2, hA3]
  have hΛm : Measurable Λ := hΛ.continuous.measurable
  have hΛd : Differentiable ℝ Λ := hΛ.differentiable (by norm_num)
  have hQm : Measurable (Function.uncurry (mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P)) := by
    show Measurable (fun p : ℝ × Config N => -β * Λ (Function.uncurry (Wclamp T f χ τv (rad N τv) N) p) + τv ^ 2 * Function.uncurry P p)
    exact (measurable_const.mul (hΛm.comp hmeasW)).add (measurable_const.mul hPm)
  have hQT : VarSupTransport T S (mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P) := by
    intro s hsP Z hZ
    have hWd := htdW s hsP Z hZ
    have hPd := hPT s hsP Z hZ
    exact ((DifferentiableAt.comp_differentiableWithinAt s (hΛd _) hWd).const_mul (-β)).add (hPd.const_mul (τv ^ 2))
  have hQbd : ∀ s ∈ Icc (0 : ℝ) t, ∀ Z : Config N,
      |mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P s Z| ≤ β * CΛ + G := by
    intro s hsI Z
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsI.1, hsI.2.trans htT⟩
    have hPb' := hPb s hsT Z
    unfold mxzQ
    have h1 := mul_le_mul_of_nonneg_left (hΛC (Wclamp T f χ τv (rad N τv) N s Z)) hβ.le
    have h2 : τv ^ 2 * |P s Z| ≤ G := by
      have := mul_le_mul hu1 hPb' (abs_nonneg _) zero_le_one
      linarith
    calc |-β * Λ (Wclamp T f χ τv (rad N τv) N s Z) + τv ^ 2 * P s Z|
        ≤ |-β * Λ (Wclamp T f χ τv (rad N τv) N s Z)| + |τv ^ 2 * P s Z| := abs_add_le _ _
      _ = β * |Λ (Wclamp T f χ τv (rad N τv) N s Z)| + τv ^ 2 * |P s Z| := by
          rw [abs_mul, abs_neg, abs_of_pos hβ, abs_mul, abs_of_nonneg hu0]
      _ ≤ β * CΛ + G := by linarith
  have hQA : ∀ s ∈ Icc (0 : ℝ) t,
      ∫ Z, |mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P s Z| ∂productLaw f s N ≤
        (β * CΛ * (C6 + 1) / 2 + G) * Real.sqrt τv := by
    intro s hsI
    have hsT : s ∈ Icc (0 : ℝ) T := ⟨hsI.1, hsI.2.trans htT⟩
    have hsP : s ∈ profileTimeInterval T := ⟨hsT.1, by linarith [hsT.2]⟩
    haveI : IsProbabilityMeasure (productLaw f s N) := mxz_prob_prod hP hsP N
    have hWcl : ∀ Z : Config N, Wclamp T f χ τv (rad N τv) N s Z =
        W f χ τv (rad N τv) N s Z := fun Z => mxe_clamp_eq T f χ τv (rad N τv) N hsP Z
    have hWs : Measurable (Wclamp T f χ τv (rad N τv) N s) := mxz_slice_meas hmeasW s
    have hWE := H6 N hN s hsT τv hτpos hτT hrτ
    have hWE' : Integrable (fun Z => Wclamp T f χ τv (rad N τv) N s Z ^ 2) (productLaw f s N) ∧
        ∫ Z, Wclamp T f χ τv (rad N τv) N s Z ^ 2 ∂productLaw f s N ≤ C6 * τv := by
      simpa only [hWcl, mul_one, pow_one] using hWE
    obtain ⟨hWabs, hWL1⟩ := mxz_L1_of_L2 hτpos hWs hWE'.1 hWE'.2
    have hpt : ∀ Z : Config N, |mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P s Z| ≤
        β * CΛ * |Wclamp T f χ τv (rad N τv) N s Z| + τv ^ 2 * G := by
      intro Z
      have hPb' := hPb s hsT Z
      unfold mxzQ
      calc |-β * Λ (Wclamp T f χ τv (rad N τv) N s Z) + τv ^ 2 * P s Z|
          ≤ |-β * Λ (Wclamp T f χ τv (rad N τv) N s Z)| + |τv ^ 2 * P s Z| := abs_add_le _ _
        _ = β * |Λ (Wclamp T f χ τv (rad N τv) N s Z)| + τv ^ 2 * |P s Z| := by
            rw [abs_mul, abs_neg, abs_of_pos hβ, abs_mul, abs_of_nonneg hu0]
        _ ≤ β * (CΛ * |Wclamp T f χ τv (rad N τv) N s Z|) + τv ^ 2 * G :=
            add_le_add (mul_le_mul_of_nonneg_left (hΛL _) hβ.le)
              (mul_le_mul_of_nonneg_left hPb' hu0)
        _ = β * CΛ * |Wclamp T f χ τv (rad N τv) N s Z| + τv ^ 2 * G := by ring
    have hbound_int : Integrable (fun Z => β * CΛ * |Wclamp T f χ τv (rad N τv) N s Z| +
        τv ^ 2 * G) (productLaw f s N) :=
      (hWabs.const_mul (β * CΛ)).add (integrable_const _)
    have hQs : Measurable (mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P s) :=
      mxz_slice_meas hQm s
    have hQint : Integrable (fun Z => |mxzQ Λ β (τv ^ 2) (Wclamp T f χ τv (rad N τv) N) P s Z|)
        (productLaw f s N) :=
      hbound_int.mono' (continuous_abs.measurable.comp hQs).aestronglyMeasurable
        (Eventually.of_forall fun Z => by
          rw [Real.norm_eq_abs, abs_abs]
          exact hpt Z)
    have hmono := integral_mono hQint hbound_int (fun Z => hpt Z)
    rw [integral_add (hWabs.const_mul (β * CΛ)) (integrable_const _), integral_const_mul,
      integral_const] at hmono
    simp only [probReal_univ, smul_eq_mul, one_mul] at hmono
    have hsq := mxz_sq_le_sqrt hτpos hτ1
    have hfinal : β * CΛ * ((C6 + 1) * Real.sqrt τv / 2) + τv ^ 2 * G ≤
        (β * CΛ * (C6 + 1) / 2 + G) * Real.sqrt τv := by
      have : τv ^ 2 * G ≤ Real.sqrt τv * G := mul_le_mul_of_nonneg_right hsq hG
      nlinarith
    linarith [hmono, mul_le_mul_of_nonneg_left hWL1 (mul_nonneg hβ.le hCΛ0), hfinal]
  have hR0 : 0 ≤ 2 * β * C4 * τv ^ (-(1 / 2 : ℝ)) + (β * ((1 + CΛ) * ((C64 + CB) / 2)) + C3) +
      τv ^ 2 * (G * (N : ℝ) ^ (coulombOmega + ε)) := by
    have h1 : 0 ≤ 2 * β * C4 * τv ^ (-(1 / 2 : ℝ)) := mul_nonneg hD10 hρ0
    have h2 : 0 ≤ τv ^ 2 * (G * (N : ℝ) ^ (coulombOmega + ε)) :=
      mul_nonneg hu0 (mul_nonneg hG hX0)
    linarith
  have key := H7 hS (by omega) hQT hQm ht0 htT hR0 hQbd (fun s hsI => (hResid s hsI).1) hQA
    (fun s hsI => (hResid s hsI).2)
  refine key.trans ?_
  exact mxz_final_real hτpos hτ1 ht0 htτ hK0 hAC0 hD10 hD20 hV0 hG hX0 hρ0 hτρ

end RieszChaos.ProofsB.Mxw
