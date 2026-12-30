module

public import RieszChaos.ProofsB.E4Free.E4FreeQuadTerm3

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

/-- `L²` bound for the fourth summand `freeQuadF4`, the centred repeated-pair
residual of the truncated force kernel, with the `K2c` constant. -/
lemma physFreeQuad_f4
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hT : T ≤ T0)
    (U : FreeQuadUniformData D T) {N : ℕ} {s t t' : ℝ}
    (I : FreeQuadInstance U N s t t') :
    Measurable (freeQuadF4 D N s t t') ∧
      Integrable (fun Z : Config N => (freeQuadF4 D N s t t' Z) ^ 2)
        (Measure.pi fun _ : Fin N => vlasovMeasure f s) ∧
      (∫ Z : Config N, (freeQuadF4 D N s t t' Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => vlasovMeasure f s)) ≤
      (U.K2c * quadLog N ^ 4 * exactCoulombErrorFactor σ N * quadM σ N t t') ^ 2 := by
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
  let Efac : ℝ := exactCoulombErrorFactor σ N
  let Q : Phase → Phase → ℝ := physIncrementKernel D N s t t'
  let g : Phase → Phase → Pos := beG Q
  let Mg : ℝ := U.Mg σ N t t'
  have hMg0 : 0 ≤ Mg := U.Mg_nonneg (sub_nonneg.mpr ht'.1)
  have hQg_bd : ∀ z z' : Phase, ‖g z z'‖ ≤ Mg := by
    intro z z'
    simpa only [g, Q, Mg] using I.hQg_bd z z'
  have hgm : Measurable (Function.uncurry g) := by
    simpa only [g, Q] using I.hgm
  -- the truncated force kernel
  let Lk : Phase → Phase → Pos :=
    fun x y : Phase => regularisedForceKernel 2 χ a f s x y
  have hLm : Measurable (Function.uncurry Lk) := by
    simpa only [Lk] using regularisedForceKernel_measurable D hs0 ha0
  have hL_bd : ∀ x y : Phase, ‖Lk x y‖ ≤ 2 * a ^ (-2 : ℝ) := by
    intro x y
    simpa only [Lk] using regularisedForceKernel_norm_le D hs0 ha0 x y
  have hML0 : 0 ≤ 2 * a ^ (-2 : ℝ) :=
    mul_nonneg (by norm_num) (Real.rpow_nonneg ha0.le _)
  have hArow0 : 0 ≤ U.C0row * a ^ (-1 : ℝ) :=
    mul_nonneg U.hC0row0 (Real.rpow_nonneg ha0.le _)
  have hL_row : ∀ x : Phase, ∫ y : Phase, ‖Lk x y‖ ^ 2 ∂μs ≤
      U.C0row * a ^ (-1 : ℝ) := by
    intro x
    simpa only [Lk, μs] using U.hrowR a ha0 ha1 s hs0 x
  have hres_raw := forceRepeatedPairSum_residual_sq_le_of_Lrow (N := N) hN2
    (μ := μs) g Lk hgm hLm hMg0 hML0 hArow0 hQg_bd hL_bd hL_row
  have hres_fun : (fun W : Config N => physIncRepeatedPairResidual D N s t t' W) =
      fun W => forceRepeatedPairSum g Lk N W -
        (((N : ℝ) - 1) / (N : ℝ)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            (N : ℝ)⁻¹ * ∑ i : Fin N,
              pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y))) := by
    funext W
    rfl
  have hres_bound :
      ∫ W : Config N, (physIncRepeatedPairResidual D N s t t' W) ^ 2
          ∂(Measure.pi fun _ : Fin N => μs) ≤
        (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * (U.C0row * a ^ (-1 : ℝ))) := by
    have hEqFun : (fun W : Config N =>
        (physIncRepeatedPairResidual D N s t t' W) ^ 2) =
        fun W => (forceRepeatedPairSum g Lk N W -
          (((N : ℝ) - 1) / (N : ℝ)) *
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
                pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
              (N : ℝ)⁻¹ * ∑ i : Fin N,
                pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
              pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)))) ^ 2 := by
      funext W
      rw [congrFun hres_fun W]
    rw [hEqFun]
    exact hres_raw
  let f4 : Config N → ℝ := fun Z => physIncRepeatedPairResidual D N s t t' Z
  have hhm : Measurable (Function.uncurry
      (fun x y : Phase => inner ℝ (g x y) (Lk x y))) := by
    exact continuous_inner.measurable.comp (hgm.prodMk hLm)
  have hres_meas : Measurable f4 := by
    dsimp [f4]
    rw [hres_fun]
    have hFr := measurable_forceRepeatedPairSum_e4 (N := N) hgm hLm
    have hER := measurable_empirical_row_e4 (N := N) (μ := μs)
      (h := fun x y : Phase => inner ℝ (g x y) (Lk x y)) hhm
    have hEC := measurable_empirical_col_e4 (N := N) (μ := μs)
      (h := fun x y : Phase => inner ℝ (g x y) (Lk x y)) hhm
    have hMLm : Measurable (fun _W : Config N =>
        pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y))) :=
      measurable_const
    exact hFr.sub (measurable_const.mul ((hER.add hEC).add hMLm))
  have hf4_sq_int : Integrable (fun Z : Config N => f4 Z ^ 2)
      (Measure.pi fun _ : Fin N => μs) := by
    have hCbd0 : 0 ≤ Mg * (2 * a ^ (-2 : ℝ)) := mul_nonneg hMg0 hML0
    have hhb : ∀ x y : Phase,
        |inner ℝ (g x y) (Lk x y)| ≤ Mg * (2 * a ^ (-2 : ℝ)) := by
      intro x y
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul (hQg_bd x y) (hL_bd x y) (norm_nonneg _) hMg0)
    have hFr_abs : ∀ W : Config N, |forceRepeatedPairSum g Lk N W| ≤
        Mg * (2 * a ^ (-2 : ℝ)) := fun W =>
      forceRepeatedPairSum_abs_le_e4 hMg0 hML0 hQg_bd hL_bd W
    have hER_abs : ∀ W : Config N,
        |(N : ℝ)⁻¹ * ∑ i : Fin N,
            pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i)| ≤
          2 * (Mg * (2 * a ^ (-2 : ℝ))) := by
      intro W
      refine empiricalMean_abs_le hN1 (C := 2 * (Mg * (2 * a ^ (-2 : ℝ))))
        (by positivity) ?_ W
      intro x
      exact pairRowMean_abs_le hhm hCbd0 hhb x
    have hEC_abs : ∀ W : Config N,
        |(N : ℝ)⁻¹ * ∑ i : Fin N,
            pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i)| ≤
          2 * (Mg * (2 * a ^ (-2 : ℝ))) := by
      intro W
      refine empiricalMean_abs_le hN1 (C := 2 * (Mg * (2 * a ^ (-2 : ℝ))))
        (by positivity) ?_ W
      intro y
      exact pairColMean_abs_le hhm hCbd0 hhb y
    have hML_abs : |pairOverallMean μs
        (fun x y : Phase => inner ℝ (g x y) (Lk x y))| ≤
        Mg * (2 * a ^ (-2 : ℝ)) := by
      dsimp [pairOverallMean]
      have hh_int : Integrable (Function.uncurry
          (fun x y : Phase => inner ℝ (g x y) (Lk x y))) (μs.prod μs) :=
        integrable_bdd_prob hhm (fun p => hhb p.1 p.2)
      calc |∫ p : Phase × Phase, inner ℝ (g p.1 p.2) (Lk p.1 p.2)
            ∂(μs.prod μs)|
          ≤ ∫ p : Phase × Phase,
              |inner ℝ (g p.1 p.2) (Lk p.1 p.2)| ∂(μs.prod μs) :=
            abs_integral_le_integral_abs
        _ ≤ ∫ _p : Phase × Phase, Mg * (2 * a ^ (-2 : ℝ)) ∂(μs.prod μs) :=
            integral_mono hh_int.abs (integrable_const _) (fun p => hhb p.1 p.2)
        _ = Mg * (2 * a ^ (-2 : ℝ)) := by
            rw [integral_const, probReal_univ]; simp
    have hres_abs : ∀ W : Config N, |f4 W| ≤ 6 * (Mg * (2 * a ^ (-2 : ℝ))) := by
      intro W
      dsimp [f4]
      rw [congrFun hres_fun W]
      have hα0 : 0 ≤ ((N : ℝ) - 1) / (N : ℝ) := by
        exact div_nonneg (by linarith) (Nat.cast_nonneg N)
      have hα1 : ((N : ℝ) - 1) / (N : ℝ) ≤ 1 := by
        rw [div_le_one (by positivity)]
        linarith
      have hsum_abs : |(N : ℝ)⁻¹ * ∑ i : Fin N,
            pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
          pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y))| ≤
          5 * (Mg * (2 * a ^ (-2 : ℝ))) := by
        have htri := abs_add_le
          (((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i)) +
            (N : ℝ)⁻¹ * ∑ i : Fin N,
              pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i))
          (pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)))
        have htri2 := abs_add_le
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i))
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i))
        linarith [hER_abs W, hEC_abs W, hML_abs, htri, htri2,
          abs_nonneg (Mg * (2 * a ^ (-2 : ℝ)))]
      have hmul_abs : |(((N : ℝ) - 1) / (N : ℝ)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            (N : ℝ)⁻¹ * ∑ i : Fin N,
              pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)))| ≤
          5 * (Mg * (2 * a ^ (-2 : ℝ))) := by
        rw [abs_mul, abs_of_nonneg hα0]
        have hmul := mul_le_mul hα1 hsum_abs (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
        simpa using hmul
      have hsub := abs_sub (forceRepeatedPairSum g Lk N W)
        ((((N : ℝ) - 1) / (N : ℝ)) *
          ((N : ℝ)⁻¹ * ∑ i : Fin N,
              pairRowMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            (N : ℝ)⁻¹ * ∑ i : Fin N,
              pairColMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y)) (W i) +
            pairOverallMean μs (fun x y : Phase => inner ℝ (g x y) (Lk x y))))
      have h1 := hFr_abs W
      linarith [abs_nonneg (Mg * (2 * a ^ (-2 : ℝ)))]
    have h6C0 : 0 ≤ 6 * (Mg * (2 * a ^ (-2 : ℝ))) := by positivity
    exact integrable_sq_of_abs_le hres_meas h6C0 hres_abs
  let X2 : ℝ := 80 * U.C0row * (U.Cu + U.Ct) ^ 2
  have hX20 : 0 ≤ X2 := by
    dsimp [X2]
    exact mul_nonneg (mul_nonneg (by norm_num) U.hC0row0) (sq_nonneg _)
  have hf4_int_le :
      ∫ Z : Config N, f4 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs) ≤
        (U.K2c * Llog ^ 4 * Efac * m) ^ 2 := by
    have hN2pow : ((N : ℝ)⁻¹) ^ 2 = (N : ℝ) ^ (-2 : ℝ) := by
      rw [← Real.rpow_neg_one (N : ℝ)]
      exact rpow_neg_one_sq (by exact_mod_cast hNpos)
    have hd6 : (softCutoffScale σ N) ^ (-6 : ℝ) =
        (((softCutoffScale σ N) ^ 3) ^ 2)⁻¹ := by
      have hx : (0 : ℝ) < softCutoffScale σ N := softCutoffScale_pos hNpos
      have h1 : (softCutoffScale σ N) ^ (-6 : ℝ) =
          ((softCutoffScale σ N) ^ (6 : ℝ))⁻¹ := by
        rw [show (-6 : ℝ) = -(6 : ℝ) by norm_num, Real.rpow_neg hx.le]
      rw [h1]
      have h2 : (softCutoffScale σ N) ^ (6 : ℝ) =
          (softCutoffScale σ N) ^ (6 : ℕ) := Real.rpow_natCast _ 6
      rw [h2]
      rw [show (softCutoffScale σ N) ^ (6 : ℕ) =
        ((softCutoffScale σ N) ^ 3) ^ 2 by ring]
    have hscale :
        (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * (U.C0row * a ^ (-1 : ℝ))) =
          X2 * ((N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
            a ^ (-1 : ℝ)) * m ^ 2 := by
      dsimp [X2, Mg, FreeQuadUniformData.Mg, m]
      rw [hN2pow, hd6, div_pow, div_eq_mul_inv]
      ring
    have hcore4 : X2 * ((N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
          a ^ (-1 : ℝ)) * m ^ 2 ≤
        U.K2c ^ 2 * Efac ^ 2 * m ^ 2 := by
      have hE_d := exactCoulombErrorFactor_sq_ge_second σ hN1
      have h1 : X2 * ((N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
            a ^ (-1 : ℝ)) ≤
          X2 * Efac ^ 2 := mul_le_mul_of_nonneg_left hE_d hX20
      have hX2_le : X2 ≤ U.K2c ^ 2 := by
        have h2 : 0 ≤ X2 ^ 2 := sq_nonneg X2
        dsimp [X2, FreeQuadUniformData.K2c]
        linarith
      have h2 : X2 * Efac ^ 2 ≤ U.K2c ^ 2 * Efac ^ 2 :=
        mul_le_mul_of_nonneg_right hX2_le (sq_nonneg Efac)
      exact mul_le_mul_of_nonneg_right (h1.trans h2) (sq_nonneg m)
    have hlast : U.K2c ^ 2 * Efac ^ 2 * m ^ 2 ≤
        (U.K2c * Llog ^ 4 * Efac * m) ^ 2 := by
      have hL8 : 1 ≤ Llog ^ 8 := one_le_pow₀ hLlog1
      have hmono : U.K2c ^ 2 * Efac ^ 2 * m ^ 2 ≤
          U.K2c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by
        have h := mul_le_mul_of_nonneg_left hL8
          (mul_nonneg (mul_nonneg (sq_nonneg U.K2c) (sq_nonneg Efac)) (sq_nonneg m))
        have h' : U.K2c ^ 2 * Efac ^ 2 * m ^ 2 * 1 ≤
            U.K2c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h
        calc U.K2c ^ 2 * Efac ^ 2 * m ^ 2
            = U.K2c ^ 2 * Efac ^ 2 * m ^ 2 * 1 := by ring
          _ ≤ U.K2c ^ 2 * Efac ^ 2 * m ^ 2 * Llog ^ 8 := h'
          _ = U.K2c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := by ring
      calc U.K2c ^ 2 * Efac ^ 2 * m ^ 2
          ≤ U.K2c ^ 2 * Llog ^ 8 * Efac ^ 2 * m ^ 2 := hmono
        _ = (U.K2c * Llog ^ 4 * Efac * m) ^ 2 := by ring
    calc ∫ Z : Config N, f4 Z ^ 2 ∂(Measure.pi fun _ : Fin N => μs)
        = ∫ Z : Config N, (physIncRepeatedPairResidual D N s t t' Z) ^ 2
            ∂(Measure.pi fun _ : Fin N => μs) := rfl
      _ ≤ (N : ℝ)⁻¹ ^ 2 * (80 * Mg ^ 2 * (U.C0row * a ^ (-1 : ℝ))) := hres_bound
      _ = X2 * ((N : ℝ) ^ (-2 : ℝ) * (softCutoffScale σ N) ^ (-6 : ℝ) *
            a ^ (-1 : ℝ)) * m ^ 2 := hscale
      _ ≤ U.K2c ^ 2 * Efac ^ 2 * m ^ 2 := hcore4
      _ ≤ (U.K2c * Llog ^ 4 * Efac * m) ^ 2 := hlast
  have hF4eq : freeQuadF4 D N s t t' = f4 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hF4eq]; exact hres_meas
  · rw [hF4eq]; simpa only [μs] using hf4_sq_int
  · rw [hF4eq]; simpa only [μs, Llog, m, Efac] using hf4_int_le

end RieszChaos.ProofsB.E4Inc
