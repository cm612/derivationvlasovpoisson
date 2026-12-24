module
public import RepulsiveChaos.Step.Rest.ForceSecant

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

noncomputable def smallExteriorKernel (χ : ℝ → ℝ) (ε σ d : ℝ) (x : Pos) : Pos :=
  coreForce ε σ x - radialForce χ (coreForce ε σ) (d/4) x

theorem smallExteriorKernel_eq (χ : ℝ → ℝ) (ε σ d : ℝ) (x : Pos) :
    smallExteriorKernel χ ε σ d x = (1-χ (‖x‖/(d/4))) • coreForce ε σ x := by
  unfold smallExteriorKernel radialForce
  rw [sub_smul,one_smul]

theorem core_norm_inv_sq (ε σ : ℝ) (hε : 0 < ε) (hσ : σ < 1) (x : Pos) (hx : 0 < ‖x‖) :
    ‖coreForce ε σ x‖ ≤ ‖x‖^(-2:ℝ) := by
  rw [coreForce_eq_softCoeff ε σ hε hσ x (norm_pos_iff.mp hx),norm_smul,
    Real.norm_of_nonneg (softCoeff_nonneg ε σ _ hε hx)]
  calc
    _ ≤ ‖x‖^(-3:ℝ)*‖x‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hx.le
    _ = _ := by nth_rw 2 [← Real.rpow_one ‖x‖]; rw [← Real.rpow_add hx]; norm_num

theorem smallExteriorKernel_zero (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ d : ℝ) (hd : 0 < d)
    (x : Pos) (hx : ‖x‖ ≤ d/4) : smallExteriorKernel χ ε σ d x = 0 := by
  rw [smallExteriorKernel_eq,hχ.inner _ ((div_le_one (by positivity : 0<d/4)).mpr hx),sub_self,zero_smul]

theorem smallExteriorKernel_norm (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ d : ℝ)
    (hε : 0 < ε) (hσ : σ < 1) (x : Pos) (hx : 0 < ‖x‖) :
    ‖smallExteriorKernel χ ε σ d x‖ ≤ ‖x‖^(-2:ℝ) := by
  rw [smallExteriorKernel_eq,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr (hχ.range _).2)]
  exact (mul_le_mul_of_nonneg_right (show 1-χ (‖x‖/(d/4)) ≤ 1 by linarith [(hχ.range (‖x‖/(d/4))).1]) (norm_nonneg _)).trans
    (by simpa using core_norm_inv_sq ε σ hε hσ x hx)

/-- Single endpoint size estimate if the displacement dominates its radius.
The max(d,r) bound remains uniform even for d below the core. -/
theorem smallExterior_size_by_gap (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (ε σ d B : ℝ)
    (hε : 0 < ε) (hσ : σ < 1) (hd : 0 < d) (hB : 0 ≤ B) (x : Pos) (hx : ‖x‖ ≤ 4*B) :
    ‖smallExteriorKernel χ ε σ d x‖ ≤ 256*B/(max d ‖x‖)^3 := by
  by_cases hz : ‖x‖ ≤ d/4
  · rw [smallExteriorKernel_zero χ hχ ε σ d hd x hz,norm_zero]
    positivity
  have hp : 0 < ‖x‖ := by linarith
  have hmax : max d ‖x‖ ≤ 4*‖x‖ := max_le (by linarith) (by linarith)
  have hmaxp : 0 < max d ‖x‖ := hd.trans_le (le_max_left _ _)
  have hpow : (max d ‖x‖)^3 ≤ 64*‖x‖^3 := by
    exact (pow_le_pow_left₀ hmaxp.le hmax 3).trans_eq (by ring)
  refine (smallExteriorKernel_norm χ hχ ε σ d hε hσ x hp).trans ?_
  rw [Real.rpow_neg hp.le,Real.rpow_ofNat,← one_div]
  apply (div_le_div_iff₀ (by positivity : 0 < ‖x‖^2) (by positivity : 0 < (max d ‖x‖)^3)).mpr
  nlinarith [mul_le_mul_of_nonneg_right hx (sq_nonneg ‖x‖)]

/-- The exterior secant at comparable radii, taking y to be the larger
endpoint. This uses the same cutoff transition estimate as RP5. -/
theorem smallExterior_close (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |χ a-χ b| ≤ L*|a-b|) (ε σ d : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (hd : 0 < d) (x y : Pos) (hxy : ‖x‖ ≤ ‖y‖) (herr : ‖x-y‖ ≤ ‖y‖/2) :
    ‖smallExteriorKernel χ ε σ d x-smallExteriorKernel χ ε σ d y‖ ≤
      (64*(32+4*L))*‖x-y‖/(max d ‖y‖)^3 := by
  by_cases hz : ‖y‖ ≤ d/4
  · rw [smallExteriorKernel_zero χ hχ ε σ d hd x (hxy.trans hz),smallExteriorKernel_zero χ hχ ε σ d hd y hz,sub_self,norm_zero]
    positivity
  have hp : 0 < ‖y‖ := by linarith
  have hmax : max d ‖y‖ ≤ 4*‖y‖ := max_le (by linarith) (by linarith)
  have hmaxp : 0 < max d ‖y‖ := hd.trans_le (le_max_left _ _)
  have hχdiff := radial_cutoff_diff χ hχ L hL hLip (d/4) (by positivity) x y hp herr
  have hcore := core_secant_far ε σ hε hσ hσ' x y hp herr
  have hFy := core_norm_inv_sq ε σ hε hσ' y hp
  let cx := 1-χ (‖x‖/(d/4))
  let cy := 1-χ (‖y‖/(d/4))
  have hcx : 0 ≤ cx := sub_nonneg.mpr (hχ.range _).2
  have hcy : cx≤1 := by unfold cx; linarith [(hχ.range (‖x‖/(d/4))).1]
  have hdiff : |cx-cy| ≤ 4*L*‖x-y‖/‖y‖ := by
    unfold cx cy
    rw [show 1-χ (‖x‖/(d/4))-(1-χ (‖y‖/(d/4)))=-(χ (‖x‖/(d/4))-χ (‖y‖/(d/4))) by ring,abs_neg]
    exact hχdiff
  rw [smallExteriorKernel_eq,smallExteriorKernel_eq]
  change ‖cx • coreForce ε σ x-cy • coreForce ε σ y‖ ≤ _
  calc
    _ = ‖cx • (coreForce ε σ x-coreForce ε σ y)+(cx-cy) • coreForce ε σ y‖ := by
      have he (a b : Pos) (c d : ℝ) : c • a-d • b=c • (a-b)+(c-d) • b := by
        rw [smul_sub,sub_smul]
        abel
      rw [he]
    _ ≤ _ := norm_add_le _ _
    _ = cx*‖coreForce ε σ x-coreForce ε σ y‖+|cx-cy| * ‖coreForce ε σ y‖ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hcx,Real.norm_eq_abs]
    _ ≤ 32*‖x-y‖/‖y‖^3+(4*L*‖x-y‖/‖y‖)*‖y‖^(-2:ℝ) :=
      add_le_add ((mul_le_mul_of_nonneg_right hcy (norm_nonneg _)).trans (by simpa using hcore))
        (mul_le_mul hdiff hFy (norm_nonneg _) (by positivity))
    _ = (32+4*L)*‖x-y‖/‖y‖^3 := by rw [Real.rpow_neg hp.le,Real.rpow_ofNat]; field_simp [hp.ne']
    _ ≤ _ := by
      apply (div_le_div_iff₀ (by positivity : 0 < ‖y‖^3) (by positivity : 0 < (max d ‖y‖)^3)).mpr
      have hpow : (max d ‖y‖)^3 ≤ 64*‖y‖^3 := (pow_le_pow_left₀ hmaxp.le hmax 3).trans_eq (by ring)
      exact (mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ (32+4*L)*‖x-y‖)).trans_eq (by ring)

/-- General exterior secant, at both endpoint radii, with constants
independent of the cutoff radius, core radius and particle number. -/
theorem smallExterior_secant_uniform (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε σ d : ℝ, 0 < ε → 0 < σ → σ < 1 → 0 < d → ∀ x y : Pos,
      ‖smallExteriorKernel χ ε σ d x-smallExteriorKernel χ ε σ d y‖ ≤
        C*‖x-y‖*((max d ‖x‖)^(-3:ℝ)+(max d ‖y‖)^(-3:ℝ)) := by
  obtain ⟨L,hL,hder,_⟩ := outer_cutoff_deriv χ hχ
  have hLip (a b : ℝ) : |χ a-χ b| ≤ L*|a-b| := by
    have hc : ContDiff ℝ 1 χ := hχ.smooth.of_le (by simp)
    have hd (x : ℝ) (hx : x ∈ (univ : Set ℝ)) :
        HasDerivWithinAt χ (deriv χ x) univ x :=
      (hc.differentiable one_ne_zero x).hasDerivAt.hasDerivWithinAt
    have hh (x : ℝ) (hx : x ∈ (univ : Set ℝ)) : ‖deriv χ x‖ ≤ L := by simpa using hder x
    have h := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le hd hh
      (Set.mem_univ b) (Set.mem_univ a)
    simpa [Real.norm_eq_abs] using h
  let C := 256+64*(32+4*L)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro ε σ d hε hσ hσ' hd x y
  have hmx : 0 < max d ‖x‖ := hd.trans_le (le_max_left _ _)
  have hmy : 0 < max d ‖y‖ := hd.trans_le (le_max_left _ _)
  rw [Real.rpow_neg hmx.le,Real.rpow_neg hmy.le,Real.rpow_ofNat,Real.rpow_ofNat]
  by_cases hfar : max ‖x‖ ‖y‖ ≤ 4*‖x-y‖
  · have h1 := smallExterior_size_by_gap χ hχ ε σ d ‖x-y‖ hε hσ' hd (norm_nonneg _) x ((le_max_left _ _).trans hfar)
    have h2 := smallExterior_size_by_gap χ hχ ε σ d ‖x-y‖ hε hσ' hd (norm_nonneg _) y ((le_max_right _ _).trans hfar)
    refine (norm_sub_le _ _).trans ((add_le_add h1 h2).trans ?_)
    calc
      _ = 256*‖x-y‖*((max d ‖x‖^3)⁻¹+(max d ‖y‖^3)⁻¹) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)) (by positivity)
  · rcases le_total ‖x‖ ‖y‖ with h|h
    · have herr : ‖x-y‖ ≤ ‖y‖/2 := by rw [max_eq_right h] at hfar; have hh := lt_of_not_ge hfar; linarith [norm_nonneg (x-y)]
      refine (smallExterior_close χ hχ L hL.le hLip ε σ d hε hσ hσ' hd x y h herr).trans ?_
      calc
        _ = (64*(32+4*L))*‖x-y‖/(max d ‖y‖)^3 := rfl
        _ ≤ C*‖x-y‖/(max d ‖y‖)^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)) (by positivity)
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
    · have herr : ‖y-x‖ ≤ ‖x‖/2 := by rw [max_eq_left h] at hfar; rw [norm_sub_rev]; have hh := lt_of_not_ge hfar; linarith [norm_nonneg (x-y)]
      rw [norm_sub_rev (smallExteriorKernel χ ε σ d x),norm_sub_rev x y]
      refine (smallExterior_close χ hχ L hL.le hLip ε σ d hε hσ hσ' hd y x h herr).trans ?_
      calc
        _ ≤ C*‖y-x‖/(max d ‖x‖)^3 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by dsimp [C]; linarith) (norm_nonneg _)) (by positivity)
        _ ≤ _ := by
          rw [div_eq_mul_inv]
          apply mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)

end RepulsiveChaos.StepRest
