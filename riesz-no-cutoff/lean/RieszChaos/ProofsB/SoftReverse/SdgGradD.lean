module

public import RieszChaos.ProofsB.SoftReverse.SdgGradC
public import RieszChaos.ProofsB.SoftReverse.SdgBeta
public import RieszChaos.ProofsB.SoftReverse.SdtTime2
public import RieszChaos.ProofsB.SoftReverse.Sdu2
public import RieszChaos.ProofsB.SoftReverse.Sdk2Ker
public import RieszChaos.ProofsB.SoftReverse.Sdk2Rd
public import RieszChaos.ProofsB.SoftReverse.SdkDiff3

/-! # Helpers for item (4): derivative bounds, the source term, elementary inequalities (prefix `sdg_`) -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

attribute [local irreducible] sdx_D1 sdx_D2 sdgV1 sdgV2 sdgV3

set_option maxHeartbeats 800000 in
/-- Uniform (for fixed data) bound on the phase derivative of `O.P`. -/
lemma sdg_P_dbd {C C₁ d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ)) :
    ∃ L : ℝ, ∀ s ∈ softTimeInterval T, ∀ t ∈ softTimeInterval T, ∀ z z' : Phase,
      ‖fderiv ℝ (fun p : Phase × Phase => O.P s t p.1 p.2) (z, z')‖ ≤ L := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  haveI : (vlasovMeasure g 0).IsOpenPosMeasure :=
    RieszChaos.Proofs.be_openPos_of_pos (f := g) (sdk_cont hD h0).measurable (hD.pos 0 h0)
  have hT : 0 ≤ T := hD.T_pos.le
  obtain ⟨C', -, hker⟩ := sdk2_ker C
  have h1 := hker d T χ g Φ hD
  have hle : C' ≤ max C' C₁ := le_max_left C' C₁
  have hK : SdoKer (max C' C₁) d T (vlasovMeasure g 0) (sdyW χ d g Φ) :=
    { C'_one := le_trans h1.C'_one hle
      d_pos := h1.d_pos
      d_le := h1.d_le
      T_pos := h1.T_pos
      T_le := h1.T_le
      wk := h1.wk
      sup := fun s hs z z' => (h1.sup s hs z z').trans (div_le_div_of_nonneg_right hle (sq_nonneg d))
      row := fun s hs z => (h1.row s hs z).trans hle
      col := fun s hs z' => (h1.col s hs z').trans hle
      time := fun s hs t ht z z' =>
        (h1.time s hs t ht z z').trans (div_le_div_of_nonneg_right hle h1.d_pos.le) }
  have hTc : Continuous (kpExt O.Tt 0 T) :=
    O.T_cont.comp_continuous (kpProj_continuous 0 T) (fun r => kpProj_mem hT r)
  have hM : ∀ r, ‖kpExt O.Tt 0 T r‖ ≤ max C' C₁ :=
    fun r => (O.T_norm _ (kpProj_mem hT r)).trans (le_max_right _ _)
  have hR : ∀ r, RepresentsIntegralOperator (fun z z' => sdyW χ d g Φ (kpProj 0 T r) z z')
      (kpExt O.Tt 0 T r) :=
    fun r => O.T_rep _ (kpProj_mem hT r)
  have hfix : ∀ r, kpExt O.Tt 0 T (kpProj 0 T r) = kpExt O.Tt 0 T r := by
    intro r
    unfold kpExt
    rw [kpProj_of_mem (kpProj_mem hT r)]
  exact sdu_P_dbd hK hTc hM hR hfix O

/-- Partial derivatives of a jointly `C¹` kernel are bounded by the joint derivative. -/
lemma sdg_D_le (F : Phase → Phase → ℝ) (hF : ContDiff ℝ 1 (fun q : Phase × Phase => F q.1 q.2))
    (a b : Phase) :
    ‖sdx_D1 F a b‖ ≤ ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (a, b)‖ ∧
      ‖sdx_D2 F a b‖ ≤ ‖fderiv ℝ (fun q : Phase × Phase => F q.1 q.2) (a, b)‖ := by
  have h := sdk2_partial_le F hF a b
  rw [(sdx_D1_has hF a b).fderiv, (sdx_D2_has hF a b).fderiv] at h
  exact h

/-- `sdyE` of the relative position is symmetric in the marks. -/
lemma sdg_E_swap (a d : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (u : ℝ) (z z' : Phase) :
    sdyE a d (sdyX Φ u z' z) = sdyE a d (sdyX Φ u z z') := by
  unfold sdyE sdyX
  rw [norm_sub_rev]

set_option maxHeartbeats 800000 in
/-- Joint continuity of `E_a` of the relative position, along a continuous time change. -/
lemma sdg_comp_Ea {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (a : ℝ) (f : ℝ → ℝ) (hf : Continuous f)
    (hmem : ∀ u : ℝ, f u ∈ softTimeInterval T) :
    Continuous (fun p : ℝ × Phase × Phase => sdyE a d (sdyX Φ (f p.1) p.2.1 p.2.2)) := by
  have hg : Continuous (fun p : ℝ × Phase × Phase => (f p.1, p.2)) :=
    (hf.comp continuous_fst).prodMk continuous_snd
  have hJ := sdt_sdyE_joint_continuousOn hD.frame a hD.d_pos
  have hmem' : ∀ p : ℝ × Phase × Phase, (f p.1, p.2) ∈ (softTimeInterval T ×ˢ (Set.univ ×ˢ Set.univ)) :=
    fun p => Set.mk_mem_prod (hmem p.1) (Set.mk_mem_prod (Set.mem_univ _) (Set.mem_univ _))
  have := hJ.comp_continuous hg hmem'
  exact this

set_option maxHeartbeats 800000 in
/-- The source term: `‖∫_s^t D₁b_u‖²_{L²} ≤ 8 Cd² (I + (t-s)²)` if the time integrals of `E₃` have rows `≤ I`. -/
lemma sdg_grad_source {C d T Cd I : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) (hCd : 0 ≤ Cd)
    (hdiff : ∀ u ∈ softTimeInterval T,
      ContDiff ℝ 1 (fun q : Phase × Phase => sdyW χ d g Φ u q.1 q.2) ∧
        ∀ z z' : Phase, ‖fderiv ℝ (fun q : Phase × Phase => sdyW χ d g Φ u q.1 q.2) (z, z')‖ ≤
          Cd * (sdyE 3 d (sdyX Φ u z z') + 1))
    {s t : ℝ} (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) (hst : s ≤ t)
    (hI : ∀ z : Phase, ∫ z', (∫ u in s..t, sdyE 3 d (sdyX Φ u z z')) ^ 2 ∂(vlasovMeasure g 0) ≤ I) :
    ∫ z, ∫ z', ‖∫ u in Ioc s t, sdgV1 (fun u => sdyW χ d g Φ (sdgClamp T u)) (u, z, z')‖ ^ 2
        ∂(vlasovMeasure g 0) ∂(vlasovMeasure g 0)
      ≤ 8 * Cd ^ 2 * (I + (t - s) ^ 2) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, hD.T_pos.le⟩
  haveI : IsProbabilityMeasure (vlasovMeasure g 0) := hD.prob 0 h0
  have hT : 0 < T := hD.T_pos
  have hd : 0 < d := hD.d_pos
  have hIcc : ∀ u ∈ Icc s t, u ∈ softTimeInterval T := fun u hu =>
    ⟨hs.1.trans hu.1, hu.2.trans ht.2⟩
  have hcl : ∀ u ∈ Icc s t, sdgClamp T u = u := fun u hu => sdgClamp_eq (hIcc u hu)
  set F : ℝ × Phase × Phase → ℝ := fun p => sdyE 3 d (sdyX Φ (sdgClamp T p.1) p.2.1 p.2.2) with hFdef
  have hF : Continuous F := sdg_comp_Ea hD 3 (sdgClamp T) (sdgClamp_cont T) (sdgClamp_mem hT)
  have hF0 : ∀ p, 0 ≤ F p := fun p => sdk2_E3_nonneg hd _
  have hFB : ∀ p, |F p| ≤ d ^ (-(3 : ℝ)) := fun p => sdt_E_abs (by norm_num) hd _
  set J : Phase → Phase → ℝ := fun z z' => ∫ u in s..t, F (u, z, z') with hJdef
  have hJ0 : ∀ z z', 0 ≤ J z z' := fun z z' =>
    intervalIntegral.integral_nonneg hst fun u _ => hF0 _
  have hJB : ∀ z z', |J z z'| ≤ d ^ (-(3 : ℝ)) * (t - s) := fun z z' =>
    sdg_ibd hst fun u _ => hFB _
  have hJc : ∀ z, Continuous (fun z' => J z z') := fun z => sdg_param_gen hF z s t
  have hJsq : ∀ z, Integrable (fun z' => J z z' ^ 2) (vlasovMeasure g 0) := fun z =>
    sdx_bdd_int ((hJc z).measurable.pow_const 2) (D := (d ^ (-(3 : ℝ)) * (t - s)) ^ 2) (fun z' => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hJB z z') 2)
  have hJI : ∀ z, ∫ z', J z z' ^ 2 ∂(vlasovMeasure g 0) ≤ I := by
    intro z
    refine le_of_eq_of_le ?_ (hI z)
    congr 1; funext z'
    congr 1
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [uIcc_of_le hst] at hu
    simp only [hFdef, hcl u hu]
  have hpt : ∀ z z', ‖∫ u in Ioc s t, sdgV1 (fun u => sdyW χ d g Φ (sdgClamp T u)) (u, z, z')‖
      ≤ 2 * Cd * (J z z' + (t - s)) := by
    intro z z'
    have hc : Continuous (fun u => F (u, z, z')) := sdg_slice hF z z'
    have hi : Integrable (fun u => 2 * Cd * (F (u, z, z') + 1)) (volume.restrict (Ioc s t)) :=
      ((hc.add continuous_const).const_mul _).integrableOn_Ioc
    refine (norm_integral_le_of_norm_le hi ?_).trans (le_of_eq ?_)
    · refine ae_of_all _ fun u => ?_
      have hu := hdiff (sdgClamp T u) (sdgClamp_mem hT u)
      have q1 := ((sdg_D_le _ hu.1 z z').1).trans (hu.2 z z')
      have q2 := ((sdg_D_le _ hu.1 z' z).2).trans (hu.2 z' z)
      rw [sdg_E_swap] at q2
      unfold sdgV1
      refine (norm_add_le _ _).trans ?_
      simp only [hFdef]
      linarith
    · have e : ∫ u in Ioc s t, F (u, z, z') = J z z' := by
        rw [hJdef]; exact (intervalIntegral.integral_of_le hst).symm
      rw [integral_const_mul, integral_add hc.integrableOn_Ioc (integrable_const _), e,
        setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul, mul_one]
  have hrow : ∀ z, ∫ z', ‖∫ u in Ioc s t, sdgV1 (fun u => sdyW χ d g Φ (sdgClamp T u)) (u, z, z')‖ ^ 2
        ∂(vlasovMeasure g 0) ≤ 8 * Cd ^ 2 * (I + (t - s) ^ 2) := by
    intro z
    have hi : Integrable (fun z' => 8 * Cd ^ 2 * (J z z' ^ 2 + (t - s) ^ 2)) (vlasovMeasure g 0) :=
      ((hJsq z).add (integrable_const _)).const_mul _
    refine (integral_mono_of_nonneg (ae_of_all _ fun z' => sq_nonneg _) hi
      (ae_of_all _ fun z' => ?_)).trans ?_
    · have h1 := pow_le_pow_left₀ (norm_nonneg _) (hpt z z') 2
      refine h1.trans ?_
      nlinarith [mul_nonneg (sq_nonneg Cd) (sq_nonneg (J z z' - (t - s)))]
    · rw [integral_const_mul, integral_add (hJsq z) (integrable_const _), integral_const]
      simp only [probReal_univ, one_smul]
      exact mul_le_mul_of_nonneg_left (add_le_add (hJI z) le_rfl) (by positivity)
  refine (integral_mono_of_nonneg (ae_of_all _ fun z => integral_nonneg fun z' => sq_nonneg _)
    (integrable_const (8 * Cd ^ 2 * (I + (t - s) ^ 2))) (ae_of_all _ hrow)).trans ?_
  simp

/-- `(d^{3/2})² = d³`. -/
lemma sdg_rpow_sq {d : ℝ} (hd : 0 ≤ d) : (d ^ ((3 : ℝ) / 2)) ^ 2 = d ^ 3 := by
  rw [← Real.rpow_natCast (d ^ ((3 : ℝ) / 2)) 2, ← Real.rpow_mul hd,
    ← Real.rpow_natCast d 3]
  norm_num

/-- Elementary bounds for the forcing term, first regime. -/
lemma sdg_force1 {Cd c3 Cr Λc d h ℓ : ℝ} (hc3 : 0 ≤ c3) (hCr : 0 ≤ Cr) (hd : 0 < d)
    (hd1 : d ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hℓ : 0 ≤ ℓ) :
    3 * (8 * Cd ^ 2 * (c3 * h / d ^ 2 + h ^ 2))
        + 3 * h ^ 2 * (Λc * (1 + ℓ)) ^ 2 * (Cr * h * (1 + ℓ))
      ≤ (24 * Cd ^ 2 * (c3 + 1) + 3 * Λc ^ 2 * Cr) * ((1 + ℓ) ^ 3 / d ^ 2) * h ^ 1 := by
  have hd2 : 0 < d ^ 2 := pow_pos hd 2
  have hd21 : d ^ 2 ≤ 1 := pow_le_one₀ hd.le hd1
  have hu : 1 ≤ (1 + ℓ) ^ 3 := one_le_pow₀ (by linarith)
  have h2 : h ^ 2 ≤ h / d ^ 2 := by
    rw [le_div_iff₀ hd2]
    have : h ^ 2 * d ^ 2 ≤ h ^ 2 * 1 := mul_le_mul_of_nonneg_left hd21 (sq_nonneg h)
    nlinarith
  have h3 : h ^ 3 ≤ h / d ^ 2 := by
    refine le_trans ?_ h2
    nlinarith [mul_nonneg (sq_nonneg h) (sub_nonneg.2 hh1)]
  have hX : 0 ≤ h / d ^ 2 := div_nonneg hh hd2.le
  have a1 : c3 * h / d ^ 2 + h ^ 2 ≤ (c3 + 1) * (h / d ^ 2) := by
    have e : c3 * h / d ^ 2 = c3 * (h / d ^ 2) := by ring
    rw [e]; linarith
  have a2 : (c3 + 1) * (h / d ^ 2) ≤ (c3 + 1) * (h / d ^ 2) * (1 + ℓ) ^ 3 :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) hX) hu
  have a3 : h ^ 3 * (1 + ℓ) ^ 3 ≤ h / d ^ 2 * (1 + ℓ) ^ 3 :=
    mul_le_mul_of_nonneg_right h3 (by positivity)
  have e1 : (24 * Cd ^ 2 * (c3 + 1) + 3 * Λc ^ 2 * Cr) * ((1 + ℓ) ^ 3 / d ^ 2) * h ^ 1
      = 24 * Cd ^ 2 * ((c3 + 1) * (h / d ^ 2) * (1 + ℓ) ^ 3)
        + 3 * Λc ^ 2 * Cr * (h / d ^ 2 * (1 + ℓ) ^ 3) := by ring
  have e2 : 3 * h ^ 2 * (Λc * (1 + ℓ)) ^ 2 * (Cr * h * (1 + ℓ))
      = 3 * Λc ^ 2 * Cr * (h ^ 3 * (1 + ℓ) ^ 3) := by ring
  rw [e1, e2]
  have b1 := mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity : (0 : ℝ) ≤ 24 * Cd ^ 2)
  have b2 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 3 * Λc ^ 2 * Cr)
  linarith

/-- Elementary bounds for the forcing term, second regime. -/
lemma sdg_force2 {Cd c3 Cr Λc d h ℓ : ℝ} (hc3 : 0 ≤ c3) (hCr : 0 ≤ Cr) (hd : 0 < d)
    (hd1 : d ≤ 1) (hh : 0 ≤ h) (hh1 : h ≤ 1) (hℓ : 0 ≤ ℓ) :
    3 * (8 * Cd ^ 2 * (c3 * h ^ 2 / d ^ 3 + h ^ 2))
        + 3 * h ^ 2 * (Λc * (1 + ℓ)) ^ 2 * (Cr * h ^ 2 / d)
      ≤ (24 * Cd ^ 2 * (c3 + 1) + 3 * Λc ^ 2 * Cr) * ((1 + ℓ) ^ 3 / d ^ 3) * h ^ 2 := by
  have hd3 : 0 < d ^ 3 := pow_pos hd 3
  have hd31 : d ^ 3 ≤ 1 := pow_le_one₀ hd.le hd1
  have hu : 1 ≤ (1 + ℓ) ^ 3 := one_le_pow₀ (by linarith)
  have hu2 : (1 + ℓ) ^ 2 ≤ (1 + ℓ) ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : h ^ 2 ≤ h ^ 2 / d ^ 3 := by
    rw [le_div_iff₀ hd3]
    exact mul_le_of_le_one_right (sq_nonneg h) hd31
  have hX : 0 ≤ h ^ 2 / d ^ 3 := div_nonneg (sq_nonneg h) hd3.le
  have a1 : c3 * h ^ 2 / d ^ 3 + h ^ 2 ≤ (c3 + 1) * (h ^ 2 / d ^ 3) := by
    have e : c3 * h ^ 2 / d ^ 3 = c3 * (h ^ 2 / d ^ 3) := by ring
    rw [e]; linarith
  have a2 : (c3 + 1) * (h ^ 2 / d ^ 3) ≤ (c3 + 1) * (h ^ 2 / d ^ 3) * (1 + ℓ) ^ 3 :=
    le_mul_of_one_le_right (mul_nonneg (by linarith) hX) hu
  have a3 : h ^ 4 / d * (1 + ℓ) ^ 2 ≤ h ^ 2 / d ^ 3 * (1 + ℓ) ^ 3 := by
    refine mul_le_mul ?_ hu2 (by positivity) hX
    have q1 : h ^ 4 ≤ h ^ 2 := pow_le_pow_of_le_one hh hh1 (by norm_num)
    have q2 : d ^ 3 ≤ d := pow_le_of_le_one hd.le hd1 (by norm_num)
    exact div_le_div₀ (sq_nonneg h) q1 hd3 q2
  have e1 : (24 * Cd ^ 2 * (c3 + 1) + 3 * Λc ^ 2 * Cr) * ((1 + ℓ) ^ 3 / d ^ 3) * h ^ 2
      = 24 * Cd ^ 2 * ((c3 + 1) * (h ^ 2 / d ^ 3) * (1 + ℓ) ^ 3)
        + 3 * Λc ^ 2 * Cr * (h ^ 2 / d ^ 3 * (1 + ℓ) ^ 3) := by ring
  have e2 : 3 * h ^ 2 * (Λc * (1 + ℓ)) ^ 2 * (Cr * h ^ 2 / d)
      = 3 * Λc ^ 2 * Cr * (h ^ 4 / d * (1 + ℓ) ^ 2) := by ring
  rw [e1, e2]
  have b1 := mul_le_mul_of_nonneg_left (a1.trans a2) (by positivity : (0 : ℝ) ≤ 24 * Cd ^ 2)
  have b2 := mul_le_mul_of_nonneg_left a3 (by positivity : (0 : ℝ) ≤ 3 * Λc ^ 2 * Cr)
  linarith

/-- Taking the square root of the two bounds. -/
lemma sdg_grad_final {F c e d h ℓ : ℝ} (hc : 0 ≤ c) (he : 0 ≤ e) (hd : 0 < d) (hh : 0 ≤ h)
    (hℓ : 0 ≤ ℓ) (h1 : F ≤ c * ((1 + ℓ) ^ 3 / d ^ 2) * h ^ 1 * e)
    (h2 : F ≤ c * ((1 + ℓ) ^ 3 / d ^ 3) * h ^ 2 * e) :
    Real.sqrt F ≤ Real.sqrt (c * e) * (1 + ℓ) ^ 2 * min (Real.sqrt h / d) (h / d ^ ((3 : ℝ) / 2)) := by
  have hu : (1 + ℓ) ^ 3 ≤ ((1 + ℓ) ^ 2) ^ 2 := by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by norm_num)
  have hce : 0 ≤ c * e := mul_nonneg hc he
  have hd32 : 0 < d ^ ((3 : ℝ) / 2) := Real.rpow_pos_of_pos hd _
  have key : ∀ X : ℝ, 0 ≤ X → F ≤ c * e * ((1 + ℓ) ^ 3 * X ^ 2) →
      Real.sqrt F ≤ Real.sqrt (c * e) * (1 + ℓ) ^ 2 * X := by
    intro X hX hF
    have h0 : 0 ≤ Real.sqrt (c * e) * (1 + ℓ) ^ 2 * X :=
      mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)) hX
    rw [Real.sqrt_le_left h0]
    refine hF.trans ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hce, mul_assoc (c * e)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hu (sq_nonneg X)) hce
  rw [mul_min_of_nonneg _ _ (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _))]
  refine le_min (key _ (div_nonneg (Real.sqrt_nonneg _) hd.le) ?_)
    (key _ (div_nonneg hh hd32.le) ?_)
  · rw [div_pow, Real.sq_sqrt hh]
    exact h1.trans (le_of_eq (by ring))
  · rw [div_pow, sdg_rpow_sq hd.le]
    exact h2.trans (le_of_eq (by ring))

end RieszChaos.ProofsB
