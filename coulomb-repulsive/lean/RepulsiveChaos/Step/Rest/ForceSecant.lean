module
public import RepulsiveChaos.Infra.Flow.Core
public import RepulsiveChaos.Likelihood.Average
public import RepulsiveChaos.Likelihood.Outer.MiddleKernel

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- Scalar multiplier for the core force; the smaller of the soft power
and the exterior Coulomb power. -/
noncomputable def softCoeff (ε σ r : ℝ) : ℝ :=
  min (ε^(σ-3)*r^(-σ)) (r^(-3:ℝ))

theorem softCoeff_nonneg (ε σ r : ℝ) (hε : 0 < ε) (hr : 0 < r) :
    0 ≤ softCoeff ε σ r := by unfold softCoeff; positivity

theorem softCoeff_anti (ε σ r s : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hs : 0 < s) (hsr : s ≤ r) :
    softCoeff ε σ r ≤ softCoeff ε σ s := by
  unfold softCoeff
  exact min_le_min (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hs hsr (neg_nonpos.mpr hσ.le)) (by positivity))
    (Real.rpow_le_rpow_of_nonpos hs hsr (by norm_num))

theorem softCoeff_scaled_mono (ε σ r s : ℝ) (hε : 0 < ε) (hσ : σ < 1) (hs : 0 < s) (hsr : s ≤ r) :
    softCoeff ε σ s*s^3 ≤ softCoeff ε σ r*r^3 := by
  have hr := hs.trans_le hsr
  have he (x : ℝ) (hx : 0 < x) :
      softCoeff ε σ x*x^3 = min (ε^(σ-3)*x^(3-σ)) 1 := by
    unfold softCoeff
    rw [min_mul_of_nonneg _ _ (by positivity),mul_assoc,← Real.rpow_natCast x 3,← Real.rpow_add hx,← Real.rpow_add hx]
    norm_num
    ring_nf
  rw [he s hs,he r hr]
  exact min_le_min (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hs.le hsr (by linarith)) (by positivity)) le_rfl

theorem coreForce_eq_softCoeff (ε σ : ℝ) (hε : 0 < ε) (hσ : σ < 1) (x : Pos) (hx : x ≠ 0) :
    coreForce ε σ x = softCoeff ε σ ‖x‖ • x := by
  have hxp := norm_pos_iff.mpr hx
  have heq : ε^(σ-3)*‖x‖^(-σ) = ε^(-3:ℝ)*(‖x‖/ε)^(-σ) := by
    rw [Real.div_rpow hxp.le hε.le,div_eq_mul_inv,← Real.rpow_neg hε.le]
    rw [neg_neg,show σ-3= -3+σ by ring,Real.rpow_add hε]
    ring
  by_cases h : ε ≤ ‖x‖
  · have hle : ‖x‖^(-3:ℝ) ≤ ε^(σ-3)*‖x‖^(-σ) := by
      have hh := Real.rpow_le_rpow_of_nonpos hε h (show σ-3 ≤ 0 by linarith)
      have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hxp.le (-σ))
      rwa [← Real.rpow_add hxp,show σ-3+ -σ = (-3:ℝ) by ring] at hh'
    rw [coreForce,if_neg hx,if_pos h,softCoeff,min_eq_right hle,CoulombCutoff.coulombKernel,one_mul]
    congr 1
    rw [Real.rpow_neg hxp.le,Real.rpow_ofNat]
  · have hle : ε^(σ-3)*‖x‖^(-σ) ≤ ‖x‖^(-3:ℝ) := by
      have hh := Real.rpow_le_rpow_of_nonpos hxp (le_of_not_ge h) (show σ-3 ≤ 0 by linarith)
      have hh' := mul_le_mul_of_nonneg_right hh (Real.rpow_nonneg hxp.le (-σ))
      rwa [← Real.rpow_add hxp,show σ-3+ -σ = (-3:ℝ) by ring] at hh'
    rw [coreForce,if_neg hx,if_neg h,softCoeff,min_eq_left hle,heq]

theorem coreForce_norm_soft (ε σ : ℝ) (hε : 0 < ε) (hσ : σ < 1) (x : Pos) :
    ‖coreForce ε σ x‖ ≤ ε^(σ-3)*‖x‖^(1-σ) := by
  by_cases hx : x=0
  · subst x
    simp [coreForce,Real.zero_rpow (show 1-σ ≠ 0 by linarith)]
  have hxp := norm_pos_iff.mpr hx
  rw [coreForce_eq_softCoeff ε σ hε hσ x hx,norm_smul,Real.norm_of_nonneg (softCoeff_nonneg ε σ _ hε hxp)]
  calc
    _ ≤ (ε^(σ-3)*‖x‖^(-σ))*‖x‖ :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hxp.le
    _ = _ := by
      rw [mul_assoc]
      nth_rw 2 [← Real.rpow_one ‖x‖]
      rw [← Real.rpow_add hxp,show -σ+1=1-σ by ring]

/-- Away from zero, the monotone scaled coefficient controls the radial
variation with exponent 3 even across the join at ε. -/
theorem coreForce_secant_ordered (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x y : Pos) (hy : y ≠ 0) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 4*softCoeff ε σ ‖y‖*‖x-y‖ := by
  have hs := norm_pos_iff.mpr hy
  have hr := hs.trans_le hxy
  have hxa := norm_pos_iff.mp hr
  let kx := softCoeff ε σ ‖x‖
  let ky := softCoeff ε σ ‖y‖
  have hkx : 0 ≤ kx := softCoeff_nonneg ε σ _ hε hr
  have hky : 0 ≤ ky := softCoeff_nonneg ε σ _ hε hs
  have hanti : kx ≤ ky := softCoeff_anti ε σ _ _ hε hσ hs hxy
  have hmono : ky*‖y‖^3 ≤ kx*‖x‖^3 := softCoeff_scaled_mono ε σ _ _ hε hσ' hs hxy
  have hcon : ky-kx ≤ ky*(1-(‖y‖/‖x‖)^3) := by
    have hh : ky*(‖y‖/‖x‖)^3 ≤ kx := by
      rw [div_pow,← mul_div_assoc]
      exact (div_le_iff₀ (by positivity)).mpr hmono
    nlinarith
  have hz : 0 ≤ ‖y‖/‖x‖ := by positivity
  have hz' : ‖y‖/‖x‖ ≤ 1 := (div_le_one hr).2 hxy
  have hcube : 1-(‖y‖/‖x‖)^3 ≤ 3*(1-‖y‖/‖x‖) := by
    nlinarith [mul_nonneg (sq_nonneg (1-‖y‖/‖x‖)) (by linarith : 0 ≤ 2+‖y‖/‖x‖)]
  have hrad : (ky-kx)*‖y‖ ≤ 3*ky*(‖x‖-‖y‖) := by
    calc
      _ ≤ (ky*(1-(‖y‖/‖x‖)^3))*‖y‖ := mul_le_mul_of_nonneg_right hcon hs.le
      _ ≤ (ky*(3*(1-‖y‖/‖x‖)))*‖y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcube hky) hs.le
      _ ≤ (ky*(3*(1-‖y‖/‖x‖)))*‖x‖ :=
        mul_le_mul_of_nonneg_left hxy (mul_nonneg hky (mul_nonneg (by norm_num) (sub_nonneg.mpr hz')))
      _ = _ := by field_simp [hr.ne']
  rw [coreForce_eq_softCoeff ε σ hε hσ' x hxa,coreForce_eq_softCoeff ε σ hε hσ' y hy]
  change ‖kx • x-ky • y‖ ≤ 4*ky*‖x-y‖
  calc
    _ = ‖kx • (x-y)+(kx-ky) • y‖ := by congr 1; rw [smul_sub,sub_smul]; abel
    _ ≤ ‖kx • (x-y)‖+‖(kx-ky) • y‖ := norm_add_le _ _
    _ = kx*‖x-y‖+(ky-kx)*‖y‖ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg hkx,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr hanti)]
      ring
    _ ≤ _ := by
      have hnorm := norm_sub_norm_le x y
      nlinarith [mul_le_mul_of_nonneg_right hanti (norm_nonneg (x-y)),mul_le_mul_of_nonneg_left hnorm hky]

/-- The homogeneous near-core estimate in terms of the larger radius.
This also holds across the join with the exterior force. -/
theorem core_secant_max_ordered (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x y : Pos) (hxy : ‖y‖ ≤ ‖x‖) :
    ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 8*ε^(σ-3)*‖x-y‖*‖x‖^(-σ) := by
  by_cases hx : x=0
  · have hy : y=0 := norm_eq_zero.mp (le_antisymm (by simpa [hx] using hxy) (norm_nonneg _))
    simp [hx,hy]
  have hp := norm_pos_iff.mpr hx
  have hA : 0 ≤ ε^(σ-3) := by positivity
  by_cases hsep : ‖x‖/2 ≤ ‖x-y‖
  · have hn := Real.rpow_le_rpow (norm_nonneg y) hxy (show 0 ≤ 1-σ by linarith)
    have hb := coreForce_norm_soft ε σ hε hσ' x
    have hc := (coreForce_norm_soft ε σ hε hσ' y).trans (mul_le_mul_of_nonneg_left hn hA)
    have hr : ‖x‖^(1-σ) = ‖x‖*‖x‖^(-σ) := by
      nth_rw 2 [← Real.rpow_one ‖x‖]
      rw [← Real.rpow_add hp,sub_eq_add_neg]
    calc
      _ ≤ ‖coreForce ε σ x‖+‖coreForce ε σ y‖ := norm_sub_le _ _
      _ ≤ 2*ε^(σ-3)*‖x‖^(1-σ) := by linarith
      _ ≤ _ := by
        rw [hr]
        have h := mul_le_mul_of_nonneg_right (show ‖x‖ ≤ 2*‖x-y‖ by linarith)
          (mul_nonneg hA (Real.rpow_nonneg hp.le (-σ)))
        nlinarith [show 0 ≤ ε^(σ-3)*‖x-y‖*‖x‖^(-σ) by positivity]
  · have hs : ‖x‖/2 ≤ ‖y‖ := by linarith [norm_sub_norm_le x y]
    have hsp : 0 < ‖y‖ := (half_pos hp).trans_le hs
    have hk : softCoeff ε σ ‖y‖ ≤ 2*ε^(σ-3)*‖x‖^(-σ) := by
      have ha := Real.rpow_le_rpow_of_nonpos (half_pos hp) hs (neg_nonpos.mpr hσ.le)
      have hb : (2:ℝ)^σ ≤ 2 := by
        calc
          _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ'.le
          _ = _ := Real.rpow_one _
      rw [Real.div_rpow hp.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ)≤2),neg_neg] at ha
      calc
        _ ≤ ε^(σ-3)*‖y‖^(-σ) := min_le_left _ _
        _ ≤ ε^(σ-3)*(‖x‖^(-σ)*2^σ) := mul_le_mul_of_nonneg_left ha hA
        _ ≤ ε^(σ-3)*(‖x‖^(-σ)*2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by positivity)) hA
        _ = _ := by ring
    calc
      _ ≤ 4*softCoeff ε σ ‖y‖*‖x-y‖ :=
        coreForce_secant_ordered ε σ hε hσ hσ' x y (norm_pos_iff.mp hsp) hxy
      _ ≤ (4*(2*ε^(σ-3)*‖x‖^(-σ)))*‖x-y‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (by norm_num)) (norm_nonneg _)
      _ = _ := by ring

/-- Corrected RP5 core bound, without clamping the denominator at ε. -/
theorem core_secant_max (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (x y : Pos) :
    ‖coreForce ε σ x-coreForce ε σ y‖ ≤
      16*ε^(σ-3)*‖x-y‖*(max ‖x-y‖ ‖y‖)^(-σ) := by
  let m := max ‖x‖ ‖y‖
  let M := max ‖x-y‖ ‖y‖
  have hm : ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 8*ε^(σ-3)*‖x-y‖*m^(-σ) := by
    rcases le_total ‖y‖ ‖x‖ with h|h
    · simpa [m,max_eq_left h] using core_secant_max_ordered ε σ hε hσ hσ' x y h
    · simpa [m,max_eq_right h,norm_sub_rev] using core_secant_max_ordered ε σ hε hσ hσ' y x h
  by_cases hz : M=0
  · have hxy : ‖x-y‖=0 := le_antisymm ((le_max_left _ _).trans_eq hz) (norm_nonneg _)
    have hxy' : x=y := sub_eq_zero.mp (norm_eq_zero.mp hxy)
    simp [hxy']
  have hMp : 0 < M := lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left _ _)) (Ne.symm hz)
  have hle : M ≤ 2*m := by
    apply max_le
    · exact (norm_sub_le _ _).trans (by dsimp [m]; linarith [le_max_left ‖x‖ ‖y‖,le_max_right ‖x‖ ‖y‖])
    · exact (le_max_right _ _).trans (by dsimp [m]; linarith [(norm_nonneg x).trans (le_max_left ‖x‖ ‖y‖)])
  have hmp : 0 < m := by linarith
  have hpow : m^(-σ) ≤ 2*M^(-σ) := by
    have hh := Real.rpow_le_rpow_of_nonpos (half_pos hMp) (show M/2 ≤ m by linarith) (neg_nonpos.mpr hσ.le)
    rw [Real.div_rpow hMp.le (by norm_num),div_eq_mul_inv,← Real.rpow_neg (by norm_num : (0:ℝ)≤2),neg_neg] at hh
    have hb : (2:ℝ)^σ ≤ 2 := by
      calc
        _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hσ'.le
        _ = _ := Real.rpow_one _
    exact hh.trans (by nlinarith [mul_le_mul_of_nonneg_left hb (Real.rpow_nonneg hMp.le (-σ))])
  exact hm.trans ((mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 8*ε^(σ-3)*‖x-y‖)).trans_eq (by ring))

/-- Exterior-scale secant: the smaller endpoint radius is ≥ |y|/2. -/
theorem core_secant_far (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x y : Pos) (hy : 0 < ‖y‖) (hxy : ‖x-y‖ ≤ ‖y‖/2) :
    ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 32*‖x-y‖/‖y‖^3 := by
  have hx : ‖y‖/2 ≤ ‖x‖ := by
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev] at hh
    linarith
  have hbound (z : Pos) (hz : ‖y‖/2 ≤ ‖z‖) : softCoeff ε σ ‖z‖ ≤ 8/‖y‖^3 := by
    have hh := Real.rpow_le_rpow_of_nonpos (half_pos hy) hz (show (-3:ℝ)≤0 by norm_num)
    rw [Real.rpow_neg (half_pos hy).le,Real.rpow_ofNat] at hh
    -- The reciprocal of the cube (parenthesized explicitly).
    have he' : ((‖y‖/2)^3)⁻¹ = 8/‖y‖^3 := by field_simp [hy.ne'] <;> norm_num
    rw [he'] at hh
    exact (min_le_right _ _).trans hh
  have hsec : ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 4*(8/‖y‖^3)*‖x-y‖ := by
    rcases le_total ‖y‖ ‖x‖ with h|h
    · exact (coreForce_secant_ordered ε σ hε hσ hσ' x y (norm_pos_iff.mp hy) h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound y (by linarith)) (by norm_num)) (norm_nonneg _))
    · rw [norm_sub_rev (coreForce ε σ x),norm_sub_rev x y]
      exact (coreForce_secant_ordered ε σ hε hσ hσ' y x (norm_pos_iff.mp ((half_pos hy).trans_le hx)) h).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbound x hx) (by norm_num)) (norm_nonneg _))
  exact hsec.trans_eq (by ring)

/-- Core part of RP5, in the precise corrected two-regime form. -/
theorem core_secant_corrected (ε σ : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1)
    (x y : Pos) (hxy : ‖x-y‖ ≤ max ε ‖y‖/2) :
    ‖coreForce ε σ x-coreForce ε σ y‖ ≤ 32*(‖x-y‖/(max ε ‖y‖)^3+
        (if ‖y‖ ≤ 2*ε then ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/max ‖x-y‖ ‖y‖)^σ else 0)) := by
  by_cases hy : ‖y‖ ≤ 2*ε
  · rw [if_pos hy]
    let M := max ‖x-y‖ ‖y‖
    by_cases hz : M=0
    · have hxy0 : ‖x-y‖=0 := le_antisymm ((le_max_left _ _).trans_eq hz) (norm_nonneg _)
      have he : x=y := sub_eq_zero.mp (norm_eq_zero.mp hxy0)
      simp [he]
    have hMp : 0 < M := lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left _ _)) (Ne.symm hz)
    have heq : ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/M)^σ = ε^(σ-3)*‖x-y‖*M^(-σ) := by
      rw [Real.div_rpow hε.le hMp.le]
      simp only [div_eq_mul_inv]
      rw [← Real.rpow_neg hMp.le,← Real.rpow_neg_one,show σ-3= -2+ -1+σ by ring,Real.rpow_add hε,Real.rpow_add hε]
      ring
    change _ ≤ 32*(‖x-y‖/(max ε ‖y‖)^3+ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/M)^σ)
    rw [heq]
    have hh := core_secant_max ε σ hε hσ hσ' x y
    change _ ≤ 16*ε^(σ-3)*‖x-y‖*M^(-σ) at hh
    refine hh.trans ?_
    have hnon : 0 ≤ ε^(σ-3)*‖x-y‖*M^(-σ) := by positivity
    have hnon' : 0 ≤ ‖x-y‖/(max ε ‖y‖)^3 := by positivity
    linarith
  · rw [if_neg hy,add_zero,max_eq_right (by linarith : ε ≤ ‖y‖)] at *
    exact (core_secant_far ε σ hε hσ hσ' x y (by linarith) hxy).trans_eq (by ring)

/-- If the endpoint radii are comparable, the cutoff Lipschitz term
has a scale-free bound even when R is arbitrarily small. -/
theorem radial_cutoff_diff (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |χ a-χ b| ≤ L*|a-b|) (R : ℝ) (hRp : 0 < R)
    (x y : Pos) (hyp : 0 < ‖y‖) (hxy : ‖x-y‖ ≤ ‖y‖/2) :
    |χ (‖x‖/R)-χ (‖y‖/R)| ≤ 4*L*‖x-y‖/‖y‖ := by
  have hxy' : ‖y‖/2 ≤ ‖x‖ := by
    have hh := norm_sub_norm_le y x
    rw [norm_sub_rev] at hh
    linarith
  by_cases h : ‖y‖ ≤ 4*R
  · have hab : |‖x‖-‖y‖| ≤ ‖x-y‖ := abs_norm_sub_norm_le _ _
    have hh := hLip (‖x‖/R) (‖y‖/R)
    rw [← sub_div,abs_div,abs_of_pos hRp] at hh
    calc
      _ ≤ L*(‖x-y‖/R) := hh.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hab hRp.le) hL)
      _ = L*‖x-y‖*(1/R) := by ring
      _ ≤ L*‖x-y‖*(4/‖y‖) :=
        mul_le_mul_of_nonneg_left ((div_le_div_iff₀ hRp hyp).mpr (by linarith)) (by positivity)
      _ = _ := by ring
  · have hx : 2*R ≤ ‖x‖ := by linarith
    rw [hχ.outer _ ((le_div_iff₀ hRp).mpr (by linarith)),
      hχ.outer _ ((le_div_iff₀ hRp).mpr (by linarith)),sub_self,abs_zero]
    positivity

/-- Corrected two-regime estimate for radial cutoffs, uniformly at every
positive cutoff radius (not merely those larger than the core). -/
theorem radial_secant_corrected (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (L : ℝ) (hL : 0 ≤ L)
    (hLip : ∀ a b, |χ a-χ b| ≤ L*|a-b|)
    (ε σ R : ℝ) (hε : 0 < ε) (hσ : 0 < σ) (hσ' : σ < 1) (hRp : 0 < R)
    (x y : Pos) (hxy : ‖x-y‖ ≤ max ε ‖y‖/2) :
    ‖radialForce χ (coreForce ε σ) R x-radialForce χ (coreForce ε σ) R y‖ ≤
      (32+4*L)*(‖x-y‖/(max ε ‖y‖)^3+
        (if ‖y‖ ≤ 2*ε then ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/max ‖x-y‖ ‖y‖)^σ else 0)) := by
  by_cases hy : ‖y‖ ≤ 2*ε
  · rw [if_pos hy]
    let M := max ‖x-y‖ ‖y‖
    have hA : 0 ≤ ε^(σ-3) := by positivity
    have hnorm (z : Pos) : ‖radialForce χ (coreForce ε σ) R z‖ ≤ ε^(σ-3)*‖z‖^(1-σ) := by
      unfold radialForce
      rw [norm_smul,Real.norm_of_nonneg (hχ.range _).1]
      exact (mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans
        (by simpa using coreForce_norm_soft ε σ hε hσ' z)
    by_cases hz : M=0
    · have hxy0 : ‖x-y‖=0 := le_antisymm ((le_max_left _ _).trans_eq hz) (norm_nonneg _)
      have he : x=y := sub_eq_zero.mp (norm_eq_zero.mp hxy0)
      simp [he]
    have hMp : 0 < M := lt_of_le_of_ne ((norm_nonneg _).trans (le_max_left _ _)) (Ne.symm hz)
    have heq : ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/M)^σ = ε^(σ-3)*‖x-y‖*M^(-σ) := by
      rw [Real.div_rpow hε.le hMp.le]
      simp only [div_eq_mul_inv]
      rw [← Real.rpow_neg hMp.le,← Real.rpow_neg_one,show σ-3= -2+ -1+σ by ring,Real.rpow_add hε,Real.rpow_add hε]
      ring
    change _ ≤ (32+4*L)*(‖x-y‖/(max ε ‖y‖)^3+ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/M)^σ)
    rw [heq]
    have hnon : 0 ≤ ε^(σ-3)*‖x-y‖*M^(-σ) := by positivity
    have hnon' : 0 ≤ ‖x-y‖/(max ε ‖y‖)^3 := by positivity
    by_cases hsmall : ‖x-y‖ ≤ ‖y‖/2
    · have hMy : M=‖y‖ := max_eq_right (by linarith [norm_nonneg (x-y)])
      have hyp : 0 < ‖y‖ := hMy ▸ hMp
      have hχdiff := radial_cutoff_diff χ hχ L hL hLip R hRp x y hyp hsmall
      have hFy := coreForce_norm_soft ε σ hε hσ' y
      have hcore := core_secant_max ε σ hε hσ hσ' x y
      change _ ≤ 16*ε^(σ-3)*‖x-y‖*M^(-σ) at hcore
      have hterm : |χ (‖x‖/R)-χ (‖y‖/R)| * ‖coreForce ε σ y‖ ≤ 4*L*(ε^(σ-3)*‖x-y‖*M^(-σ)) := by
        refine (mul_le_mul hχdiff hFy (norm_nonneg _) (by positivity)).trans_eq ?_
        rw [hMy,show (1-σ:ℝ)=1+ -σ by ring,Real.rpow_add hyp,Real.rpow_one]
        field_simp [hyp.ne']
      unfold radialForce
      calc
        _ = ‖χ (‖x‖/R) • (coreForce ε σ x-coreForce ε σ y)+
              (χ (‖x‖/R)-χ (‖y‖/R)) • coreForce ε σ y‖ := by congr 1; rw [smul_sub,sub_smul]; abel
        _ ≤ _ := norm_add_le _ _
        _ = χ (‖x‖/R)*‖coreForce ε σ x-coreForce ε σ y‖+
              |χ (‖x‖/R)-χ (‖y‖/R)| * ‖coreForce ε σ y‖ := by
          rw [norm_smul,norm_smul,Real.norm_of_nonneg (hχ.range _).1,Real.norm_eq_abs]
        _ ≤ 16*ε^(σ-3)*‖x-y‖*M^(-σ)+4*L*(ε^(σ-3)*‖x-y‖*M^(-σ)) :=
          add_le_add ((mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans (by simpa using hcore)) hterm
        _ ≤ _ := by nlinarith [mul_nonneg hL hnon']
    · have hd : M ≤ 2*‖x-y‖ := max_le (by linarith [norm_nonneg (x-y)]) (by linarith)
      have hx : ‖x‖ ≤ 2*M := by
        have h := norm_sub_norm_le x y
        dsimp [M] at *
        linarith [le_max_left ‖x-y‖ ‖y‖,le_max_right ‖x-y‖ ‖y‖]
      have hn (z : Pos) (hz : ‖z‖ ≤ 2*M) : ‖z‖^(1-σ) ≤ 2*M^(1-σ) := by
        have hh := Real.rpow_le_rpow (norm_nonneg z) hz (show 0 ≤ 1-σ by linarith)
        rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hMp.le] at hh
        have h2 : (2:ℝ)^(1-σ) ≤ 2 := by
          calc _ ≤ (2:ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
               _ = _ := Real.rpow_one _
        exact hh.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      have nhx := (hnorm x).trans (mul_le_mul_of_nonneg_left (hn x hx) hA)
      have nhy := (hnorm y).trans (mul_le_mul_of_nonneg_left (hn y (by dsimp [M]; linarith [le_max_right ‖x-y‖ ‖y‖])) hA)
      have hh : M^(1-σ)=M*M^(-σ) := by nth_rw 2 [← Real.rpow_one M]; rw [← Real.rpow_add hMp,sub_eq_add_neg]
      rw [hh] at nhx nhy
      have hmul := mul_le_mul_of_nonneg_right hd (mul_nonneg hA (Real.rpow_nonneg hMp.le (-σ)))
      refine (norm_sub_le _ _).trans ?_
      nlinarith [mul_nonneg hL hnon,mul_nonneg hL hnon']
  · have hypoth : ε ≤ ‖y‖ := by linarith
    have hyp : 0 < ‖y‖ := hε.trans_le hypoth
    rw [max_eq_right hypoth] at hxy
    have hxy' : ‖y‖/2 ≤ ‖x‖ := by
      have hh := norm_sub_norm_le y x
      rw [norm_sub_rev] at hh
      linarith
    have hχdiff := radial_cutoff_diff χ hχ L hL hLip R hRp x y hyp hxy
    have hFy : ‖coreForce ε σ y‖ ≤ ‖y‖^(-2:ℝ) := by
      rw [coreForce_eq_softCoeff ε σ hε hσ' y (norm_pos_iff.mp hyp),norm_smul,
        Real.norm_of_nonneg (softCoeff_nonneg ε σ _ hε hyp)]
      calc
        _ ≤ ‖y‖^(-3:ℝ)*‖y‖ := mul_le_mul_of_nonneg_right (min_le_right _ _) hyp.le
        _ = _ := by nth_rw 2 [← Real.rpow_one ‖y‖]; rw [← Real.rpow_add hyp]; norm_num
    rw [max_eq_right hypoth,if_neg hy,add_zero]
    unfold radialForce
    calc
      _ = ‖χ (‖x‖/R) • (coreForce ε σ x-coreForce ε σ y)+
            (χ (‖x‖/R)-χ (‖y‖/R)) • coreForce ε σ y‖ := by congr 1; rw [smul_sub,sub_smul]; abel
      _ ≤ _ := norm_add_le _ _
      _ = χ (‖x‖/R)*‖coreForce ε σ x-coreForce ε σ y‖+
            |χ (‖x‖/R)-χ (‖y‖/R)| * ‖coreForce ε σ y‖ := by
        rw [norm_smul,norm_smul,Real.norm_of_nonneg (hχ.range _).1,Real.norm_eq_abs]
      _ ≤ 32*‖x-y‖/‖y‖^3 + (4*L*‖x-y‖/‖y‖)*‖y‖^(-2:ℝ) :=
        add_le_add ((mul_le_mul_of_nonneg_right (hχ.range _).2 (norm_nonneg _)).trans
          (by simpa using core_secant_far ε σ hε hσ hσ' x y hyp hxy))
          (mul_le_mul hχdiff hFy (norm_nonneg _) (by positivity))
      _ = _ := by rw [Real.rpow_neg hyp.le,Real.rpow_ofNat]; field_simp [hyp.ne']

/-- Uniform three-kernel secant. In particular its constants do not
depend on the positive cutoff radius, needed since Valid allows the
step tuning to vary with N. -/
theorem force_secant_three_uniform (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ε σ R R' : ℝ, 0 < ε → 0 < σ → σ < 1 → 0 < R → 0 < R' →
      ∀ F ∈ ({coreForce ε σ,radialForce χ (coreForce ε σ) R,radialForce χ (coreForce ε σ) R'} : Set (Pos → Pos)),
      ∀ x y : Pos, ‖x-y‖ ≤ max ε ‖y‖/2 →
      ‖F x-F y‖ ≤ C*(‖x-y‖/(max ε ‖y‖)^3+
        (if ‖y‖ ≤ 2*ε then ε^(-2:ℝ)*(‖x-y‖/ε)*(ε/max ‖x-y‖ ‖y‖)^σ else 0)) := by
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
  refine ⟨32+4*L,by linarith,?_⟩
  intro ε σ R R' hε hσ hσ' hR hR' F hF x y hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hF
  rcases hF with rfl|rfl|rfl
  · refine (core_secant_corrected ε σ hε hσ hσ' x y hxy).trans ?_
    apply mul_le_mul_of_nonneg_right (by linarith)
    split_ifs <;> positivity
  · exact radial_secant_corrected χ hχ L hL.le hLip ε σ R hε hσ hσ' hR x y hxy
  · exact radial_secant_corrected χ hχ L hL.le hLip ε σ R' hε hσ hσ' hR' x y hxy

/-- RP5 with the corrected denominator approved by Team A. -/
theorem force_secant_three (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ)
    (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ F ∈ ({coreForce (coreRadius δ N) σ, radialForce χ (coreForce (coreRadius δ N) σ) (c₀*spacingD N/4),
        nearForce χ δ σ N} : Set (Pos → Pos)),
    ∀ x y : Pos, ‖x-y‖ ≤ max (coreRadius δ N) ‖y‖/2 →
      charge N*‖F x-F y‖ ≤ C*charge N*(‖x-y‖/(max (coreRadius δ N) ‖y‖)^3 +
        (if ‖y‖ ≤ 2*coreRadius δ N then ((coreRadius δ N)^(-2:ℝ)*(‖x-y‖/coreRadius δ N)*
          (coreRadius δ N/max ‖x-y‖ ‖y‖)^σ) else 0)) := by
  obtain ⟨C,hC,h⟩ := force_secant_three_uniform χ hχ
  refine ⟨C,hC,2,?_⟩
  intro N hN F hF x y hxy
  have hN' : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hε : 0 < coreRadius δ N := by unfold coreRadius; positivity
  have hR : 0 < c₀*spacingD N/4 := by unfold spacingD; positivity
  have hR' : 0 < radiusR δ N := by unfold radiusR; positivity
  have hh := h (coreRadius δ N) σ (c₀*spacingD N/4) (radiusR δ N) hε hσ (by linarith) hR hR' F hF x y hxy
  exact (mul_le_mul_of_nonneg_left hh (by unfold charge; positivity : 0 ≤ charge N)).trans_eq (by ring)

end RepulsiveChaos.StepRest
