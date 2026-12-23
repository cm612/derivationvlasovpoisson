module

public import VPFPChaos.Occupation.ValueBound
public import VPFPChaos.Stops.Angular

/-! The velocity-gradient bound for the occupation profile. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Real InnerProductSpace
open scoped ENNReal
open VPFPChaos.Hierarchy (rStarE Dd)

/-- A scalar product rule expressed via the real Riesz isometry. -/
private theorem occ_hasGradient_mul {f g : Pos → ℝ} {u F G : Pos}
    (hf : HasGradientAt f F u) (hg : HasGradientAt g G u) :
    HasGradientAt (fun v => f v * g v) (f u • G + g u • F) u := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  change HasFDerivAt (f * g) _ u
  simpa only [map_add,map_smul] using hf.hasFDerivAt.mul hg.hasFDerivAt

/-- The gradient of a fixed linear functional is its representing vector. -/
private theorem occ_hasGradient_inner (z u : Pos) :
    HasGradientAt (fun v => inner ℝ z v) z u := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  exact (innerSL ℝ z).hasFDerivAt

/-- First derivative of the regularized velocity reciprocal. -/
theorem occ_hasGradient_qy {y : ℝ} (hy : 0 < y) (u : Pos) :
    HasGradientAt (qy y) ((-(qy y u)^3) • u) u := by
  let b := fun v : Pos => ‖v‖^2 + y^(2*(1/16 : ℝ))
  have hb : 0 < b u := add_pos_of_nonneg_of_pos (sq_nonneg _) (Real.rpow_pos_of_pos hy _)
  have hbD : HasFDerivAt b ((2 : ℝ) • innerSL ℝ u) u := by
    simpa only [two_smul] using
      (hasStrictFDerivAt_norm_sq u).hasFDerivAt.add_const (y^(2*(1/16 : ℝ)))
  have hD := hbD.rpow_const (p := -(1/2 : ℝ)) (Or.inl hb.ne')
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt (fun v => (b v)^(-(1/2 : ℝ)))
    ((-(qy y u)^3) • innerSL ℝ u) u
  have hp : (qy y u)^3 = (b u)^(-(3/2 : ℝ)) := by
    change ((b u)^(-(1/2 : ℝ)))^3 = _
    rw [← Real.rpow_mul_natCast hb.le]
    norm_num
  have he : (-(1/2 : ℝ) * (b u)^(-(1/2 : ℝ)-1)) * 2 = -(qy y u)^3 := by
    rw [hp]
    norm_num
    ring
  rw [smul_smul,he] at hD
  exact hD

/-- The soft reciprocal's gradient has size at most the reciprocal
square of the smoothing scale. -/
theorem occ_grad_qy_le_scale {y : ℝ} (hy : 0 < y) (u : Pos) :
    ‖gradient (qy y) u‖ ≤ y ^ (-(1/8 : ℝ)) := by
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le y hy.le u
  rw [(occ_hasGradient_qy hy u).gradient, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg (pow_nonneg hq _)]
  calc
    _ = (‖u‖ * qy y u) * (qy y u)^2 := by ring
    _ ≤ (qy y u)^2 := mul_le_of_le_one_left (sq_nonneg _) hqu
    _ ≤ (y^(-(1/16 : ℝ)))^2 := pow_le_pow_left₀ hq (occ_qy_le_scale hy u) 2
    _ = _ := by rw [← Real.rpow_mul_natCast hy.le]; norm_num

/-- The first derivative of the Japanese bracket. -/
theorem occ_hasGradient_jb (u : Pos) :
    HasGradientAt jb ((jb u)⁻¹ • u) u := by
  let b := fun v : Pos => 1+‖v‖^2
  have hb : 0 < b u := by dsimp [b]; positivity
  have hbD : HasFDerivAt b ((2 : ℝ) • innerSL ℝ u) u := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_add (1 : ℝ)
  have hD := hbD.rpow_const (p := (1/2 : ℝ)) (Or.inl hb.ne')
  rw [show jb = (fun v : Pos => (b v)^(1/2 : ℝ)) by funext v; rw [jb,Real.sqrt_eq_rpow]]
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt (fun v => (b v)^(1/2 : ℝ))
    (((b u)^(1/2 : ℝ))⁻¹ • innerSL ℝ u) u
  have he : ((1/2 : ℝ) * (b u)^((1/2 : ℝ)-1)) * 2 = ((b u)^(1/2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hb.le]
    norm_num
    ring
  rw [smul_smul,he] at hD
  exact hD

/-- The Japanese bracket is one-Lipschitz in velocity. -/
theorem occ_grad_jb_le_one (u : Pos) : ‖gradient jb u‖ ≤ 1 := by
  rw [(occ_hasGradient_jb u).gradient, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (jb_pos _).le),mul_comm,← div_eq_mul_inv]
  apply (div_le_one (jb_pos u)).mpr
  have hj : (jb u)^2 = 1 + ‖u‖^2 := by rw [jb,Real.sq_sqrt (by positivity)]
  nlinarith [norm_nonneg u, (jb_pos u).le]


/-- Local constant subtraction negates the velocity gradient. -/
private theorem occ_hasGradient_const_sub {f : Pos → ℝ} {u F : Pos} (c : ℝ)
    (hf : HasGradientAt f F u) : HasGradientAt (fun v => c - f v) (-F) u := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  simpa only [map_neg] using hf.hasFDerivAt.const_sub c

/-- The derivative of the clipped scalar projection is bounded by
twice the soft reciprocal times the spatial radius. -/
theorem occ_grad_projection_le {h : ℝ} (hh : 0 < h) (z u : Pos) :
    ‖gradient (fun v => inner ℝ z v * qy h v) u‖ ≤ 2 * ‖z‖ * qy h u := by
  let q := qy h u
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
  have h := occ_hasGradient_mul (occ_hasGradient_inner z u) (occ_hasGradient_qy hh u)
  rw [h.gradient]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_neg, abs_of_nonneg (pow_nonneg hq _),abs_of_nonneg hq]
  change |inner ℝ z u| * (q^3 * ‖u‖) + q * ‖z‖ ≤ 2*‖z‖*q
  have hb : (‖u‖*q)^2 ≤ 1 := pow_le_one₀ (mul_nonneg (norm_nonneg u) hq) hqu
  calc
    _ ≤ (‖z‖*‖u‖)*(q^3*‖u‖) + q*‖z‖ :=
      add_le_add (mul_le_mul_of_nonneg_right (abs_real_inner_le_norm z u)
        (mul_nonneg (pow_nonneg hq 3) (norm_nonneg u))) le_rfl
    _ = (‖z‖*q)*(‖u‖*q)^2 + ‖z‖*q := by ring
    _ ≤ 2*‖z‖*q := by
      have hm := mul_le_mul_of_nonneg_left hb (mul_nonneg (norm_nonneg z) hq)
      rw [mul_one] at hm
      linarith only [hm]

/-- Product rule for the inner profile, keeping the precise power
needed for the subsequent integration in the short shell. -/
theorem occ_grad_inner_pointwise {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1)
    (z u : Pos) (hr : ‖z‖ ≤ 4*h) :
    ‖gradient (fun v => occU h z v) u‖ ≤ 26 * h ^ (1-(1/8 : ℝ)) * jb u := by
  let q := qy h u
  let A := fun v : Pos => jb v * qy h v
  let P := fun v : Pos => inner ℝ z v * qy h v
  let B := fun v : Pos => 5*h - P v
  have hj1 : 1 ≤ jb u := by
    unfold jb
    have he : Real.sqrt (1 : ℝ) ≤ Real.sqrt (1+‖u‖^2) :=
      Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg ‖u‖))
    simpa only [Real.sqrt_one] using he
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
  have hA0 : 0 ≤ A u := mul_nonneg (jb_pos _).le hq
  have hA := occ_hasGradient_mul (occ_hasGradient_jb u) (occ_hasGradient_qy hh u)
  have hP := occ_hasGradient_mul (occ_hasGradient_inner z u) (occ_hasGradient_qy hh u)
  have hB := occ_hasGradient_const_sub (5*h) hP
  have hU := occ_hasGradient_mul hA hB
  have hAn : ‖gradient A u‖ ≤ jb u * h ^ (-(1/8 : ℝ)) + q := by
    calc
      _ = ‖jb u • gradient (qy h) u + q • gradient jb u‖ := by
        rw [hA.gradient,(occ_hasGradient_qy hh u).gradient,(occ_hasGradient_jb u).gradient]
      _ ≤ ‖jb u • gradient (qy h) u‖ + ‖q • gradient jb u‖ := norm_add_le _ _
      _ = jb u * ‖gradient (qy h) u‖ + q * ‖gradient jb u‖ := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_pos (jb_pos _),abs_of_nonneg (show 0 ≤ q from hq)]
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (occ_grad_qy_le_scale hh u) (jb_pos _).le)
        ((mul_le_mul_of_nonneg_left (occ_grad_jb_le_one u) hq).trans_eq (mul_one _))
  have hBn : ‖gradient B u‖ ≤ 2*‖z‖*q := by
    rw [hB.gradient,norm_neg, ← hP.gradient]
    exact occ_grad_projection_le hh z u
  have hb : |B u| ≤ 9*h := by
    have ht : |P u| ≤ 4*h := by
      change |inner ℝ z u*q| ≤ _
      rw [abs_mul,abs_of_nonneg hq]
      calc
        _ ≤ (‖z‖*‖u‖)*q := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hq
        _ ≤ ‖z‖ := by rw [mul_assoc]; exact mul_le_of_le_one_right (norm_nonneg _) hqu
        _ ≤ 4*h := hr
    have he := abs_sub (5*h) (P u)
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*h)] at he
    exact he.trans (by linarith only [ht])
  have hqB : q ≤ h ^ (-(1/8 : ℝ)) :=
    (occ_qy_le_scale hh u).trans (Real.rpow_le_rpow_of_exponent_ge hh hh1 (by norm_num))
  have hq2 : q^2 ≤ h ^ (-(1/8 : ℝ)) := by
    refine (pow_le_pow_left₀ hq (occ_qy_le_scale hh u) 2).trans_eq ?_
    rw [← Real.rpow_mul_natCast hh.le]
    norm_num
  change ‖gradient (fun v => A v * B v) u‖ ≤ _
  rw [hU.gradient]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hA0,
    ← hA.gradient,← hB.gradient]
  calc
    _ ≤ A u * (2*‖z‖*q) + (9*h) * (jb u * h ^ (-(1/8 : ℝ)) + q) := by
      exact add_le_add (mul_le_mul_of_nonneg_left hBn hA0)
        (mul_le_mul hb hAn (norm_nonneg _) (by positivity))
    _ = (2*‖z‖) * jb u * q^2 + (9*h) * (jb u * h ^ (-(1/8 : ℝ)) + q) := by
      change (jb u*q) * (2*‖z‖*q) + _ = _
      ring
    _ ≤ (8*h) * jb u * h ^ (-(1/8 : ℝ)) +
        (9*h) * (jb u * h ^ (-(1/8 : ℝ)) + jb u * h ^ (-(1/8 : ℝ))) := by
      have hqr : q ≤ jb u * h ^ (-(1/8 : ℝ)) :=
        hqB.trans ((one_mul _).symm.trans_le
          (mul_le_mul_of_nonneg_right hj1 (Real.rpow_nonneg hh.le _)))
      have h1 : (2*‖z‖)*jb u ≤ (8*h)*jb u :=
        mul_le_mul_of_nonneg_right (by linarith only [hr]) (jb_pos _).le
      exact add_le_add (mul_le_mul h1 hq2 (sq_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl hqr) (by positivity))
    _ = _ := by
      have he : h * h ^ (-(1/8 : ℝ)) = h ^ (1-(1/8 : ℝ)) := by
        conv_lhs => arg 1; rw [← Real.rpow_one h]
        rw [← Real.rpow_add hh]
        congr 1
      calc
        _ = 26 * (h * h ^ (-(1/8 : ℝ))) * jb u := by ring
        _ = _ := by rw [he]

/-- An inner-shell velocity envelope with an adequate positive gain
controls the weighted norm. -/
private theorem occ_inner_gradient_envelope {ε c lam0 A0 α : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hA0 : 0 < A0) (hα : 1/64 ≤ α) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ},
      0 < h → h ≤ 1/4 → lam ∈ Icc (lam0/2) lam0 →
      ∀ obs : Pos → Pos → ℝ,
        (∀ z u : Pos, ‖z‖ < 4*h → |obs z u| ≤ A0*h^α*jb u) →
        (∀ z u : Pos, 4*h ≤ ‖z‖ → obs z u = 0) →
      starIntE ε (rStarE N ε) (2*c/N) lam obs ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let κ := lam0/1020
  obtain ⟨Cg,hCg,hg⟩ := occ_lintegral_jb_gauss (show 0 < κ by dsimp [κ]; positivity)
  let γ : ℝ := 3 - 1/255
  let K := Real.exp 1 * A0 ^ (256/255 : ℝ) *
    (Cg * (4 * Real.pi * (4 : ℝ)^γ / γ))
  have hγ : 0 < γ := by norm_num [γ]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨max 1 K,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro N hN h lam hh h4 hlam obs hobs hzero
  let B := Metric.ball (0 : Pos) (4*h)
  let S := {p : Phase | rStarE N ε ≤ ‖p.1‖}
  let q : ℝ := 256/255
  let A := Real.exp 1 * (A0*h^α)^q
  let f := B.indicator (fun z : Pos => ENNReal.ofReal (‖z‖ ^ (-(1/255 : ℝ))))
  let g := fun u : Pos => ENNReal.ofReal ((jb u)^q * Real.exp (-κ*‖u‖^2))
  have hA : 0 ≤ A := by dsimp only [A]; positivity
  have hκ2 : κ ≤ lam/510 := by dsimp [κ]; linarith [hlam.1]
  have hlam0 : 0 ≤ lam := by linarith [hlam.1]
  have hq : 0 < q := by norm_num [q]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hmin : 0 < rStarE N ε := by
    have hl := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    unfold rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  let w := fun p : Phase => ENNReal.ofReal (|obs p.1 p.2|^q *
    Real.exp ((-ε * lam * (2*c/N) / ‖p.1‖ - lam*‖p.2‖^2/2)/255))
  have hp (p : Phase) (hpS : p ∈ S) : w p ≤ ENNReal.ofReal A * (f p.1 * g p.2) := by
    by_cases hpB : p.1 ∈ B
    · have hrad : ‖p.1‖ < 4*h := by simpa [B,Metric.mem_ball,dist_zero_right] using hpB
      have hr0 : 0 < ‖p.1‖ := hmin.trans_le hpS
      have hR := occ_signed_radial_weight hε hc hlam0 hlam.2 hcl hN hpS hr0 (by linarith)
      have hU : |obs p.1 p.2| ≤ A0*h^α*jb p.2 := hobs _ _ hrad
      have hw : Real.exp (-(lam*‖p.2‖^2)/510) ≤ Real.exp (-κ*‖p.2‖^2) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg ‖p.2‖)
        linarith only [h, show -(lam * ‖p.2‖^2)/510 = -(lam/510 * ‖p.2‖^2) by ring]
      change w p ≤ ENNReal.ofReal A * (B.indicator _ p.1 * g p.2)
      rw [indicator_of_mem hpB]
      have hpt : |obs p.1 p.2|^q *
          Real.exp ((-ε * lam * (2*c/N) / ‖p.1‖ - lam*‖p.2‖^2/2)/255) ≤
          A * (‖p.1‖ ^ (-(1/255 : ℝ)) * ((jb p.2)^q * Real.exp (-κ*‖p.2‖^2))) := by
        rw [show ((-ε * lam * (2*c/N) / ‖p.1‖ - lam * ‖p.2‖ ^ 2 / 2)/255) =
          (-ε * lam * (2*c/N) / (255*‖p.1‖)) + (-(lam*‖p.2‖^2)/510) by ring,Real.exp_add]
        have he := Real.rpow_le_rpow (abs_nonneg _) hU hq.le
        have h0 : 0 ≤ A0*h^α := by positivity
        rw [Real.mul_rpow h0 (jb_pos _).le] at he
        calc
          _ ≤ ((A0*h^α)^q * (jb p.2)^q) *
              ((Real.exp 1 * ‖p.1‖ ^ (-(1/255 : ℝ))) * Real.exp (-κ*‖p.2‖^2)) := by
            gcongr
            exact mul_nonneg (Real.rpow_nonneg h0 _) (Real.rpow_nonneg (jb_pos _).le _)
          _ = _ := by dsimp only [A]; ring
      dsimp only [w,g]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _),← ENNReal.ofReal_mul hA]
      exact ENNReal.ofReal_le_ofReal hpt
    · have hrad : 4*h ≤ ‖p.1‖ := by
        have hx : ¬ ‖p.1‖ < 4*h := by simpa [B,Metric.mem_ball,dist_zero_right] using hpB
        exact le_of_not_gt hx
      have hz : obs p.1 p.2 = 0 := hzero _ _ hrad
      dsimp only [w]
      rw [hz,abs_zero,Real.zero_rpow hq.ne',zero_mul,ENNReal.ofReal_zero]
      exact bot_le
  have hf : Measurable f :=
    (measurable_norm.pow_const (-(1/255 : ℝ))).ennreal_ofReal.indicator measurableSet_ball
  have hgm : Measurable g := by
    have hj : Measurable jb := by unfold jb; fun_prop
    exact ((hj.pow_const q).mul
      (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2)))).ennreal_ofReal
  have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  have hfm : Measurable (fun p : Phase => f p.1 * g p.2) :=
    (hf.comp measurable_fst).mul (hgm.comp measurable_snd)
  change (∫⁻ p in S, w p) ≤ _
  refine (setLIntegral_mono' hSm hp).trans ?_
  refine (setLIntegral_le_lintegral S _).trans ?_
  rw [lintegral_const_mul _ hfm,Measure.volume_eq_prod,lintegral_prod_mul hf.aemeasurable hgm.aemeasurable]
  have hfi : (∫⁻ z, f z) = ENNReal.ofReal (4 * Real.pi * (4*h)^γ / γ) := by
    exact (lintegral_indicator measurableSet_ball _).trans
      (occ_lintegral_radial (by norm_num) (by positivity : 0 < 4*h))
  rw [hfi]
  refine (show _ ≤ ENNReal.ofReal A *
      (ENNReal.ofReal (4 * Real.pi * (4*h)^γ / γ) * ENNReal.ofReal Cg) by gcongr).trans ?_
  have hrad0 : 0 ≤ 4 * Real.pi * (4*h)^γ / γ := by positivity
  rw [← ENNReal.ofReal_mul hrad0,← ENNReal.ofReal_mul hA]
  have hnum : A * ((4*Real.pi*(4*h)^γ/γ)*Cg) ≤ K * (h^3)^q := by
    have he : A * ((4*Real.pi*(4*h)^γ/γ)*Cg) =
        K * h ^ (q*α+γ) := by
      unfold A K
      rw [Real.mul_rpow hA0.le (Real.rpow_nonneg hh.le _),
        ← Real.rpow_mul hh.le, Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hh.le, mul_comm q,
        Real.rpow_add hh]
      ring
    rw [he, ← Real.rpow_natCast_mul hh.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh (h4.trans (by norm_num)) (by dsimp [q,γ]; linarith only [hα])) hK
  exact (ENNReal.ofReal_le_ofReal hnum).trans (final_const_le (pow_nonneg hh.le _))



/-- The angular velocity-gradient estimate holds with a free width
parameter, after absorbing its polynomial factor into the Gaussian. -/
theorem occ_grad_angPhi_le_envelope {σ : ℝ} (hσ : 0 < σ) :
    ∃ K > 0, ∀ {a d r0 : ℝ}, 0 < a → d ≠ 0 → 0 < r0 →
      ∀ {z : Pos}, z ≠ 0 → ‖z‖ ≤ 1 → ∀ u : Pos,
        ‖gradient (fun v => angPhi a d σ r0 z v) u‖ ≤
          K*(1+|-inner ℝ z u / ‖z‖|)*(‖z‖^(7/8 : ℝ))⁻¹ *
            angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖)
              (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) := by
  obtain ⟨⟨K1,h1⟩,⟨K2,h2⟩⟩ := angEta_deriv_bdd
  obtain ⟨Kd,hd⟩ := angH0_deriv_bdd
  let A := K1+Kd+2*(1+1/σ)
  have h1n : 0 ≤ K1 := (abs_nonneg _).trans (h1 0)
  have hdn : 0 ≤ Kd := (abs_nonneg _).trans (hd 0)
  have hA : 0 < A := by dsimp [A]; positivity
  refine ⟨13*A,by positivity,?_⟩
  intro a d r0 ha hd0 hr0 z hz hr1 u
  let r := ‖z‖
  let s := -inner ℝ z u / r
  let Q := ‖z‖^2*‖u‖^2-(inner ℝ z u)^2
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hQ : 0 ≤ Q := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm z u) 2
    rw [sq_abs,mul_pow] at h
    exact sub_nonneg.mpr h
  have hb := grad_angPhi_le ha hσ hd0 hr0.ne' h1 hd hz hr1 u
  have hg := W_le_G (d := d) (s := s) hσ.le hd0 hr hQ
  rw [rpow_seven_eighth hr] at hb
  change ‖gradient (fun v => angPhi a d σ r0 z v) u‖ ≤
    13*A*(1+|s|)*(r^(7/8 : ℝ))⁻¹*angGbd d σ r s Q
  refine hb.trans ?_
  change A*(1+|s|)*((1+Q/angTheta d σ r s)^2*angF d σ r s Q)*(r^(7/8 : ℝ))⁻¹ ≤ _
  calc
    _ ≤ A*(1+|s|)*(13*angGbd d σ r s Q)*(r^(7/8 : ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hg (by positivity))
        (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))
    _ = _ := by ring

/-- First derivative of the Gaussian compensation factor. -/
private theorem occ_hasGradient_gauss_factor (β : ℝ) (u : Pos) :
    HasGradientAt (fun v : Pos => Real.exp (β*‖v‖^2))
      ((2*β*Real.exp (β*‖u‖^2)) • u) u := by
  have hd : HasFDerivAt (fun v : Pos => β*‖v‖^2)
      (β • ((2 : ℝ) • innerSL ℝ u)) u := by
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq u).hasFDerivAt.const_mul β
  have he := hd.exp
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  change HasFDerivAt _ ((2*β*Real.exp (β*‖u‖^2)) • innerSL ℝ u) u
  have hcoef : Real.exp (β*‖u‖^2) * (β*2) = 2*β*Real.exp (β*‖u‖^2) := by ring
  rw [smul_smul β,smul_smul,hcoef] at he
  exact he


/-- Local multiplication by a constant scales the velocity gradient. -/
private theorem occ_hasGradient_const_mul {f : Pos → ℝ} {u F : Pos} (c : ℝ)
    (hf : HasGradientAt f F u) : HasGradientAt (fun v => c * f v) (c • F) u := by
  apply hasGradientAt_iff_hasFDerivAt.mpr
  rw [map_smul]
  exact hf.hasFDerivAt.const_mul c

/-- The velocity derivative of the inner cutoff profile has no spatial
cutoff derivative. -/
theorem occ_grad_inner_cut_le {h : ℝ} (hh : 0 < h) (hh1 : h ≤ 1) (z u : Pos)
    (hr : ‖z‖ < 4*h) :
    ‖gradient (fun v => occInnerCut h z v) u‖ ≤ 26*h^(1-(1/8 : ℝ))*jb u := by
  have hU := occ_hasGradient_mul
    (occ_hasGradient_mul (occ_hasGradient_jb u) (occ_hasGradient_qy hh u))
    (occ_hasGradient_const_sub (5*h) (occ_hasGradient_mul (occ_hasGradient_inner z u)
      (occ_hasGradient_qy hh u)))
  have hUd : DifferentiableAt ℝ (occU h z) u := hU.differentiableAt
  have hU' := hUd.hasGradientAt
  unfold occInnerCut
  rw [(occ_hasGradient_const_mul (occCut (‖z‖/h)) hU').gradient,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ occCut (‖z‖/h) from Real.smoothTransition.nonneg _)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one _)).trans
    (occ_grad_inner_pointwise hh hh1 z u hr.le)

/-- Beyond the cutoff the inner velocity derivative vanishes. -/
theorem occ_grad_inner_cut_zero {h : ℝ} (hh : 0 < h) (z u : Pos) (hr : 4*h ≤ ‖z‖) :
    gradient (fun v => occInnerCut h z v) u = 0 := by
  rw [show (fun v => occInnerCut h z v) = fun _ => (0 : ℝ) by
    funext v; simp [occInnerCut,occCut_eq_zero ((le_div_iff₀ hh).2 hr)]]
  exact (hasGradientAt_const u (0 : ℝ)).gradient

/-- The weighted inner velocity-gradient bound. -/
theorem occ_grad_inner_star_bound {ε c lam0 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ},
      0 < h → h ≤ 1/4 → lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (fun z u => ‖gradient (fun v => occInnerCut h z v) u‖) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨C,hC,h⟩ := occ_inner_gradient_envelope hε hc hl0 hcl
    (A0 := 26) (α := 1-(1/8:ℝ)) (by norm_num) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro N hN b lam h0 h4 hl
  refine h N hN h0 h4 hl _ ?_ ?_
  · intro z u hr
    rw [abs_of_nonneg (norm_nonneg _)]
    exact occ_grad_inner_cut_le h0 (h4.trans (by norm_num)) z u hr
  · intro z u hr
    rw [occ_grad_inner_cut_zero h0 z u hr,norm_zero]

/-- Pointwise outer gradient envelope. The extra radial cost over the
angular derivative is the single soft velocity reciprocal. -/
theorem occ_grad_outer_pointwise {σ β C1 : ℝ} (hσ : 0 < σ) (hβ : 0 ≤ β) (hC1 : 0 < C1) :
    ∃ K > 0, ∀ {a d r0 h : ℝ}, 0 < a → d ≠ 0 → 0 < r0 → 0 < h →
      ∀ {z : Pos}, z ≠ 0 → ‖z‖ ≤ 1 → ∀ u : Pos,
        ‖gradient (fun v => occOuterCut a d σ r0 C1 β h z v) u‖ ≤
          K*h*(1+|-inner ℝ z u/‖z‖|)*(‖z‖^(15/16 : ℝ))⁻¹ *
            angGbd d σ ‖z‖ (-inner ℝ z u/‖z‖)
              (‖z‖^2*‖u‖^2-(inner ℝ z u)^2) * Real.exp (β*‖u‖^2) := by
  obtain ⟨K,hK,hKd⟩ := occ_grad_angPhi_le_envelope hσ
  let L := C1*(K+1+2*β)
  have hL : 0 < L := by dsimp only [L]; positivity
  refine ⟨L,hL,?_⟩
  intro a d r0 h ha hd hr0 hh z hz hr1 u
  let r := ‖z‖
  let s := -inner ℝ z u / r
  let G := angGbd d σ r s (‖z‖^2*‖u‖^2-(inner ℝ z u)^2)
  let P := angPhi a d σ r0 z
  let E := fun v : Pos => Real.exp (β*‖v‖^2)
  let q := qy r
  let T := (r^(15/16 : ℝ))⁻¹
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hG : 0 ≤ G := angGbd_nonneg hr hσ.le hd
  have hT : 0 ≤ T := inv_nonneg.mpr (Real.rpow_nonneg hr.le _)
  have hT1 : 1 ≤ T := by
    rw [show T = r^(-(15/16 : ℝ)) from (Real.rpow_neg hr.le _).symm]
    exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr hr1 (by norm_num)
  have hqD := occ_hasGradient_qy hr u
  have hED := occ_hasGradient_gauss_factor β u
  have hPd : DifferentiableAt ℝ P u := by
    have hp := angPhi_contDiffOn ha hσ hd hr0.ne'
    have hs : IsOpen {p : Phase | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    have hconst : DifferentiableAt ℝ (fun _ : Pos => z) u := differentiableAt_const z
    have hid : DifferentiableAt ℝ (fun v : Pos => v) u := differentiableAt_id
    exact ((hp (z,u) (show z ≠ 0 from hz)).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
      |>.comp u (hconst.prodMk hid)
  have hPD := hPd.hasGradientAt
  have hVE := occ_hasGradient_mul (occ_hasGradient_mul hqD hED) hPD
  let cut := 1-occCut (r/h)
  have hcut : 0 ≤ cut := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hcut1 : cut ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hVp := occ_hasGradient_const_mul cut (occ_hasGradient_const_mul (C1*h) hVE)
  have hφ0 : 0 ≤ P u := (angPhi_mem hσ.le hd z u hz).1
  have hφG : P u ≤ G := occ_angPhi_le_envelope hd hσ.le z u hz
  have hq0 : 0 ≤ q u := (occ_qy_nonneg_mul_le r hr.le u).1
  have hqu : ‖u‖*q u ≤ 1 := (occ_qy_nonneg_mul_le r hr.le u).2
  have hE0 : 0 ≤ E u := Real.exp_nonneg _
  have hTq : q u * (r^(7/8 : ℝ))⁻¹ ≤ T := by
    have hqS := occ_qy_le_scale hr u
    refine (mul_le_mul_of_nonneg_right hqS (inv_nonneg.mpr (Real.rpow_nonneg hr.le _))).trans_eq ?_
    rw [← Real.rpow_neg hr.le,← Real.rpow_add hr,
      show -(1/16 : ℝ) + -(7/8 : ℝ) = -(15/16 : ℝ) by norm_num]
    exact Real.rpow_neg hr.le _
  have hTd : ‖gradient q u‖ ≤ T := by
    refine (occ_grad_qy_le_scale hr u).trans ?_
    rw [show T = r^(-(15/16 : ℝ)) from (Real.rpow_neg hr.le _).symm]
    exact Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num)
  have hTE : q u * ‖gradient E u‖ ≤ 2*β*E u := by
    rw [hED.gradient,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    change q u * (2*β*E u * ‖u‖) ≤ _
    rw [show q u*(2*β*E u*‖u‖) = (2*β*E u)*(‖u‖*q u) by ring]
    exact mul_le_of_le_one_right (by positivity) hqu
  have hH : q u * E u * ‖gradient P u‖ ≤ K*(1+|s|)*T*G*E u := by
    have hpw := hKd ha hd hr0 hz hr1 u
    refine (mul_le_mul_of_nonneg_left hpw (mul_nonneg hq0 hE0)).trans ?_
    change q u * E u * (K*(1+|s|)*(r^(7/8 : ℝ))⁻¹*G) ≤ _
    rw [show q u * E u * (K*(1+|s|)*(r^(7/8 : ℝ))⁻¹*G) =
      K*(1+|s|)*(q u*(r^(7/8 : ℝ))⁻¹)*G*E u by ring]
    gcongr
  have hJ : P u * (q u * ‖gradient E u‖ + E u * ‖gradient q u‖) ≤
      (1+2*β)*(1+|s|)*T*G*E u := by
    have hB := add_le_add hTE (mul_le_mul_of_nonneg_left hTd hE0)
    refine (mul_le_mul hφG hB (by positivity) hG).trans ?_
    have hs1 : 1 ≤ 1+|s| := le_add_of_nonneg_right (abs_nonneg _)
    have hb : 2*β*E u ≤ (2*β*E u)*T :=
      le_mul_of_one_le_right (by positivity) hT1
    refine (mul_le_mul_of_nonneg_left (add_le_add hb le_rfl) hG).trans ?_
    calc
      _ = (1+2*β)*T*G*E u := by ring
      _ = (1+2*β)*1*T*G*E u := by rw [mul_one]
      _ ≤ _ := by gcongr
  have he : (fun v => occOuterCut a d σ r0 C1 β h z v) =
      fun v => cut*((C1*h)*(q v*E v*P v)) := by
    funext v
    dsimp only [occOuterCut,occV,cut,r,q,E,P]
    ring
  rw [he,hVp.gradient]
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hcut,abs_of_nonneg (mul_nonneg hC1.le hh.le)]
  refine (mul_le_of_le_one_left (by positivity) hcut1).trans ?_
  apply (mul_le_mul_of_nonneg_left (norm_add_le _ _) (mul_nonneg hC1.le hh.le)).trans
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hq0 hE0),abs_of_nonneg hφ0,
    ← hPD.gradient]
  refine (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_add_le _ _) hφ0))
    (mul_nonneg hC1.le hh.le)).trans ?_
  rw [← hED.gradient,← hqD.gradient]
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg hq0,abs_of_nonneg hE0]
  exact (mul_le_mul_of_nonneg_left (add_le_add hH hJ) (mul_nonneg hC1.le hh.le)).trans_eq
    (by dsimp only [L]; ring)

/-- Extra radial weight for the angular gradient: its power is still integrable. -/
private theorem occ_grad_angBq_integral {σ lam0 r0 : ℝ} (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K l a d rlow : ℝ}, 0 ≤ K → d ≠ 0 → 0 < rlow →
      lam0/2 ≤ l →
      (∀ r ∈ Icc rlow r0, Real.exp (l*a/(255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ))) →
      (∫⁻ p : Phase, ENNReal.ofReal (‖p.1‖^(-(16/255 : ℝ))) * angBq K l a d σ rlow r0 p.1 p.2) ≤
        ENNReal.ofReal (C * (K*d^2) ^ (256/255 : ℝ)) := by
  obtain ⟨Cs,hCs,hCsb⟩ := lintegral_s_finite hl0
  let R := 4 * Real.pi * (2*r0) ^ (3 - (754/255 : ℝ)) / (3 - (754/255 : ℝ))
  let C := angKc 1 σ * Cs * R
  have hR : 0 ≤ R := by
    dsimp only [R]
    exact div_nonneg (by positivity) (by norm_num)
  have hC : 0 ≤ C := mul_nonneg (mul_nonneg (angKc_nonneg zero_le_one hσ) hCs) hR
  refine ⟨C,hC,?_⟩
  intro K l a d rlow hK hd hrl hl hw
  let f := fun p : Phase => angBq K l a d σ rlow r0 p.1 p.2
  let A := angKc K σ * (d^2)^(256/255 : ℝ) * Cs
  let B := Metric.ball (0 : Pos) (2*r0)
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (angKc_nonneg hK hσ) (Real.rpow_nonneg (sq_nonneg _) _)) hCs
  have hn (z : Pos) : (∫⁻ u, ENNReal.ofReal (‖z‖^(-(16/255 : ℝ))) * f (z,u)) ≤ B.indicator
      (fun w => ENNReal.ofReal (A * ‖w‖^(-(754/255 : ℝ)))) z := by
    by_cases hz : rlow ≤ ‖z‖ ∧ ‖z‖ ≤ r0
    · have hzn : z ≠ 0 := norm_pos_iff.mp (hrl.trans_le hz.1)
      have hzb : z ∈ B := by
        change dist z 0 < 2*r0
        rw [dist_zero_right]; linarith only [hz.2,hr0]
      rw [indicator_of_mem hzb]
      have hfe (u : Pos) : f (z,u) = ENNReal.ofReal
          (angWf K l a d σ ‖z‖ (-inner ℝ z u / ‖z‖)
            (‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2)) := by
        exact ite_eq_left hz
      simp_rw [hfe]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine (mul_le_mul_right (inner_u_bound hK hd hσ (hCsb l hl) hzn (hz.2.trans hr01)
        (hw _ hz)) _).trans_eq ?_
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _)]
      congr 1
      have he : ‖z‖ ^ (-(16/255 : ℝ)) * ‖z‖ ^ (-(738/255 : ℝ)) =
          ‖z‖ ^ (-(754/255 : ℝ)) := by rw [← Real.rpow_add (norm_pos_iff.mpr hzn)]; norm_num
      rw [← he]
      unfold A angKc
      ring
    · have hzero (u : Pos) : f (z,u) = 0 := ite_eq_right hz
      simp_rw [hzero,mul_zero,lintegral_zero]
      exact bot_le
  let F := fun p : Phase => ENNReal.ofReal (‖p.1‖^(-(16/255 : ℝ))) * f p
  have hfm : Measurable F := ((measurable_norm.comp measurable_fst).pow_const
    (-(16/255 : ℝ))).ennreal_ofReal.mul (measurable_angBq K l a d σ rlow r0)
  change (∫⁻ p, F p) ≤ _
  rw [Measure.volume_eq_prod,lintegral_prod _ hfm.aemeasurable]
  refine (lintegral_mono hn).trans_eq ?_
  rw [lintegral_indicator measurableSet_ball]
  simp_rw [ENNReal.ofReal_mul hA]
  have hm : Measurable (fun z : Pos => ENNReal.ofReal (‖z‖ ^ (-(754/255 : ℝ)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hm,occ_lintegral_radial (by norm_num) (by positivity : 0 < 2*r0)]
  change ENNReal.ofReal A * ENNReal.ofReal R = _
  rw [← ENNReal.ofReal_mul hA,Real.mul_rpow hK (sq_nonneg _)]
  congr 1
  unfold A C angKc
  rw [Real.one_rpow,one_mul]
  ring

/-- The complementary cutoff times the outer profile has the required
weighted velocity-gradient norm. -/
theorem occ_grad_outer_star_bound {ε c σ lam0 r0 K0 C1 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hK0 : 0 < K0) (hC1 : 0 < C1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (fun z u => ‖gradient (fun v => occOuterCut (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h z v) u‖) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨C0,hC0,hbound⟩ := occ_grad_angBq_integral hσ (half_pos hl0) hr0 hr01
  let β := lam0/(8*256)
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  obtain ⟨K1,hK1,hV⟩ := occ_grad_outer_pointwise hσ hβ hC1
  let C := max 1 C0 * (K1*K0^2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N hN h lam hh hlam
  let a := 2*c/(N : ℝ)
  let d := K0*h
  let K := K1*h
  let l := lam - lam0/4
  let a' := -ε * lam * a / l
  let low := rStarE N ε
  have hd : 0 < d := by dsimp [d]; positivity
  have hapos : 0 < a := by dsimp [a]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hl : lam0/2/2 ≤ l := by dsimp [l]; linarith [hlam.1]
  have hlp : 0 < l := (by positivity : 0 < lam0/2/2).trans_le hl
  have hlam0 : 0 ≤ lam := by linarith [hlam.1]
  have hNr : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  have hlow : 0 < low := by
    have hlN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    unfold low rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  have hla : l * a' = -ε * lam * a := by dsimp only [a']; field_simp
  have hw (r : ℝ) (hr : r ∈ Icc low r0) :
      Real.exp (l*a'/(255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ)) := by
    rw [hla]
    exact occ_signed_radial_weight hε hc hlam0 hlam.2 hcl hN hr.1 (hlow.trans_le hr.1) (hr.2.trans hr01)
  let S := {p : Phase | low ≤ ‖p.1‖}
  let obs := fun p : Phase => ‖gradient (fun v => occOuterCut a d σ r0 C1 β h p.1 v) p.2‖
  let W := fun p : Phase => ENNReal.ofReal
    (|obs p|^(256/255 : ℝ) *
      Real.exp ((-ε * lam*a / ‖p.1‖ - lam*‖p.2‖^2/2)/255))
  have hpt (p : Phase) (hp : p ∈ S) : W p ≤ ENNReal.ofReal (‖p.1‖^(-(16/255 : ℝ))) * angBq K l a' d σ low r0 p.1 p.2 := by
    by_cases hr : ‖p.1‖ ≤ r0
    · have hzp : 0 < ‖p.1‖ := hlow.trans_le hp
      have hzn : p.1 ≠ 0 := norm_pos_iff.mp hzp
      let r := ‖p.1‖
      let s := -inner ℝ p.1 p.2 / r
      let Q := ‖p.1‖^2 * ‖p.2‖^2 - (inner ℝ p.1 p.2)^2
      let X := K*(1+|s|)*(r^(7/8 : ℝ))⁻¹ * angGbd d σ r s Q
      have htheta := angTheta_pos (s := s) hzp hσ.le hd.ne'
      have hX : 0 ≤ X := by unfold X angGbd; positivity
      have hpw := pw_bound (lam := l) (a := a') (r := r) (s := s) (q := Q)
        (nu := ‖p.2‖^2) hX hK hd.ne' hσ.le hzp hlp.le (s_sq_le_nu (u := p.2) hzn) (le_refl X)
      let R := r^(-(1/16 : ℝ))
      have hR : 0 ≤ R := Real.rpow_nonneg hzp.le _
      have hRe : (r^(15/16 : ℝ))⁻¹ = R*(r^(7/8 : ℝ))⁻¹ := by
        dsimp only [R]
        rw [← Real.rpow_neg hzp.le,← Real.rpow_neg hzp.le,← Real.rpow_add hzp]
        congr 1
        norm_num
      have hv := hV hapos hd.ne' hr0 hh hzn (hr.trans hr01) p.2
      have hv' : |obs p| ≤ R*(X*Real.exp (β*‖p.2‖^2)) := by
        rw [abs_of_nonneg (norm_nonneg _)]
        change obs p ≤ _
        refine hv.trans_eq ?_
        change K*(1+|s|)*(r^(15/16 : ℝ))⁻¹*angGbd d σ r s Q*Real.exp (β*‖p.2‖^2) = _
        rw [hRe]
        unfold X
        ring
      have he := Real.rpow_le_rpow (abs_nonneg _) hv' (by norm_num : 0 ≤ (256/255 : ℝ))
      rw [Real.mul_rpow hR (mul_nonneg hX (Real.exp_nonneg _)),
        Real.mul_rpow hX (Real.exp_nonneg _)] at he
      have hRp : R ^ (256/255 : ℝ) = r^(-(16/255 : ℝ)) := by
        unfold R
        rw [← Real.rpow_mul hzp.le]
        norm_num [r]
      have he' : (Real.exp (β*‖p.2‖^2))^(256/255 : ℝ) *
          Real.exp ((-ε * lam*a/r - lam*‖p.2‖^2/2)/255) =
          Real.exp ((l*a'/r - l*‖p.2‖^2/2)/255) := by
        rw [← Real.exp_mul,← Real.exp_add,hla]
        congr 1
        unfold l β
        ring
      have hex : |obs p|^(256/255 : ℝ) *
          Real.exp ((-ε * lam*a/r - lam*‖p.2‖^2/2)/255) ≤
          r^(-(16/255 : ℝ)) * (X^(256/255 : ℝ) *
            Real.exp ((l*a'/r - l*‖p.2‖^2/2)/255)) := by
        rw [hRp] at he
        refine (mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)).trans_eq ?_
        rw [← he']
        ring
      unfold angBq
      rw [ite_eq_left (And.intro (show low ≤ ‖p.1‖ from hp) hr)]
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hzp.le _)]
      exact ENNReal.ofReal_le_ofReal (hex.trans (mul_le_mul_of_nonneg_left hpw (Real.rpow_nonneg hzp.le _)))
    · have hz : (fun v => occOuterCut a d σ r0 C1 β h p.1 v) = fun _ => (0 : ℝ) := by
        funext v
        simp [occOuterCut,occV, angPhi_eq_zero hr0 p.1 v (le_of_not_ge hr)]
      have hz' : obs p = 0 := by
        unfold obs
        rw [hz,(hasGradientAt_const p.2 (0 : ℝ)).gradient,norm_zero]
      simp [W,hz',Real.zero_rpow (by norm_num : (256/255 : ℝ) ≠ 0)]
  have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  change (∫⁻ p in S, W p) ≤ _
  refine (setLIntegral_mono' hSm hpt).trans ((setLIntegral_le_lintegral S _).trans ?_)
  refine (hbound hK hd.ne' hlow hl hw).trans ?_
  have he : K*d^2 = (K1*K0^2)*h^3 := by dsimp only [K,d]; ring
  rw [he]
  refine (final_const_le (by positivity : 0 ≤ (K1*K0^2)*h^3)).trans_eq ?_
  congr 2
  dsimp only [C]
  ring



/-- The inner derivative is Borel in both variables, by its explicit
product-rule expression. -/
private theorem occ_grad_inner_measurable {h : ℝ} (hh : 0 < h) :
    Measurable (fun p : Phase => ‖gradient (fun v => occInnerCut h p.1 v) p.2‖) := by
  let J := fun p : Phase => jb p.2
  let Q := fun p : Phase => qy h p.2
  let Z := fun p : Phase => inner ℝ p.1 p.2
  let cut := fun p : Phase => occCut (‖p.1‖/h)
  let DJ := fun p : Phase => (J p)⁻¹ • p.2
  let DQ := fun p : Phase => (-(Q p)^3) • p.2
  have hJ : Measurable J := by unfold J jb; fun_prop
  have hQ : Measurable Q := by
    unfold Q qy
    exact (((measurable_norm.comp measurable_snd).pow_const 2).add measurable_const).pow_const _
  have hZ : Measurable Z := by unfold Z; fun_prop
  have ht : Measurable cut := by
    unfold cut occCut
    exact Real.smoothTransition.continuous.measurable.comp
      ((measurable_const.sub ((measurable_norm.comp measurable_fst).div_const h)).div_const 2)
  have hDJ : Measurable DJ := hJ.inv.smul measurable_snd
  have hDQ : Measurable DQ := (hQ.pow_const 3).neg.smul measurable_snd
  let D := fun p : Phase => cut p •
    ((J p * Q p) • -(Z p • DQ p + Q p • p.1) +
      (5*h-Z p*Q p) • (J p • DQ p + Q p • DJ p))
  have hD : Measurable D := ht.smul
    (((hJ.mul hQ).smul ((hZ.smul hDQ).add (hQ.smul measurable_fst)).neg).add
      ((measurable_const.sub (hZ.mul hQ)).smul ((hJ.smul hDQ).add (hQ.smul hDJ))))
  have he (p : Phase) : gradient (fun v => occInnerCut h p.1 v) p.2 = D p := by
    have hp := occ_hasGradient_mul (occ_hasGradient_inner p.1 p.2) (occ_hasGradient_qy hh p.2)
    have hi := occ_hasGradient_mul
      (occ_hasGradient_mul (occ_hasGradient_jb p.2) (occ_hasGradient_qy hh p.2))
      (occ_hasGradient_const_sub (5*h) hp)
    exact (occ_hasGradient_const_mul (cut p) hi).gradient
  simp_rw [he]
  exact hD.norm

/-- The spatial cutoff leaves the velocity-gradient product rule
unchanged; the deficit outside the nonzero spatial shell is not used. -/
private theorem occ_grad_split {a d σ r0 C1 β h : ℝ} (ha : 0 < a) (hd : d ≠ 0)
    (hσ : 0 < σ) (hr0 : 0 < r0) (hh : 0 < h) (z u : Pos) (hz : z ≠ 0) :
    ‖gradient (fun v => occPsi a d σ r0 C1 β h z v) u‖ ≤
      ‖gradient (fun v => occInnerCut h z v) u‖ +
        ‖gradient (fun v => occOuterCut a d σ r0 C1 β h z v) u‖ := by
  let F := fun v => occInnerCut h z v
  let G := fun v => occOuterCut a d σ r0 C1 β h z v
  let H := fun v => occPsi a d σ r0 C1 β h z v
  have hsum : H = fun v => F v + G v := rfl
  have hf : DifferentiableAt ℝ F u := by
    exact (occ_hasGradient_const_mul (occCut (‖z‖/h))
      (occ_hasGradient_mul
        (occ_hasGradient_mul (occ_hasGradient_jb u) (occ_hasGradient_qy hh u))
        (occ_hasGradient_const_sub (5*h)
          (occ_hasGradient_mul (occ_hasGradient_inner z u) (occ_hasGradient_qy hh u))))).differentiableAt
  have hh' : DifferentiableAt ℝ H u := by
    have hp := occPsi_contDiffOn (C1 := C1) (β := β) ha hσ hd hr0.ne' hh
    have hs : IsOpen {p : Phase | p.1 ≠ 0} := isOpen_ne_fun continuous_fst continuous_const
    have hc0 : DifferentiableAt ℝ (fun _ : Pos => z) u := differentiableAt_const z
    have hi : DifferentiableAt ℝ (fun v : Pos => v) u := differentiableAt_id
    exact ((hp (z,u) (show z ≠ 0 from hz)).contDiffAt (hs.mem_nhds hz)).differentiableAt (by simp)
      |>.comp u (hc0.prodMk hi)
  have hg : DifferentiableAt ℝ G u := by
    have he : G = fun v => H v - F v := by funext v; rw [hsum]; ring
    rw [he]
    exact hh'.sub hf
  have hs : HasGradientAt (fun v => F v + G v) (gradient F u + gradient G u) u := by
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_add]
    exact hf.hasGradientAt.hasFDerivAt.add hg.hasGradientAt.hasFDerivAt
  change ‖gradient H u‖ ≤ _
  rw [hsum,hs.gradient]
  exact norm_add_le _ _

/-- Second weighted bound of the occupation test: the velocity gradient
has weighted norm at most a constant times the shell volume. -/
theorem occ_gradient_star_bound {ε c σ lam0 r0 K0 C1 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hK0 : 0 < K0) (hC1 : 0 < C1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (fun z u => ‖gradient (fun v => occPsi (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h z v) u‖) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨Ci,hi,hI⟩ := occ_grad_inner_star_bound hε hc hl0 hcl
  obtain ⟨Co,ho,hO⟩ := occ_grad_outer_star_bound hε hc hσ hl0 hcl hr0 hr01 hK0 hC1
  let C := max Ci Co
  have hC : 0 < C := hi.trans_le (le_max_left _ _)
  refine ⟨4*C,by positivity,?_⟩
  intro N hN h lam hh h4 hlam
  let a := 2*c/(N:ℝ)
  let d := K0*h
  let β := lam0/(8*256)
  let F := fun z u => ‖gradient (fun v => occInnerCut h z v) u‖
  let G := fun z u => ‖gradient (fun v => occOuterCut a d σ r0 C1 β h z v) u‖
  let H := fun z u => ‖gradient (fun v => occPsi a d σ r0 C1 β h z v) u‖
  let q : ℝ := 256/255
  let low := rStarE N ε
  have hq : 0 < q := by norm_num [q]
  have ha : 0 < a := by
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    dsimp [a]; positivity
  have hlow : 0 < low := by
    have hlN := Real.log_pos (show (1 : ℝ) < N by exact_mod_cast (show 1 < N by omega))
    have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    unfold low rStarE VPFPChaos.Hierarchy.rStar
    split <;> positivity
  have hs : MeasurableSet {p : Phase | low ≤ ‖p.1‖} :=
    measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  have hmono {c' : ℝ} (hc0 : 0 ≤ c') (hle : c' ≤ C) :
      ENNReal.ofReal ((c'*h^3)^q) ≤ ENNReal.ofReal ((C*h^3)^q) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hle (pow_nonneg hh.le _)) hq.le)
  have hi' := (hI N hN hh h4 hlam).trans (hmono hi.le (le_max_left _ _))
  have ho' := (hO N hN hh hlam).trans (hmono ho.le (le_max_right _ _))
  have hle : starIntE ε low a lam H ≤ starIntE ε low a lam (fun z u => F z u + G z u) := by
    unfold starIntE
    apply setLIntegral_mono' hs
    intro p hp
    have hr : 0 < ‖p.1‖ := hlow.trans_le hp
    have hg := occ_grad_split (β := β) (C1 := C1) ha (mul_ne_zero hK0.ne' hh.ne')
      hσ hr0 hh p.1 p.2 (norm_pos_iff.mp hr)
    have he : H p.1 p.2 ≤ F p.1 p.2 + G p.1 p.2 := hg
    rw [abs_of_nonneg (norm_nonneg _),abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (norm_nonneg _) he hq.le) (Real.exp_nonneg _))
  change starIntE ε low a lam H ≤ _
  refine hle.trans ((occ_starIntE_add _ _ _ _ F G (occ_grad_inner_measurable hh)).trans ?_)
  refine (mul_le_mul_right (add_le_add hi' ho') _).trans ?_
  have hch : 0 ≤ C*h^3 := by positivity
  rw [← ENNReal.ofReal_add (Real.rpow_nonneg hch _) (Real.rpow_nonneg hch _),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _)]
  apply ENNReal.ofReal_le_ofReal
  have h2 : (2 : ℝ) ≤ (2 : ℝ)^q := Real.self_le_rpow_of_one_le (by norm_num) (by norm_num [q])
  calc
    _ = (2:ℝ) * ((2:ℝ)^q * (C*h^3)^q) := by ring
    _ ≤ (2:ℝ)^q * ((2:ℝ)^q * (C*h^3)^q) :=
      mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by
      rw [show 4*C*h^3 = (2:ℝ)*(2*(C*h^3)) by ring,
        Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) (by positivity),
        Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) hch]

end VPFPChaos
