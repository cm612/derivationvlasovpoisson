module

public import VPFPChaos.Occupation.Profile
public import VPFPChaos.Stops.AngularNorm

/-! The weighted value estimate for the occupation test. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory Set Real
open scoped ENNReal
open VPFPChaos.Hierarchy (rStarE Dd)

/-- The soft velocity reciprocal is bounded by the reciprocal of its
smoothing scale. -/
theorem occ_qy_le_scale {y : ℝ} (hy : 0 < y) (u : Pos) :
    qy y u ≤ y ^ (-(1 / 16 : ℝ)) := by
  have hp : 0 < y ^ (2 * (1 / 16 : ℝ)) := Real.rpow_pos_of_pos hy _
  unfold qy
  calc
    _ ≤ (y ^ (2 * (1 / 16 : ℝ))) ^ (-(1/2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hp (le_add_of_nonneg_left (sq_nonneg _)) (by norm_num)
    _ = _ := by rw [← Real.rpow_mul hy.le]; norm_num

/-- Pointwise envelope for the inner profile, before velocity integration. -/
theorem occ_inner_value_bound {h : ℝ} (hh : 0 < h) (z u : Pos) (hr : ‖z‖ ≤ 4*h) :
    |occU h z u| ≤ 9 * h ^ (1 - (1/16 : ℝ)) * jb u := by
  obtain ⟨hq,hqu⟩ := occ_qy_nonneg_mul_le h hh.le u
  have hc : |inner ℝ z u * qy h u| ≤ 4*h := by
    rw [abs_mul,abs_of_nonneg hq]
    calc
      _ ≤ (‖z‖*‖u‖)*qy h u := mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) hq
      _ = ‖z‖*(‖u‖*qy h u) := mul_assoc _ _ _
      _ ≤ ‖z‖ := mul_le_of_le_one_right (norm_nonneg _) hqu
      _ ≤ 4*h := hr
  have hc' : |5*h - inner ℝ z u * qy h u| ≤ 9*h := by
    have htri := abs_sub (5*h) (inner ℝ z u * qy h u)
    rw [abs_of_nonneg (by positivity : 0 ≤ 5*h)] at htri
    linarith only [htri,hc]
  unfold occU
  rw [abs_mul,abs_mul,abs_of_pos (jb_pos _),abs_of_nonneg hq]
  calc
    _ ≤ jb u * h ^ (-(1/16 : ℝ)) * (9*h) := by
      have hj : 0 ≤ jb u := (jb_pos u).le
      gcongr
      exact occ_qy_le_scale hh u
    _ = _ := by
      rw [show (1 - (1/16 : ℝ)) = -(1/16 : ℝ) + 1 by ring,Real.rpow_add hh,Real.rpow_one]
      ring

/-- The attractive radial exponential costs only the small radial power
from the angular norm bound; the repulsive factor is at most one. -/
theorem occ_signed_radial_weight {ε c lam lam0 r : ℝ} {N : ℕ}
    (hε : ε = 1 ∨ ε = -1) (hc : 0 < c) (hl : 0 ≤ lam) (hl0 : lam ≤ lam0)
    (hcl : 2*c*lam0 ≤ 1) (hN : 3 ≤ N) (hr : rStarE N ε ≤ r) (hr0 : 0 < r)
    (hr1 : r ≤ 1) :
    Real.exp (-ε * lam * (2*c/N) / (255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ)) := by
  rcases hε with rfl | rfl
  · have ha : 0 ≤ 2*c/(N : ℝ) := by positivity
    have he : Real.exp (-1 * lam * (2*c/N) / (255*r)) ≤ 1 := by
      apply Real.exp_le_one_iff.mpr
      exact div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by norm_num) hl) ha)
        (by positivity)
    exact he.trans (one_le_mul_of_one_le_of_one_le (Real.one_le_exp zero_le_one)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hr0 hr1 (by norm_num)))
  · have hs : rStar N ≤ r := by
      have he : rStarE N (-1) = rStar N := by
        rw [rStarE, ite_eq_right (show (-1 : ℝ) ≠ 1 by norm_num),
          VPFPChaos.Hierarchy.rStar, rStar, logN]
      exact he ▸ hr
    simpa using exp_split_le hc hl0 hcl hN hs hr1 hr0

/-- The angular profile lies below the positive transverse envelope
used in the Gaussian fiber integral. -/
theorem occ_angPhi_le_envelope {a d σ r0 : ℝ} (hd : d ≠ 0) (hσ : 0 ≤ σ)
    (z u : Pos) (hz : z ≠ 0) :
    angPhi a d σ r0 z u ≤ angGbd d σ ‖z‖ (-inner ℝ z u / ‖z‖)
      (‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2) := by
  let r := ‖z‖
  let s := -inner ℝ z u / ‖z‖
  let q := ‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hq : 0 ≤ q := by
    have hab := abs_real_inner_le_norm z u
    have h := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs,mul_pow] at h
    exact sub_nonneg.mpr h
  have hθ := angTheta_pos (s := s) hr hσ hd
  have hF0 := angF_nonneg (s := s) (q := q) hr hσ hd
  change angChi r0 r * angEta (s / angB a r) * angF d σ r s q ≤ angGbd d σ r s q
  calc
    _ ≤ angF d σ r s q := by
      apply mul_le_of_le_one_left hF0
      exact (mul_le_mul_of_nonneg_left (angEta_mem _).2 angChi_mem.1).trans_eq (mul_one _) |>.trans angChi_mem.2
    _ ≤ angGbd d σ r s q := by
      unfold angF angGbd
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      have h0 : 0 ≤ q / angTheta d σ r s := div_nonneg hq hθ.le
      rw [show -q / (2*angTheta d σ r s) = -(q / angTheta d σ r s)/2 by ring]
      rw [neg_div]
      linarith only [h0]


/-- The three-dimensional Gaussian mass, in coordinates matched to the
angular-profile integration. -/
theorem occ_lintegral_gauss3 {κ : ℝ} (hκ : 0 < κ) :
    (∫⁻ u : Pos, ENNReal.ofReal (Real.exp (-κ*‖u‖^2))) =
      ENNReal.ofReal (Real.sqrt (Real.pi/κ) * (Real.pi/κ)) := by
  let f := fun u : Pos => ENNReal.ofReal (Real.exp (-κ*‖u‖^2))
  have hf : Measurable f :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))).ennreal_ofReal
  change (∫⁻ u, f u) = _
  rw [lintegral_coords _ hf]
  have he (t a b : ℝ) : -κ * ‖(WithLp.toLp 2 ![t,a,b] : Pos)‖^2 =
      -κ*t^2 + -κ*(a^2+b^2) := by rw [norm_sq_coords]; ring
  have hg (t : ℝ) (p : ℝ × ℝ) :
      f (WithLp.toLp 2 ![t,p.1,p.2]) =
        ENNReal.ofReal (Real.exp (-κ*t^2)) * ENNReal.ofReal (Real.exp (-κ*(p.1^2+p.2^2))) := by
    dsimp only [f]
    rw [he,Real.exp_add,ENNReal.ofReal_mul (Real.exp_pos _).le]
  have hgM : Measurable (fun p : ℝ × ℝ =>
      ENNReal.ofReal (Real.exp (-κ*(p.1^2+p.2^2)))) := by fun_prop
  have htM : Measurable (fun t : ℝ => ENNReal.ofReal (Real.exp (-κ*t^2))) := by fun_prop
  simp_rw [hg,lintegral_const_mul _ hgM,lintegral_gauss2 hκ]
  rw [lintegral_mul_const _ htM, ← ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_sq hκ)
    (Filter.Eventually.of_forall fun _ => (Real.exp_pos _).le), integral_gaussian κ,
    ENNReal.ofReal_mul (Real.sqrt_nonneg _)]

/-- The polynomial velocity factor in the inner value bound is
absorbed into the remaining Gaussian. -/
theorem occ_lintegral_jb_gauss {κ : ℝ} (hκ : 0 < κ) :
    ∃ C > 0, (∫⁻ u : Pos, ENNReal.ofReal ((jb u) ^ (256 / 255 : ℝ) *
      Real.exp (-κ*‖u‖^2))) ≤ ENNReal.ofReal C := by
  let b := 1 + 2/κ
  let v := Real.sqrt (Real.pi/(κ/2)) * (Real.pi/(κ/2))
  have hb : 0 < b := by dsimp [b]; positivity
  have hv : 0 < v := by
    dsimp only [v]
    exact mul_pos (Real.sqrt_pos_of_pos (div_pos Real.pi_pos (half_pos hκ)))
      (div_pos Real.pi_pos (half_pos hκ))
  refine ⟨b*v,mul_pos hb hv,?_⟩
  have hp (u : Pos) : (jb u) ^ (256 / 255 : ℝ) * Real.exp (-κ*‖u‖^2) ≤
      b * Real.exp (-(κ/2)*‖u‖^2) := by
    have hj1 : 1 ≤ jb u := by
      unfold jb
      have hs : Real.sqrt (1 : ℝ) ≤ Real.sqrt (1 + ‖u‖^2) :=
        Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
      simpa only [Real.sqrt_one] using hs
    have hj : (jb u) ^ (256 / 255 : ℝ) ≤ 1 + ‖u‖^2 := by
      refine (Real.rpow_le_rpow_of_exponent_le hj1 (by norm_num : (256/255 : ℝ) ≤ 2)).trans_eq ?_
      rw [Real.rpow_two,jb,Real.sq_sqrt (by positivity)]
    let t := (κ/2)*‖u‖^2
    have ht : 0 ≤ t := by dsimp [t]; positivity
    have h0 : (1 : ℝ) ≤ Real.exp t := Real.one_le_exp ht
    have h1 : t ≤ Real.exp t := by linarith only [Real.add_one_le_exp t]
    have h2 : ‖u‖^2 ≤ (2/κ) * Real.exp t := by
      have hz := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2/κ)
      have he : 2/κ * t = ‖u‖^2 := by dsimp only [t]; field_simp
      rwa [he] at hz
    have h3 : 1 + ‖u‖^2 ≤ b * Real.exp t := by dsimp [b]; rw [add_mul,one_mul]; exact add_le_add h0 h2
    calc
      _ ≤ (1 + ‖u‖^2) * Real.exp (-κ*‖u‖^2) :=
        mul_le_mul_of_nonneg_right hj (Real.exp_nonneg _)
      _ ≤ b * Real.exp t * Real.exp (-κ*‖u‖^2) :=
        mul_le_mul_of_nonneg_right h3 (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc,← Real.exp_add]; congr 2; dsimp [t]; ring
  have hm : Measurable (fun u : Pos => ENNReal.ofReal (Real.exp (-(κ/2)*‖u‖^2))) :=
    (Real.measurable_exp.comp (measurable_const.mul (measurable_norm.pow_const 2))).ennreal_ofReal
  refine (lintegral_mono (fun u => ENNReal.ofReal_le_ofReal (hp u))).trans_eq ?_
  simp_rw [ENNReal.ofReal_mul hb.le]
  rw [lintegral_const_mul _ hm,occ_lintegral_gauss3 (half_pos hκ),← ENNReal.ofReal_mul hb.le]

/-- Radial powers in the value bound integrate exactly on balls. -/
theorem occ_lintegral_radial {s r : ℝ} (hs : s < 3) (hr : 0 < r) :
    (∫⁻ z in Metric.ball (0 : Pos) r, ENNReal.ofReal (‖z‖ ^ (-s))) =
      ENNReal.ofReal (4 * Real.pi * r ^ (3-s) / (3-s)) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_rpow_norm_ball hs hr)
    (Filter.Eventually.of_forall fun z => Real.rpow_nonneg (norm_nonneg z) _),
    integral_rpow_norm_ball hs hr]


/-- Inner profile after multiplying by the spatial interpolation cutoff. -/
noncomputable def occInnerCut (h : ℝ) (z u : Pos) : ℝ :=
  occCut (‖z‖/h) * occU h z u

/-- Outer profile after multiplying by the complementary interpolation cutoff. -/
noncomputable def occOuterCut (a d σ r0 C1 β h : ℝ) (z u : Pos) : ℝ :=
  (1-occCut (‖z‖/h)) * occV a d σ r0 C1 β h z u

/-- The value of the inner profile has the required weighted norm. -/
theorem occ_inner_star_bound {ε c lam0 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ},
      0 < h → h ≤ 1/4 → lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam (occInnerCut h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  let κ := lam0/1020
  obtain ⟨Cg,hCg,hg⟩ := occ_lintegral_jb_gauss (show 0 < κ by dsimp [κ]; positivity)
  let γ : ℝ := 3 - 1/255
  let K := Real.exp 1 * (9 : ℝ) ^ (256/255 : ℝ) *
    (Cg * (4 * Real.pi * (4 : ℝ)^γ / γ))
  have hγ : 0 < γ := by norm_num [γ]
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  refine ⟨max 1 K,lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  intro N hN h lam hh h4 hlam
  let B := Metric.ball (0 : Pos) (4*h)
  let S := {p : Phase | rStarE N ε ≤ ‖p.1‖}
  let q : ℝ := 256/255
  let A := Real.exp 1 * (9 * h ^ (1 - (1/16 : ℝ)))^q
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
  let w := fun p : Phase => ENNReal.ofReal (|occInnerCut h p.1 p.2|^q *
    Real.exp ((-ε * lam * (2*c/N) / ‖p.1‖ - lam*‖p.2‖^2/2)/255))
  have hp (p : Phase) (hpS : p ∈ S) : w p ≤ ENNReal.ofReal A * (f p.1 * g p.2) := by
    by_cases hpB : p.1 ∈ B
    · have hrad : ‖p.1‖ < 4*h := by simpa [B,Metric.mem_ball,dist_zero_right] using hpB
      have hr0 : 0 < ‖p.1‖ := hmin.trans_le hpS
      have hR := occ_signed_radial_weight hε hc hlam0 hlam.2 hcl hN hpS hr0 (by linarith)
      have hU : |occInnerCut h p.1 p.2| ≤ 9 * h ^ (1 - (1/16 : ℝ)) * jb p.2 := by
        unfold occInnerCut
        rw [abs_mul,abs_of_nonneg (show 0 ≤ occCut (‖p.1‖/h) from Real.smoothTransition.nonneg _)]
        exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans
          (occ_inner_value_bound hh p.1 p.2 hrad.le)
      have hw : Real.exp (-(lam*‖p.2‖^2)/510) ≤ Real.exp (-κ*‖p.2‖^2) := by
        apply Real.exp_le_exp.mpr
        have h := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg ‖p.2‖)
        linarith only [h, show -(lam * ‖p.2‖^2)/510 = -(lam/510 * ‖p.2‖^2) by ring]
      change w p ≤ ENNReal.ofReal A * (B.indicator _ p.1 * g p.2)
      rw [indicator_of_mem hpB]
      have hpt : |occInnerCut h p.1 p.2|^q *
          Real.exp ((-ε * lam * (2*c/N) / ‖p.1‖ - lam*‖p.2‖^2/2)/255) ≤
          A * (‖p.1‖ ^ (-(1/255 : ℝ)) * ((jb p.2)^q * Real.exp (-κ*‖p.2‖^2))) := by
        rw [show ((-ε * lam * (2*c/N) / ‖p.1‖ - lam * ‖p.2‖ ^ 2 / 2)/255) =
          (-ε * lam * (2*c/N) / (255*‖p.1‖)) + (-(lam*‖p.2‖^2)/510) by ring,Real.exp_add]
        have he := Real.rpow_le_rpow (abs_nonneg _) hU hq.le
        have h0 : 0 ≤ 9 * h ^ (1 - (1/16 : ℝ)) := by positivity
        rw [Real.mul_rpow h0 (jb_pos _).le] at he
        calc
          _ ≤ ((9 * h ^ (1 - (1/16 : ℝ)))^q * (jb p.2)^q) *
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
      have hz : occInnerCut h p.1 p.2 = 0 := by
        simp [occInnerCut,occCut_eq_zero ((le_div_iff₀ hh).2 hrad)]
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
        K * h ^ (q*(1-(1/16 : ℝ))+γ) := by
      unfold A K
      rw [Real.mul_rpow (by norm_num : 0 ≤ (9:ℝ)) (Real.rpow_nonneg hh.le _),
        ← Real.rpow_mul hh.le, Real.mul_rpow (by norm_num : 0 ≤ (4:ℝ)) hh.le, mul_comm q,
        Real.rpow_add hh]
      ring
    rw [he, ← Real.rpow_natCast_mul hh.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hh (h4.trans (by norm_num)) (by norm_num [q,γ])) hK
  exact (ENNReal.ofReal_le_ofReal hnum).trans (final_const_le (pow_nonneg hh.le _))


/-- Uniform fiber integration of the angular majorant with free width
and free radial energy coefficient. -/
theorem occ_angBq_integral {σ lam0 r0 : ℝ} (hσ : 0 < σ) (hl0 : 0 < lam0)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {K l a d rlow : ℝ}, 0 ≤ K → d ≠ 0 → 0 < rlow →
      lam0/2 ≤ l →
      (∀ r ∈ Icc rlow r0, Real.exp (l*a/(255*r)) ≤ Real.exp 1 * r ^ (-(1/255 : ℝ))) →
      (∫⁻ p : Phase, angBq K l a d σ rlow r0 p.1 p.2) ≤
        ENNReal.ofReal (C * (K*d^2) ^ (256/255 : ℝ)) := by
  obtain ⟨Cs,hCs,hCsb⟩ := lintegral_s_finite hl0
  let R := 4 * Real.pi * (2*r0) ^ (3 - (738/255 : ℝ)) / (3 - (738/255 : ℝ))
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
  have hn (z : Pos) : (∫⁻ u, f (z,u)) ≤ B.indicator
      (fun w => ENNReal.ofReal (A * ‖w‖^(-(738/255 : ℝ)))) z := by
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
      refine (inner_u_bound hK hd hσ (hCsb l hl) hzn (hz.2.trans hr01)
        (hw _ hz)).trans_eq ?_
      congr 1
      unfold A angKc
      ring
    · have hzero (u : Pos) : f (z,u) = 0 := ite_eq_right hz
      simp_rw [hzero,lintegral_zero]
      exact bot_le
  have hfm : Measurable f := measurable_angBq K l a d σ rlow r0
  change (∫⁻ p, f p) ≤ _
  rw [Measure.volume_eq_prod,lintegral_prod _ hfm.aemeasurable]
  refine (lintegral_mono hn).trans_eq ?_
  rw [lintegral_indicator measurableSet_ball]
  simp_rw [ENNReal.ofReal_mul hA]
  have hm : Measurable (fun z : Pos => ENNReal.ofReal (‖z‖ ^ (-(738/255 : ℝ)))) :=
    (measurable_norm.pow_const _).ennreal_ofReal
  rw [lintegral_const_mul _ hm,occ_lintegral_radial (by norm_num) (by positivity : 0 < 2*r0)]
  change ENNReal.ofReal A * ENNReal.ofReal R = _
  rw [← ENNReal.ofReal_mul hA,Real.mul_rpow hK (sq_nonneg _)]
  congr 1
  unfold A C angKc
  rw [Real.one_rpow,one_mul]
  ring

/-- A cutoff angular value is dominated by the Gaussian transverse
envelope, with the explicit exponential velocity factor retained. -/
theorem occ_outer_value_bound {a d σ r0 C1 β h : ℝ} (hd : d ≠ 0) (hσ : 0 ≤ σ)
    (hC1 : 0 ≤ C1) (hh : 0 < h) (z u : Pos) (hz : z ≠ 0) (hr1 : ‖z‖ ≤ 1) :
    |occOuterCut a d σ r0 C1 β h z u| ≤
      ((C1*h) * (1 + |-inner ℝ z u / ‖z‖|) * ((‖z‖ ^ (7/8 : ℝ))⁻¹) *
        angGbd d σ ‖z‖ (-inner ℝ z u / ‖z‖) (‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2)) *
      Real.exp (β*‖u‖^2) := by
  let r := ‖z‖
  let s := -inner ℝ z u / r
  let Q := ‖z‖^2 * ‖u‖^2 - (inner ℝ z u)^2
  let G := angGbd d σ r s Q
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hθ := angTheta_pos (s := s) hr hσ hd
  have hG : 0 ≤ G := by unfold G angGbd; positivity
  have hΦ := occ_angPhi_le_envelope (a := a) (r0 := r0) hd hσ z u hz
  have hΦ0 := (angPhi_mem (a := a) (r0 := r0) hσ hd z u hz).1
  have hq0 := (occ_qy_nonneg_mul_le r hr.le u).1
  have hcut : 0 ≤ 1 - occCut (r/h) := sub_nonneg.mpr (Real.smoothTransition.le_one _)
  have hcut1 : 1 - occCut (r/h) ≤ 1 := sub_le_self _ (Real.smoothTransition.nonneg _)
  have hq : qy r u ≤ (r^(7/8 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hr.le]
    exact (occ_qy_le_scale hr u).trans
      (Real.rpow_le_rpow_of_exponent_ge hr hr1 (by norm_num))
  have hV : 0 ≤ occV a d σ r0 C1 β h z u := by
    unfold occV
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC1 hh.le) hq0) (Real.exp_nonneg _)) hΦ0
  change |(1-occCut (r/h))*occV a d σ r0 C1 β h z u| ≤ _
  rw [abs_of_nonneg (mul_nonneg hcut hV)]
  refine (mul_le_of_le_one_left hV hcut1).trans ?_
  change C1*h*qy r u*Real.exp (β*‖u‖^2)*angPhi a d σ r0 z u ≤
    (C1*h*(1+|s|)*(r^(7/8 : ℝ))⁻¹*G)*Real.exp (β*‖u‖^2)
  calc
    _ ≤ C1*h*(r^(7/8 : ℝ))⁻¹*Real.exp (β*‖u‖^2)*G := by gcongr
    _ = (C1*h*(r^(7/8 : ℝ))⁻¹*G)*Real.exp (β*‖u‖^2) := by ring
    _ ≤ _ := by
      have hs : 1 ≤ 1 + |s| := le_add_of_nonneg_right (abs_nonneg _)
      have hc : C1*h ≤ C1*h*(1+|s|) :=
        le_mul_of_one_le_right (mul_nonneg hC1 hh.le) hs
      gcongr


/-- The complementary cutoff times the outer profile has the required
weighted value norm for every fixed width multiplier and amplitude. -/
theorem occ_outer_star_bound {ε c σ lam0 r0 K0 C1 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hK0 : 0 < K0) (hC1 : 0 < C1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (occOuterCut (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨C0,hC0,hbound⟩ := occ_angBq_integral hσ (half_pos hl0) hr0 hr01
  let C := max 1 C0 * (C1*K0^2)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨C,hC,?_⟩
  intro N hN h lam hh hlam
  let a := 2*c/(N : ℝ)
  let d := K0*h
  let K := C1*h
  let β := lam0/(8*256)
  let l := lam - lam0/4
  let a' := -ε * lam * a / l
  let low := rStarE N ε
  have hd : 0 < d := by dsimp [d]; positivity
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
  let W := fun p : Phase => ENNReal.ofReal
    (|occOuterCut a d σ r0 C1 β h p.1 p.2|^(256/255 : ℝ) *
      Real.exp ((-ε * lam*a / ‖p.1‖ - lam*‖p.2‖^2/2)/255))
  have hpt (p : Phase) (hp : p ∈ S) : W p ≤ angBq K l a' d σ low r0 p.1 p.2 := by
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
      have hV := occ_outer_value_bound (a := a) (r0 := r0) (β := β) hd.ne' hσ.le hC1.le hh p.1 p.2 hzn (hr.trans hr01)
      have he := Real.rpow_le_rpow (abs_nonneg _) hV (by norm_num : 0 ≤ (256/255 : ℝ))
      change |occOuterCut a d σ r0 C1 β h p.1 p.2| ^ (256/255 : ℝ) ≤
        (X * Real.exp (β*‖p.2‖^2)) ^ (256/255 : ℝ) at he
      have he' : (Real.exp (β*‖p.2‖^2))^(256/255 : ℝ) *
          Real.exp ((-ε * lam*a/r - lam*‖p.2‖^2/2)/255) =
          Real.exp ((l*a'/r - l*‖p.2‖^2/2)/255) := by
        rw [← Real.exp_mul,← Real.exp_add,hla]
        congr 1
        unfold l β
        ring
      have hex : |occOuterCut a d σ r0 C1 β h p.1 p.2|^(256/255 : ℝ) *
          Real.exp ((-ε * lam*a/r - lam*‖p.2‖^2/2)/255) ≤
          X^(256/255 : ℝ) * Real.exp ((l*a'/r - l*‖p.2‖^2/2)/255) := by
        rw [Real.mul_rpow hX (Real.exp_nonneg _)] at he
        rw [← he',← mul_assoc]
        exact mul_le_mul_of_nonneg_right he (Real.exp_nonneg _)
      unfold angBq
      rw [ite_eq_left (And.intro (show low ≤ ‖p.1‖ from hp) hr)]
      exact ENNReal.ofReal_le_ofReal (hex.trans hpw)
    · have hz : occOuterCut a d σ r0 C1 β h p.1 p.2 = 0 := by
        simp [occOuterCut,occV, angPhi_eq_zero hr0 p.1 p.2 (le_of_not_ge hr)]
      simp [W,hz,Real.zero_rpow (by norm_num : (256/255 : ℝ) ≠ 0)]
  have hSm : MeasurableSet S := measurableSet_le measurable_const (measurable_norm.comp measurable_fst)
  change (∫⁻ p in S, W p) ≤ _
  refine (setLIntegral_mono' hSm hpt).trans ((setLIntegral_le_lintegral S _).trans ?_)
  refine (hbound hK hd.ne' hlow hl hw).trans ?_
  have he : K*d^2 = (C1*K0^2)*h^3 := by dsimp only [K,d]; ring
  rw [he]
  refine (final_const_le (by positivity : 0 ≤ (C1*K0^2)*h^3)).trans_eq ?_
  congr 2
  dsimp only [C]
  ring


/-- The inner profile is Borel even at the collision position. -/
theorem occInnerCut_measurable (h : ℝ) :
    Measurable (fun p : Phase => occInnerCut h p.1 p.2) := by
  have hx : Measurable (fun p : Phase => ‖p.1‖) := measurable_norm.comp measurable_fst
  have hu : Measurable (fun p : Phase => ‖p.2‖) := measurable_norm.comp measurable_snd
  have hi : Measurable (fun p : Phase => inner ℝ p.1 p.2) := by fun_prop
  have hj : Measurable (fun p : Phase => jb p.2) := by unfold jb; fun_prop
  have hq : Measurable (fun p : Phase => qy h p.2) :=
    ((hu.pow_const 2).add measurable_const).pow_const (-(1/2 : ℝ))
  have hcut : Measurable (fun p : Phase => occCut (‖p.1‖/h)) :=
    Real.smoothTransition.continuous.measurable.comp (measurable_const.sub (hx.div_const h) |>.div_const 2)
  exact hcut.mul ((hj.mul hq).mul (measurable_const.sub (hi.mul hq)))

/-- A fixed two-term bound for the weighted integral of a sum, with the
first summand Borel. -/
theorem occ_starIntE_add (ε low a lam : ℝ) (f g : Pos → Pos → ℝ)
    (hf : Measurable (fun p : Phase => f p.1 p.2)) :
    starIntE ε low a lam (fun z u => f z u + g z u) ≤
      ENNReal.ofReal ((2 : ℝ)^(256/255 : ℝ)) *
        (starIntE ε low a lam f + starIntE ε low a lam g) := by
  let q : ℝ := 256/255
  have hq : 0 < q := by norm_num [q]
  let W := fun p : Phase => Real.exp ((-ε*lam*a/‖p.1‖ - lam*‖p.2‖^2/2)/255)
  let S := {p : Phase | low ≤ ‖p.1‖}
  let μ := (volume : Measure Phase).restrict S
  let F := fun p : Phase => ENNReal.ofReal (|f p.1 p.2|^q * W p)
  let G := fun p : Phase => ENNReal.ofReal (|g p.1 p.2|^q * W p)
  let c := ENNReal.ofReal ((2:ℝ)^q)
  have hW : Measurable W := by unfold W; fun_prop
  have hFm : Measurable F := (((continuous_abs.measurable.comp hf).pow_const q).mul hW).ennreal_ofReal
  have hpow (x y : ℝ) : |x+y|^q ≤ (2:ℝ)^q * (|x|^q + |y|^q) := by
    have hm : |x+y| ≤ 2 * max |x| |y| :=
      (abs_add_le _ _).trans (by have := le_max_left |x| |y|; have := le_max_right |x| |y|; linarith)
    refine (Real.rpow_le_rpow (abs_nonneg _) hm hq.le).trans ?_
    rw [Real.mul_rpow (by norm_num : 0 ≤ (2:ℝ)) ((abs_nonneg x).trans (le_max_left _ _))]
    apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (by norm_num) _)
    rcases le_total |x| |y| with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg _) _)
    · rw [max_eq_left h]
      exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg _) _)
  have hp (p : Phase) : ENNReal.ofReal (|f p.1 p.2 + g p.1 p.2|^q * W p) ≤
      c * (F p + G p) := by
    dsimp only [F,G,c]
    rw [← ENNReal.ofReal_add
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _))
      (mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (Real.exp_nonneg _)),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg (by norm_num) _), ← add_mul, ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hpow _ _) (Real.exp_nonneg _))
  change (∫⁻ p, ENNReal.ofReal (|f p.1 p.2 + g p.1 p.2|^q * W p) ∂μ) ≤
    c * ((∫⁻ p, F p ∂μ) + (∫⁻ p, G p ∂μ))
  refine (lintegral_mono hp).trans_eq ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,lintegral_add_left hFm]

/-- First weighted bound of the occupation test: the test function
itself has weighted norm at most a constant times the shell volume. -/
theorem occ_value_star_bound {ε c σ lam0 r0 K0 C1 : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hc : 0 < c) (hσ : 0 < σ) (hl0 : 0 < lam0) (hcl : 2*c*lam0 ≤ 1)
    (hr0 : 0 < r0) (hr01 : r0 ≤ 1) (hK0 : 0 < K0) (hC1 : 0 < C1) :
    ∃ C > 0, ∀ (N : ℕ), 3 ≤ N → ∀ {h lam : ℝ}, 0 < h → h ≤ 1/4 →
      lam ∈ Icc (lam0/2) lam0 →
      starIntE ε (rStarE N ε) (2*c/N) lam
        (occPsi (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h) ≤
        ENNReal.ofReal ((C*h^3)^(256/255 : ℝ)) := by
  obtain ⟨Ci,hi,hI⟩ := occ_inner_star_bound hε hc hl0 hcl
  obtain ⟨Co,ho,hO⟩ := occ_outer_star_bound hε hc hσ hl0 hcl hr0 hr01 hK0 hC1
  let C := max Ci Co
  have hC : 0 < C := hi.trans_le (le_max_left _ _)
  refine ⟨4*C,by positivity,?_⟩
  intro N hN h lam hh h4 hlam
  let F := occInnerCut h
  let G := occOuterCut (2*c/N) (K0*h) σ r0 C1 (lam0/(8*256)) h
  let q : ℝ := 256/255
  have hq : 0 < q := by norm_num [q]
  have hmono {c' : ℝ} (hc0 : 0 ≤ c') (hle : c' ≤ C) :
      ENNReal.ofReal ((c'*h^3)^q) ≤ ENNReal.ofReal ((C*h^3)^q) :=
    ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (by positivity)
      (mul_le_mul_of_nonneg_right hle (pow_nonneg hh.le _)) hq.le)
  have hi' := (hI N hN hh h4 hlam).trans (hmono hi.le (le_max_left _ _))
  have ho' := (hO N hN hh hlam).trans (hmono ho.le (le_max_right _ _))
  change starIntE ε (rStarE N ε) (2*c/N) lam (fun z u => F z u + G z u) ≤ _
  refine (occ_starIntE_add _ _ _ _ F G (occInnerCut_measurable h)).trans ?_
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
