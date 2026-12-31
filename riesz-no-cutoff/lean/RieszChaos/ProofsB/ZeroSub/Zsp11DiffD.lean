module

public import RieszChaos.ProofsB.ZeroSub.Zsp11DiffC

/-!
# zsp_11: velocity gradient bound `‖beG D z z'‖ ≤ K' W h(z,z')`
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

theorem zsp11_sq_le {G : ℝ} (hG : 0 < G) (hG1 : G ≤ 1) :
    G ^ (-(1 / 512 : ℝ)) * G ^ (-(1 / 512 : ℝ)) ≤ G ^ (-(1 / 64 : ℝ)) := by
  rw [← Real.rpow_add hG]
  exact Real.rpow_le_rpow_of_exponent_ge hG hG1 (by norm_num)

theorem zsp11_beG_D_bound {μ : Measure RieszChaos.Phase} [IsProbabilityMeasure μ]
    {G : RieszChaos.Phase → ℝ} {Q : RieszChaos.Phase → RieszChaos.Phase → ℝ} {N : ℕ}
    {W A Cs Ca Mh Cv A0 : ℝ}
    (hN : 2 ≤ N) (hW : 0 ≤ W) (hA : 1 ≤ A) (hGA : ∀ z, G z ≤ A) (hGpos : ∀ z, 0 < G z)
    (hGC : ContDiff ℝ 1 G)
    (hQ : ContDiff ℝ 1 (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2))
    (hQi : ∀ z, Integrable (fun u => Q z u) μ) (hcent : ∀ z, ∫ z', Q z z' ∂μ = 0)
    (hgb : ∀ z z', ‖RieszChaos.Proofs.beG Q z z'‖ ≤
      W * G z ^ (-(1 / 512 : ℝ)) * G z' ^ (-(1 / 512 : ℝ)))
    (hQb : ∀ z z', |Q z z'| ≤ W * G z ^ (-(1 / 512 : ℝ)) * G z' ^ (-(1 / 512 : ℝ)))
    (hai : Integrable (fun u => G u ^ (-(1 / 512 : ℝ))) μ)
    (hCa : ∫ u, G u ^ (-(1 / 512 : ℝ)) ∂μ ≤ Ca) (hCa0 : 0 ≤ Ca)
    (hsi : Integrable (fun u => if G u < 2 / (N : ℝ) ^ 8 then G u ^ (-(1 / 512 : ℝ)) else 0) μ)
    (hS : ∫ u, (if G u < 2 / (N : ℝ) ^ 8 then G u ^ (-(1 / 512 : ℝ)) else 0) ∂μ
      ≤ Cs * ((N : ℝ) ^ 2)⁻¹)
    (hCs : 0 ≤ Cs) (hMh : ∀ y : ℝ, |deriv zsp11_h y| ≤ Mh) (hMh0 : 0 ≤ Mh) (hCv : 0 ≤ Cv)
    (hV : ∀ z : RieszChaos.Phase,
      ‖gradient (fun w : Pos => Real.log (G (z.1, w))) z.2‖ ≤ Cv * G z ^ (-(1 / 512 : ℝ)))
    (hdec : ∀ u : RieszChaos.Phase, (1 + ‖u‖) ^ (4 : ℕ) * G u ≤ A0)
    (z z' : RieszChaos.Phase) :
    ‖RieszChaos.Proofs.beG (fun p q => Q p q -
        zsp11_Qt μ (fun u => zsp11_h ((N : ℝ) ^ 8 * G u)) Q p q) z z'‖ ≤
      zsp11_K2 A Mh Cv Cs Ca * W *
        (((if G z < 2 / (N : ℝ) ^ 8 then 1 else 0) + (if G z' < 2 / (N : ℝ) ^ 8 then 1 else 0)
          + ((N : ℝ) ^ 2)⁻¹) * G z ^ (-(1 / 64 : ℝ)) * G z' ^ (-(1 / 64 : ℝ))) := by
  obtain ⟨x, v0⟩ := z
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 8 := pow_pos (by linarith) 8
  have hA0' : 0 ≤ A := by linarith
  set b : ℝ := 2 / (N : ℝ) ^ 8 with hb
  set φ : RieszChaos.Phase → ℝ := fun u => zsp11_h ((N : ℝ) ^ 8 * G u) with hφ
  have hφc : Continuous φ := zsp11_h_contDiff.continuous.comp (continuous_const.mul hGC.continuous)
  have hφ0 : ∀ u, 0 ≤ φ u := fun u => zsp11_h_nonneg _
  have hφ1 : ∀ u, φ u ≤ 1 := fun u => zsp11_h_le_one _
  have hφb : ∀ u, b ≤ G u → φ u = 1 := by
    intro u hu
    have h2 : 2 ≤ G u * (N : ℝ) ^ 8 := (div_le_iff₀ hNpos).1 hu
    show zsp11_h ((N : ℝ) ^ 8 * G u) = 1
    apply zsp11_h_eq_one
    linarith [mul_comm (G u) ((N : ℝ) ^ 8)]
  have hb1 : b ≤ 1 := by
    rw [hb, div_le_one hNpos]
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hNr 8
    norm_num at this ⊢
    linarith
  have hsn : ∀ u : RieszChaos.Phase, 0 ≤ (if G u < b then (1 : ℝ) else 0) := fun u => by
    split_ifs <;> norm_num
  have hR : ∀ u, φ u ≠ 0 → ‖u‖ ≤ A0 * (N : ℝ) ^ 8 := fun u hu =>
    zsp11_supp_R hN hGpos hdec u hu
  obtain ⟨hIC, -, -⟩ := zsp11_I_contDiff hφc hφ0 hφ1 hR hQ hQi
  have hQd : Differentiable ℝ (fun p : RieszChaos.Phase × RieszChaos.Phase => Q p.1 p.2) :=
    hQ.differentiable (by norm_num)
  have hqd : DifferentiableAt ℝ (fun v : Pos => Q (x, v) z') v0 :=
    (hQd ((x, v0), z')).comp v0
      (((differentiableAt_const x).prodMk differentiableAt_id).prodMk (differentiableAt_const z'))
  have hpd : DifferentiableAt ℝ (fun v : Pos => φ (x, v)) v0 := by
    have h1 : DifferentiableAt ℝ (fun v : Pos => (N : ℝ) ^ 8 * G (x, v)) v0 :=
      (differentiableAt_const _).mul
        ((hGC.differentiable (by norm_num) (x, v0)).comp v0
          ((differentiableAt_const x).prodMk differentiableAt_id))
    exact (zsp11_h_contDiff.differentiable (by norm_num) _).comp v0 h1
  have hid : DifferentiableAt ℝ (fun v : Pos => zsp11_I μ φ Q (x, v)) v0 :=
    (hIC.differentiable (by norm_num) (x, v0)).comp v0
      ((differentiableAt_const x).prodMk differentiableAt_id)
  have hfun : (fun v : Pos => Q (x, v) z' - zsp11_Qt μ φ Q (x, v) z') =
      (fun v : Pos => (1 - φ z' * φ (x, v)) * Q (x, v) z' + φ (x, v) * zsp11_I μ φ Q (x, v)
        + (zsp11_c μ φ Q z' - zsp11_c0 μ φ Q)) := by
    funext v
    unfold zsp11_Qt zsp11_c
    ring
  have hAd : HasFDerivAt (fun v : Pos => 1 - φ z' * φ (x, v))
      (0 - φ z' • fderiv ℝ (fun v : Pos => φ (x, v)) v0) v0 :=
    (hasFDerivAt_const (1 : ℝ) v0).sub (hpd.hasFDerivAt.const_mul (φ z'))
  have hf := ((hAd.mul hqd.hasFDerivAt).add (hpd.hasFDerivAt.mul hid.hasFDerivAt)).add_const
    (zsp11_c μ φ Q z' - zsp11_c0 μ φ Q)
  have hf' : HasFDerivAt (fun v : Pos => (1 - φ z' * φ (x, v)) * Q (x, v) z'
      + φ (x, v) * zsp11_I μ φ Q (x, v) + (zsp11_c μ φ Q z' - zsp11_c0 μ φ Q)) _ v0 := hf
  show ‖gradient (fun v : Pos => Q (x, v) z' - zsp11_Qt μ φ Q (x, v) z') v0‖ ≤ _
  rw [zsp11_norm_gradient, hfun, hf'.fderiv]
  beta_reduce
  set a1 : ℝ := G (x, v0) ^ (-(1 / 512 : ℝ)) with ha1
  set a2 : ℝ := G z' ^ (-(1 / 512 : ℝ)) with ha2
  set g1 : ℝ := G (x, v0) ^ (-(1 / 64 : ℝ)) with hg1
  set g2 : ℝ := G z' ^ (-(1 / 64 : ℝ)) with hg2
  set s1 : ℝ := if G (x, v0) < b then 1 else 0 with hs1d
  set s2 : ℝ := if G z' < b then 1 else 0 with hs2d
  have hs1_0 : 0 ≤ s1 := by rw [hs1d]; exact hsn _
  have hs2_0 : 0 ≤ s2 := by rw [hs2d]; exact hsn _
  have ha1_0 : 0 ≤ a1 := Real.rpow_nonneg (hGpos _).le _
  have ha2_0 : 0 ≤ a2 := Real.rpow_nonneg (hGpos _).le _
  have hg1_0 : 0 ≤ g1 := Real.rpow_nonneg (hGpos _).le _
  have hg2_0 : 0 ≤ g2 := Real.rpow_nonneg (hGpos _).le _
  have hε0 : 0 ≤ ((N : ℝ) ^ 2)⁻¹ := by positivity
  have hK1_0 : 0 ≤ A ^ (7 / 512 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hAh_0 : 0 ≤ A ^ (1 / 64 : ℝ) := Real.rpow_nonneg (by linarith) _
  have hpw1 : a1 ≤ A ^ (7 / 512 : ℝ) * g1 := zsp11_pw_le (hGpos _) (hGA _)
  have hpw2 : a2 ≤ A ^ (7 / 512 : ℝ) * g2 := zsp11_pw_le (hGpos z') (hGA z')
  have hone2 : 1 ≤ A ^ (1 / 64 : ℝ) * g2 := zsp11_one_le_pw hA (hGpos z') (hGA z')
  have hsq1 : s1 * (a1 * a1) ≤ s1 * g1 := by
    rw [hs1d]
    split_ifs with hlt
    · rw [one_mul, one_mul]
      exact zsp11_sq_le (hGpos _) (hlt.le.trans hb1)
    · simp
  -- the four term bounds
  have hq1 : ‖fderiv ℝ (fun v : Pos => Q (x, v) z') v0‖ ≤ W * a1 * a2 := by
    rw [← zsp11_norm_gradient]; exact hgb (x, v0) z'
  have hqv : |Q (x, v0) z'| ≤ W * a1 * a2 := hQb (x, v0) z'
  have hp_b : ‖fderiv ℝ (fun v : Pos => φ (x, v)) v0‖ ≤ 2 * Mh * Cv * a1 * s1 := by
    rw [← zsp11_norm_gradient]
    obtain ⟨hdisj, hbd⟩ := zsp11_phi_grad_facts (G2 := G) (p := 1 / 512) (C_V := Cv) (Mh := Mh)
      (M := (N : ℝ) ^ 8) hGC hGpos hMh (le_of_lt hNpos) hMh0 hCv hV (x, v0)
    by_cases hlt : G (x, v0) < b
    · rw [hs1d, if_pos hlt, mul_one]; exact hbd
    · rw [hs1d, if_neg hlt, mul_zero]
      rcases hdisj with h0 | ⟨_, h2⟩
      · have h0' : gradient (fun v : Pos => φ (x, v)) v0 = 0 := h0
        rw [h0', norm_zero]
      · exfalso
        apply hlt
        rw [hb, lt_div_iff₀ hNpos]
        linarith [mul_comm (G (x, v0)) ((N : ℝ) ^ 8)]
  have hi_b : ‖fderiv ℝ (fun v : Pos => zsp11_I μ φ Q (x, v)) v0‖ ≤
      W * a1 * (Cs * ((N : ℝ) ^ 2)⁻¹) := by
    have hd := zsp11_I_fderiv_small (μ := μ) (φ := φ) (a := fun u => G u ^ (-(1 / 512 : ℝ)))
      (G := G) (Q := Q) (W := W) (p := 1 / 512) (R := A0 * (N : ℝ) ^ 8) (by norm_num) hW hφc
      hφ0 hφ1 hR hQ hQi hcent hGC.continuous (fun u => Real.rpow_nonneg (hGpos u).le _) hai
      (fun z u => hgb z u) (x, v0) (hGpos _)
    have hint : ∫ u, (1 - φ u) * G u ^ (-(1 / 512 : ℝ)) ∂μ ≤ Cs * ((N : ℝ) ^ 2)⁻¹ := by
      have hm := integral_mono_of_nonneg
        (f := fun u => (1 - φ u) * G u ^ (-(1 / 512 : ℝ)))
        (g := fun u => if G u < b then G u ^ (-(1 / 512 : ℝ)) else 0)
        (Filter.Eventually.of_forall fun u => mul_nonneg (by linarith [hφ1 u])
          (Real.rpow_nonneg (hGpos u).le _))
        hsi
        (Filter.Eventually.of_forall fun u => by
          dsimp only
          by_cases hu : G u < b
          · rw [if_pos hu]
            exact mul_le_of_le_one_left (Real.rpow_nonneg (hGpos u).le _)
              (by linarith [hφ0 u])
          · rw [if_neg hu, hφb u (not_lt.1 hu)]
            simp)
      exact hm.trans hS
    exact hd.trans (mul_le_mul_of_nonneg_left hint (mul_nonneg hW (Real.rpow_nonneg (hGpos _).le _)))
  have hIb : |zsp11_I μ φ Q (x, v0)| ≤ W * a1 * Ca :=
    zsp11_I_bound (μ := μ) (φ := φ) (a := fun u => G u ^ (-(1 / 512 : ℝ))) (Q := Q) (W := W)
      (Ca := Ca) hW (fun u => Real.rpow_nonneg (hGpos u).le _) hai hCa
      (fun u => by rw [abs_of_nonneg (hφ0 u)]; exact hφ1 u) (fun z u => hQb z u) (x, v0)
  have hA_b : |1 - φ z' * φ (x, v0)| ≤ s2 + s1 := zsp11_one_sub_prod hφ0 hφ1 hφb z' (x, v0)
  have hT1 : ‖(1 - φ z' * φ (x, v0)) • fderiv ℝ (fun v : Pos => Q (x, v) z') v0‖ ≤
      (s2 + s1) * (W * a1 * a2) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hA_b hq1 (norm_nonneg _) (add_nonneg hs2_0 hs1_0)
  have hφ'1 : |φ z'| ≤ 1 := by rw [abs_of_nonneg (hφ0 z')]; exact hφ1 z'
  have hpp : |φ z'| * ‖fderiv ℝ (fun v : Pos => φ (x, v)) v0‖ ≤ 2 * Mh * Cv * a1 * s1 :=
    (mul_le_mul_of_nonneg_right hφ'1 (norm_nonneg _)).trans (by rw [one_mul]; exact hp_b)
  have hT2 : ‖Q (x, v0) z' • (0 - φ z' • fderiv ℝ (fun v : Pos => φ (x, v)) v0)‖ ≤
      (W * a1 * a2) * (2 * Mh * Cv * a1 * s1) := by
    rw [zero_sub, norm_smul, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact mul_le_mul hqv hpp (mul_nonneg (abs_nonneg _) (norm_nonneg _))
      (mul_nonneg (mul_nonneg hW ha1_0) ha2_0)
  have hT3 : ‖φ (x, v0) • fderiv ℝ (fun v : Pos => zsp11_I μ φ Q (x, v)) v0‖ ≤
      W * a1 * (Cs * ((N : ℝ) ^ 2)⁻¹) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hφ0 _)]
    calc φ (x, v0) * ‖fderiv ℝ (fun v : Pos => zsp11_I μ φ Q (x, v)) v0‖
        ≤ 1 * ‖fderiv ℝ (fun v : Pos => zsp11_I μ φ Q (x, v)) v0‖ :=
          mul_le_mul_of_nonneg_right (hφ1 _) (norm_nonneg _)
      _ = _ := one_mul _
      _ ≤ _ := hi_b
  have hT4 : ‖zsp11_I μ φ Q (x, v0) • fderiv ℝ (fun v : Pos => φ (x, v)) v0‖ ≤
      (W * a1 * Ca) * (2 * Mh * Cv * a1 * s1) := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hIb hp_b (norm_nonneg _) (mul_nonneg (mul_nonneg hW ha1_0) hCa0)
  -- algebra
  have hcoef : 0 ≤ 2 * Mh * Cv * W := mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMh0) hCv) hW
  have hcoef4 : 0 ≤ 2 * Mh * Cv * Ca * W :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hMh0) hCv) hCa0) hW
  have hP1 : (s2 + s1) * (W * a1 * a2) ≤ (A ^ (7 / 512 : ℝ)) ^ 2 * W * (s1 + s2) * (g1 * g2) := by
    have haa : a1 * a2 ≤ (A ^ (7 / 512 : ℝ)) ^ 2 * (g1 * g2) := by
      calc a1 * a2 ≤ (A ^ (7 / 512 : ℝ) * g1) * (A ^ (7 / 512 : ℝ) * g2) :=
            mul_le_mul hpw1 hpw2 ha2_0 (mul_nonneg hK1_0 hg1_0)
        _ = (A ^ (7 / 512 : ℝ)) ^ 2 * (g1 * g2) := by ring
    calc (s2 + s1) * (W * a1 * a2) = (s2 + s1) * (W * (a1 * a2)) := by ring
      _ ≤ (s2 + s1) * (W * ((A ^ (7 / 512 : ℝ)) ^ 2 * (g1 * g2))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left haa hW) (add_nonneg hs2_0 hs1_0)
      _ = (A ^ (7 / 512 : ℝ)) ^ 2 * W * (s1 + s2) * (g1 * g2) := by ring
  have hP2 : (W * a1 * a2) * (2 * Mh * Cv * a1 * s1) ≤
      2 * Mh * Cv * W * A ^ (7 / 512 : ℝ) * s1 * (g1 * g2) := by
    calc (W * a1 * a2) * (2 * Mh * Cv * a1 * s1)
        = (2 * Mh * Cv * W * (s1 * (a1 * a1))) * a2 := by ring
      _ ≤ (2 * Mh * Cv * W * (s1 * g1)) * (A ^ (7 / 512 : ℝ) * g2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hsq1 hcoef) hpw2 ha2_0
            (mul_nonneg hcoef (mul_nonneg hs1_0 hg1_0))
      _ = 2 * Mh * Cv * W * A ^ (7 / 512 : ℝ) * s1 * (g1 * g2) := by ring
  have hP3 : W * a1 * (Cs * ((N : ℝ) ^ 2)⁻¹) ≤
      W * A ^ (7 / 512 : ℝ) * Cs * A ^ (1 / 64 : ℝ) * ((N : ℝ) ^ 2)⁻¹ * (g1 * g2) := by
    have ha1le : a1 ≤ A ^ (7 / 512 : ℝ) * A ^ (1 / 64 : ℝ) * (g1 * g2) := by
      calc a1 ≤ A ^ (7 / 512 : ℝ) * g1 := hpw1
        _ ≤ A ^ (7 / 512 : ℝ) * ((A ^ (1 / 64 : ℝ) * g2) * g1) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hg1_0 hone2) hK1_0
        _ = A ^ (7 / 512 : ℝ) * A ^ (1 / 64 : ℝ) * (g1 * g2) := by ring
    calc W * a1 * (Cs * ((N : ℝ) ^ 2)⁻¹)
        ≤ W * (A ^ (7 / 512 : ℝ) * A ^ (1 / 64 : ℝ) * (g1 * g2)) * (Cs * ((N : ℝ) ^ 2)⁻¹) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha1le hW)
            (mul_nonneg hCs hε0)
      _ = W * A ^ (7 / 512 : ℝ) * Cs * A ^ (1 / 64 : ℝ) * ((N : ℝ) ^ 2)⁻¹ * (g1 * g2) := by ring
  have hP4 : (W * a1 * Ca) * (2 * Mh * Cv * a1 * s1) ≤
      2 * Mh * Cv * Ca * W * A ^ (1 / 64 : ℝ) * s1 * (g1 * g2) := by
    calc (W * a1 * Ca) * (2 * Mh * Cv * a1 * s1) = (2 * Mh * Cv * Ca * W) * (s1 * (a1 * a1)) := by
          ring
      _ ≤ (2 * Mh * Cv * Ca * W) * (s1 * g1) := mul_le_mul_of_nonneg_left hsq1 hcoef4
      _ ≤ (2 * Mh * Cv * Ca * W) * (s1 * ((A ^ (1 / 64 : ℝ) * g2) * g1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left hg1_0 hone2) hs1_0) hcoef4
      _ = 2 * Mh * Cv * Ca * W * A ^ (1 / 64 : ℝ) * s1 * (g1 * g2) := by ring
  have hcomb := zsp11_combo (K1 := A ^ (7 / 512 : ℝ)) (Cs := Cs) (Ah := A ^ (1 / 64 : ℝ))
    (Mh := Mh) (Cv := Cv) (Ca := Ca) (W := W) (s1 := s1) (s2 := s2) (ε := ((N : ℝ) ^ 2)⁻¹)
    (g1 := g1) (g2 := g2) hK1_0 hCs (hAh_0) hMh0 hCv hCa0 hW hs1_0 hs2_0 hε0 hg1_0 hg2_0
  refine le_trans ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) (norm_add_le _ _))) ?_
  refine le_trans (add_le_add (add_le_add hT1 hT2) (add_le_add hT3 hT4)) ?_
  unfold zsp11_K2
  linarith [hP1, hP2, hP3, hP4, hcomb]

end RieszChaos.ProofsB
