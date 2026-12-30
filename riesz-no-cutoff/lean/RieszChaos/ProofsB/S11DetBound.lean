module

public import RieszChaos.ProofsB.S11DetForce

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

private lemma det_variationSize_nonneg (w : Phase) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ variationSize w u := by
  unfold variationSize
  exact add_nonneg (norm_nonneg _) (div_nonneg (norm_nonneg _) hu)

lemma abs_fderiv_predictionPhi_apply_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Cψ L Cχ : ℝ}
    (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    (hCψ0 : 0 ≤ Cψ) (hL0 : 0 ≤ L)
    (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hψb : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ Cψ)
    (hψL : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖velocityScore f t z - velocityScore f t z'‖ ≤ L * phaseDist z z')
    (hsmall : signA row N + 2 * signRstar row N ≤ 1)
    (h2R : 2 * signRstar row N ≤ 1 / 2)
    (hRw : signRstar row N ≤ signW row N)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu0 : 0 < u) (hu1 : u ≤ signH row N)
    (p d : Phase × Phase) :
    |fderiv ℝ (predictionPhi α f χ row N s u) p d| ≤
      (16 * L + 2 * Cψ * ((3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)) +
          16 * L * Cχ) *
        derivFactor row N u (position p.1 - position p.2) *
        (variationSize d.1 u + variationSize d.2 u) := by
  haveI : ContinuousSMul ℝ (Phase × Phase) :=
    Prod.continuousSMul (M := ℝ) (X := Phase) (Y := Phase)
  have hsignH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hu_le_one : u ≤ 1 := le_trans hu1 hsignH1
  have htime : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1], by linarith [hs.2, hsignH1]⟩
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  have hbYpos : 0 < signA row N + ‖position p.1 - position p.2‖ := by positivity
  let Y : Pos := position p.1 - position p.2
  let W : Pos := velocity p.1 - velocity p.2
  let V : ℝ := variationSize d.1 u + variationSize d.2 u
  let k2 : ℝ := truncKernel row N 2 Y
  let k3 : ℝ := truncKernel row N 3 Y
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  let D : ℝ := derivFactor row N u Y
  have hV0 : 0 ≤ V := by
    dsimp [V]
    exact add_nonneg (det_variationSize_nonneg d.1 hu0.le)
      (det_variationSize_nonneg d.2 hu0.le)
  have hVS1 : 0 ≤ variationSize d.1 u := det_variationSize_nonneg d.1 hu0.le
  have hVS2 : 0 ≤ variationSize d.2 u := det_variationSize_nonneg d.2 hu0.le
  have hYbpos : 0 < signA row N + ‖Y‖ := by
    dsimp [Y]; positivity
  have hk2nn : 0 ≤ k2 := by
    dsimp [k2]
    unfold truncKernel
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hYbpos.le _) zero_le_one
    · exact mul_nonneg (Real.rpow_nonneg hYbpos.le _) (by norm_num)
  have hk3nn : 0 ≤ k3 := by
    dsimp [k3]
    unfold truncKernel
    split_ifs
    · exact mul_nonneg (Real.rpow_nonneg hYbpos.le _) zero_le_one
    · exact mul_nonneg (Real.rpow_nonneg hYbpos.le _) (by norm_num)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  have hD0 : 0 ≤ D := by
    dsimp [D]
    unfold derivFactor
    exact add_nonneg (mul_nonneg hu0.le hk3nn) hk2nn
  have hD_k2 : k2 ≤ D := by
    dsimp [D]
    unfold derivFactor
    have h : 0 ≤ u * truncKernel row N 3 Y := mul_nonneg hu0.le hk3nn
    dsimp [k2]
    linarith
  have hD_uk3 : u * k3 ≤ D := by
    dsimp [D]
    unfold derivFactor
    have h : 0 ≤ truncKernel row N 2 Y := hk2nn
    dsimp [k3]
    linarith
  have hFval : ‖predictionForce α χ row N Y‖ ≤ 4 * k2 := by
    dsimp [k2, Y]
    exact norm_predictionForce_le_k2 hα hχ hrow hd hN hsmall _
  have hFder : ‖fderiv ℝ (predictionForce α χ row N) Y‖ ≤ CC * k3 := by
    dsimp [CC, k3, Y]
    exact norm_fderiv_predictionForce_le_k3 hα hχ hrow hd hN h2R hCχ0 hCχ _
  have hψder : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f (s + u) z') z‖ ≤ 2 * L := by
    intro z
    exact RieszChaos.Proofs.rk_velocityScore_fderiv_bound
      (L := L) (g := fun z' : Phase => velocityScore f (s + u) z')
      (fun z z' => hψL (s + u) htime z z') hL0 z
  have hAnorm : ‖velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2‖ ≤ 2 * Cψ := by
    calc ‖velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2‖
        ≤ ‖velocityScore f (s + u) p.1‖ + ‖velocityScore f (s + u) p.2‖ := norm_sub_le _ _
      _ ≤ Cψ + Cψ := add_le_add (hψb (s + u) htime p.1) (hψb (s + u) htime p.2)
      _ = 2 * Cψ := by ring
  have hBnorm :
      ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
          fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖ ≤ 4 * L * V := by
    have hd1 : ‖d.1‖ ≤ 2 * variationSize d.1 u :=
      phase_norm_le_two_mul_variationSize hu0 hu_le_one
    have hd2 : ‖d.2‖ ≤ 2 * variationSize d.2 u :=
      phase_norm_le_two_mul_variationSize hu0 hu_le_one
    have h1 : ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1‖ ≤
        2 * L * ‖d.1‖ := by
      calc ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1‖
          ≤ ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1‖ * ‖d.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * L) * ‖d.1‖ := by
            exact mul_le_mul_of_nonneg_right (hψder p.1) (norm_nonneg _)
    have h2 : ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖ ≤
        2 * L * ‖d.2‖ := by
      calc ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖
          ≤ ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2‖ * ‖d.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * L) * ‖d.2‖ := by
            exact mul_le_mul_of_nonneg_right (hψder p.2) (norm_nonneg _)
    calc ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
            fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖
        ≤ ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1‖ +
            ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖ := norm_sub_le _ _
      _ ≤ 2 * L * ‖d.1‖ + 2 * L * ‖d.2‖ := add_le_add h1 h2
      _ ≤ 2 * L * (2 * variationSize d.1 u) + 2 * L * (2 * variationSize d.2 u) := by
            exact add_le_add
              (mul_le_mul_of_nonneg_left hd1 (by positivity))
              (mul_le_mul_of_nonneg_left hd2 (by positivity))
      _ = 4 * L * V := by dsimp [V]; ring
  have hDFd : ‖fderiv ℝ (predictionForce α χ row N) Y (position d.1 - position d.2)‖ ≤
      CC * k3 * (u * V) := by
    have hposd : ‖position d.1 - position d.2‖ ≤ u * V := by
      calc ‖position d.1 - position d.2‖
          ≤ ‖position d.1‖ + ‖position d.2‖ := norm_sub_le _ _
        _ ≤ u * variationSize d.1 u + u * variationSize d.2 u :=
            add_le_add (position_le_mul_variationSize hu0) (position_le_mul_variationSize hu0)
        _ = u * V := by dsimp [V]; ring
    calc ‖fderiv ℝ (predictionForce α χ row N) Y (position d.1 - position d.2)‖
        ≤ ‖fderiv ℝ (predictionForce α χ row N) Y‖ * ‖position d.1 - position d.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (CC * k3) * (u * V) := by
          exact mul_le_mul hFder hposd (norm_nonneg _)
            (mul_nonneg hCC0 hk3nn)
  have hGp_abs : |1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)| ≤ 1 := by
    have hmem := hχ.mem_Icc (div_nonneg (norm_nonneg (velocity p.1 - velocity p.2)) hw.le)
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hDGd :
      |fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
          (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)| ≤
        (if ‖velocity p.1 - velocity p.2‖ ≤ 2 * signW row N
          then Cχ / signW row N else 0) * V := by
    have hcut := RieszChaos.N2.norm_fderiv_cutV_le (χ := χ) hχ hCχ0 hCχ hw
      (velocity p.1 - velocity p.2)
    have hvel : ‖velocity d.1 - velocity d.2‖ ≤ V := by
      calc ‖velocity d.1 - velocity d.2‖
          ≤ ‖velocity d.1‖ + ‖velocity d.2‖ := norm_sub_le _ _
        _ ≤ variationSize d.1 u + variationSize d.2 u := by
            have hv1 : ‖velocity d.1‖ ≤ variationSize d.1 u := by
              dsimp [variationSize]
              have : 0 ≤ ‖position d.1‖ / u := div_nonneg (norm_nonneg _) hu0.le
              linarith
            have hv2 : ‖velocity d.2‖ ≤ variationSize d.2 u := by
              dsimp [variationSize]
              have : 0 ≤ ‖position d.2‖ / u := div_nonneg (norm_nonneg _) hu0.le
              linarith
            exact add_le_add hv1 hv2
        _ = V := rfl
    calc |fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
            (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)|
        = ‖(fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
            (velocity p.1 - velocity p.2)) (velocity d.1 - velocity d.2)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ ‖fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
            (velocity p.1 - velocity p.2)‖ * ‖velocity d.1 - velocity d.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (if ‖velocity p.1 - velocity p.2‖ ≤ 2 * signW row N
            then Cχ / signW row N else 0) * V := by
          refine mul_le_mul hcut hvel (norm_nonneg _) ?_
          split_ifs <;> positivity
  rw [fderiv_predictionPhi_apply_eq hbase hχ hN hrow hs hu0 hu1 p d]
  set Aexpr : Pos := velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2
  set Bexpr : Pos :=
    fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
      fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2
  set Fp : Pos := predictionForce α χ row N (position p.1 - position p.2)
  set DFd : Pos :=
    fderiv ℝ (predictionForce α χ row N) (position p.1 - position p.2)
      (position d.1 - position d.2)
  set Gp : ℝ := 1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)
  set DGd : ℝ :=
    fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
      (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)
  have hA' : ‖Aexpr‖ ≤ 2 * Cψ := by dsimp [Aexpr]; exact hAnorm
  have hB' : ‖Bexpr‖ ≤ 4 * L * V := by dsimp [Bexpr]; exact hBnorm
  have hFp : ‖Fp‖ ≤ 4 * k2 := by dsimp [Fp, Y, k2] at *; exact hFval
  have hDFd' : ‖DFd‖ ≤ CC * k3 * (u * V) := by dsimp [DFd, Y]; exact hDFd
  have hGp' : |Gp| ≤ 1 := by dsimp [Gp]; exact hGp_abs
  have hDGd' : |DGd| ≤
      (if ‖velocity p.1 - velocity p.2‖ ≤ 2 * signW row N
        then Cχ / signW row N else 0) * V := by
    dsimp [DGd]; exact hDGd
  have hT1 : |⟪Aexpr, DFd⟫_ℝ| ≤ (2 * Cψ * CC) * (u * k3) * V := by
    calc |⟪Aexpr, DFd⟫_ℝ|
        ≤ ‖Aexpr‖ * ‖DFd‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * Cψ) * (CC * k3 * (u * V)) := by
          exact mul_le_mul hA' hDFd' (norm_nonneg _) (by positivity)
      _ = (2 * Cψ * CC) * (u * k3) * V := by ring
  have hT2 : |⟪Bexpr, Fp⟫_ℝ| ≤ (16 * L * k2) * V := by
    calc |⟪Bexpr, Fp⟫_ℝ|
        ≤ ‖Bexpr‖ * ‖Fp‖ := abs_real_inner_le_norm _ _
      _ ≤ (4 * L * V) * (4 * k2) := by
          exact mul_le_mul hB' hFp (norm_nonneg _) (by positivity)
      _ = (16 * L * k2) * V := by ring
  have hinner : |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| ≤
      (2 * Cψ * CC + 16 * L) * D * V := by
    have htri : |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| ≤
        |⟪Aexpr, DFd⟫_ℝ| + |⟪Bexpr, Fp⟫_ℝ| := abs_add_le _ _
    have hsum : |⟪Aexpr, DFd⟫_ℝ| + |⟪Bexpr, Fp⟫_ℝ| ≤
        (2 * Cψ * CC + 16 * L) * D * V := by
      have hcoef1 : 0 ≤ 2 * Cψ * CC := by positivity
      have hcoef2 : 0 ≤ 16 * L := by positivity
      have hupper : (2 * Cψ * CC) * (u * k3) * V + (16 * L * k2) * V ≤
          (2 * Cψ * CC + 16 * L) * D * V := by
        have hL1 : (2 * Cψ * CC) * (u * k3) * V ≤ (2 * Cψ * CC) * (D * V) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_uk3 hV0) hcoef1
        have hL2 : (16 * L * k2) * V ≤ (16 * L) * (D * V) := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hD_k2 hV0) hcoef2
        calc (2 * Cψ * CC) * (u * k3) * V + (16 * L * k2) * V
            ≤ (2 * Cψ * CC) * (D * V) + (16 * L) * (D * V) := add_le_add hL1 hL2
          _ = (2 * Cψ * CC + 16 * L) * D * V := by ring
      linarith
    exact htri.trans hsum
  have hT3 : |⟪Aexpr, Fp⟫_ℝ| * |DGd| ≤ (16 * L * Cχ) * D * V := by
    have hinnerbound : |⟪Aexpr, Fp⟫_ℝ| ≤ ‖Aexpr‖ * ‖Fp‖ := abs_real_inner_le_norm _ _
    by_cases hW : ‖velocity p.1 - velocity p.2‖ ≤ 2 * signW row N
    · rw [if_pos hW] at hDGd'
      by_cases hY : ‖Y‖ ≤ 2 * signRstar row N
      · have hA_lip : ‖Aexpr‖ ≤ 4 * L * signW row N := by
          have hlip := hψL (s + u) htime p.1 p.2
          have hpd := phaseDist_le_norm_add p.1 p.2
          have hYeq : ‖position p.1 - position p.2‖ = ‖Y‖ := rfl
          have hWeq : ‖velocity p.1 - velocity p.2‖ = ‖W‖ := rfl
          have hYN : ‖Y‖ + ‖W‖ ≤ 4 * signW row N := by
            have h1 : ‖Y‖ ≤ 2 * signRstar row N := hY
            have h2 : ‖W‖ ≤ 2 * signW row N := by simpa [W] using hW
            have h3 : signRstar row N ≤ signW row N := hRw
            have hw0 : 0 ≤ signW row N := hw.le
            linarith
          have hA_le : ‖Aexpr‖ ≤ L * (‖Y‖ + ‖W‖) := by
            calc ‖Aexpr‖ = ‖velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2‖ := rfl
              _ ≤ L * phaseDist p.1 p.2 := hlip
              _ ≤ L * (‖position p.1 - position p.2‖ +
                    ‖velocity p.1 - velocity p.2‖) :=
                    mul_le_mul_of_nonneg_left hpd hL0
              _ = L * (‖Y‖ + ‖W‖) := by rw [hYeq, hWeq]
          calc ‖Aexpr‖ ≤ L * (‖Y‖ + ‖W‖) := hA_le
            _ ≤ L * (4 * signW row N) := mul_le_mul_of_nonneg_left hYN hL0
            _ = 4 * L * signW row N := by ring
        have hprod : |⟪Aexpr, Fp⟫_ℝ| * |DGd| ≤
            (4 * L * signW row N) * (4 * k2) * ((Cχ / signW row N) * V) := by
          calc |⟪Aexpr, Fp⟫_ℝ| * |DGd|
              ≤ (‖Aexpr‖ * ‖Fp‖) * |DGd| :=
                mul_le_mul_of_nonneg_right hinnerbound (abs_nonneg _)
            _ = ‖Aexpr‖ * ‖Fp‖ * |DGd| := by ring
            _ ≤ (4 * L * signW row N) * (4 * k2) * |DGd| := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul hA_lip hFp (norm_nonneg _) (by positivity)) (abs_nonneg _)
            _ ≤ (4 * L * signW row N) * (4 * k2) * ((Cχ / signW row N) * V) :=
                mul_le_mul_of_nonneg_left hDGd' (by positivity)
        have heq : (4 * L * signW row N) * (4 * k2) * ((Cχ / signW row N) * V) =
            (16 * L * Cχ * k2) * V := by
          field_simp [hw.ne']
          ring
        calc |⟪Aexpr, Fp⟫_ℝ| * |DGd|
            ≤ (4 * L * signW row N) * (4 * k2) * ((Cχ / signW row N) * V) := hprod
          _ = (16 * L * Cχ * k2) * V := heq
          _ ≤ (16 * L * Cχ * D) * V := by
              refine mul_le_mul_of_nonneg_right ?_ hV0
              exact mul_le_mul_of_nonneg_left hD_k2 (by positivity)
          _ = (16 * L * Cχ) * D * V := by ring
      · have hYgt : 2 * signRstar row N < ‖Y‖ := lt_of_not_ge hY
        have hk2zero : k2 = 0 := by
          dsimp [k2]
          unfold truncKernel
          rw [if_neg (by linarith : ¬ ‖Y‖ ≤ 2 * signRstar row N)]
          ring
        have hFp0 : ‖Fp‖ = 0 := by
          have := hFp
          rw [hk2zero, mul_zero] at this
          exact le_antisymm this (norm_nonneg _)
        have hprod0 : |⟪Aexpr, Fp⟫_ℝ| * |DGd| = 0 := by
          have h1 : |⟪Aexpr, Fp⟫_ℝ| = 0 := by
            have := hinnerbound
            rw [hFp0, mul_zero] at this
            exact le_antisymm this (abs_nonneg _)
          rw [h1, zero_mul]
        rw [hprod0]
        have hk3zero : k3 = 0 := by
          dsimp [k3]
          unfold truncKernel
          rw [if_neg (by linarith : ¬ ‖Y‖ ≤ 2 * signRstar row N)]
          ring
        have htk2 : truncKernel row N 2 Y = 0 := by simpa [k2] using hk2zero
        have htk3 : truncKernel row N 3 Y = 0 := by simpa [k3] using hk3zero
        have hD0eq : D = 0 := by
          dsimp [D]
          change u * truncKernel row N 3 Y + truncKernel row N 2 Y = 0
          rw [htk2, htk3]
          ring
        rw [hD0eq]
        simp
    · rw [if_neg hW] at hDGd'
      have hDGd0 : |DGd| = 0 := by
        have : |DGd| ≤ 0 := by simpa using hDGd'
        exact le_antisymm this (abs_nonneg _)
      rw [hDGd0, mul_zero]
      have hc : 0 ≤ 16 * L * Cχ := by positivity
      have hDV : 0 ≤ D * V := mul_nonneg hD0 hV0
      have hnn : 0 ≤ (16 * L * Cχ) * (D * V) := mul_nonneg hc hDV
      simpa [mul_assoc] using hnn
  calc |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp + ⟪Aexpr, Fp⟫_ℝ * DGd|
      ≤ |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp| +
          |⟪Aexpr, Fp⟫_ℝ * DGd| := abs_add_le _ _
    _ = |Gp| * |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| +
          |⟪Aexpr, Fp⟫_ℝ| * |DGd| := by
          rw [abs_mul, abs_mul]
          ring
    _ ≤ 1 * ((2 * Cψ * CC + 16 * L) * D * V) + (16 * L * Cχ) * D * V := by
          have hterm1 : |Gp| * |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| ≤
              1 * ((2 * Cψ * CC + 16 * L) * D * V) := by
            calc |Gp| * |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ|
                ≤ 1 * |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| :=
                  mul_le_mul_of_nonneg_right hGp' (abs_nonneg _)
              _ ≤ 1 * ((2 * Cψ * CC + 16 * L) * D * V) :=
                  mul_le_mul_of_nonneg_left hinner zero_le_one
          exact add_le_add hterm1 hT3
    _ ≤ (16 * L + 2 * Cψ * CC + 16 * L * Cχ) * D * V := by
          have hc : 0 ≤ 16 * L + 2 * Cψ * CC + 16 * L * Cχ := by positivity
          have hDV : 0 ≤ D * V := mul_nonneg hD0 hV0
          nlinarith
    _ = (16 * L + 2 * Cψ * ((3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)) +
          16 * L * Cχ) *
        derivFactor row N u (position p.1 - position p.2) *
        (variationSize d.1 u + variationSize d.2 u) := by
          dsimp [CC, D, Y, V]


/-! ## The deterministic estimate for `predictionLT` -/

theorem eventually_predictionLT_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
      ∀ Z : Config N,
        |predictionLT α T f χ row flow n s N i j u Z| ≤
          C * derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u) := by
  obtain ⟨Cψ, hCψ0, hψb⟩ := hbase.score_boundedLipschitz.bounded
  obtain ⟨L, hL0, hψL⟩ := hbase.score_boundedLipschitz.lipschitz
  obtain ⟨Cχ, hCχ0, hCχ⟩ := RieszChaos.N2.smoothCutoff_exists_deriv_bound hχ
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  let C : ℝ := 16 * L + 2 * Cψ * CC + 16 * L * Cχ
  have hC0 : 0 ≤ C := by
    dsimp [C]
    positivity
  refine ⟨C, hC0, ?_⟩
  filter_upwards [eventually_scale_small row hrow, eventually_signRstar_le_signW row hrow,
    eventually_ge_atTop 1] with N hscaleN hRwN hN1
  obtain ⟨hsmall, h2R⟩ := hscaleN
  intro i j hij u hu Z
  have hbound := abs_fderiv_predictionPhi_apply_le (α := α) (T := T) (f := f)
    (χ := χ) (row := row) (Cψ := Cψ) (L := L) (Cχ := Cχ)
    hbase hχ hα hrow hd hN1 hCψ0 hL0 hCχ0 hCχ hψb hψL hsmall h2R hRwN hs
    hu.1 hu.2
    (predictedPath α χ row flow.Φ n s N i j i u Z,
      predictedPath α χ row flow.Φ n s N i j j u Z)
    (testedVariation α χ row flow.Φ n s N i j i n u Z,
      testedVariation α χ row flow.Φ n s N i j j n u Z)
  simpa [predictionLT, predRelPos, C, CC] using hbound

theorem eventually_det_bound
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ}
    (hbase : BaseProfile α T f)
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    (hα : IsRieszExponent α) (hd : (row.d : ℝ) ≤ 2 - α)
    (hs : s ∈ Set.Icc (0 : ℝ) T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ u ∈ Set.Ioc (0 : ℝ) (signH row N),
      ∀ Z : Config N,
        (1 - transEta χ row N u * switchCij χ row N i j Z) *
          |predictionLT α T f χ row flow n s N i j u Z| ≤
        C * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u) := by
  obtain ⟨C, hC0, hC⟩ := eventually_predictionLT_bound hbase hχ hrow hα hd hs
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 1] with N hCN hN1
  intro i j hij u hu Z
  have hcut0 : 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z := by
    have hη := transEta_mem_Icc (χ := χ) hχ row hN1 hu.1.le
    have hCj := switchCij_mem_Icc hχ row hN1 i j Z
    nlinarith
  have hb := hCN i j hij u hu Z
  calc (1 - transEta χ row N u * switchCij χ row N i j Z) *
        |predictionLT α T f χ row flow n s N i j u Z|
      ≤ (1 - transEta χ row N u * switchCij χ row N i j Z) *
          (C * derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
            (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
              variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u)) :=
        mul_le_mul_of_nonneg_left hb hcut0
    _ = C * (1 - transEta χ row N u * switchCij χ row N i j Z) *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) *
          (variationSize (testedVariation α χ row flow.Φ n s N i j i n u Z) u +
            variationSize (testedVariation α χ row flow.Φ n s N i j j n u Z) u) := by
        ring

end RieszChaos.ProofsB.S11
