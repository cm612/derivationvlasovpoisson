module

public import RieszChaos.ProofsB.S11.GoodComplement.Crude6

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

set_option maxHeartbeats 400000 in
lemma abs_fderiv_predictionPhi_apply_crude_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hα : IsRieszExponent α) (hrow : IsSignScaleRow row)
    (hd : (row.d : ℝ) ≤ 2 - α) {N : ℕ} (hN : 1 ≤ N)
    {Cψ L Cχ : ℝ} (hCψ0 : 0 ≤ Cψ) (hψb : ∀ t ∈ profileTimeInterval T,
      ∀ z : Phase, ‖velocityScore f t z‖ ≤ Cψ)
    (hL0 : 0 ≤ L) (hψL : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖velocityScore f t z - velocityScore f t z'‖ ≤ L * phaseDist z z')
    (hCχ0 : 0 ≤ Cχ) (hCχ : ∀ r : ℝ, 0 < r → |deriv χ r| ≤ Cχ)
    (hsmall : signA row N + 2 * signRstar row N ≤ 1)
    (h2R : 2 * signRstar row N ≤ 1 / 2)
    (hRw : signRstar row N ≤ signW row N)
    {s u : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T)
    (hu0 : 0 < u) (hu1 : u ≤ signH row N)
    (p d : Phase × Phase) :
    |fderiv ℝ (predictionPhi α f χ row N s u) p d| ≤
      (2 * (2 * Cψ * ((3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)) +
          8 * L + 8 * Cψ * Cχ / signW row N)) *
        (signA row N) ^ (-(3 - (row.d : ℝ))) * (‖d.1‖ + ‖d.2‖) := by
  have hsignH1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
  have hu_le_one : u ≤ 1 := le_trans hu1 hsignH1
  have htime : s + u ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1], by linarith [hs.2, hu_le_one]⟩
  have hw : 0 < signW row N := lengthScale_pos (row.w : ℝ) hN
  have ha : 0 < signA row N := lengthScale_pos (row.a : ℝ) hN
  let Y : Pos := position p.1 - position p.2
  let V : ℝ := ‖d.1‖ + ‖d.2‖
  have hV0 : 0 ≤ V := by dsimp [V]; positivity
  let k2 : ℝ := truncKernel row N 2 Y
  let k3 : ℝ := truncKernel row N 3 Y
  have hk2nn : 0 ≤ k2 := by
    dsimp [k2]; unfold truncKernel
    split_ifs <;> positivity
  have hk3nn : 0 ≤ k3 := by
    dsimp [k3]; unfold truncKernel
    split_ifs <;> positivity
  let CC : ℝ := (3 : ℝ) ^ (3 - (row.d : ℝ)) * (4 * (2 + α) + 6 * Cχ)
  have hCC0 : 0 ≤ CC := by
    dsimp [CC]
    refine mul_nonneg (Real.rpow_nonneg (by norm_num) _) ?_
    linarith [hα.pos, hCχ0]
  let Ccut : ℝ := 2 * Cψ * CC + 8 * L + 8 * Cψ * Cχ / signW row N
  have hCcut0 : 0 ≤ Ccut := by
    dsimp [Ccut]
    have h1 : 0 ≤ 2 * Cψ * CC := by positivity
    have h2 : 0 ≤ 8 * L := by positivity
    have h3 : 0 ≤ 8 * Cψ * Cχ / signW row N := by positivity
    linarith
  let Cψ' : ℝ := Cψ
  let L' : ℝ := L
  have hAnorm : ‖velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2‖ ≤ 2 * Cψ := by
    calc ‖velocityScore f (s + u) p.1 - velocityScore f (s + u) p.2‖
        ≤ ‖velocityScore f (s + u) p.1‖ + ‖velocityScore f (s + u) p.2‖ := norm_sub_le _ _
      _ ≤ Cψ + Cψ := add_le_add (hψb (s + u) htime p.1) (hψb (s + u) htime p.2)
      _ = 2 * Cψ := by ring
  have hψder : ∀ z : Phase,
      ‖fderiv ℝ (fun z' : Phase => velocityScore f (s + u) z') z‖ ≤ 2 * L := by
    intro z
    exact RieszChaos.Proofs.rk_velocityScore_fderiv_bound
      (L := L) (g := fun z' : Phase => velocityScore f (s + u) z')
      (fun z z' => hψL (s + u) htime z z') hL0 z
  have hBnorm :
      ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
          fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖ ≤ 2 * L * V := by
    have h1 : ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1‖ ≤
        2 * L * ‖d.1‖ := by
      calc _ ≤ ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1‖ * ‖d.1‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * L) * ‖d.1‖ := mul_le_mul_of_nonneg_right (hψder p.1) (norm_nonneg _)
    have h2 : ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖ ≤
        2 * L * ‖d.2‖ := by
      calc _ ≤ ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2‖ * ‖d.2‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ ≤ (2 * L) * ‖d.2‖ := mul_le_mul_of_nonneg_right (hψder p.2) (norm_nonneg _)
    calc ‖fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.1 d.1 -
            fderiv ℝ (fun z : Phase => velocityScore f (s + u) z) p.2 d.2‖
        ≤ _ + _ := norm_sub_le _ _
      _ ≤ 2 * L * ‖d.1‖ + 2 * L * ‖d.2‖ := add_le_add h1 h2
      _ = 2 * L * V := by dsimp [V]; ring
  have hFval : ‖predictionForce α χ row N Y‖ ≤ 4 * k2 := by
    dsimp [k2, Y]
    exact norm_predictionForce_le_k2 hα hχ hrow hd hN hsmall _
  have hFder : ‖fderiv ℝ (predictionForce α χ row N) Y‖ ≤ CC * k3 := by
    dsimp [CC, k3, Y]
    exact norm_fderiv_predictionForce_le_k3 hα hχ hrow hd hN h2R hCχ0 hCχ _
  have hposd : ‖position d.1 - position d.2‖ ≤ V := by
    calc ‖position d.1 - position d.2‖
        ≤ ‖position d.1‖ + ‖position d.2‖ := norm_sub_le _ _
      _ ≤ ‖d.1‖ + ‖d.2‖ := add_le_add
          (by rw [Prod.norm_def] at *; exact le_max_left _ _)
          (by rw [Prod.norm_def] at *; exact le_max_left _ _)
      _ = V := rfl
  have hDFd : ‖fderiv ℝ (predictionForce α χ row N) Y (position d.1 - position d.2)‖ ≤
      CC * k3 * V := by
    calc _ ≤ ‖fderiv ℝ (predictionForce α χ row N) Y‖ * ‖position d.1 - position d.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (CC * k3) * V := mul_le_mul hFder hposd (norm_nonneg _) (by positivity)
  have hGp_abs : |1 - χ (‖velocity p.1 - velocity p.2‖ / signW row N)| ≤ 1 := by
    have hmem := hχ.mem_Icc (div_nonneg (norm_nonneg (velocity p.1 - velocity p.2)) hw.le)
    rw [abs_le]
    constructor <;> linarith [hmem.1, hmem.2]
  have hvel_d : ‖velocity d.1 - velocity d.2‖ ≤ V := by
    calc ‖velocity d.1 - velocity d.2‖
        ≤ ‖velocity d.1‖ + ‖velocity d.2‖ := norm_sub_le _ _
      _ ≤ ‖d.1‖ + ‖d.2‖ := add_le_add
          (by rw [Prod.norm_def] at *; exact le_max_right _ _)
          (by rw [Prod.norm_def] at *; exact le_max_right _ _)
      _ = V := rfl
  have hDGd : |fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
        (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)| ≤
      (Cχ / signW row N) * V := by
    have hcut := RieszChaos.N2.norm_fderiv_cutV_le (χ := χ) hχ hCχ0 hCχ hw
      (velocity p.1 - velocity p.2)
    have hcut' : ‖fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
        (velocity p.1 - velocity p.2)‖ ≤ Cχ / signW row N := by
      by_cases hW : ‖velocity p.1 - velocity p.2‖ ≤ 2 * signW row N
      · rw [if_pos hW] at hcut; exact hcut
      · rw [if_neg hW] at hcut
        have hnn : 0 ≤ Cχ / signW row N := by positivity
        linarith
    have hvel_eq : ‖fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
        (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)‖ =
        |fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
          (velocity p.1 - velocity p.2) (velocity d.1 - velocity d.2)| :=
      (Real.norm_eq_abs _).symm
    rw [← hvel_eq]
    calc _ ≤ ‖fderiv ℝ (fun W' : Pos => 1 - χ (‖W'‖ / signW row N))
            (velocity p.1 - velocity p.2)‖ * ‖velocity d.1 - velocity d.2‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ (Cχ / signW row N) * V :=
          mul_le_mul hcut' hvel_d (norm_nonneg _) (by positivity)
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
  have hA' : ‖Aexpr‖ ≤ 2 * Cψ := hAnorm
  have hB' : ‖Bexpr‖ ≤ 2 * L * V := hBnorm
  have hFp : ‖Fp‖ ≤ 4 * k2 := hFval
  have hDFd' : ‖DFd‖ ≤ CC * k3 * V := hDFd
  have hGp' : |Gp| ≤ 1 := hGp_abs
  have hDGd' : |DGd| ≤ (Cχ / signW row N) * V := hDGd
  have hT1 : |⟪Aexpr, DFd⟫_ℝ| ≤ (2 * Cψ * CC) * k3 * V := by
    calc |⟪Aexpr, DFd⟫_ℝ|
        ≤ ‖Aexpr‖ * ‖DFd‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * Cψ) * (CC * k3 * V) := mul_le_mul hA' hDFd' (norm_nonneg _) (by positivity)
      _ = (2 * Cψ * CC) * k3 * V := by ring
  have hT2 : |⟪Bexpr, Fp⟫_ℝ| ≤ (8 * L * k2) * V := by
    calc |⟪Bexpr, Fp⟫_ℝ|
        ≤ ‖Bexpr‖ * ‖Fp‖ := abs_real_inner_le_norm _ _
      _ ≤ (2 * L * V) * (4 * k2) := mul_le_mul hB' hFp (norm_nonneg _) (by positivity)
      _ = (8 * L * k2) * V := by ring
  have hT3 : |⟪Aexpr, Fp⟫_ℝ| * |DGd| ≤ (8 * Cψ * Cχ / signW row N * k2) * V := by
    have hinner : |⟪Aexpr, Fp⟫_ℝ| ≤ (2 * Cψ) * (4 * k2) := by
      calc |⟪Aexpr, Fp⟫_ℝ|
          ≤ ‖Aexpr‖ * ‖Fp‖ := abs_real_inner_le_norm _ _
        _ ≤ (2 * Cψ) * (4 * k2) := mul_le_mul hA' hFp (norm_nonneg _) (by positivity)
    have hmul := mul_le_mul hinner hDGd' (abs_nonneg _) (by positivity)
    calc |⟪Aexpr, Fp⟫_ℝ| * |DGd|
        ≤ ((2 * Cψ) * (4 * k2)) * ((Cχ / signW row N) * V) := hmul
      _ = (8 * Cψ * Cχ / signW row N * k2) * V := by field_simp [hw.ne']; ring
  have hinner : |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| ≤
      (2 * Cψ * CC * k3 + 8 * L * k2) * V := by
    calc |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ|
        ≤ |⟪Aexpr, DFd⟫_ℝ| + |⟪Bexpr, Fp⟫_ℝ| := abs_add_le _ _
      _ ≤ (2 * Cψ * CC) * k3 * V + (8 * L * k2) * V := add_le_add hT1 hT2
      _ = (2 * Cψ * CC * k3 + 8 * L * k2) * V := by ring
  have hprod : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp| ≤
      (2 * Cψ * CC * k3 + 8 * L * k2) * V := by
    calc |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp|
        = |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| * |Gp| := abs_mul _ _
      _ ≤ |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| * 1 :=
          mul_le_mul_of_nonneg_left hGp' (abs_nonneg _)
      _ = |⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ| := mul_one _
      _ ≤ (2 * Cψ * CC * k3 + 8 * L * k2) * V := hinner
  have hcoef : 2 * Cψ * CC * k3 + 8 * L * k2 +
      8 * Cψ * Cχ / signW row N * k2 ≤ Ccut * (k3 + k2) := by
    dsimp [Ccut]
    have hk3 : 0 ≤ k3 := hk3nn
    have hk2 : 0 ≤ k2 := hk2nn
    have hc : 0 ≤ 2 * Cψ * CC := by positivity
    have hd : 0 ≤ 8 * L := by positivity
    have he : 0 ≤ 8 * Cψ * Cχ / signW row N := by positivity
    nlinarith
  have hupper : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp +
      ⟪Aexpr, Fp⟫_ℝ * DGd| ≤ Ccut * (k3 + k2) * V := by
    have htri := abs_add_le ((⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp)
      (⟪Aexpr, Fp⟫_ℝ * DGd)
    have hsum : (2 * Cψ * CC * k3 + 8 * L * k2) * V +
        (8 * Cψ * Cχ / signW row N * k2) * V ≤ Ccut * (k3 + k2) * V := by
      calc _ = (2 * Cψ * CC * k3 + 8 * L * k2 +
              8 * Cψ * Cχ / signW row N * k2) * V := by ring
        _ ≤ Ccut * (k3 + k2) * V := mul_le_mul_of_nonneg_right hcoef hV0
    calc |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp + ⟪Aexpr, Fp⟫_ℝ * DGd|
        ≤ |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp| + |⟪Aexpr, Fp⟫_ℝ * DGd| := htri
      _ = |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp| + |⟪Aexpr, Fp⟫_ℝ| * |DGd| := by
          rw [abs_mul (⟪Aexpr, Fp⟫_ℝ) DGd]
      _ ≤ (2 * Cψ * CC * k3 + 8 * L * k2) * V +
            (8 * Cψ * Cχ / signW row N * k2) * V := add_le_add hprod hT3
      _ ≤ Ccut * (k3 + k2) * V := hsum
  have hk_bound : k3 + k2 ≤ 2 * (signA row N) ^ (-(3 - (row.d : ℝ))) := by
    have hd1 : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
    have ha1 : signA row N ≤ 1 := by
      unfold signA lengthScale
      have haexp : 0 ≤ (row.a : ℝ) := by
        rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
      exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hN) (by linarith)
    have hexp_le : 0 ≤ 3 - (row.d : ℝ) := by linarith
    have hk3 : k3 ≤ (signA row N) ^ (-(3 - (row.d : ℝ))) := by
      have htr : k3 = (signA row N + ‖Y‖) ^ (-(3 - (row.d : ℝ))) *
          (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
        dsimp [k3]
        unfold truncKernel
        rw [show -(3 : ℝ) + (row.d : ℝ) = -(3 - (row.d : ℝ)) by ring]
      rw [htr]
      split_ifs with h
      · rw [mul_one]
        refine Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right (norm_nonneg Y)) ?_
        linarith
      · rw [mul_zero]
        exact Real.rpow_nonneg ha.le _
    have hk2 : k2 ≤ (signA row N) ^ (-(2 - (row.d : ℝ))) := by
      have htr : k2 = (signA row N + ‖Y‖) ^ (-(2 - (row.d : ℝ))) *
          (if ‖Y‖ ≤ 2 * signRstar row N then (1 : ℝ) else 0) := by
        dsimp [k2]
        unfold truncKernel
        rw [show -(2 : ℝ) + (row.d : ℝ) = -(2 - (row.d : ℝ)) by ring]
      rw [htr]
      split_ifs with h
      · rw [mul_one]
        refine Real.rpow_le_rpow_of_nonpos ha (le_add_of_nonneg_right (norm_nonneg Y)) ?_
        linarith
      · rw [mul_zero]
        exact Real.rpow_nonneg ha.le _
    have hpow_le : (signA row N) ^ (-(2 - (row.d : ℝ))) ≤
        (signA row N) ^ (-(3 - (row.d : ℝ))) := by
      have hexpord : -(3 - (row.d : ℝ)) ≤ -(2 - (row.d : ℝ)) := by linarith
      exact Real.rpow_le_rpow_of_exponent_ge ha ha1 hexpord
    linarith
  have hmain : |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp +
      ⟪Aexpr, Fp⟫_ℝ * DGd| ≤ Ccut * (k3 + k2) * V := hupper
  have hCcutnonneg : 0 ≤ Ccut := hCcut0
  calc |(⟪Aexpr, DFd⟫_ℝ + ⟪Bexpr, Fp⟫_ℝ) * Gp +
        ⟪Aexpr, Fp⟫_ℝ * DGd|
      ≤ Ccut * (k3 + k2) * V := hmain
    _ ≤ Ccut * (2 * (signA row N) ^ (-(3 - (row.d : ℝ)))) * V := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hk_bound hCcutnonneg) hV0
    _ = (2 * Ccut) * (signA row N) ^ (-(3 - (row.d : ℝ))) *
          (‖d.1‖ + ‖d.2‖) := by dsimp [V]; ring

end RieszChaos.ProofsB.S11
