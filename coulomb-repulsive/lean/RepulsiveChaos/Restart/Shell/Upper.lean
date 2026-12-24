module
public import RepulsiveChaos.Restart.Shell.Lower

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

/-- Above the interface the piece equals `(pcW·g) • unitOuterForce` everywhere. -/
theorem nearPiece_upper_fun (χ : ℝ → ℝ) {δ σ : ℝ} {N : ℕ} {ε : ℝ} {j : ℕ}
    (hcr : coreRadius δ N < 2^(j-1)*ε)
    (hz : ∀ x : Pos, ‖x‖ < 2^(j-1)*ε → pcW χ ε j x = 0) :
    nearPiece χ δ σ N ε j = fun x => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) • unitOuterForce x := by
  funext x
  by_cases hxc : ‖x‖ < coreRadius δ N
  · have hxr : ‖x‖ < 2^(j-1)*ε := lt_trans hxc hcr
    simp only [nearPiece, pcPiece, hz x hxr, zero_mul, zero_smul]
  · push_neg at hxc
    simp only [nearPiece, pcPiece]
    rw [coreForce_outer_eq x hxc]

/-- (RD8) The pieces above the interface (`m+2 ≤ j ≤ M`) are valid non-crossing shells. -/
theorem upper_piece_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      ∀ j : ℕ, m + 2 ≤ j → j ≤ M →
        (⟨(2:ℝ)^(j-1)*ε, nearPiece χ δ σ N ε j, false⟩ : RestartShell).Valid δ σ N C := by
  obtain ⟨Cχ, hCχ, hrad⟩ := radial_profile_bounds hχ
  obtain ⟨CG, hCG, hbG⟩ := homog_bound_unif (p := -2) unitOuter_contDiffOn unitOuter_homog
  have hsq : 0 ≤ Cχ^2 * CG := mul_nonneg (sq_nonneg Cχ) hCG.le
  have hCbig : CG ≤ 32*Cχ^2*CG + CG + 1 := by nlinarith
  have hCpos : 0 < 32*Cχ^2*CG + CG + 1 := by nlinarith
  refine ⟨32*Cχ^2*CG + CG + 1, hCpos, 2, fun N hN M m ε hd j hjm hjM => ?_⟩
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hRpos : 0 < radiusR δ N := Real.rpow_pos_of_pos hNpos _
  have hε := hd.eps_pos
  have hj : 1 ≤ j := by omega
  have hgap : m + 2 ≤ M := hd.gap
  have hr : 0 < (2:ℝ)^(j-1)*ε := mul_pos (by positivity) hε
  have hcr : coreRadius δ N < (2:ℝ)^(j-1)*ε := by
    have h1 : (2:ℝ)^(m+1) ≤ 2^(j-1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 := mul_le_mul_of_nonneg_right h1 hε.le
    have h3 := hd.core_high
    linarith
  have hrR : (2:ℝ)^(j-1)*ε ≤ radiusR δ N := by
    have h2j : (2:ℝ)^j = 2 * 2^(j-1) := by
      rw [← pow_succ']; congr 1; omega
    have hjM' : (2:ℝ)^j ≤ 2^M := pow_le_pow_right₀ (by norm_num) hjM
    have h4 := mul_le_mul_of_nonneg_right hjM' hε.le
    rw [h2j] at h4
    have htop := hd.top
    linarith
  have hrc : coreRadius δ N ≤ (2:ℝ)^(j-1)*ε := hcr.le
  obtain ⟨hhcd, hhb, hhz, hhabs⟩ := h_facts hχ hCχ.le hrad hε hj hRpos hrR
  obtain ⟨hpcd, hpcb, hpcz, hpcabs⟩ := pcW_facts hχ hCχ.le hrad hε hj
  have hz' : ∀ x : Pos, ‖x‖ < (2:ℝ)^(j-1)*ε → pcW χ ε j x = 0 := fun x hx => hpcz x (Or.inl hx)
  have hG_eq := nearPiece_upper_fun χ (δ := δ) (σ := σ) (N := N) (ε := ε) (j := j) hcr hz'
  have hA : 0 ≤ 8*Cχ*Cχ := mul_nonneg (mul_nonneg (by norm_num) hCχ.le) hCχ.le
  have hK : 0 ≤ CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ) := mul_nonneg hCG.le (Real.rpow_nonneg hr.le _)
  have hHb : ∀ k : ℕ, k ≤ 2 → ∀ x : Pos, x ≠ 0 → (2:ℝ)^(j-1)*ε ≤ ‖x‖ → ‖x‖ ≤ 4*((2:ℝ)^(j-1)*ε) →
      ‖iteratedFDeriv ℝ k (unitOuterForce) x‖ ≤ CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ) / ((2:ℝ)^(j-1)*ε)^k := by
    intro k hk x hx hxr1 _
    have hF := hbG k hk x hx
    have hpw : ‖x‖^((-2:ℝ) - (k:ℝ)) ≤ ((2:ℝ)^(j-1)*ε)^((-2:ℝ) - (k:ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hr hxr1 (by linarith [(Nat.cast_nonneg k : (0:ℝ) ≤ k)])
    have hrk : ((2:ℝ)^(j-1)*ε)^((-2:ℝ) - (k:ℝ)) = ((2:ℝ)^(j-1)*ε)^(-2:ℝ) / ((2:ℝ)^(j-1)*ε)^k := by
      rw [Real.rpow_sub hr, Real.rpow_natCast]
    calc ‖iteratedFDeriv ℝ k unitOuterForce x‖ ≤ CG * ‖x‖^((-2:ℝ) - (k:ℝ)) := hF
      _ ≤ CG * (((2:ℝ)^(j-1)*ε)^((-2:ℝ) - (k:ℝ))) := mul_le_mul_of_nonneg_left hpw hCG.le
      _ = CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ) / ((2:ℝ)^(j-1)*ε)^k := by rw [hrk]; ring
  obtain ⟨hGraw, hGb⟩ := piece_smul_bounds (h := fun x : Pos => pcW χ ε j x * χ (‖x‖/radiusR δ N))
    (H := unitOuterForce) (r := (2:ℝ)^(j-1)*ε) (A := 8*Cχ*Cχ) (K := CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ))
    hr hA hK hhcd hhb
    (fun x hx => hhz x (hx.elim (fun h => Or.inl h) (fun h => Or.inr h.le)))
    unitOuter_contDiffOn hHb
  have hGC : ContDiff ℝ 2 (nearPiece χ δ σ N ε j) := by
    rw [hG_eq]; exact hGraw
  unfold RestartShell.Valid
  dsimp only
  refine ⟨hr, hrR, ?_, hGC.continuous, ?_, ?_, ?_, ?_, ?_, hGC.contDiffOn,
    fun _ => hGC, ?_, ?_⟩
  · have := hd.eps_low
    have hε' : ε ≤ (2:ℝ)^(j-1)*ε := le_mul_of_one_le_left hε.le (one_le_pow₀ (by norm_num))
    linarith
  · have hpneg : ∀ y : Pos, pcW χ ε j (-y) = pcW χ ε j y := fun y => by
      simp [pcW, pcCut, norm_neg]
    intro x
    rw [hG_eq]
    simp only [norm_neg, hpneg, unitOuterForce, smul_neg]
  · intro x hx
    rw [hG_eq]
    simp [hhz x (Or.inr hx.le)]
  · intro x
    rw [hG_eq]
    by_cases hx : ‖x‖ < (2:ℝ)^(j-1)*ε ∨ 4*((2:ℝ)^(j-1)*ε) ≤ ‖x‖
    · simp only [hhz x hx, zero_smul, norm_zero]
      exact div_nonneg hCpos.le (sq_nonneg _)
    · push_neg at hx
      have hxr : (2:ℝ)^(j-1)*ε ≤ ‖x‖ := hx.1
      have hx0 : x ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le hr hxr)
      simp only []
      rw [norm_smul, Real.norm_eq_abs]
      have hF := hbG 0 (by norm_num) x hx0
      simp only [norm_iteratedFDeriv_zero, Nat.cast_zero, sub_zero] at hF
      have hpw : ‖x‖^(-2:ℝ) ≤ ((2:ℝ)^(j-1)*ε)^(-2:ℝ) :=
        Real.rpow_le_rpow_of_nonpos hr hxr (by norm_num)
      calc |pcW χ ε j x * χ (‖x‖/radiusR δ N)| * ‖unitOuterForce x‖
          ≤ 1 * (CG * ((2:ℝ)^(j-1)*ε)^(-2:ℝ)) :=
            mul_le_mul (hhabs x) (le_trans hF (mul_le_mul_of_nonneg_left hpw hCG.le)) (norm_nonneg _) zero_le_one
        _ = CG * ((2:ℝ)^(j-1)*ε)^(-2:ℝ) := one_mul _
        _ ≤ (32*Cχ^2*CG + CG + 1) / (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2 := by
          rw [max_eq_left hrc, shell_rpow_neg_two hr, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right (by nlinarith) (inv_nonneg.mpr (sq_nonneg _))
  · exact iff_of_false Bool.false_ne_true (ne_of_gt hcr)
  · intro x hx
    rw [hG_eq]
    simp [hhz x (Or.inl (by linarith))]
  · intro x _ _ n hn
    rw [hG_eq]
    refine le_trans (hGb n hn x) ?_
    have h4 : (2:ℝ)^n ≤ 4 := by
      calc (2:ℝ)^n ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hn
        _ = 4 := by norm_num
    rw [max_eq_left hrc, shell_rpow_neg_two hr]
    have key : (2:ℝ)^n*(8*Cχ*Cχ)*(CG*(((2:ℝ)^(j-1)*ε)^2)⁻¹)/((2:ℝ)^(j-1)*ε)^n
        = ((2:ℝ)^n*(8*Cχ*Cχ*CG))/(((2:ℝ)^(j-1)*ε)^n * ((2:ℝ)^(j-1)*ε)^2) := by
      field_simp
    rw [key]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg hr.le n) (sq_nonneg _))
    nlinarith [mul_nonneg hsq (by norm_num : (0:ℝ) ≤ 8)]
  · intro x y
    have hG' : ∀ z : Pos, ‖fderiv ℝ (fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) •
        unitOuterForce x) z‖ ≤
        2^1*(8*Cχ*Cχ)*(CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1 := by
      intro z
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hGb 1 (by norm_num) z
    have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x : Pos =>
        (pcW χ ε j x * χ (‖x‖/radiusR δ N)) • unitOuterForce x)
      (s := Set.univ) (fun z _ => (hGraw.differentiable (by norm_num)) z) (fun z _ => hG' z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    have hB : 2^1*(8*Cχ*Cχ)*(CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1
        ≤ (32*Cχ^2*CG + CG + 1)/(((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2) := by
      rw [max_eq_left hrc, shell_rpow_neg_two hr]
      have key : (2:ℝ)^1*(8*Cχ*Cχ)*(CG*(((2:ℝ)^(j-1)*ε)^2)⁻¹)/((2:ℝ)^(j-1)*ε)^1
          = (16*Cχ*Cχ*CG)/(((2:ℝ)^(j-1)*ε) * ((2:ℝ)^(j-1)*ε)^2) := by
        field_simp
        ring
      rw [key]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hr.le (sq_nonneg _))
      nlinarith
    rw [hG_eq]
    calc ‖(fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) • unitOuterForce x) x -
          (fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) • unitOuterForce x) y‖
        ≤ 2^1*(8*Cχ*Cχ)*(CG*((2:ℝ)^(j-1)*ε)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1 * ‖x - y‖ := hLip
      _ ≤ (32*Cχ^2*CG + CG + 1)/(((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2)
            * ‖x - y‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = (32*Cχ^2*CG + CG + 1) * ‖x - y‖ /
            (((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2) := by ring

end RepulsiveChaos
