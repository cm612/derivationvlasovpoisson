module
public import RepulsiveChaos.Restart.Shell.Pieces
public import RepulsiveChaos.Restart.Shell.Arith

@[expose] public section
namespace RepulsiveChaos
open Set Filter Topology MeasureTheory

theorem pow_pred_four {j : ℕ} (hj : 1 ≤ j) : (2:ℝ)^(j+1) = 4 * 2^(j-1) := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  rw [Nat.add_sub_cancel]; ring

theorem pow_pred_eight {j M : ℕ} (hj : 1 ≤ j) (hjM : j + 3 ≤ M) : 8 * (2:ℝ)^(j-1) ≤ 2^M := by
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j-1, by omega⟩
  rw [Nat.add_sub_cancel]
  have h1 : (2:ℝ)^(i+1+3) ≤ 2^M := pow_le_pow_right₀ (by norm_num) (by omega)
  have e : (2:ℝ)^(i+1+3) = 16 * 2^i := by ring
  rw [e] at h1
  linarith [pow_pos (by norm_num : (0:ℝ) < 2) i]

/-- Arithmetic of a dyadic piece `j` with `1 ≤ j`, `j+1 ≤ m`. -/
theorem setup_facts {δ : ℝ} {N M m : ℕ} {ε : ℝ} (hd : DyadicData δ N M m ε) {j : ℕ}
    (hj : 1 ≤ j) (hjm : j+1 ≤ m) :
    4*(2^(j-1)*ε) ≤ coreRadius δ N ∧ 2^(j-1)*ε ≤ radiusR δ N ∧ ε ≤ 2^(j-1)*ε := by
  have hε := hd.eps_pos
  have hpow1 : (1:ℝ) ≤ 2^(j-1) := one_le_pow₀ (by norm_num)
  refine ⟨?_, ?_, le_mul_of_one_le_left hε.le hpow1⟩
  · have h1 : (2:ℝ)^(j+1) ≤ 2^m := pow_le_pow_right₀ (by norm_num) hjm
    have h2 : 4*(2^(j-1)*ε) = 2^(j+1)*ε := by rw [pow_pred_four hj]; ring
    rw [h2]
    calc 2^(j+1)*ε ≤ 2^m*ε := mul_le_mul_of_nonneg_right h1 hε.le
      _ ≤ coreRadius δ N := hd.core_low
  · have hgap : m + 2 ≤ M := hd.gap
    have h8 := pow_pred_eight (M := M) hj (by omega)
    have h3 := mul_le_mul_of_nonneg_right h8 hε.le
    have hr : 0 ≤ 2^(j-1)*ε := by positivity
    have htop := hd.top
    have e8 : 8 * (2:ℝ)^(j-1) * ε = 8 * (2^(j-1)*ε) := by ring
    rw [e8] at h3
    linarith

/-- The `h`-factor `pcW · χ(|x|/R)` with its derivative bounds and support. -/
theorem h_facts {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {C : ℝ} (hC : 0 ≤ C)
    (hrad : ∀ ρ : ℝ, 0 < ρ → ContDiff ℝ 2 (fun x : Pos => χ (‖x‖/ρ)) ∧
      ∀ n : ℕ, n ≤ 2 → ∀ x : Pos, ‖iteratedFDeriv ℝ n (fun x : Pos => χ (‖x‖/ρ)) x‖ ≤ C/ρ^n)
    {ε : ℝ} (hε : 0 < ε) {j : ℕ} (hj : 1 ≤ j) {R : ℝ} (hRpos : 0 < R)
    (hR : 2^(j-1)*ε ≤ R) :
    ContDiff ℝ 2 (fun x : Pos => pcW χ ε j x * χ (‖x‖/R)) ∧
    (∀ k : ℕ, k ≤ 2 → ∀ x : Pos,
      ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε j x * χ (‖x‖/R)) x‖ ≤ 8*C*C/(2^(j-1)*ε)^k) ∧
    (∀ x : Pos, (‖x‖ < 2^(j-1)*ε ∨ 4*(2^(j-1)*ε) ≤ ‖x‖) → pcW χ ε j x * χ (‖x‖/R) = 0) ∧
    (∀ x : Pos, |pcW χ ε j x * χ (‖x‖/R)| ≤ 1) := by
  obtain ⟨hcd, hb, hz, habs⟩ := pcW_facts hχ hC hrad hε hj
  have hg := hrad R hRpos
  have hr : 0 < 2^(j-1)*ε := by positivity
  refine ⟨hcd.mul hg.1, ?_, ?_, ?_⟩
  · intro k hk x
    have hP := real_prod_bounds (f := fun x : Pos => pcW χ ε j x) (g := fun x : Pos => χ (‖x‖/R))
      hr (by linarith [hC]) hC hcd hg.1 (fun k hk x => hb k hk x)
      (fun k hk x => le_trans (hg.2 k hk x) (by gcongr)) k hk x
    have h4 : (2:ℝ)^k ≤ 4 := by
      calc (2:ℝ)^k ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hk
        _ = 4 := by norm_num
    have hbnd : (2:ℝ)^k * (2*C) * C ≤ 8*C*C := by
      nlinarith [mul_nonneg hC hC]
    calc ‖iteratedFDeriv ℝ k (fun x : Pos => pcW χ ε j x * χ (‖x‖/R)) x‖
        ≤ 2^k * (2*C) * C / (2^(j-1)*ε)^k := hP
      _ ≤ 8*C*C/(2^(j-1)*ε)^k := by
          apply div_le_div_of_nonneg_right hbnd (pow_nonneg hr.le k)
  · intro x hx
    simp [hz x hx]
  · intro x
    rw [abs_mul]
    have hg1 : |χ (‖x‖/R)| ≤ 1 := by
      rw [abs_le]; constructor
      · linarith [hχ.range (‖x‖/R)]
      · linarith [hχ.range (‖x‖/R)]
    exact mul_le_one₀ (habs x) (abs_nonneg _) hg1

/-- The lower piece equals `(pcW·g) • (c^{σ-3} • unitInnerForce σ)` everywhere. -/
theorem nearPiece_lower_fun (χ : ℝ → ℝ) {δ σ : ℝ} {N : ℕ} {ε : ℝ} {j : ℕ}
    (hc : 0 < coreRadius δ N) (hrc4 : 4*(2^(j-1)*ε) ≤ coreRadius δ N)
    (hz : ∀ x : Pos, 4*(2^(j-1)*ε) ≤ ‖x‖ → pcW χ ε j x = 0) :
    nearPiece χ δ σ N ε j = fun x => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) •
      ((coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x) := by
  funext x
  by_cases hxc : ‖x‖ < coreRadius δ N
  · simp only [nearPiece, pcPiece]
    rw [coreForce_inner_eq hc x hxc]
  · push_neg at hxc
    have h4 : 4*(2^(j-1)*ε) ≤ ‖x‖ := le_trans hrc4 hxc
    simp only [nearPiece, pcPiece, hz x h4, zero_mul, zero_smul]

/-- (RD7) The pieces below the interface (`1 ≤ j ≤ m-1`, radius `r_j = 2^{j-1} ε`) are valid
non-crossing shells. -/
theorem lower_piece_valid {χ : ℝ → ℝ} (hχ : RadialCutoff χ) (δ σ : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (M m : ℕ) (ε : ℝ), DyadicData δ N M m ε →
      ∀ j : ℕ, 1 ≤ j → j + 1 ≤ m →
        (⟨(2:ℝ)^(j-1)*ε, nearPiece χ δ σ N ε j, false⟩ : RestartShell).Valid δ σ N C := by
  obtain ⟨Cχ, hCχ, hrad⟩ := radial_profile_bounds hχ
  obtain ⟨CF, hCF, hbF⟩ := homog_bound_unif (p := 1-σ) (unitInner_contDiffOn σ) (unitInner_homog σ)
  have hσ1 : σ < 1 := by linarith
  have hsq : 0 ≤ Cχ^2 * CF := mul_nonneg (sq_nonneg Cχ) hCF.le
  have hCbig : CF ≤ 128*Cχ^2*CF + CF + 1 := by nlinarith
  have hCpos : 0 < 128*Cχ^2*CF + CF + 1 := by nlinarith
  refine ⟨128*Cχ^2*CF + CF + 1, hCpos, 2, fun N hN M m ε hd j hj hjm => ?_⟩
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hc : 0 < coreRadius δ N := Real.rpow_pos_of_pos hNpos _
  have hRpos : 0 < radiusR δ N := Real.rpow_pos_of_pos hNpos _
  have hε := hd.eps_pos
  obtain ⟨hrc4, hrR, hεr⟩ := setup_facts hd hj hjm
  have hr : 0 < (2:ℝ)^(j-1)*ε := mul_pos (by positivity) hε
  have hrc : (2:ℝ)^(j-1)*ε ≤ coreRadius δ N := by linarith
  have hrclt : (2:ℝ)^(j-1)*ε < coreRadius δ N := by linarith
  obtain ⟨hHcd, hHb, hHs⟩ := H_in_facts (σ := σ) (c := coreRadius δ N)
    (r := (2:ℝ)^(j-1)*ε) (CF := CF) hσ hσ1 hc hr hrc hCF (fun k hk x hx => hbF k hk x hx)
  obtain ⟨hhcd, hhb, hhz, hhabs⟩ := h_facts hχ hCχ.le hrad hε hj hRpos hrR
  obtain ⟨hpcd, hpcb, hpcz, hpcabs⟩ := pcW_facts hχ hCχ.le hrad hε hj
  have hpcz' : ∀ x : Pos, 4*(2^(j-1)*ε) ≤ ‖x‖ → pcW χ ε j x = 0 := fun x hx => hpcz x (Or.inr hx)
  have hGdef := nearPiece_lower_fun χ (δ := δ) (σ := σ) (N := N) (ε := ε) (j := j) hc hrc4 hpcz'
  have hA : 0 ≤ 8*Cχ*Cχ := mul_nonneg (mul_nonneg (by norm_num) hCχ.le) hCχ.le
  have hK : 0 ≤ 4*CF*(coreRadius δ N)^(-2:ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) hCF.le) (Real.rpow_nonneg hc.le _)
  have hh0 : ∀ x : Pos, (‖x‖ < (2:ℝ)^(j-1)*ε ∨ 4*((2:ℝ)^(j-1)*ε) < ‖x‖) →
      pcW χ ε j x * χ (‖x‖/radiusR δ N) = 0 :=
    fun x hx => hhz x (hx.elim (fun h => Or.inl h) (fun h => Or.inr h.le))
  obtain ⟨hGraw, hGb⟩ := piece_smul_bounds (h := fun x : Pos => pcW χ ε j x * χ (‖x‖/radiusR δ N))
    (H := fun x : Pos => (coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x) (r := (2:ℝ)^(j-1)*ε)
    (A := 8*Cχ*Cχ) (K := 4*CF*(coreRadius δ N)^(-2:ℝ)) hr hA hK hhcd hhb hh0 hHcd hHb
  have hGC : ContDiff ℝ 2 (nearPiece χ δ σ N ε j) := by
    rw [hGdef]; exact hGraw
  have hpneg : ∀ y : Pos, pcW χ ε j (-y) = pcW χ ε j y := fun y => by
    simp [pcW, pcCut, norm_neg]
  unfold RestartShell.Valid
  dsimp only
  refine ⟨hr, hrR, le_trans hd.eps_low hεr, hGC.continuous, ?_, ?_, ?_, ?_, ?_, hGC.contDiffOn,
    fun _ => hGC, ?_, ?_⟩
  · intro x
    rw [hGdef]
    simp only [norm_neg, hpneg, unitInnerForce, smul_neg]
  · intro x hx
    rw [hGdef]
    simp [hpcz' x hx.le]
  · intro x
    rw [hGdef]
    by_cases hx : ‖x‖ < (2:ℝ)^(j-1)*ε ∨ 4*((2:ℝ)^(j-1)*ε) ≤ ‖x‖
    · simp only [hhz x hx, zero_smul, norm_zero]
      exact div_nonneg hCpos.le (sq_nonneg _)
    · push_neg at hx
      have hxc : ‖x‖ ≤ coreRadius δ N := by linarith [hx.2]
      simp only []
      rw [norm_smul, Real.norm_eq_abs]
      calc |pcW χ ε j x * χ (‖x‖/radiusR δ N)| * ‖(coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x‖
          ≤ 1 * (CF * (coreRadius δ N)^(-2:ℝ)) := mul_le_mul (hhabs x) (hHs x hxc) (norm_nonneg _) zero_le_one
        _ = CF * (coreRadius δ N)^(-2:ℝ) := one_mul _
        _ ≤ (128*Cχ^2*CF + CF + 1) / (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2 := by
          rw [max_eq_right hrc, shell_rpow_neg_two hc, div_eq_mul_inv]
          exact mul_le_mul_of_nonneg_right hCbig (inv_nonneg.mpr (sq_nonneg _))
  · exact iff_of_false Bool.false_ne_true (ne_of_lt hrclt)
  · intro x hx
    rw [hGdef]
    simp [hhz x (Or.inl (by linarith))]
  · intro x _ _ n hn
    rw [hGdef]
    refine le_trans (hGb n hn x) ?_
    have h4 : (2:ℝ)^n ≤ 4 := by
      calc (2:ℝ)^n ≤ 2^2 := pow_le_pow_right₀ (by norm_num) hn
        _ = 4 := by norm_num
    rw [max_eq_right hrc, shell_rpow_neg_two hc]
    have key : (2:ℝ)^n*(8*Cχ*Cχ)*(4*CF*((coreRadius δ N)^2)⁻¹)/((2:ℝ)^(j-1)*ε)^n
        = ((2:ℝ)^n*(32*Cχ*Cχ*CF))/(((2:ℝ)^(j-1)*ε)^n * (coreRadius δ N)^2) := by
      field_simp
      ring
    rw [key]
    apply div_le_div_of_nonneg_right _ (mul_nonneg (pow_nonneg hr.le n) (sq_nonneg _))
    nlinarith [mul_nonneg hsq (by norm_num : (0:ℝ) ≤ 32)]
  · intro x y
    have hG' : ∀ z : Pos, ‖fderiv ℝ (fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) •
        ((coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x)) z‖ ≤
        2^1*(8*Cχ*Cχ)*(4*CF*(coreRadius δ N)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1 := by
      intro z
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ)]
      exact hGb 1 (by norm_num) z
    have hLip := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun x : Pos =>
        (pcW χ ε j x * χ (‖x‖/radiusR δ N)) • ((coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x))
      (s := Set.univ) (fun z _ => (hGraw.differentiable (by norm_num)) z) (fun z _ => hG' z)
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
    have hB : 2^1*(8*Cχ*Cχ)*(4*CF*(coreRadius δ N)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1
        ≤ (128*Cχ^2*CF + CF + 1)/(((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2) := by
      rw [max_eq_right hrc, shell_rpow_neg_two hc]
      have key : (2:ℝ)^1*(8*Cχ*Cχ)*(4*CF*((coreRadius δ N)^2)⁻¹)/((2:ℝ)^(j-1)*ε)^1
          = (64*Cχ*Cχ*CF)/(((2:ℝ)^(j-1)*ε) * (coreRadius δ N)^2) := by
        field_simp
        ring
      rw [key]
      apply div_le_div_of_nonneg_right _ (mul_nonneg hr.le (sq_nonneg _))
      nlinarith
    rw [hGdef]
    calc ‖(fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) •
          ((coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x)) x -
          (fun x : Pos => (pcW χ ε j x * χ (‖x‖/radiusR δ N)) •
          ((coreRadius δ N)^(σ-3:ℝ) • unitInnerForce σ x)) y‖
        ≤ 2^1*(8*Cχ*Cχ)*(4*CF*(coreRadius δ N)^(-2:ℝ))/((2:ℝ)^(j-1)*ε)^1 * ‖x - y‖ := by
          exact hLip
      _ ≤ (128*Cχ^2*CF + CF + 1)/(((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2)
            * ‖x - y‖ := mul_le_mul_of_nonneg_right hB (norm_nonneg _)
      _ = (128*Cχ^2*CF + CF + 1) * ‖x - y‖ /
            (((2:ℝ)^(j-1)*ε) * (max ((2:ℝ)^(j-1)*ε) (coreRadius δ N))^2) := by ring

end RepulsiveChaos
