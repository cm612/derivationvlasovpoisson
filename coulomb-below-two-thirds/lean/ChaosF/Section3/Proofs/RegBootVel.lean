module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section3.Proofs.RegBootOwn

/-! # Part F, Section 3: velocity identities and the far-field estimate for the bootstrap step (prefix `rbv_`)

The velocity of a label is the integral of its force, and the reference velocity is the integral of the mean field
along the reference flow; `E` is jointly continuous along the flow (`reference_clamped_field`). `rbv_far` bounds the
far-force error of `ForceTests` by `3 sc(ed0 - 100η)`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ} {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ}

lemma rbv_eta_pos : 0 < eta := rb_eta_pos

lemma rbv_logpow (m : ℕ) (hm : 1 ≤ m) (d : ℝ) (hd : 0 < d) :
    ∃ M : ℝ, 0 < M ∧ ∀ n : ℕ, 1 ≤ n → logScale n ^ m ≤ M * sc d n := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨2 ^ d / (d / m) ^ m, by positivity, fun n hn => ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hx : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
  have hL0 : 0 ≤ Real.log (2 * (n : ℝ)) := Real.log_nonneg (by linarith)
  have hL : Real.log (2 * (n : ℝ)) ≤ (2 * (n : ℝ)) ^ (d / m) / (d / m) :=
    Real.log_le_rpow_div hx (by positivity)
  have hpow : ((2 * (n : ℝ)) ^ (d / m)) ^ m = (2 * (n : ℝ)) ^ d := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
    congr 1
    field_simp
  have hmul : (2 * (n : ℝ)) ^ d = 2 ^ d * sc d n := by
    unfold sc
    rw [Real.mul_rpow (by norm_num) (by positivity)]
  show Real.log (2 * (n : ℝ)) ^ m ≤ 2 ^ d / (d / m) ^ m * sc d n
  calc Real.log (2 * (n : ℝ)) ^ m ≤ ((2 * (n : ℝ)) ^ (d / m) / (d / m)) ^ m :=
        pow_le_pow_left₀ hL0 hL m
    _ = ((2 * (n : ℝ)) ^ (d / m)) ^ m / (d / m) ^ m := div_pow _ _ _
    _ = 2 ^ d * sc d n / (d / m) ^ m := by rw [hpow, hmul]
    _ = 2 ^ d / (d / m) ^ m * sc d n := by ring

/-- For `n ≥ 2` the logarithm is at least one. -/
lemma rbv_logScale_ge_one {n : ℕ} (hn : 2 ≤ n) : 1 ≤ logScale n := by
  show 1 ≤ Real.log (2 * (n : ℝ))
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  rw [Real.le_log_iff_exp_le (by linarith)]
  have := Real.exp_one_lt_d9
  linarith

/-- The likelihood factor `likelihoodScale · charge / sc(eb)` is the single power `sc(ep - 1 - eb)`. -/
lemma rbv_Q (n : ℕ) (hn : 1 ≤ n) : likelihoodScale n * charge n / sc eb n = sc (ep - 1 - eb) n := by
  have hc : charge n = sc (-1) n := by
    unfold charge sc; rw [Real.rpow_neg_one]
  have hl : likelihoodScale n = sc ep n := rfl
  rw [hl, hc, div_eq_mul_inv, ← one_div, rw_inv_sc eb hn, rw_sc_split _ _ hn, rw_sc_split _ _ hn]
  congr 1

/-- The far-force error of `ForceTests` (with `t₁ = 0`, `t₂ = x ≤ 2 sc eH`) is at most `3 sc(ed0 - 100η)`. -/
lemma rbv_far (CR : ℝ) (hCR : 0 < CR) (m₁ : ℕ) : ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : ℝ, 0 ≤ x →
    x ≤ 2 * sc eH n →
    CR * logScale n ^ m₁ * (x + (n : ℝ) ^ (-10 : ℝ)) *
      (sc eb n + Real.sqrt (likelihoodScale n * charge n / sc eb n) +
        likelihoodScale n * charge n / sc eb n ^ 2) ≤ 3 * sc (ed0 - 100 * eta) n := by
  obtain ⟨M1, hM1, hL⟩ := rbv_logpow (m₁ + 1) (by omega) eta rbv_eta_pos
  have e1 : eH + eb + eta < ed0 - 100 * eta := by unfold eH eb ed0 eta; norm_num
  have e2 : eH + (ep - 1 - eb) / 2 + eta < ed0 - 100 * eta := by unfold eH eb ed0 ep eta; norm_num
  have e3 : eH + (ep - 1 - 2 * eb) + eta < ed0 - 100 * eta := by unfold eH eb ed0 ep eta; norm_num
  have hK : (0 : ℝ) ≤ 3 * CR * M1 := mul_nonneg (mul_nonneg (by norm_num) hCR.le) hM1.le
  obtain ⟨N1, h1⟩ := rg_pow_small _ _ (3 * CR * M1) 1 e1 hK one_pos
  obtain ⟨N2, h2⟩ := rg_pow_small _ _ (3 * CR * M1) 1 e2 hK one_pos
  obtain ⟨N3, h3⟩ := rg_pow_small _ _ (3 * CR * M1) 1 e3 hK one_pos
  refine ⟨max (max N1 N2) (max N3 2), fun n hn x hx0 hxH => ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hn2 : 2 ≤ n := by omega
  have hH0 : 0 ≤ sc eH n := (rs_sc_pos _ n hn1).le
  have hb0 : 0 ≤ sc eb n := (rs_sc_pos _ n hn1).le
  have hη0 : 0 ≤ sc eta n := (rs_sc_pos _ n hn1).le
  have hL1 : 1 ≤ logScale n := rbv_logScale_ge_one hn2
  have hsq : Real.sqrt (likelihoodScale n * charge n / sc eb n) = sc ((ep - 1 - eb) / 2) n := by
    rw [rbv_Q n hn1, Real.sqrt_eq_rpow]
    unfold sc
    rw [← Real.rpow_mul (by positivity)]
    congr 1
    ring
  have hsq2 : likelihoodScale n * charge n / sc eb n ^ 2 = sc (ep - 1 - 2 * eb) n := by
    rw [sq, ← div_div, rbv_Q n hn1, div_eq_mul_one_div, rw_inv_sc eb hn1, rw_sc_split _ _ hn1]
    congr 1
    ring
  have hn10 : (n : ℝ) ^ (-10 : ℝ) ≤ sc eH n := rg_sc_le (by unfold eH eta; norm_num) n hn1
  have hLpow : logScale n ^ m₁ ≤ M1 * sc eta n :=
    (pow_le_pow_right₀ hL1 (Nat.le_succ m₁)).trans (hL n hn1)
  have hx' : x + (n : ℝ) ^ (-10 : ℝ) ≤ 3 * sc eH n := by linarith
  have hx0' : 0 ≤ x + (n : ℝ) ^ (-10 : ℝ) := add_nonneg hx0 (Real.rpow_nonneg (by positivity) _)
  have hS0 : 0 ≤ sc eb n + sc ((ep - 1 - eb) / 2) n + sc (ep - 1 - 2 * eb) n :=
    add_nonneg (add_nonneg hb0 (rs_sc_pos _ n hn1).le) (rs_sc_pos _ n hn1).le
  have p1 : sc eta n * sc eH n * sc eb n = sc (eH + eb + eta) n := by
    rw [rw_sc_split _ _ hn1, rw_sc_split _ _ hn1]; congr 1; ring
  have p2 : sc eta n * sc eH n * sc ((ep - 1 - eb) / 2) n = sc (eH + (ep - 1 - eb) / 2 + eta) n := by
    rw [rw_sc_split _ _ hn1, rw_sc_split _ _ hn1]; congr 1; ring
  have p3 : sc eta n * sc eH n * sc (ep - 1 - 2 * eb) n = sc (eH + (ep - 1 - 2 * eb) + eta) n := by
    rw [rw_sc_split _ _ hn1, rw_sc_split _ _ hn1]; congr 1; ring
  rw [hsq, hsq2]
  calc CR * logScale n ^ m₁ * (x + (n : ℝ) ^ (-10 : ℝ)) *
        (sc eb n + sc ((ep - 1 - eb) / 2) n + sc (ep - 1 - 2 * eb) n)
      ≤ CR * (M1 * sc eta n) * (3 * sc eH n) * (sc eb n + sc ((ep - 1 - eb) / 2) n + sc (ep - 1 - 2 * eb) n) := by
        apply mul_le_mul_of_nonneg_right _ hS0
        apply mul_le_mul _ hx' hx0' (by positivity)
        exact mul_le_mul_of_nonneg_left hLpow hCR.le
    _ = 3 * CR * M1 * (sc eta n * sc eH n * sc eb n + sc eta n * sc eH n * sc ((ep - 1 - eb) / 2) n +
          sc eta n * sc eH n * sc (ep - 1 - 2 * eb) n) := by ring
    _ = 3 * CR * M1 * sc (eH + eb + eta) n + 3 * CR * M1 * sc (eH + (ep - 1 - eb) / 2 + eta) n +
          3 * CR * M1 * sc (eH + (ep - 1 - 2 * eb) + eta) n := by rw [p1, p2, p3]; ring
    _ ≤ 1 * sc (ed0 - 100 * eta) n + 1 * sc (ed0 - 100 * eta) n + 1 * sc (ed0 - 100 * eta) n := by
        have g1 := h1 n (le_trans (le_trans (le_max_left N1 N2) (le_max_left _ _)) hn)
        have g2 := h2 n (le_trans (le_trans (le_max_right N1 N2) (le_max_left _ _)) hn)
        have g3 := h3 n (le_trans (le_trans (le_max_left N3 2) (le_max_right _ _)) hn)
        linarith [g1, g2, g3]
    _ = 3 * sc (ed0 - 100 * eta) n := by ring

/-- The force on `j` from the other labels is continuous in time on `[0, tf]`. -/
lemma rbv_force_cont {D : Block N} (hD : D.Physical T pad f) (hN : 2 ≤ N) (j : Fin N) :
    ContinuousOn (fun u => charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)) (Icc 0 D.tf) := by
  have hsum : ContinuousOn (fun u => ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ u j).1 - (D.γ u i).1)) (Icc 0 D.tf) := by
    refine continuousOn_finsetSum _ (fun i hi => ?_)
    have hij : j ≠ i := (Finset.ne_of_mem_erase hi).symm
    intro u hu
    have hx : (D.γ u j).1 - (D.γ u i).1 ≠ 0 := sub_ne_zero.2 (phys_dist D hD u hu j i hij)
    have hdiff : ContinuousOn (fun v => (D.γ v j).1 - (D.γ v i).1) (Icc 0 D.tf) :=
      (phys_gamma D hD j).sub (phys_gamma D hD i)
    have hc := coreForce_contAt hD.cut.smooth.continuousOn (block_eps_pos D hN) hx
    exact ContinuousAt.comp_continuousWithinAt (f := fun v => (D.γ v j).1 - (D.γ v i).1) hc (hdiff u hu)
  exact ContinuousOn.smul (f := fun _ : ℝ => charge N) continuousOn_const hsum

/-- The mean field along a continuous trajectory is continuous in time (joint continuity along the reference flow). -/
lemma rbv_E_cont {t₀ tf : ℝ} (hC : BaseData T pad Cf cf f) (hstart : t₀ ∈ Icc 0 T) (htf : 0 ≤ tf)
    (hpad : tf < pad) (p : ℝ → Pos) (hp : ContinuousOn p (Icc 0 tf)) :
    ContinuousOn (fun s => E f (t₀ + s) (p s)) (Icc 0 tf) := by
  have hk : Continuous (fun s : ℝ => t₀ + max 0 (min s tf)) := by fun_prop
  have hmem : ∀ s : ℝ, t₀ + max 0 (min s tf) ∈ paddedWindow T pad := by
    intro s
    have h1 : max 0 (min s tf) ≤ tf := max_le htf (min_le_right _ _)
    have h2 : 0 ≤ max 0 (min s tf) := le_max_left _ _
    have hp0 : 0 < pad := lt_of_le_of_lt htf hpad
    exact ⟨by linarith [hstart.1], by linarith [hstart.2]⟩
  have hG := dns_reference_clamped_field hC _ hk hmem
  have hcomp : ContinuousOn (fun s => E f (t₀ + max 0 (min s tf)) (p s)) (Icc 0 tf) :=
    hG.comp_continuousOn (continuousOn_id.prodMk hp)
  refine hcomp.congr (fun s hs => ?_)
  show E f (t₀ + s) (p s) = E f (t₀ + max 0 (min s tf)) (p s)
  rw [min_eq_left hs.2, max_eq_right hs.1]

/-- The velocity of `j` is the time integral of its force. -/
lemma rbv_vel_ftc {D : Block N} (hD : D.Physical T pad f) (hN : 2 ≤ N) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    (D.γ u j).2 - (D.γ 0 j).2 = ∫ s in (0 : ℝ)..u, charge N • ∑ i ∈ Finset.univ.erase j,
      coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) := by
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hint := ContinuousOn.intervalIntegrable (μ := volume) ((rbv_force_cont hD hN j).mono hsub)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt (fun s => (D.γ s j).2)
      (charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ x j).1 - (D.γ x i).1)) x := by
    intro x hx
    have hw := hD.system.velocity j (Finset.mem_univ _) x ⟨hx.1.le, hx.2.le.trans hu.2⟩
    have hnhds : Icc 0 D.tf ∈ 𝓝 x := Icc_mem_nhds hx.1 (lt_of_lt_of_le hx.2 hu.2)
    simpa using hw.hasDerivAt hnhds
  have hcont : ContinuousOn (fun s => (D.γ s j).2) (Icc 0 u) :=
    (phys_vel D hD j).mono (Icc_subset_Icc_right hu.2)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont hderiv hint).symm

/-- The reference velocity is the time integral of the mean field at the reference position. -/
lemma rbv_bar_ftc {D : Block N} (hD : D.Physical T pad f) (hpad : D.tf < pad) (hC : BaseData T pad Cf cf f)
    (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    (D.bar u j).2 - (D.bar 0 j).2 = ∫ s in (0 : ℝ)..u, E f (D.t₀ + s) (D.bar s j).1 := by
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hEc := rbv_E_cont hC hD.start hD.range.1 hpad (fun s => (D.bar s j).1)
    (continuous_fst.comp_continuousOn (bar_contOn D hD hpad j))
  have hint := ContinuousOn.intervalIntegrable (μ := volume) (hEc.mono hsub)
  have hderiv : ∀ x ∈ Ioo (0 : ℝ) u, HasDerivAt (fun s => (D.bar s j).2) (E f (D.t₀ + x) (D.bar x j).1) x := by
    intro x hx
    exact rg_bar_snd_hasDeriv D hD hpad j ⟨hx.1.le, hx.2.le.trans hu.2⟩
  have hcont : ContinuousOn (fun s => (D.bar s j).2) (Icc 0 u) :=
    (continuous_snd.comp_continuousOn (bar_contOn D hD hpad j)).mono (Icc_subset_Icc_right hu.2)
  exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hu.1 hcont hderiv hint).symm

/-- The velocity difference from the reference is the time integral of the force minus the mean field. -/
lemma rbv_W_eq {D : Block N} (hD : D.Physical T pad f) (hpad : D.tf < pad) (hN : 2 ≤ N)
    (hC : BaseData T pad Cf cf f) (j : Fin N) {u : ℝ} (hu : u ∈ Icc 0 D.tf) :
    (D.γ u j).2 - (D.bar u j).2 = ∫ s in (0 : ℝ)..u,
      (charge N • ∑ i ∈ Finset.univ.erase j, coreForce D.ζ D.ε ((D.γ s j).1 - (D.γ s i).1) -
        E f (D.t₀ + s) (D.bar s j).1) := by
  have hsub : uIcc 0 u ⊆ Icc 0 D.tf := by
    rw [uIcc_of_le hu.1]; exact Icc_subset_Icc_right hu.2
  have hF := ContinuousOn.intervalIntegrable (μ := volume) ((rbv_force_cont hD hN j).mono hsub)
  have hEc := rbv_E_cont hC hD.start hD.range.1 hpad (fun s => (D.bar s j).1)
    (continuous_fst.comp_continuousOn (bar_contOn D hD hpad j))
  have hE := ContinuousOn.intervalIntegrable (μ := volume) (hEc.mono hsub)
  have h0 : (D.bar 0 j).2 = (D.γ 0 j).2 := by rw [rg_bar_zero D hD hpad j]
  have e1 := rbv_vel_ftc hD hN j hu
  have e2 := rbv_bar_ftc hD hpad hC j hu
  have key : (D.γ u j).2 - (D.bar u j).2 =
      ((D.γ u j).2 - (D.γ 0 j).2) - ((D.bar u j).2 - (D.bar 0 j).2) := by
    rw [h0]; abel
  rw [key, e1, e2, intervalIntegral.integral_sub hF hE]

/-- Coulomb forces are odd. -/
lemma rbv_coreForce_neg {ζ : ℝ → ℝ} {ε : ℝ} (x : Pos) : coreForce ζ ε (-x) = -coreForce ζ ε x := by
  by_cases hx : x = 0
  · subst hx; simp [coreForce]
  · rw [coreForce, coreForce, if_neg (neg_ne_zero.2 hx), if_neg hx, norm_neg, smul_neg, smul_neg]

/-- The pair force `F` is symmetric. -/
lemma rbv_F_symm (D : Block N) (u : ℝ) (i j : Fin N) : D.F u i j = D.F u j i := by
  unfold Block.F Sparse.pairF
  congr 1
  have h : (D.γ u j).1 - (D.γ u i).1 = -((D.γ u i).1 - (D.γ u j).1) := (neg_sub _ _).symm
  rw [h, rbv_coreForce_neg, norm_neg]

/-- The distance is symmetric. -/
lemma rbv_r_symm (D : Block N) (u : ℝ) (i j : Fin N) : D.r u i j = D.r u j i := by
  unfold Block.r
  exact norm_sub_rev _ _

end ChaosF.Proofs
