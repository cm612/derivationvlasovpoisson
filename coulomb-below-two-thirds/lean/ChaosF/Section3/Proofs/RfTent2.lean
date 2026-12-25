module

public import ChaosF.Section3.Proofs.RfBase

/-! # Part F, Section 3: tent lemmas for the heights (FILE RfTent2, prefix `rf_t1_`)

Continuity, bounds, window representation, Lipschitz bound, the tent of height `1`, the supremum of the admissible heights,
and the oscillation bound on the central half of a tent (used by `RfTent.lean`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 S3.Entries MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The row `L_i` is continuous on `[0,T]`. -/
lemma rf_t1_L_contOn {ζ : ℝ → ℝ} {ε T : ℝ} {γ : ℝ → Config N} (hε : 0 < ε)
    (h : Sparse.IsSystem ζ ε Finset.univ 0 T γ (fun _ _ => 0)) (A : Finset (Fin N)) (i : Fin N) :
    ContinuousOn (rf_L ε A γ i) (Icc 0 T) := by
  unfold rf_L
  refine continuousOn_finsetSum _ fun l _ => ?_
  simp only [Sparse.mu]
  have hx : ContinuousOn (fun u => ‖(γ u i).1 - (γ u l).1‖ / ε) (Icc 0 T) :=
    (((rf_pos_contOn h i).sub (rf_pos_contOn h l)).norm).div_const ε
  refine (continuousOn_const.add hx).inv₀ fun u _ => ?_
  have : 0 ≤ ‖(γ u i).1 - (γ u l).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
  show (1:ℝ) + ‖(γ u i).1 - (γ u l).1‖ / ε ≠ 0
  exact ne_of_gt (by linarith)

/-- The row `L_i` lies in `[0, card A]`. -/
lemma rf_t1_L_bound {ε : ℝ} (hε : 0 < ε) (A : Finset (Fin N)) (γ : ℝ → Config N) (i : Fin N) (u : ℝ) :
    0 ≤ rf_L ε A γ i u ∧ rf_L ε A γ i u ≤ (A.card : ℝ) := by
  unfold rf_L
  have hmu : ∀ l : Fin N, 0 ≤ Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) ∧
      Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε) ≤ 1 := by
    intro l
    have h0 : 0 ≤ ‖(γ u i).1 - (γ u l).1‖ / ε := div_nonneg (norm_nonneg _) hε.le
    unfold Sparse.mu
    constructor
    · exact inv_nonneg.2 (by linarith)
    · exact inv_le_one_of_one_le₀ (by linarith)
  constructor
  · exact Finset.sum_nonneg fun l _ => (hmu l).1
  · have h1 := Finset.sum_le_card_nsmul (A.erase i) (fun l => Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / ε)) 1
      (fun l _ => (hmu l).2)
    have h2 : ((A.erase i).card : ℝ) ≤ A.card := by exact_mod_cast Finset.card_erase_le
    simp only [nsmul_eq_mul, mul_one] at h1
    linarith

/-- The integrand of the tent is continuous when `f` is. -/
lemma rf_t1_phi_cont {τ t h : ℝ} {s : Set ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f s) :
    ContinuousOn (fun u => max 0 (h * τ - |t - u|) * f u) s := by
  have hc : Continuous fun u : ℝ => max 0 (h * τ - |t - u|) := by fun_prop
  exact hc.continuousOn.mul hf

/-- The tent integral over the window `[t - J τ, t + J τ]` (the weight is zero outside the tent). -/
lemma rf_t1_window {τ J t h : ℝ} (f : ℝ → ℝ) (hτ : 0 ≤ τ) (h0 : 0 ≤ h) (hh : h ≤ J)
    (hf : ContinuousOn f (Icc (t - J * τ) (t + J * τ))) :
    rf_tent τ h t f = ∫ u in (t - J * τ)..(t + J * τ), max 0 (h * τ - |t - u|) * f u := by
  have hhτ : h * τ ≤ J * τ := mul_le_mul_of_nonneg_right hh hτ
  have hφc := rf_t1_phi_cont (τ := τ) (t := t) (h := h) hf
  have hI : ∀ x y, t - J * τ ≤ x → x ≤ y → y ≤ t + J * τ →
      IntervalIntegrable (fun u => max 0 (h * τ - |t - u|) * f u) volume x y :=
    fun x y hx hxy hy => (hφc.mono (Icc_subset_Icc hx hy)).intervalIntegrable_of_Icc hxy
  have hap : t - J * τ ≤ t - h * τ := by linarith
  have hpq : t - h * τ ≤ t + h * τ := by linarith [mul_nonneg h0 hτ]
  have hqb : t + h * τ ≤ t + J * τ := by linarith
  have e1 : ∫ u in (t - J * τ)..(t - h * τ), max 0 (h * τ - |t - u|) * f u = 0 := by
    have : ∀ u ∈ uIcc (t - J * τ) (t - h * τ), max 0 (h * τ - |t - u|) * f u = 0 := by
      intro u hu
      rw [uIcc_of_le hap] at hu
      have hab : |t - u| = t - u := abs_of_nonneg (by linarith [hu.2, mul_nonneg h0 hτ])
      rw [hab, max_eq_left (show h * τ - (t - u) ≤ 0 by linarith [hu.2]), zero_mul]
    rw [intervalIntegral.integral_congr this]
    simp
  have e3 : ∫ u in (t + h * τ)..(t + J * τ), max 0 (h * τ - |t - u|) * f u = 0 := by
    have : ∀ u ∈ uIcc (t + h * τ) (t + J * τ), max 0 (h * τ - |t - u|) * f u = 0 := by
      intro u hu
      rw [uIcc_of_le hqb] at hu
      have hab : |t - u| = u - t := by
        rw [abs_sub_comm]; exact abs_of_nonneg (by linarith [hu.1, mul_nonneg h0 hτ])
      rw [hab, max_eq_left (show h * τ - (u - t) ≤ 0 by linarith [hu.1]), zero_mul]
    rw [intervalIntegral.integral_congr this]
    simp
  have e2 : ∫ u in (t - h * τ)..(t + h * τ), max 0 (h * τ - |t - u|) * f u =
      ∫ u in (t - h * τ)..(t + h * τ), (h * τ - |t - u|) * f u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hpq] at hu
    have hle : |t - u| ≤ h * τ := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    dsimp only
    rw [max_eq_right (show (0:ℝ) ≤ h * τ - |t - u| by linarith)]
  unfold rf_tent
  have I_ap := hI (t - J * τ) (t - h * τ) le_rfl hap (hpq.trans hqb)
  have I_pb := hI (t - h * τ) (t + J * τ) hap (hpq.trans hqb) le_rfl
  have I_pq := hI (t - h * τ) (t + h * τ) hap hpq hqb
  have I_qb := hI (t + h * τ) (t + J * τ) (hap.trans hpq) hqb le_rfl
  rw [← intervalIntegral.integral_add_adjacent_intervals I_ap I_pb,
    ← intervalIntegral.integral_add_adjacent_intervals I_pq I_qb]
  rw [e1, e2, e3, zero_add, add_zero]

/-- Lipschitz bound of the tent in its height, for a bounded continuous `f`. -/
lemma rf_t1_lip {τ J t M : ℝ} (f : ℝ → ℝ) (hτ : 0 ≤ τ) (hJ : 0 ≤ J)
    (hf : ContinuousOn f (Icc (t - J * τ) (t + J * τ)))
    (hM : ∀ u ∈ Icc (t - J * τ) (t + J * τ), |f u| ≤ M)
    {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ J) (h0' : 0 ≤ h') (hh' : h' ≤ J) :
    |rf_tent τ h t f - rf_tent τ h' t f| ≤ |h - h'| * τ * M * (2 * J * τ) := by
  have hJτ : 0 ≤ J * τ := mul_nonneg hJ hτ
  have hab : t - J * τ ≤ t + J * τ := by linarith
  have hI1 : IntervalIntegrable (fun u => max 0 (h * τ - |t - u|) * f u) volume (t - J * τ) (t + J * τ) :=
    (rf_t1_phi_cont (τ := τ) (t := t) (h := h) hf).intervalIntegrable_of_Icc hab
  have hI2 : IntervalIntegrable (fun u => max 0 (h' * τ - |t - u|) * f u) volume (t - J * τ) (t + J * τ) :=
    (rf_t1_phi_cont (τ := τ) (t := t) (h := h') hf).intervalIntegrable_of_Icc hab
  have hdiff : rf_tent τ h t f - rf_tent τ h' t f = ∫ u in (t - J * τ)..(t + J * τ),
      (max 0 (h * τ - |t - u|) * f u - max 0 (h' * τ - |t - u|) * f u) := by
    rw [rf_t1_window f hτ h0 hh hf, rf_t1_window f hτ h0' hh' hf, intervalIntegral.integral_sub hI1 hI2]
  have key : ∀ u ∈ uIoc (t - J * τ) (t + J * τ),
      ‖max 0 (h * τ - |t - u|) * f u - max 0 (h' * τ - |t - u|) * f u‖ ≤ |h - h'| * τ * M := by
    intro u hu
    rw [uIoc_of_le hab] at hu
    have hM' := hM u (Ioc_subset_Icc_self hu)
    rw [← sub_mul, Real.norm_eq_abs, abs_mul]
    have hx : |max 0 (h * τ - |t - u|) - max 0 (h' * τ - |t - u|)| ≤ |h - h'| * τ := by
      have h1 := abs_max_sub_max_le_abs (h * τ - |t - u|) (h' * τ - |t - u|) (0:ℝ)
      rw [max_comm (h * τ - |t - u|) 0, max_comm (h' * τ - |t - u|) 0] at h1
      have e : h * τ - |t - u| - (h' * τ - |t - u|) = (h - h') * τ := by ring
      rw [e, abs_mul, abs_of_nonneg hτ] at h1
      exact h1
    exact mul_le_mul hx hM' (abs_nonneg _) (mul_nonneg (abs_nonneg _) hτ)
  have hn := intervalIntegral.norm_integral_le_of_norm_le_const key
  have hbab : |(t + J * τ) - (t - J * τ)| = 2 * J * τ := by
    rw [show (t + J * τ) - (t - J * τ) = 2 * J * τ by ring]
    exact abs_of_nonneg (by linarith)
  rw [hdiff, ← Real.norm_eq_abs]
  refine hn.trans (le_of_eq ?_)
  rw [hbab]

/-- Lipschitz bound of `λ τ⁻² · tent` in the height. -/
lemma rf_t1_G_lip {τ lam J M t : ℝ} (f : ℝ → ℝ) (hτ : 0 < τ) (hlam : 0 ≤ lam) (hJ : 0 ≤ J)
    (hf : ContinuousOn f (Icc (t - J * τ) (t + J * τ)))
    (hM : ∀ u ∈ Icc (t - J * τ) (t + J * τ), |f u| ≤ M)
    {h h' : ℝ} (h0 : 0 ≤ h) (hh : h ≤ J) (h0' : 0 ≤ h') (hh' : h' ≤ J) :
    |lam / τ ^ 2 * rf_tent τ h t f - lam / τ ^ 2 * rf_tent τ h' t f| ≤ 2 * J * lam * M * |h - h'| := by
  have hτne : τ ≠ 0 := hτ.ne'
  have hτ2 : 0 < τ ^ 2 := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg (div_nonneg hlam hτ2.le)]
  calc lam / τ ^ 2 * |rf_tent τ h t f - rf_tent τ h' t f|
      ≤ lam / τ ^ 2 * (|h - h'| * τ * M * (2 * J * τ)) :=
        mul_le_mul_of_nonneg_left (rf_t1_lip f hτ.le hJ hf hM h0 hh h0' hh') (div_nonneg hlam hτ2.le)
    _ = 2 * J * lam * M * |h - h'| := by field_simp

/-- `∫_{t-τ}^{t+τ} (τ - |t-u|) du = τ²`. -/
lemma rf_t1_integral_tent (τ t : ℝ) (hτ : 0 ≤ τ) : ∫ u in (t - τ)..(t + τ), (τ - |t - u|) = τ ^ 2 := by
  have hc : Continuous fun u : ℝ => τ - |t - u| := by fun_prop
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (t - τ) t)
    (hc.intervalIntegrable t (t + τ))]
  have e1 : ∫ u in (t - τ)..t, (τ - |t - u|) = ∫ u in (t - τ)..t, (u - (t - τ)) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show t - τ ≤ t by linarith)] at hu
    dsimp only
    rw [abs_of_nonneg (by linarith [hu.2] : (0:ℝ) ≤ t - u)]
    ring
  have e2 : ∫ u in t..(t + τ), (τ - |t - u|) = ∫ u in t..(t + τ), ((t + τ) - u) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le (show t ≤ t + τ by linarith)] at hu
    dsimp only
    rw [abs_of_nonpos (by linarith [hu.1] : t - u ≤ 0)]
    ring
  have f1 : ∫ u in (t - τ)..t, (u - (t - τ)) = τ ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_sub_right (fun x : ℝ => x) (t - τ) (a := t - τ) (b := t)
    rw [show t - τ - (t - τ) = 0 by ring, show t - (t - τ) = τ by ring, integral_id] at h
    rw [h]; ring
  have f2 : ∫ u in t..(t + τ), ((t + τ) - u) = τ ^ 2 / 2 := by
    have h := intervalIntegral.integral_comp_sub_left (fun x : ℝ => x) (t + τ) (a := t) (b := t + τ)
    rw [show t + τ - (t + τ) = 0 by ring, show t + τ - t = τ by ring, integral_id] at h
    rw [h]; ring
  rw [e1, e2, f1, f2]
  ring

/-- The tent of height `1` is at most `k τ²` when `0 ≤ ...` and `|f| ≤ k`. -/
lemma rf_t1_one_le {τ t lam k : ℝ} (f : ℝ → ℝ) (hτ : 0 < τ) (hlam : 0 ≤ lam) (hk : 0 ≤ k)
    (hf : ContinuousOn f (Icc (t - τ) (t + τ))) (hb : ∀ u ∈ Icc (t - τ) (t + τ), |f u| ≤ k) :
    lam / τ ^ 2 * rf_tent τ 1 t f ≤ lam * k := by
  have hab : t - τ ≤ t + τ := by linarith
  have hX : rf_tent τ 1 t f ≤ k * τ ^ 2 := by
    have e : rf_tent τ 1 t f = ∫ u in (t - τ)..(t + τ), (τ - |t - u|) * f u := by
      unfold rf_tent
      simp only [one_mul]
    rw [e]
    have hc : Continuous fun u : ℝ => τ - |t - u| := by fun_prop
    have hI1 : IntervalIntegrable (fun u => (τ - |t - u|) * f u) volume (t - τ) (t + τ) :=
      (hc.continuousOn.mul hf).intervalIntegrable_of_Icc hab
    have hI2 : IntervalIntegrable (fun u => (τ - |t - u|) * k) volume (t - τ) (t + τ) :=
      (hc.mul continuous_const).intervalIntegrable _ _
    have hnn : ∀ u ∈ Icc (t - τ) (t + τ), 0 ≤ τ - |t - u| := fun u hu =>
      sub_nonneg.2 (abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    calc ∫ u in (t - τ)..(t + τ), (τ - |t - u|) * f u
        ≤ ∫ u in (t - τ)..(t + τ), (τ - |t - u|) * k :=
          intervalIntegral.integral_mono_on hab hI1 hI2 fun u hu =>
            mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb u hu)) (hnn u hu)
      _ = k * ∫ u in (t - τ)..(t + τ), (τ - |t - u|) := by
          rw [← intervalIntegral.integral_const_mul]
          congr 1
          ext u
          ring
      _ = k * τ ^ 2 := by rw [rf_t1_integral_tent τ t hτ.le]
  have h2 : lam / τ ^ 2 * rf_tent τ 1 t f ≤ lam / τ ^ 2 * (k * τ ^ 2) :=
    mul_le_mul_of_nonneg_left hX (div_nonneg hlam (sq_nonneg _))
  have h3 : lam / τ ^ 2 * (k * τ ^ 2) = lam * k := by
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp
  linarith

/-- Maximality: the supremum of the admissible heights in `[0,J]` is admissible, is at least `1`, and is saturated below `J`. -/
lemma rf_t1_sup {G : ℝ → ℝ} {J eta Lc : ℝ} (hJ1 : 1 ≤ J) (hLc : 0 ≤ Lc)
    (hLip : ∀ h ∈ Icc (0:ℝ) J, ∀ h' ∈ Icc (0:ℝ) J, |G h - G h'| ≤ Lc * |h - h'|) (h1 : G 1 ≤ eta) :
    1 ≤ sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) ∧ sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) ≤ J ∧
      G (sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta))) ≤ eta ∧
      (sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) < J → eta ≤ G (sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)))) := by
  have hcont : ContinuousOn G (Icc (0:ℝ) J) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hL1 : 0 < Lc + 1 := by linarith
    refine ⟨ε / (Lc + 1), div_pos hε hL1, fun {y} hy hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have h2 := hLip y hy x hx
    have h3 : (Lc + 1) * |y - x| < (Lc + 1) * (ε / (Lc + 1)) := mul_lt_mul_of_pos_left hd hL1
    have hne : Lc + 1 ≠ 0 := hL1.ne'
    have h4 : (Lc + 1) * (ε / (Lc + 1)) = ε := by field_simp
    have h5 : Lc * |y - x| ≤ (Lc + 1) * |y - x| := by nlinarith [abs_nonneg (y - x)]
    linarith
  have hne : (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)).Nonempty :=
    ⟨1, ⟨⟨zero_le_one, hJ1⟩, Set.mem_preimage.2 (Set.mem_Iic.2 h1)⟩⟩
  have hbdd : BddAbove (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) := ⟨J, fun x hx => hx.1.2⟩
  have hclosed : IsClosed (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) :=
    hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmem := hclosed.csSup_mem hne hbdd
  have hH1 : 1 ≤ sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) :=
    le_csSup hbdd ⟨⟨zero_le_one, hJ1⟩, Set.mem_preimage.2 (Set.mem_Iic.2 h1)⟩
  set H := sSup (Icc (0:ℝ) J ∩ (G ⁻¹' Iic eta)) with hHdef
  have hGH : G H ≤ eta := Set.mem_Iic.1 (Set.mem_preimage.1 hmem.2)
  refine ⟨hH1, hmem.1.2, hGH, fun hlt => ?_⟩
  by_contra hcon
  have hlt' : G H < eta := not_le.1 hcon
  have hD : 0 < eta - G H := by linarith
  have hH0 : 0 ≤ H := by linarith
  have hL1 : 0 < Lc + 1 := by linarith
  have hne1 : Lc + 1 ≠ 0 := hL1.ne'
  obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = (eta - G H) / (2 * (Lc + 1)) := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδ]; exact div_pos hD (by linarith)
  have hδL : (Lc + 1) * δ = (eta - G H) / 2 := by rw [hδ]; field_simp
  obtain ⟨h', hh'⟩ : ∃ h' : ℝ, h' = min J (H + δ) := ⟨_, rfl⟩
  have hHlt : H < h' := by rw [hh']; exact lt_min hlt (by linarith)
  have hh'le : h' ≤ H + δ := by rw [hh']; exact min_le_right _ _
  have hh'J : h' ≤ J := by rw [hh']; exact min_le_left _ _
  have hh'mem : h' ∈ Icc (0:ℝ) J := ⟨by linarith, hh'J⟩
  have hHmem : H ∈ Icc (0:ℝ) J := ⟨hH0, hmem.1.2⟩
  have hl := hLip h' hh'mem H hHmem
  have hnn : 0 ≤ h' - H := by linarith
  have hd : |h' - H| ≤ δ := by
    rw [abs_of_nonneg hnn]; linarith
  have hLcd : Lc * |h' - H| ≤ Lc * δ := mul_le_mul_of_nonneg_left hd hLc
  have hG' : G h' ≤ eta := by
    have := le_abs_self (G h' - G H)
    linarith
  have hle : h' ≤ H := le_csSup hbdd ⟨hh'mem, Set.mem_preimage.2 (Set.mem_Iic.2 hG')⟩
  linarith

/-- The arithmetic of the oscillation bound. -/
lemma rf_t1_arith {C1 Ea ev eta lam W τ J H : ℝ} (hC1 : 0 ≤ C1) (hEa : 0 ≤ Ea) (hev : 0 ≤ ev)
    (hτ : 0 < τ) (hlam : 0 < lam) (hW : 0 < W) (hH1 : 1 ≤ H) (hHJ : H ≤ J)
    (hs : 1000 * (C1 * eta) ≤ 1) (hx : (Ea * J * τ + ev) * J ≤ W / 200) :
    C1 * (lam * W / τ) * (2 * eta * τ / (lam * H)) + (Ea * (H * τ) + ev) ≤ W / (100 * H) := by
  have hH0 : 0 < H := by linarith
  have hJ0 : 0 ≤ J := by linarith
  have hτne : τ ≠ 0 := hτ.ne'
  have hlne : lam ≠ 0 := hlam.ne'
  have hHne : H ≠ 0 := hH0.ne'
  have hX : 0 ≤ W / H := div_nonneg hW.le hH0.le
  have e1 : C1 * (lam * W / τ) * (2 * eta * τ / (lam * H)) = (2 * C1 * eta) * (W / H) := by
    field_simp
  have e2 : W / (100 * H) = (1 / 100) * (W / H) := by
    field_simp
  have hHτ : H * τ ≤ J * τ := mul_le_mul_of_nonneg_right hHJ hτ.le
  have hZ : Ea * (H * τ) ≤ Ea * (J * τ) := mul_le_mul_of_nonneg_left hHτ hEa
  have hZ0 : 0 ≤ Ea * J * τ + ev := add_nonneg (mul_nonneg (mul_nonneg hEa hJ0) hτ.le) hev
  have hZH : (Ea * J * τ + ev) * H ≤ W / 200 := le_trans (mul_le_mul_of_nonneg_left hHJ hZ0) hx
  have hZ' : Ea * J * τ + ev ≤ (1 / 200) * (W / H) := by
    have h := (le_div_iff₀ hH0).2 hZH
    calc Ea * J * τ + ev ≤ W / 200 / H := h
      _ = (1 / 200) * (W / H) := by ring
  have hs' : 2 * C1 * eta ≤ 1 / 500 := by linarith
  have h1 : (2 * C1 * eta) * (W / H) ≤ (1 / 500) * (W / H) := mul_le_mul_of_nonneg_right hs' hX
  rw [e1, e2]
  linarith

/-- The oscillation bound on the central half of a tent of height `H`. -/
lemma rf_t1_osc {τ lam eta H t : ℝ} (f : ℝ → ℝ) (hτ : 0 < τ) (hlam : 0 < lam) (hH : 0 < H)
    (hf0 : ∀ u, 0 ≤ f u) (hfc : ContinuousOn f (Icc (t - H * τ) (t + H * τ)))
    (htent : lam / τ ^ 2 * rf_tent τ H t f ≤ eta) :
    ∫ u in (t - H * τ / 2)..(t + H * τ / 2), f u ≤ 2 * eta * τ / (lam * H) := by
  have hτne : τ ≠ 0 := hτ.ne'
  have hHτ : 0 < H * τ := mul_pos hH hτ
  have hsub : t - H * τ / 2 ≤ t + H * τ / 2 := by linarith
  have hsub1 : t - H * τ ≤ t - H * τ / 2 := by linarith
  have hsub2 : t + H * τ / 2 ≤ t + H * τ := by linarith
  have hc : Continuous fun u : ℝ => H * τ - |t - u| := by fun_prop
  have hφc : ContinuousOn (fun u => (H * τ - |t - u|) * f u) (Icc (t - H * τ) (t + H * τ)) :=
    hc.continuousOn.mul hfc
  have hF : IntervalIntegrable (fun u => (H * τ - |t - u|) * f u) volume (t - H * τ) (t + H * τ) :=
    hφc.intervalIntegrable_of_Icc (by linarith)
  have hF' : IntervalIntegrable (fun u => (H * τ - |t - u|) * f u) volume
      (t - H * τ / 2) (t + H * τ / 2) :=
    (hφc.mono (Icc_subset_Icc hsub1 hsub2)).intervalIntegrable_of_Icc hsub
  have hfI : IntervalIntegrable f volume (t - H * τ / 2) (t + H * τ / 2) :=
    (hfc.mono (Icc_subset_Icc hsub1 hsub2)).intervalIntegrable_of_Icc hsub
  have hA : ∫ u in (t - H * τ / 2)..(t + H * τ / 2), f u ≤
      ∫ u in (t - H * τ / 2)..(t + H * τ / 2), 2 / (H * τ) * ((H * τ - |t - u|) * f u) := by
    refine intervalIntegral.integral_mono_on hsub hfI (hF'.const_mul _) ?_
    intro u hu
    have hle : |t - u| ≤ H * τ / 2 := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    have hw : 1 ≤ 2 / (H * τ) * (H * τ - |t - u|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hHτ]
      linarith
    have key := mul_le_mul_of_nonneg_right hw (hf0 u)
    calc f u = 1 * f u := (one_mul _).symm
      _ ≤ 2 / (H * τ) * (H * τ - |t - u|) * f u := key
      _ = 2 / (H * τ) * ((H * τ - |t - u|) * f u) := by ring
  have hA' : ∫ u in (t - H * τ / 2)..(t + H * τ / 2), 2 / (H * τ) * ((H * τ - |t - u|) * f u) =
      2 / (H * τ) * ∫ u in (t - H * τ / 2)..(t + H * τ / 2), (H * τ - |t - u|) * f u :=
    intervalIntegral.integral_const_mul _ _
  have hC : ∫ u in (t - H * τ / 2)..(t + H * τ / 2), (H * τ - |t - u|) * f u ≤ rf_tent τ H t f := by
    unfold rf_tent
    refine intervalIntegral.integral_mono_interval hsub1 hsub hsub2
      (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu => ?_) hF
    have hle : |t - u| ≤ H * τ := abs_le.2 ⟨by linarith [hu.2], by linarith [hu.1]⟩
    exact mul_nonneg (sub_nonneg.2 hle) (hf0 u)
  have htent' : rf_tent τ H t f ≤ eta * τ ^ 2 / lam := by
    rw [le_div_iff₀ hlam]
    have h2 := mul_le_mul_of_nonneg_right htent (sq_nonneg τ)
    have e : lam / τ ^ 2 * rf_tent τ H t f * τ ^ 2 = lam * rf_tent τ H t f := by
      field_simp
    linarith [h2, e]
  have hfin : 2 / (H * τ) * (eta * τ ^ 2 / lam) = 2 * eta * τ / (lam * H) := by
    field_simp
  calc ∫ u in (t - H * τ / 2)..(t + H * τ / 2), f u
      ≤ 2 / (H * τ) * ∫ u in (t - H * τ / 2)..(t + H * τ / 2), (H * τ - |t - u|) * f u :=
        hA.trans (le_of_eq hA')
    _ ≤ 2 / (H * τ) * rf_tent τ H t f :=
        mul_le_mul_of_nonneg_left hC (div_nonneg (by norm_num) hHτ.le)
    _ ≤ 2 / (H * τ) * (eta * τ ^ 2 / lam) :=
        mul_le_mul_of_nonneg_left htent' (div_nonneg (by norm_num) hHτ.le)
    _ = 2 * eta * τ / (lam * H) := hfin

end ChaosF.Proofs
