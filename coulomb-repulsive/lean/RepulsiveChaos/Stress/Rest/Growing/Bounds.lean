module

public import RepulsiveChaos.Stress.Rest.Growing.Defs
public import RepulsiveChaos.Stress.Rest.Budgets
public import RepulsiveChaos.Stress.Chord.CorrectionBudgets
public import RepulsiveChaos.Stress.Chord.Weights

/-! # Growing work: elementary bounds (blueprint `G1`, `G5`, `G6`, `G10`, `G4` in `harness/blueprint/lean/StressRest.lean`).

Upstream of `Stress/Work.lean`, which closes `growing_work_bound` from these lemmas. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter
open scoped ENNReal

/-- Projection estimate for a vector `w` and a unit-or-smaller `n` (Pythagoras). -/
theorem perp_norm_le_aux {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (w n : E)
    (hn : ‖n‖ ≤ 1) : ‖w - inner ℝ w n • n‖ ≤ ‖w‖ := by
  have h2 : ‖w - inner ℝ w n • n‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    have hn2 : ‖n‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg n]
    nlinarith [mul_nonneg (sq_nonneg (inner ℝ w n)) (by linarith : (0 : ℝ) ≤ 1 - ‖n‖ ^ 2)]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h2

/-- The unit direction has norm at most one. -/
theorem relN_norm_le_one {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) : ‖relN a t i j‖ ≤ 1 := by
  unfold relN
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (show 0 ≤ relR a t i j by exact norm_nonneg _))]
  change (relR a t i j)⁻¹ * relR a t i j ≤ 1
  by_cases h : relR a t i j = 0
  · simp [h]
  · rw [inv_mul_cancel₀ h]

/-- The transverse part of the relative velocity is not longer than the relative velocity. -/
theorem perpV_norm_le_relV {n : ℕ} (a : StressPaths n) (t : ℝ) (i j : Fin n) :
    ‖perpV a t i j‖ ≤ ‖relV a t i j‖ :=
  perp_norm_le_aux (relV a t i j) (relN a t i j) (relN_norm_le_one a t i j)

/-- `r F(r) ≤ λ` for the dimensional force `F = dimForce p`, `r ≥ 0` (`σ < 1`, `λ ≥ 0`). -/
theorem dimForce_mul_le {p : StressParams} (hp : p.Valid) {r : ℝ} (hr : 0 ≤ r) :
    r * dimForce p r ≤ p.lam := by
  obtain ⟨-, -, -, -, -, -, hσ1, hlam, -⟩ := hp
  unfold dimForce
  have hm : r * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) ≤ 1 := by
    rcases le_total r 1 with h1 | h1
    · have hpow : r ^ (1 - p.sigma) ≤ 1 := Real.rpow_le_one hr h1 (by linarith)
      calc r * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) ≤ r * r ^ (1 - p.sigma) :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) hr
        _ ≤ r * 1 := mul_le_mul_of_nonneg_left hpow hr
        _ ≤ 1 := by linarith
    · have hr2 : (0 : ℝ) < r ^ 2 := pow_pos (by linarith) 2
      have hneg : r ^ (-2 : ℝ) = (r ^ 2)⁻¹ := by
        rw [show (-2 : ℝ) = -(2 : ℝ) by norm_num, Real.rpow_neg hr, Real.rpow_two]
      calc r * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)) ≤ r * r ^ (-2 : ℝ) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _) hr
        _ = r * (r ^ 2)⁻¹ := by rw [hneg]
        _ = r / r ^ 2 := by ring
        _ ≤ 1 := by
            rw [div_le_one hr2]
            nlinarith
  calc r * (p.lam * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ)))
      = p.lam * (r * min (r ^ (1 - p.sigma)) (r ^ (-2 : ℝ))) := by ring
    _ ≤ p.lam * 1 := mul_le_mul_of_nonneg_left hm hlam.le
    _ = p.lam := mul_one _

/-- The operator norm of `D_v²g(t,z)` is at most the score constant (on `[0,T]`). -/
theorem velHess_norm_le {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (z : Phase) : ‖velHess g t z‖ ≤ Cs := by
  have h := hg.2.2.2 t ht z
  have h2 : 0 ≤ (1 + p.T) * (‖fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1‖ +
      ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (1, (z.2, 0))‖) :=
    mul_nonneg (by linarith) (by positivity)
  have h3 : 0 ≤ ‖fderiv ℝ (fun v => velHess g t (z.1, v)) z.2‖ := by positivity
  linarith

/-- The `x`-derivative of `velGrad` is at most `Cs/(1+T)` (on `[0,T]`). -/
theorem velGrad_x_norm_le {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (z : Phase) :
    (1 + p.T) * ‖fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1‖ ≤ Cs := by
  have h := hg.2.2.2 t ht z
  have h2 : 0 ≤ ‖velHess g t z‖ + ‖fderiv ℝ (fun v => velHess g t (z.1, v)) z.2‖ := by positivity
  have hB0 : 0 ≤ ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (1, (z.2, 0))‖ := by positivity
  have hA0 : 0 ≤ ‖fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1‖ := by positivity
  have h3 : (1 + p.T) * ‖fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1‖ ≤
      (1 + p.T) * (‖fderiv ℝ (fun x : Pos => velGrad g t (x, z.2)) z.1‖ +
        ‖fderiv ℝ (fun y : ℝ × Phase => velHess g y.1 y.2) (t, z) (1, (z.2, 0))‖) := by
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  linarith

/-- (G1) The growing sum is bounded by the full nonnegative sum (all pairs; `m t ⊆ univ`). -/
theorem growingImpulse_le_full {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (m : ℝ → Finset (Fin n)) (hm : GrowingList p m) :
    growingImpulse p a m ≤ ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hnn : ∀ t i j, 0 ≤ dimForce p (relR a t i j) * ‖relV a t i j‖ := fun t i j =>
    mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)
  have hint : IntegrableOn (fun t => ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖)
      (Icc 0 p.T) volume := by
    refine integrable_finsetSum _ fun i _ => ?_
    refine integrable_finsetSum _ fun j hj => ?_
    have hij : i ≠ j := ne_of_lt (Finset.mem_Ioi.1 hj)
    obtain ⟨h1, -, h2, -⟩ := StressRest.budget_pair_cont p a ha i j hij
    exact (h1.mul h2.norm).integrableOn_compact isCompact_Icc
  unfold growingImpulse
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (norm_nonneg _)
  · exact hint
  · refine ae_of_all _ fun t => ?_
    calc ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) * ‖relV a t i j‖
        ≤ ∑ i ∈ m t, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum_of_subset_of_nonneg
          · intro j hj
            simp only [Finset.mem_filter] at hj
            exact Finset.mem_Ioi.2 hj.2
          · intro j _ _
            exact hnn t i j
      _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ :=
          Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hnn t i j

/-- Pointwise estimate for the transverse part (G6): `F ψ(w) ‖w^⊥‖ ≤ F ‖w^⊥‖ 1_{‖w‖≤1} + F ‖w‖ min(1,‖w‖)`. -/
theorem transverse_pointwise (F : ℝ) (hF : 0 ≤ F) (w perp : Pos) (hp : ‖perp‖ ≤ ‖w‖) :
    F * stressPsi w * ‖perp‖ ≤
      (if ‖w‖ ≤ 1 then F * ‖perp‖ else 0) + F * ‖w‖ * min 1 ‖w‖ := by
  obtain ⟨-, hψ, -⟩ := StressChord.stressPsi_facts
  have h0 := (hψ w).1
  have h1 := (hψ w).2
  have hpn := norm_nonneg perp
  have hwn := norm_nonneg w
  split_ifs with hw
  · have hmin : 0 ≤ F * ‖w‖ * min 1 ‖w‖ :=
      mul_nonneg (mul_nonneg hF hwn) (le_min zero_le_one hwn)
    have : F * stressPsi w * ‖perp‖ ≤ F * ‖perp‖ := by
      have := mul_le_mul_of_nonneg_right h1 hpn
      nlinarith [mul_le_mul_of_nonneg_left this hF]
    linarith
  · have hw1 : 1 ≤ ‖w‖ := le_of_lt (lt_of_not_ge hw)
    rw [min_eq_left hw1]
    have : F * stressPsi w * ‖perp‖ ≤ F * ‖w‖ := by
      have hψp : stressPsi w * ‖perp‖ ≤ ‖perp‖ := mul_le_of_le_one_left hpn h1
      have hFp : F * (stressPsi w * ‖perp‖) ≤ F * ‖w‖ := mul_le_mul_of_nonneg_left (hψp.trans hp) hF
      nlinarith [hFp]
    linarith

/-- (G6) Transverse part: `∫ ∑_{i<j} F ψ ‖perpV‖ ≤ budgetT + budgetW` (all pairs, `s = T`). -/
theorem transverse_budget {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ ≤
      budgetT p a p.T + budgetW p a p.T := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨hWi, hTi, -⟩ := StressRest.budget_integrable p a ha
  have hpt : ∀ t, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖ ≤
      (∑ i, ∑ j ∈ Finset.Ioi i, (if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j) * ‖perpV a t i j‖ else 0)) +
      ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ := by
    intro t
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro j _
    exact transverse_pointwise _ (dimForce_nonneg hlam (norm_nonneg _)) _ _ (perpV_norm_le_relV a t i j)
  calc ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * stressPsi (relV a t i j) * ‖perpV a t i j‖
      ≤ ∫ t in Icc 0 p.T, ((∑ i, ∑ j ∈ Finset.Ioi i, (if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j) * ‖perpV a t i j‖ else 0)) +
          ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖) := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _)) (stressPsi_nonneg _)) (norm_nonneg _)
        · exact hTi.add hWi
        · exact ae_of_all _ hpt
    _ = (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, (if ‖relV a t i j‖ ≤ 1 then dimForce p (relR a t i j) * ‖perpV a t i j‖ else 0)) +
          ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ :=
        integral_add hTi hWi
    _ = budgetT p a p.T + budgetW p a p.T := rfl

/-- Pointwise estimate for the fast part (G5). -/
theorem fast_pointwise (F Cs : ℝ) (hF : 0 ≤ F) (hCs : 0 ≤ Cs) (w : Pos) (I : ℝ)
    (hIle : I ≤ Cs * ‖w‖) :
    F * (1 - stressPsi w) * I ≤ Cs * (F * ‖w‖ * min 1 ‖w‖) := by
  obtain ⟨-, hψ, h10, -⟩ := StressChord.stressPsi_facts
  have h0 := (hψ w).1
  have h1 := (hψ w).2
  have hwn := norm_nonneg w
  have hA : 0 ≤ F * (1 - stressPsi w) := mul_nonneg hF (by linarith)
  have hB : F * (1 - stressPsi w) * I ≤ F * (1 - stressPsi w) * (Cs * ‖w‖) :=
    mul_le_mul_of_nonneg_left hIle hA
  by_cases hw : ‖w‖ ≤ 10
  · have hψ1 := h10 w hw
    rw [hψ1] at hB ⊢
    have : F * (1 - 1) * I = 0 := by ring
    rw [this]
    exact mul_nonneg hCs (mul_nonneg (mul_nonneg hF hwn) (le_min zero_le_one hwn))
  · have hw1 : 1 ≤ ‖w‖ := le_trans (by norm_num) (le_of_lt (lt_of_not_ge hw))
    have h10' : 10 ≤ ‖w‖ := le_of_lt (lt_of_not_ge hw)
    rw [min_eq_left (by linarith)]
    have hF1 : F * (1 - stressPsi w) * ‖w‖ ≤ F * ‖w‖ := by
      have : (1 - stressPsi w) * ‖w‖ ≤ ‖w‖ := mul_le_of_le_one_left hwn (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left this hF]
    have : F * (1 - stressPsi w) * (Cs * ‖w‖) ≤ Cs * (F * ‖w‖ * 1) := by
      have := mul_le_mul_of_nonneg_left hF1 hCs
      nlinarith [this]
    linarith

/-- (G5) The `1 - ψ` part of the velocity term costs `budgetW`: `‖D_v²g‖ ≤ C_g`, `1 - ψ(w) ≠ 0 ⇒ ‖w‖ ≥ 10`. -/
theorem growing_fast_part {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) :
    ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤ Cs * budgetW p a p.T := by
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hCs : 0 ≤ Cs := by
    have := velHess_norm_le hT hg (t := 0) ⟨le_rfl, hT⟩ 0
    exact le_trans (by positivity) this
  obtain ⟨hWi, -, -⟩ := StressRest.budget_integrable p a ha
  have hpt : ∀ t ∈ Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
      ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤
      Cs * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ := by
    intro t ht
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    -- the Bochner integral of `u ↦ D_v²g(·)(w)` (vector valued) is at most `Cs ‖w‖`
    have hb : ∀ u ∈ Icc (0 : ℝ) 1, ‖velHess g t (chordPt a t i j u) (relV a t i j)‖ ≤ Cs * ‖relV a t i j‖ := by
      intro u _
      calc ‖velHess g t (chordPt a t i j u) (relV a t i j)‖
          ≤ ‖velHess g t (chordPt a t i j u)‖ * ‖relV a t i j‖ := ContinuousLinearMap.le_opNorm _ _
        _ ≤ Cs * ‖relV a t i j‖ :=
          mul_le_mul_of_nonneg_right (velHess_norm_le hT hg ht _) (norm_nonneg _)
    have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) hb
    have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
    rw [hvol, mul_one] at hI
    exact fast_pointwise _ Cs (dimForce_nonneg hlam (norm_nonneg _)) hCs _ _ hI
  calc ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * (1 - stressPsi (relV a t i j)) *
        ‖∫ u in Icc (0 : ℝ) 1, velHess g t (chordPt a t i j u) (relV a t i j)‖
      ≤ ∫ t in Icc 0 p.T, Cs * ∑ i, ∑ j ∈ Finset.Ioi i, dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖ := by
        apply integral_mono_of_nonneg
        · exact ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
            mul_nonneg (mul_nonneg (dimForce_nonneg hlam (norm_nonneg _))
              (by linarith [(StressChord.stressPsi_facts.2.1 (relV a t i j)).2])) (norm_nonneg _)
        · exact hWi.const_mul Cs
        · exact (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ fun t ht => hpt t ht)
    _ = Cs * budgetW p a p.T := by
        rw [integral_const_mul]
        rfl

/-- `‖D_v²g(t, x_u, v_u)‖` bounds the scalar `hessNN` for unit directions. -/
theorem hessNN_abs_le {n : ℕ} {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) (a : StressPaths n) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) (u : ℝ) :
    |hessNN g a t i j u| ≤ Cs := by
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hn := relN_norm_le_one a t i j
  have hX : ‖velHess g t (chordPt a t i j u) (relN a t i j)‖ ≤ Cs * ‖relN a t i j‖ :=
    le_trans (ContinuousLinearMap.le_opNorm _ _)
      (mul_le_mul_of_nonneg_right (velHess_norm_le hT hg ht _) (norm_nonneg _))
  have hI := abs_real_inner_le_norm (relN a t i j) (velHess g t (chordPt a t i j u) (relN a t i j))
  have hn2 : ‖relN a t i j‖ * ‖relN a t i j‖ ≤ 1 := by nlinarith [norm_nonneg (relN a t i j)]
  have hfin : ‖relN a t i j‖ * (Cs * ‖relN a t i j‖) ≤ Cs := by
    nlinarith [mul_le_mul_of_nonneg_left hn2 hCs]
  unfold hessNN
  have := mul_le_mul_of_nonneg_left hX (norm_nonneg (relN a t i j))
  linarith

/-- The scalar `K = ψ(w) ∫ hessNN` is bounded by `Cs` on `[0,T]`. -/
theorem scalarK_abs_le {n : ℕ} {p : StressParams} (hT : 0 ≤ p.T) {Cs : ℝ} {g : ℝ × Phase → ℝ}
    (hg : StressScore p Cs g) (a : StressPaths n) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |scalarK g a t i j| ≤ Cs := by
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  obtain ⟨-, hψ, -⟩ := (StressChord.stressPsi_facts : _ ∧ (∀ w : Pos, 0 ≤ stressPsi w ∧ stressPsi w ≤ 1) ∧ _)
  have hI : ‖∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u‖ ≤ Cs * volume.real (Icc (0 : ℝ) 1) :=
    norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp)
      (fun u _ => by rw [Real.norm_eq_abs]; exact hessNN_abs_le hT hg a ht i j u)
  have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
  rw [hvol, mul_one, Real.norm_eq_abs] at hI
  unfold scalarK
  rw [abs_mul, abs_of_nonneg (hψ (relV a t i j)).1]
  have hψ1 := (hψ (relV a t i j)).2
  calc stressPsi (relV a t i j) * |∫ u in Icc (0 : ℝ) 1, hessNN g a t i j u|
      ≤ 1 * Cs := mul_le_mul hψ1 hI (abs_nonneg _) zero_le_one
    _ = Cs := one_mul _

/-- (G10) Endpoint costs: `|c(r)| ≤ 3λ` (`correctionC_uniform`, `H = 1`) and `|K| ≤ C_g`, so the boundary term is `≤ 12 λ C_g`. -/
theorem growing_endpoint_cost {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) {Cs : ℝ}
    (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) (i j : Fin n) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc 0 p.T) :
    |correctionC p 1 (relR a t₀ i j) * scalarK g a t₀ i j| ≤ 12 * p.lam * Cs := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht₀ 0)
  have hr : (0 : ℝ) ≤ relR a t₀ i j := norm_nonneg _
  have hc := StressChord.correctionC_uniform ha.valid (le_refl (1 : ℝ)) hr
  have hK := scalarK_abs_le hT hg a ht₀ i j
  rw [abs_mul]
  calc |correctionC p 1 (relR a t₀ i j)| * |scalarK g a t₀ i j| ≤ (3 * p.lam) * Cs :=
        mul_le_mul hc hK (abs_nonneg _) (by linarith)
    _ ≤ 12 * p.lam * Cs := by nlinarith

/-- Per-pair bound of the spatial term: `F |⟨n, ∫_u D_x D_vg[relX]⟩| ≤ Cs λ/(1+T)` (`F r ≤ λ`, `‖D_x D_v g‖ ≤ Cs/(1+T)`). -/
theorem growing_pair_bound {n : ℕ} {p : StressParams} (a : StressPaths n) (ha : StressData p a) {Cs : ℝ} (g : ℝ × Phase → ℝ)
    (hg : StressScore p Cs g) {t : ℝ} (ht : t ∈ Icc 0 p.T) (i j : Fin n) :
    |dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j))| ≤ Cs * p.lam / (1 + p.T) := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ht 0)
  have hpos : (0 : ℝ) < 1 + p.T := by linarith
  have hq0 : 0 ≤ Cs / (1 + p.T) := div_nonneg hCs hpos.le
  have hb : ∀ u ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j)‖ ≤ Cs / (1 + p.T) * relR a t i j := by
    intro u _
    have hx := velGrad_x_norm_le hT hg ht (chord u (a.x t i) (a.x t j), chord u (a.v t i) (a.v t j))
    have hL : ‖fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
        (chord u (a.x t i) (a.x t j))‖ ≤ Cs / (1 + p.T) := by
      rw [le_div_iff₀ hpos]
      linarith
    calc _ ≤ ‖fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j))‖ * ‖relX a t i j‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ Cs / (1 + p.T) * ‖relX a t i j‖ := mul_le_mul_of_nonneg_right hL (norm_nonneg _)
      _ = Cs / (1 + p.T) * relR a t i j := rfl
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc (0 : ℝ) 1) (by simp) hb
  have hvol : volume.real (Icc (0 : ℝ) 1) = 1 := by simp
  rw [hvol, mul_one] at hI
  have hinner : |inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j))| ≤ ‖∫ u in Icc (0 : ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j)‖ := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg _) (relN_norm_le_one a t i j)
  have hF : 0 ≤ dimForce p (relR a t i j) := dimForce_nonneg hlam (norm_nonneg _)
  calc |dimForce p (relR a t i j) * inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j))|
      = dimForce p (relR a t i j) * |inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1,
        fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j))) (chord u (a.x t i) (a.x t j))
          (relX a t i j))| := by rw [abs_mul, abs_of_nonneg hF]
    _ ≤ dimForce p (relR a t i j) * (Cs / (1 + p.T) * relR a t i j) :=
        mul_le_mul_of_nonneg_left (hinner.trans hI) hF
    _ = Cs / (1 + p.T) * (relR a t i j * dimForce p (relR a t i j)) := by ring
    _ ≤ Cs / (1 + p.T) * p.lam := mul_le_mul_of_nonneg_left (dimForce_mul_le ha.valid (norm_nonneg _)) hq0
    _ = Cs * p.lam / (1 + p.T) := by ring

/-- (G4) Spatial term: `|∫ ∑_{i<j ∈ m} F ⟨n, ∫_u D_x D_vg[relX]⟩| ≤ C_g λ k²` (`n ≤ k`, `∫_0^T dt/(1+T) ≤ 1`). -/
theorem growing_spatial_term {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (m : ℝ → Finset (Fin n))
    (hm : GrowingList p m) {Cs : ℝ} (g : ℝ × Phase → ℝ) (hg : StressScore p Cs g) :
    |∫ t in Icc 0 p.T, ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
        inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j)) (relX a t i j))| ≤ Cs * p.lam * (p.k : ℝ) ^ 2 := by
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  have hCs : 0 ≤ Cs := le_trans (norm_nonneg _) (velHess_norm_le hT hg ⟨le_rfl, hT⟩ 0)
  have hk : (n : ℝ) ≤ p.k := Nat.cast_le.2 ha.count
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hc0 : 0 ≤ Cs * p.lam / (1 + p.T) := div_nonneg (mul_nonneg hCs hlam) (by linarith)
  have hbound : ∀ t ∈ Icc 0 p.T, ‖∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
        inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j)) (relX a t i j))‖ ≤
      (p.k : ℝ) * ((p.k : ℝ) * (Cs * p.lam / (1 + p.T))) := by
    intro t ht
    rw [Real.norm_eq_abs]
    calc |∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), dimForce p (relR a t i j) *
          inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j)) (relX a t i j))|
        ≤ ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), |dimForce p (relR a t i j) *
          inner ℝ (relN a t i j) (∫ u in Icc (0 : ℝ) 1, fderiv ℝ (fun x : Pos => velGrad g t (x, chord u (a.v t i) (a.v t j)))
          (chord u (a.x t i) (a.x t j)) (relX a t i j))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i ∈ m t, ∑ j ∈ (m t).filter (fun j => i < j), Cs * p.lam / (1 + p.T) := by
          apply Finset.sum_le_sum
          intro i _
          apply Finset.sum_le_sum
          intro j hj
          have hij : i ≠ j := ne_of_lt (Finset.mem_filter.1 hj).2
          exact growing_pair_bound a ha g hg ht i j
      _ ≤ ∑ i : Fin n, ∑ j : Fin n, Cs * p.lam / (1 + p.T) := by
          refine (Finset.sum_le_sum fun i _ => Finset.sum_le_univ_sum_of_nonneg fun j => hc0).trans ?_
          exact Finset.sum_le_univ_sum_of_nonneg fun i => Finset.sum_nonneg fun j _ => hc0
      _ = (n : ℝ) * ((n : ℝ) * (Cs * p.lam / (1 + p.T))) := by
          simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      _ ≤ (p.k : ℝ) * ((p.k : ℝ) * (Cs * p.lam / (1 + p.T))) :=
          mul_le_mul hk (mul_le_mul_of_nonneg_right hk hc0) (mul_nonneg hn0 hc0) (by linarith)
  have hI := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Icc 0 p.T) (by simp) hbound
  rw [Real.volume_real_Icc_of_le hT, sub_zero, Real.norm_eq_abs] at hI
  have hcT : (Cs * p.lam / (1 + p.T)) * p.T ≤ Cs * p.lam := by
    have hq : p.T / (1 + p.T) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    calc (Cs * p.lam / (1 + p.T)) * p.T = (Cs * p.lam) * (p.T / (1 + p.T)) := by ring
      _ ≤ (Cs * p.lam) * 1 := mul_le_mul_of_nonneg_left hq (mul_nonneg hCs hlam)
      _ = Cs * p.lam := mul_one _
  calc _ ≤ (p.k : ℝ) * ((p.k : ℝ) * (Cs * p.lam / (1 + p.T))) * p.T := hI
    _ = (p.k : ℝ) ^ 2 * ((Cs * p.lam / (1 + p.T)) * p.T) := by ring
    _ ≤ (p.k : ℝ) ^ 2 * (Cs * p.lam) := mul_le_mul_of_nonneg_left hcT (by positivity)
    _ = Cs * p.lam * (p.k : ℝ) ^ 2 := by ring

end RepulsiveChaos
