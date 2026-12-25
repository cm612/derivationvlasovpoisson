module

public import RepulsiveChaos.Stress.Chord.Gap

/-! # Part E. D4: the second conjunct of `stress_chord_bound` (blueprint items (6)-(8)). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos.StressChord

open MeasureTheory Set
open scoped ENNReal

/-- (E3) Frame-summed weights (item (5) applied to the majorants): for a finite set of frames,
every `u ∈ [0,1]` and `τ`, `∑_b pairInd (1 + ‖V_u - b‖) ≤ C μ(r)`, with `pairInd ≤ μ ≤ 1`. -/
theorem pairInd_frame_sum :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (a : StressPaths n) (H : ℝ) (F : Finset Frame) (i j : Fin n) (u τ : ℝ),
      ∑ b ∈ F, pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
        C * stressMu (scaledR a H τ i j) := by
  obtain ⟨C, hC0, hC⟩ := frame_sum 1
  refine ⟨C, hC0, fun a H F i j u τ => ?_⟩
  have hmu : 0 ≤ stressMu (scaledR a H τ i j) := (RepulsiveChaos.stressMu_pos_le_one _).1.le
  have hmu1 : stressMu (scaledR a H τ i j) ≤ 1 := (RepulsiveChaos.stressMu_pos_le_one _).2
  have hind : ind11 a H τ i j ≤ 1 := by
    unfold ind11
    split_ifs <;> norm_num
  have hind0 : 0 ≤ ind11 a H τ i j := by
    unfold ind11
    split_ifs <;> norm_num
  have hsum : ∑ b ∈ F, pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) =
      stressMu (scaledR a H τ i j) * ind11 a H τ i j *
        ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
          velocityWeight (Vu a H τ i j u - frameVec b) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    unfold pairInd chiU
    ring
  rw [hsum]
  have hS := hC F (Vu a H τ i j u)
  have hS0 : 0 ≤ ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
      velocityWeight (Vu a H τ i j u - frameVec b) := by
    refine Finset.sum_nonneg (fun b _ => mul_nonneg (pow_nonneg (by positivity) _) ?_)
    unfold velocityWeight
    positivity
  have h1 : stressMu (scaledR a H τ i j) * ind11 a H τ i j *
      (∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b)) ≤
      stressMu (scaledR a H τ i j) * 1 *
        (∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
          velocityWeight (Vu a H τ i j u - frameVec b)) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hind hmu) hS0
  have h2 : stressMu (scaledR a H τ i j) * 1 *
      (∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b)) ≤
      stressMu (scaledR a H τ i j) * 1 * C :=
    mul_le_mul_of_nonneg_left hS (by linarith)
  calc _ ≤ stressMu (scaledR a H τ i j) * 1 * C := h1.trans h2
    _ = C * stressMu (scaledR a H τ i j) := by ring

/-- The integrand of `budgetW` as a function of the scaled time `t`. -/
noncomputable def budgetWIntegrand {n : ℕ} (p : StressParams) (a : StressPaths n) (t : ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Ioi i,
    dimForce p (relR a t i j) * ‖relV a t i j‖ * min 1 ‖relV a t i j‖

theorem budgetW_eq_integral {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ) :
    budgetW p a s = ∫ t in Icc 0 s, budgetWIntegrand p a t := rfl

/-- The integrand of `budgetW` is continuous on `[0, s] ⊆ [0, T]`. -/
theorem budgetWIntegrand_continuousOn {n : ℕ} {p : StressParams} {a : StressPaths n}
    (ha : StressData p a) {s : ℝ} (hs : s ∈ Icc 0 p.T) :
    ContinuousOn (budgetWIntegrand p a) (Icc 0 s) := by
  have hsT : Icc 0 s ⊆ Icc 0 p.T := Icc_subset_Icc le_rfl hs.2
  unfold budgetWIntegrand
  refine continuousOn_finsetSum _ (fun i _ => continuousOn_finsetSum _ (fun j hj => ?_))
  have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
  have hR : ContinuousOn (fun t => relR a t i j) (Icc 0 s) :=
    (((ha.continuous_x i).sub (ha.continuous_x j)).mono hsT).norm
  have hRpos : ∀ t ∈ Icc 0 s, 0 < relR a t i j := fun t ht => ha.distinct t (hsT ht) i j hij
  have hF : ContinuousOn (fun t => dimForce p (relR a t i j)) (Icc 0 s) :=
    (dimForce_continuousOn p).comp hR (fun t ht => Set.mem_Ioi.mpr (hRpos t ht))
  have hV : ContinuousOn (fun t => ‖relV a t i j‖) (Icc 0 s) :=
    (((ha.continuous_v i).sub (ha.continuous_v j)).mono hsT).norm
  exact (hF.mul hV).mul ((continuous_const.min continuous_id).comp_continuousOn hV)

/-- Pure real inequality behind (E2): for `r ≥ 1`, `λ μ² ≤ 4 dimForce(r)`, and `‖W‖ ≤ 11`
(i.e. `w ≤ 11 H`) with `H ≥ 1` gives the bound by `44 H⁻¹ dimForce(r) w min(1,w)`. -/
theorem large_term_bound {lam σ H r w μ : ℝ} (hlam : 0 ≤ lam) (hσ : σ ≤ 3) (hH : 1 ≤ H)
    (hr0 : 0 ≤ r) (hw : 0 ≤ w) (hμ0 : 0 ≤ μ) (hrμ : r * μ ≤ 2) :
    lam / H ^ 2 * ((if 1 ≤ r then μ ^ 2 * (w / H) ^ 2 else 0) * (if w / H ≤ 11 then 1 else 0)) ≤
      44 / H * (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w * min 1 w) := by
  have hH0 : 0 < H := by linarith
  have hmin0 : 0 ≤ min (r ^ (1 - σ)) (r ^ (-2:ℝ)) :=
    le_min (Real.rpow_nonneg hr0 _) (Real.rpow_nonneg hr0 _)
  have hm1 : 0 ≤ min 1 w := le_min zero_le_one hw
  have hRHS0 : 0 ≤ 44 / H * (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w * min 1 w) :=
    mul_nonneg (div_nonneg (by norm_num) hH0.le)
      (mul_nonneg (mul_nonneg (mul_nonneg hlam hmin0) hw) hm1)
  by_cases hr1 : 1 ≤ r
  · by_cases hind : w / H ≤ 11
    · have hr : 0 < r := by linarith
      have hρ0 : 0 ≤ r ^ (-2:ℝ) := Real.rpow_nonneg hr0 _
      have hρr : r ^ (-2:ℝ) * r ^ 2 = 1 := by
        rw [Real.rpow_neg hr0, Real.rpow_two]
        exact inv_mul_cancel₀ (by positivity)
      have hD : r ^ (-2:ℝ) ≤ min (r ^ (1 - σ)) (r ^ (-2:ℝ)) :=
        le_min (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)) le_rfl
      have hμsq : μ ^ 2 ≤ 4 * r ^ (-2:ℝ) := by
        have h1 : (r * μ) ^ 2 ≤ 2 ^ 2 := pow_le_pow_left₀ (mul_nonneg hr0 hμ0) hrμ 2
        have h2 := mul_le_mul_of_nonneg_right h1 hρ0
        have e : μ ^ 2 = (r * μ) ^ 2 * r ^ (-2:ℝ) := by
          calc μ ^ 2 = μ ^ 2 * (r ^ (-2:ℝ) * r ^ 2) := by rw [hρr, mul_one]
            _ = (r * μ) ^ 2 * r ^ (-2:ℝ) := by ring
        rw [e]
        nlinarith
      have hlμ : lam * μ ^ 2 ≤ 4 * lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) := by
        have h3 : lam * μ ^ 2 ≤ lam * (4 * r ^ (-2:ℝ)) := mul_le_mul_of_nonneg_left hμsq hlam
        have h4 : lam * (4 * r ^ (-2:ℝ)) ≤ lam * (4 * min (r ^ (1 - σ)) (r ^ (-2:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hD (by norm_num)) hlam
        nlinarith
      have hLHS : lam / H ^ 2 * (μ ^ 2 * (w / H) ^ 2) ≤
          4 * lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w ^ 2 / H ^ 4 := by
        have e : lam / H ^ 2 * (μ ^ 2 * (w / H) ^ 2) = (lam * μ ^ 2) * w ^ 2 / H ^ 4 := by
          field_simp
        rw [e]
        exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hlμ (sq_nonneg w)) (pow_pos hH0 4).le
      have hkey : 4 * w ≤ 44 * min 1 w * H ^ 3 := by
        rcases le_total w 1 with h | h
        · rw [min_eq_right h]
          have h1 : 1 ≤ H ^ 3 := one_le_pow₀ hH
          nlinarith
        · rw [min_eq_left h]
          have hw11 : w ≤ 11 * H := by
            have := (div_le_iff₀ hH0).1 hind
            linarith
          have h1 : H ≤ H ^ 3 := by nlinarith
          nlinarith
      have hK0 : 0 ≤ lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) := mul_nonneg hlam hmin0
      have hfin : 4 * lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w ^ 2 / H ^ 4 ≤
          44 / H * (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w * min 1 w) := by
        have e : 44 / H * (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w * min 1 w) -
            4 * lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ)) * w ^ 2 / H ^ 4 =
            (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ))) * w * (44 * min 1 w * H ^ 3 - 4 * w) / H ^ 4 := by
          field_simp
        have hnn : 0 ≤ (lam * min (r ^ (1 - σ)) (r ^ (-2:ℝ))) * w * (44 * min 1 w * H ^ 3 - 4 * w) /
            H ^ 4 :=
          div_nonneg (mul_nonneg (mul_nonneg hK0 hw) (by linarith)) (pow_pos hH0 4).le
        linarith
      simp only [hr1, hind, ↓reduceIte, mul_one]
      linarith
    · calc _ = 0 := by simp [hr1, hind]
        _ ≤ _ := hRHS0
  · calc _ = 0 := by simp [hr1]
      _ ≤ _ := hRHS0

/-- The scaled relative speed: `‖scaledW‖ = ‖relV‖ / H`. -/
theorem scaledW_norm_eq {n : ℕ} (a : StressPaths n) {H : ℝ} (hH : 0 < H) (τ : ℝ) (i j : Fin n) :
    ‖scaledW a H τ i j‖ = ‖relV a (τ / H) i j‖ / H := by
  have e : scaledW a H τ i j = H⁻¹ • relV a (τ / H) i j := by
    unfold scaledW scaledV relV
    rw [smul_sub]
  rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hH.le]
  ring

/-- (E2) The large-radius term (item (7)): `ℓ ∫_{r≥1, ‖W‖≤11} μ² ‖W‖² ≤ C 𝓦` in the scaled time, summed
over ordered pairs `i < j`; the weights `χ_u (1+‖V_u-b‖)` are removed by `frame_sum` before. -/
theorem large_radius_budgetW :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ell p H * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j ≤ C * budgetW p a s := by
  refine ⟨44 * ProfileFamily.Cg, by have := ProfileFamily.one_le; positivity, ?_⟩
  intro n p a ha H s hH hs
  have hH0 : 0 < H := speedScale_pos hH
  have hH1 : 1 ≤ H := by
    obtain ⟨-, -, h, -⟩ := hH
    exact h
  have hs0 : 0 ≤ s := hs.1
  obtain ⟨-, -, -, -, -, hσ0, hσ1, hl, -⟩ := ha.valid
  have hσ : p.sigma ≤ 3 := by linarith
  have hlam : 0 ≤ p.lam := hl.le
  have hΦint : IntegrableOn (fun τ => budgetWIntegrand p a (τ / H)) (Icc 0 (H * s)) := by
    refine ContinuousOn.integrableOn_Icc ?_
    refine (budgetWIntegrand_continuousOn ha hs).comp (continuousOn_id.div_const H) ?_
    intro τ hτ
    exact ⟨div_nonneg hτ.1 hH0.le, (div_le_iff₀ hH0).2 (by linarith [hτ.2, mul_comm H s])⟩
  have hT0 : ∀ τ i j, 0 ≤ (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
      ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j := by
    intro τ i j
    unfold ind11
    split_ifs <;> positivity
  have hpt : ∀ τ ∈ Icc 0 (H * s), ell p H * ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j ≤
      (44 * ProfileFamily.Cg) / H * budgetWIntegrand p a (τ / H) := by
    intro τ hτ
    have hτH : τ / H ∈ Icc 0 s :=
      ⟨div_nonneg hτ.1 hH0.le, (div_le_iff₀ hH0).2 (by linarith [hτ.2, mul_comm H s])⟩
    have hT : ∀ i j, j ∈ Finset.Ioi i →
        ell p H * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) ≤
        (44 * ProfileFamily.Cg) / H * (dimForce p (relR a (τ / H) i j) * ‖relV a (τ / H) i j‖ *
          min 1 ‖relV a (τ / H) i j‖) := by
      intro i j hj
      have hij : i ≠ j := (Finset.mem_Ioi.mp hj).ne
      have hr0 : 0 ≤ relR a (τ / H) i j := norm_nonneg _
      have hr0' : 0 < relR a (τ / H) i j := ha.distinct (τ / H) ⟨hτH.1, hτH.2.trans hs.2⟩ i j hij
      have hμ0 : 0 ≤ stressMu (relR a (τ / H) i j) := (RepulsiveChaos.stressMu_pos_le_one _).1.le
      obtain ⟨-, C, -, hC⟩ := stressMu_facts
      have hrμ : relR a (τ / H) i j * stressMu (relR a (τ / H) i j) ≤ 2 :=
        (hC _ hr0).2.2.1
      have key := large_term_bound (lam := p.lam) (σ := p.sigma) (H := H)
        (r := relR a (τ / H) i j) (w := ‖relV a (τ / H) i j‖)
        (μ := stressMu (relR a (τ / H) i j)) hlam hσ hH1 hr0 (norm_nonneg _) hμ0 hrμ
      have hsW : ‖scaledW a H τ i j‖ = ‖relV a (τ / H) i j‖ / H := scaledW_norm_eq a hH0 τ i j
      have hind : ind11 a H τ i j = if ‖relV a (τ / H) i j‖ / H ≤ 11 then 1 else 0 := by
        unfold ind11
        rw [hsW]
      have hR : scaledR a H τ i j = relR a (τ / H) i j := rfl
      rw [hR, hsW, hind]
      have hCg0 : 0 < ProfileFamily.Cg := lt_of_lt_of_le one_pos ProfileFamily.one_le
      have henv := env_le_dimForce hσ0 hσ1 hlam hr0'
      have hm : p.lam * min (relR a (τ / H) i j ^ (1 - p.sigma)) (relR a (τ / H) i j ^ (-2:ℝ)) ≤
          ProfileFamily.Cg * dimForce p (relR a (τ / H) i j) := by
        have := mul_le_mul_of_nonneg_left henv hCg0.le
        rwa [← mul_assoc, mul_inv_cancel₀ hCg0.ne', one_mul] at this
      have hw0 : 0 ≤ ‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖ :=
        mul_nonneg (norm_nonneg _) (le_min zero_le_one (norm_nonneg _))
      have hH' : 0 ≤ 44 / H := by positivity
      have hm2 := mul_le_mul_of_nonneg_right hm hw0
      have hm3 := mul_le_mul_of_nonneg_left hm2 hH'
      unfold ell
      refine key.trans ?_
      calc 44 / H * (p.lam * min (relR a (τ / H) i j ^ (1 - p.sigma)) (relR a (τ / H) i j ^ (-2:ℝ)) *
            ‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖)
          = 44 / H * ((p.lam * min (relR a (τ / H) i j ^ (1 - p.sigma)) (relR a (τ / H) i j ^ (-2:ℝ))) *
            (‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖)) := by ring
        _ ≤ 44 / H * ((ProfileFamily.Cg * dimForce p (relR a (τ / H) i j)) *
            (‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖)) := hm3
        _ = (44 * ProfileFamily.Cg) / H * (dimForce p (relR a (τ / H) i j) *
            ‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖) := by ring
    calc ell p H * ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j
        = ∑ i, ∑ j ∈ Finset.Ioi i, ell p H * ((if 1 ≤ scaledR a H τ i j then
            stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 else 0) *
            ind11 a H τ i j) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (44 * ProfileFamily.Cg) / H * (dimForce p (relR a (τ / H) i j) *
            ‖relV a (τ / H) i j‖ * min 1 ‖relV a (τ / H) i j‖) :=
          Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j hj => hT i j hj))
      _ = (44 * ProfileFamily.Cg) / H * budgetWIntegrand p a (τ / H) := by
          unfold budgetWIntegrand
          simp only [Finset.mul_sum]
  have hnn : ∀ τ : ℝ, 0 ≤ ell p H * ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j := by
    intro τ
    refine mul_nonneg (div_nonneg hlam (sq_nonneg H)) ?_
    exact Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => hT0 τ i j))
  calc ell p H * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j
      = ∫ τ in Icc 0 (H * s), ell p H * ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j :=
        (integral_const_mul _ _).symm
    _ ≤ ∫ τ in Icc 0 (H * s), (44 * ProfileFamily.Cg) / H * budgetWIntegrand p a (τ / H) :=
        integral_mono_of_nonneg (ae_of_all _ hnn) (hΦint.const_mul _)
          (ae_restrict_of_forall_mem measurableSet_Icc (fun τ hτ => hpt τ hτ))
    _ = (44 * ProfileFamily.Cg) / H * ∫ τ in Icc 0 (H * s), budgetWIntegrand p a (τ / H) :=
        integral_const_mul _ _
    _ = (44 * ProfileFamily.Cg) / H * (H * ∫ t in Icc 0 s, budgetWIntegrand p a t) := by
        rw [integral_scale_div _ hH0 hs0]
    _ = 44 * ProfileFamily.Cg * budgetW p a s := by
        rw [budgetW_eq_integral]
        field_simp

/-- Symmetrized pair sum: `∑_{i<j} (K_i + K_j) ≤ n ∑_i K_i` for nonnegative `K`. -/
theorem pair_sum_le {n : ℕ} (K : Fin n → ℝ) (hK : ∀ i, 0 ≤ K i) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (K i + K j) ≤ (n : ℝ) * ∑ i, K i := by
  have e1 : ∀ i, ∑ j ∈ Finset.Ioi i, (K i + K j) =
      ∑ j, ((if i < j then K i else 0) + (if i < j then K j else 0)) := by
    intro i
    rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  have e2 : ∑ i, ∑ j, (if i < j then K j else 0) = ∑ i, ∑ j, (if j < i then K i else 0) :=
    Finset.sum_comm
  have e3 : ∀ i j, (if i < j then K i else 0) + (if j < i then K i else 0) ≤ K i := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · have h' : ¬ j < i := not_lt.2 h.le
      simp [h, h', hK i]
    · subst h
      simp [hK i]
    · have h' : ¬ i < j := not_lt.2 h.le
      simp [h, h', hK i]
  calc ∑ i, ∑ j ∈ Finset.Ioi i, (K i + K j)
      = ∑ i, ∑ j, ((if i < j then K i else 0) + (if i < j then K j else 0)) :=
        Finset.sum_congr rfl (fun i _ => e1 i)
    _ = ∑ i, ∑ j, (if i < j then K i else 0) + ∑ i, ∑ j, (if i < j then K j else 0) := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ i, ∑ j, ((if i < j then K i else 0) + (if j < i then K i else 0)) := by
        rw [e2]
        simp only [Finset.sum_add_distrib]
    _ ≤ ∑ i, ∑ j, K i :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => e3 i j))
    _ = (n : ℝ) * ∑ i, K i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [Finset.sum_const, Finset.card_univ]

/-- (E4) The kinetic majorant (item (4), endpoint kinetic terms): with `μ ψ ≤ 1` and at most `n - 1 ≤ k`
partners, `∑_{i<j} μψ (kin_i + kin_j) ≤ k ∑_i kin_i`, and `∑_b ∫ ∑_i kin_i ≤ (actionFamily).toReal`
(`action_facts`: the action density is nonnegative and integrable and `actionFamily < ⊤`, so `toReal` is faithful; kinetic part ≤ density since the pressure part is `≥ 0`). -/
theorem kinetic_le_action {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) ≤
      p.k * (actionFamily p a P H s c).toReal := by
  obtain ⟨hdens, hfin⟩ := action_facts p a ha P H s hH hs c hc
  have hk0 : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hnk : (n : ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hlam : 0 ≤ p.lam := by
    obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := ha.valid
    exact hl.le
  have hframe : ∀ b ∈ c.frames,
      ∫ τ in Icc 0 (H * s), ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) ≤
        p.k * ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) := by
    intro b hb
    have hconv := (hc b hb).1.1
    have hC := (hc b hb).2.1
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ ((hdens b hb).1.const_mul _) ?_
    · refine ae_of_all _ (fun τ => ?_)
      refine Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => ?_))
      refine mul_nonneg (mul_nonneg (stressMu_pos_le_one _).1.le (stressPsi_facts.2.1 _).1) ?_
      exact add_nonneg (kinetic_nonneg p a P H τ b hconv hC i)
        (kinetic_nonneg p a P H τ b hconv hC j)
    · refine ae_restrict_of_forall_mem measurableSet_Icc (fun τ hτ => ?_)
      have hK : ∀ i, 0 ≤ kineticTerm a P H τ b (c.test b) i :=
        fun i => kinetic_nonneg p a P H τ b hconv hC i
      have hμψ : ∀ i j, stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) ≤ 1 := by
        intro i j
        have h1 := (stressMu_pos_le_one (scaledR a H τ i j))
        have h2 := (stressPsi_facts.2.1 (scaledW a H τ i j))
        nlinarith [h1.1, h1.2, h2.1, h2.2]
      have hp : 0 ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, pressureTerm p a P H τ b (c.test b) i j :=
        Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ =>
          pressure_nonneg hlam a P H τ b hconv hC i j))
      calc ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
              (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j)
          ≤ ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ =>
              mul_le_of_le_one_left (add_nonneg (hK i) (hK j)) (hμψ i j)))
        _ ≤ (n : ℝ) * ∑ i : Fin n, kineticTerm a P H τ b (c.test b) i :=
            pair_sum_le (fun i => kineticTerm a P H τ b (c.test b) i) hK
        _ ≤ (p.k : ℝ) * ∑ i : Fin n, kineticTerm a P H τ b (c.test b) i :=
            mul_le_mul_of_nonneg_right hnk (Finset.sum_nonneg (fun i _ => hK i))
        _ ≤ (p.k : ℝ) * actionDensity p a P H τ b (c.test b) := by
            refine mul_le_mul_of_nonneg_left ?_ hk0
            unfold actionDensity
            linarith
  have hfr : ∀ b ∈ c.frames, (actionFrame p a P H s b (c.test b)).toReal =
      ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) := by
    intro b hb
    unfold actionFrame
    have hnn : 0 ≤ᵐ[volume.restrict (Icc 0 (H * s))]
        (fun τ => actionDensity p a P H τ b (c.test b)) :=
      (ae_restrict_iff' measurableSet_Icc).2 (ae_of_all _ (fun τ hτ => (hdens b hb).2 τ hτ))
    rw [← ofReal_integral_eq_lintegral_ofReal (hdens b hb).1 hnn, ENNReal.toReal_ofReal]
    exact setIntegral_nonneg measurableSet_Icc (fun τ hτ => (hdens b hb).2 τ hτ)
  have hne : ∀ b ∈ c.frames, actionFrame p a P H s b (c.test b) ≠ ⊤ := by
    intro b hb
    have hle : actionFrame p a P H s b (c.test b) ≤
        ∑ b ∈ c.frames, actionFrame p a P H s b (c.test b) :=
      Finset.single_le_sum (f := fun b => actionFrame p a P H s b (c.test b))
        (by intros; exact zero_le) hb
    unfold actionFamily at hfin
    exact ne_top_of_le_ne_top hfin.ne hle
  calc ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i : Fin n, ∑ j ∈ Finset.Ioi i,
          stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j)
      ≤ ∑ b ∈ c.frames, p.k * ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) :=
        Finset.sum_le_sum hframe
    _ = p.k * ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), actionDensity p a P H τ b (c.test b) := by
        rw [Finset.mul_sum]
    _ = p.k * (actionFamily p a P H s c).toReal := by
        congr 1
        unfold actionFamily
        rw [ENNReal.toReal_sum hne]
        exact Finset.sum_congr rfl (fun b hb => (hfr b hb).symm)

/-- A function of the first variable, continuous on `A`, is continuous on `A ×ˢ B`. -/
theorem fst_continuousOn_prod {E : Type*} [TopologicalSpace E] {f : ℝ → E} {A B : Set ℝ}
    (hf : ContinuousOn f A) : ContinuousOn (fun q : ℝ × ℝ => f q.1) (A ×ˢ B) :=
  hf.comp continuous_fst.continuousOn (fun _ hq => hq.1)

/-- Joint continuity of the chord `(u, x, y) ↦ (1-u) y + u x`. -/
theorem chord_continuousOn_prod {m : ℕ} {x y : ℝ × ℝ → Space m} {S : Set (ℝ × ℝ)}
    (hx : ContinuousOn x S) (hy : ContinuousOn y S) :
    ContinuousOn (fun q => chord q.2 (x q) (y q)) S := by
  unfold chord
  exact ((continuousOn_const.sub continuous_snd.continuousOn).smul hy).add
    (continuous_snd.continuousOn.smul hx)

/-- Joint continuity of `(τ, u) ↦ pairWt · chordK` on `[0, H s] × [0, 1]`. -/
theorem pairWt_chordK_continuousOn {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H)
    (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) :
    ContinuousOn (fun q : ℝ × ℝ => pairWt a H b i j q.2 q.1 * chordK a P H q.1 b φ i j q.2)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hVc : ∀ k, ContinuousOn (fun τ => scaledV a H τ k) (Icc 0 (H * s)) :=
    fun k => (path_regularity p a ha hH hs k).2.2.2.2
  have hXc : ∀ k, ContinuousOn (fun τ => a.x (τ / H) k) (Icc 0 (H * s)) := fun k => by
    have h := (path_regularity p a ha hH hs k).2.2.1.continuousOn
    rwa [uIcc_of_le hHs0] at h
  have hμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) := by
    have hR : ContinuousOn (fun τ => relR a (τ / H) i j) (Icc 0 (H * s)) :=
      ((hXc i).sub (hXc j)).norm
    exact (stressMu_facts.1.continuous).comp_continuousOn hR
  have hψ : ContinuousOn (fun τ => stressPsi (scaledW a H τ i j)) (Icc 0 (H * s)) :=
    (stressPsi_facts.1.continuous).comp_continuousOn ((hVc i).sub (hVc j))
  have hS1 : ContinuousOn (fun q : ℝ × ℝ => stressMu (scaledR a H q.1 i j))
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) := fst_continuousOn_prod hμ
  have hS2 : ContinuousOn (fun q : ℝ × ℝ => stressPsi (scaledW a H q.1 i j))
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) := fst_continuousOn_prod hψ
  have hVu : ContinuousOn (fun q : ℝ × ℝ => Vu a H q.1 i j q.2)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) :=
    chord_continuousOn_prod (fst_continuousOn_prod (hVc i)) (fst_continuousOn_prod (hVc j))
  have hχ : ContinuousOn (fun q : ℝ × ℝ => chiU a H b i j q.2 q.1)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) :=
    (velocityWeight_facts.1.continuous).comp_continuousOn (hVu.sub continuousOn_const)
  have hC2 : ContDiff ℝ (2 : ℕ∞) φ := hφ.2.1.of_le (by exact_mod_cast le_top)
  have hFD : Continuous (fderiv ℝ (gradient φ)) :=
    (chord_gradient_contDiff hC2).continuous_fderiv (by norm_num)
  have hZc : ∀ k, ContinuousOn (fun τ => frameZ a P H τ b k) (Icc 0 (H * s)) :=
    fun k => (chord_frame_facts p a ha hH hs P b k).2.1
  have hHc : ∀ k, ContinuousOn (fun τ => frameH a P H τ b k) (Icc 0 (H * s)) :=
    fun k => (chord_frame_facts p a ha hH hs P b k).2.2.1
  have hZu : ContinuousOn (fun q : ℝ × ℝ => Zu a P H q.1 b i j q.2)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) :=
    chord_continuousOn_prod (fst_continuousOn_prod (hZc i)) (fst_continuousOn_prod (hZc j))
  have hHu : ContinuousOn (fun q : ℝ × ℝ => Hu a P H q.1 b i j q.2)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) :=
    chord_continuousOn_prod (fst_continuousOn_prod (hHc i)) (fst_continuousOn_prod (hHc j))
  have hK : ContinuousOn (fun q : ℝ × ℝ => chordK a P H q.1 b φ i j q.2)
      (Icc 0 (H * s) ×ˢ Icc (0 : ℝ) 1) := by
    have h1 := (hFD.comp_continuousOn hZu).clm_apply hHu
    exact h1.inner hHu
  exact ((hS1.mul hS2).mul hχ).mul hK

/-- (E5) Fubini form of `chordBudgetU`: `ℓ ∑_b ∑_{i<j} ∫_0^1 ∫_τ μ ψ χ_u K_u du`, all integrands continuous on the
compact rectangle `[0, H s] × [0, 1]`, so the `τ`-integral of the finite sum of `u`-integrals can be exchanged;
nonnegative integrands, so no integrability hypothesis is hidden. -/
theorem chordBudgetU_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    chordBudgetU p a P H s c =
      ell p H * ∑ b ∈ c.frames, ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0 : ℝ) 1,
        ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u := by
  set μ1 := volume.restrict (Icc (0 : ℝ) (H * s)) with hμ1
  set μ2 := volume.restrict (Icc (0 : ℝ) 1) with hμ2
  -- the uncurried integrand on the product, integrable by compactness
  have hint : ∀ b ∈ c.frames, ∀ i j : Fin n,
      Integrable (fun q : ℝ × ℝ => pairWt a H b i j q.2 q.1 * chordK a P H q.1 b (c.test b) i j q.2)
        (μ1.prod μ2) := by
    intro b hb i j
    rw [hμ1, hμ2, Measure.prod_restrict]
    exact (pairWt_chordK_continuousOn p a ha P hH hs b i j (hc b hb)).integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)
  -- pointwise identification of the inner `u`-integral
  have h1 : ∀ b i j (τ : ℝ), stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      (∫ u in Icc (0 : ℝ) 1, velocityWeight (chord u (scaledV a H τ i) (scaledV a H τ j) - frameVec b) *
        chordK a P H τ b (c.test b) i j u) =
      ∫ u in Icc (0 : ℝ) 1, pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u := by
    intro b i j τ
    rw [← integral_const_mul]
    congr 1
    funext u
    simp only [pairWt, chiU, Vu]
    ring
  -- integrability in `τ` of each inner integral
  have hI : ∀ b ∈ c.frames, ∀ i j : Fin n,
      Integrable (fun τ => ∫ u in Icc (0 : ℝ) 1,
        pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) μ1 := fun b hb i j =>
    (hint b hb i j).integral_prod_left
  unfold chordBudgetU
  congr 1
  simp only [h1]
  rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _
    (fun i _ => integrable_finsetSum _ (fun j _ => hI b hb i j)))]
  refine Finset.sum_congr rfl (fun b hb => ?_)
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hI b hb i j))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [integral_finsetSum _ (fun j _ => hI b hb i j)]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  exact integral_integral_swap (hint b hb i j)

/-- Pure real core of `pair_chord_ibp`: the convexity bound `K ≤ A + Q - z2` is integrated against `m D ≥ 0`,
and the second-order integration by parts (`double_ibp`, supplied as `hibp`) turns `∫ m D z2` into end terms
and an integral of products with at most one second derivative. -/
theorem ibp_core {α β : ℝ} (hαβ : α ≤ β) {K A Q m D z z1 z2 m1 m2 D1 : ℝ → ℝ}
    (hKle : ∀ τ ∈ Icc α β, K τ ≤ A τ + Q τ - z2 τ)
    (hm0 : ∀ τ ∈ Icc α β, 0 ≤ m τ) (hD0 : ∀ τ ∈ Icc α β, 0 ≤ D τ)
    (hmK : IntervalIntegrable (fun τ => m τ * D τ * K τ) volume α β)
    (hmA : IntervalIntegrable (fun τ => m τ * D τ * A τ) volume α β)
    (hmQ : IntervalIntegrable (fun τ => m τ * D τ * Q τ) volume α β)
    (hmz2 : IntervalIntegrable (fun τ => m τ * D τ * z2 τ) volume α β)
    (hR1 : IntervalIntegrable (fun τ => m2 τ * D τ * z τ) volume α β)
    (hR2 : IntervalIntegrable (fun τ => m1 τ * D1 τ * z τ) volume α β)
    (hR3 : IntervalIntegrable (fun τ => m τ * D1 τ * z1 τ) volume α β)
    (hibp : ∫ t in α..β, m t * D t * z2 t =
      ((m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α)) +
        ∫ t in α..β, (m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t)) :
    (∫ t in α..β, m t * D t * K t) ≤
      (∫ t in α..β, m t * D t * A t) + (∫ t in α..β, m t * D t * Q t) +
        |(m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α)| +
        (∫ t in α..β, (‖m2 t * D t * z t‖ + ‖m1 t * D1 t * z t‖ + ‖m t * D1 t * z1 t‖)) := by
  have hA2 : IntervalIntegrable (fun τ => m τ * D τ * A τ + m τ * D τ * Q τ) volume α β :=
    hmA.add hmQ
  have hX : IntervalIntegrable (fun t => m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t)
      volume α β := (hR1.add hR2).sub hR3
  have hG : IntervalIntegrable (fun t => ‖m2 t * D t * z t‖ + ‖m1 t * D1 t * z t‖ + ‖m t * D1 t * z1 t‖)
      volume α β := ((hR1.norm).add hR2.norm).add hR3.norm
  have hmono : ∫ t in α..β, m t * D t * K t ≤
      ∫ t in α..β, (m t * D t * A t + m t * D t * Q t - m t * D t * z2 t) := by
    refine intervalIntegral.integral_mono_on hαβ hmK (hA2.sub hmz2) ?_
    intro τ hτ
    show m τ * D τ * K τ ≤ m τ * D τ * A τ + m τ * D τ * Q τ - m τ * D τ * z2 τ
    have h := mul_le_mul_of_nonneg_left (hKle τ hτ) (mul_nonneg (hm0 τ hτ) (hD0 τ hτ))
    have e : m τ * D τ * (A τ + Q τ - z2 τ) = m τ * D τ * A τ + m τ * D τ * Q τ - m τ * D τ * z2 τ := by
      ring
    rw [← e]
    exact h
  have hsplit : ∫ t in α..β, (m t * D t * A t + m t * D t * Q t - m t * D t * z2 t) =
      (∫ t in α..β, m t * D t * A t) + (∫ t in α..β, m t * D t * Q t) -
        ∫ t in α..β, m t * D t * z2 t := by
    rw [intervalIntegral.integral_sub hA2 hmz2, intervalIntegral.integral_add hmA hmQ]
  have hneg : -∫ t in α..β, (m2 t * D t * z t + m1 t * D1 t * z t - m t * D1 t * z1 t) ≤
      ∫ t in α..β, (‖m2 t * D t * z t‖ + ‖m1 t * D1 t * z t‖ + ‖m t * D1 t * z1 t‖) := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hαβ hX.neg hG ?_
    intro τ _
    have h1 := neg_le_abs (m2 τ * D τ * z τ + m1 τ * D1 τ * z τ - m τ * D1 τ * z1 τ)
    have h2 := abs_add_three (m2 τ * D τ * z τ) (m1 τ * D1 τ * z τ) (-(m τ * D1 τ * z1 τ))
    have h3 : m2 τ * D τ * z τ + m1 τ * D1 τ * z τ + -(m τ * D1 τ * z1 τ) =
        m2 τ * D τ * z τ + m1 τ * D1 τ * z τ - m τ * D1 τ * z1 τ := by ring
    rw [h3] at h2
    simp only [Real.norm_eq_abs]
    have h4 : |-(m τ * D1 τ * z1 τ)| = |m τ * D1 τ * z1 τ| := abs_neg _
    linarith [h1, h2, h4]
  rw [hsplit, hibp] at hmono
  have hb := neg_le_abs ((m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α))
  have key := add_le_add hb hneg
  have hmono' := hmono
  rw [sub_eq_add_neg, ← sub_eq_add_neg] at hmono'
  calc ∫ t in α..β, m t * D t * K t ≤ _ := hmono
    _ ≤ (∫ t in α..β, m t * D t * A t) + (∫ t in α..β, m t * D t * Q t) +
        (|(m β * D β * z1 β - m α * D α * z1 α) - (m1 β * D β * z β - m1 α * D α * z α)| +
          (∫ t in α..β, (‖m2 t * D t * z t‖ + ‖m1 t * D1 t * z t‖ + ‖m t * D1 t * z1 t‖))) := by
      rw [add_comm (|_|) _]
      linarith [key]
    _ = _ := by ring

/-! Named functions of one time variable used by `pair_chord_ibp`. -/

/-- The weight `μ(r)` along a pair. -/
noncomputable def e1m {n : ℕ} (a : StressPaths n) (H : ℝ) (i j : Fin n) : ℝ → ℝ :=
  fun τ => stressMu (scaledR a H τ i j)

/-- The derivative `μ'(r) ⟨N, W⟩` of `e1m`. -/
noncomputable def e1m1 {n : ℕ} (a : StressPaths n) (H : ℝ) (i j : Fin n) : ℝ → ℝ :=
  fun τ => deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)

/-- The a.e. second derivative of `e1m1` (formula of `mu_path`). -/
noncomputable def e1m2 {n : ℕ} (p : StressParams) (a : StressPaths n) (H : ℝ) (i j : Fin n) : ℝ → ℝ :=
  fun τ => deriv (deriv stressMu) (scaledR a H τ i j) *
      inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2 +
    deriv stressMu (scaledR a H τ i j) *
      ((‖scaledW a H τ i j‖ ^ 2 - inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) ^ 2) /
          scaledR a H τ i j +
        inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j))

/-- The weight `ψ(W) χ_u` along a pair. -/
noncomputable def e1D {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u : ℝ) : ℝ → ℝ :=
  fun τ => stressPsi (scaledW a H τ i j) * chiU a H b i j u τ

/-- The a.e. derivative of `e1D` (formula of `weight_path`). -/
noncomputable def e1D1 {n : ℕ} (p : StressParams) (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n)
    (u : ℝ) : ℝ → ℝ :=
  fun τ => fderiv ℝ stressPsi (scaledW a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j) *
      chiU a H b i j u τ +
    stressPsi (scaledW a H τ i j) *
      fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
        (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))

/-- Second-order integration by parts for `m D z''` (`double_ibp` applied to the facts of `mu_path`,
`weight_path` and `chordGap_derivatives`). -/
theorem e1_ibp_eq {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    ∫ t in (0:ℝ)..(H * s), e1m a H i j t * e1D a H b i j u t * chordGap2 p φ a P H b i j u t =
      ((e1m a H i j (H * s) * e1D a H b i j u (H * s) * chordGap1 φ a P H b i j u (H * s) -
          e1m a H i j 0 * e1D a H b i j u 0 * chordGap1 φ a P H b i j u 0) -
        (e1m1 a H i j (H * s) * e1D a H b i j u (H * s) * chordGap φ a P H b i j u (H * s) -
          e1m1 a H i j 0 * e1D a H b i j u 0 * chordGap φ a P H b i j u 0)) +
      ∫ t in (0:ℝ)..(H * s), (e1m2 p a H i j t * e1D a H b i j u t * chordGap φ a P H b i j u t +
          e1m1 a H i j t * e1D1 p a H b i j u t * chordGap φ a P H b i j u t -
          e1m a H i j t * e1D1 p a H b i j u t * chordGap1 φ a P H b i j u t) := by
  obtain ⟨Cμ, -, hμ⟩ := mu_path
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hμ p a ha hH hs hij
  obtain ⟨Cw, -, hw⟩ := weight_path
  obtain ⟨hDac, hDd, -⟩ := hw p a ha hH hs b i j u hu
  obtain ⟨hzac, hzd, hz1ac, hz1d, -⟩ := chordGap_derivatives p a ha hH hs P hφ b i j u
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  exact double_ibp (m := e1m a H i j) (m1 := e1m1 a H i j) (m2 := e1m2 p a H i j)
    (D := e1D a H b i j u) (D1 := e1D1 p a H b i j u) (z := chordGap φ a P H b i j u)
    (z1 := chordGap1 φ a P H b i j u) (z2 := chordGap2 p φ a P H b i j u) hHs0 h2 h3 hDac hzac hz1ac
    (Filter.Eventually.of_forall fun t ht => h1 t ht) h4 hDd (Filter.Eventually.of_forall fun t ht => hzd t ht)
    hz1d

/-- Harnack bound for the velocity weight along a chord: `χ_u ≤ e^{‖x - y‖} χ_y`. -/
theorem harnack_chord (x y b : Pos) (u : ℝ) (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    velocityWeight (chord u x y - b) ≤ Real.exp ‖x - y‖ * velocityWeight (y - b) := by
  obtain ⟨-, -, -, -, hH⟩ := velocityWeight_facts
  have e : chord u x y - b = (y - b) + u • (x - y) := by
    unfold chord
    simp only [smul_sub, sub_smul, one_smul]
    abel
  have hn : ‖u • (x - y)‖ ≤ ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg hu0]
    exact mul_le_of_le_one_left (norm_nonneg _) hu1
  rw [e]
  refine (hH (y - b) (u • (x - y))).trans ?_
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hn) (velocityWeight_facts.2.1 (y - b)).1.le

/-- Swap of the chord endpoints: `chord u x y = chord (1 - u) y x`. -/
theorem chord_swap (x y : Pos) (u : ℝ) : chord u x y = chord (1 - u) y x := by
  unfold chord
  simp only [sub_sub_cancel]
  abel

/-- Scalar kinetic bound: frame-weighted chord term is controlled by the endpoint kinetic terms. -/
theorem kin_pointwise {μ ψ χu qj qi χj χi u E : ℝ} (hμ : 0 ≤ μ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hqj : 0 ≤ qj) (hqi : 0 ≤ qi) (hχj : 0 ≤ χj) (hχi : 0 ≤ χi) (hχu : 0 ≤ χu)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (hE : 0 ≤ E)
    (hEj : ψ ≠ 0 → χu ≤ E * χj) (hEi : ψ ≠ 0 → χu ≤ E * χi) :
    μ * (ψ * χu) * ((1 - u) * qj + u * qi) ≤ E * (μ * ψ * (χj * qj + χi * qi)) := by
  by_cases hψ : ψ = 0
  · simp [hψ]
  have hEj' := hEj hψ
  have hEi' := hEi hψ
  have h1u : (0 : ℝ) ≤ 1 - u := by linarith
  have hP : 0 ≤ μ * ψ := mul_nonneg hμ hψ0
  have a1 : χu * ((1 - u) * qj) ≤ E * χj * ((1 - u) * qj) :=
    mul_le_mul_of_nonneg_right hEj' (mul_nonneg h1u hqj)
  have a2 : E * χj * ((1 - u) * qj) ≤ E * χj * qj :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hqj (by linarith))
      (mul_nonneg hE hχj)
  have b1 : χu * (u * qi) ≤ E * χi * (u * qi) :=
    mul_le_mul_of_nonneg_right hEi' (mul_nonneg hu0 hqi)
  have b2 : E * χi * (u * qi) ≤ E * χi * qi :=
    mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hqi hu1) (mul_nonneg hE hχi)
  calc μ * (ψ * χu) * ((1 - u) * qj + u * qi)
      = (μ * ψ) * (χu * ((1 - u) * qj) + χu * (u * qi)) := by ring
    _ ≤ (μ * ψ) * ((E * χj * qj) + (E * χi * qi)) :=
        mul_le_mul_of_nonneg_left (add_le_add ((a1.trans a2)) (b1.trans b2)) hP
    _ = E * (μ * ψ * (χj * qj + χi * qi)) := by ring

/-- An indicator `1_{w ≤ c}` times an interval integrable function, with `w` continuous on `[α, β]`. -/
theorem ind_le_intervalIntegrable {α β c : ℝ} (hαβ : α ≤ β) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Icc α β)) (hh : IntervalIntegrable h volume α β) :
    IntervalIntegrable (fun τ => (if w τ ≤ c then (1 : ℝ) else 0) * h τ) volume α β := by
  rw [intervalIntegrable_iff, uIoc_of_le hαβ] at hh ⊢
  have hS : IsClosed (Icc α β ∩ w ⁻¹' Iic c) :=
    hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  have hmeas : MeasurableSet (Icc α β ∩ w ⁻¹' Iic c) := hS.measurableSet
  refine (hh.indicator hmeas).congr_fun ?_ measurableSet_Ioc
  intro τ hτ
  have hτI : τ ∈ Icc α β := Ioc_subset_Icc_self hτ
  by_cases hc : w τ ≤ c
  · simp [Set.indicator, hτI, hc]
  · simp [Set.indicator, hτI, hc]

/-- The same for the indicator `1_{c ≤ w}`. -/
theorem ind_ge_intervalIntegrable {α β c : ℝ} (hαβ : α ≤ β) {w h : ℝ → ℝ}
    (hw : ContinuousOn w (Icc α β)) (hh : IntervalIntegrable h volume α β) :
    IntervalIntegrable (fun τ => (if c ≤ w τ then (1 : ℝ) else 0) * h τ) volume α β := by
  rw [intervalIntegrable_iff, uIoc_of_le hαβ] at hh ⊢
  have hS : IsClosed (Icc α β ∩ w ⁻¹' Ici c) :=
    hw.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hmeas : MeasurableSet (Icc α β ∩ w ⁻¹' Ici c) := hS.measurableSet
  refine (hh.indicator hmeas).congr_fun ?_ measurableSet_Ioc
  intro τ hτ
  have hτI : τ ∈ Icc α β := Ioc_subset_Icc_self hτ
  by_cases hc : c ≤ w τ
  · simp [Set.indicator, hτI, hc]
  · simp [Set.indicator, hτI, hc]

/-- Conversion of a set integral over `Icc 0 (H s)` into an interval integral. -/
theorem icc_eq_interval (f : ℝ → ℝ) {x : ℝ} (hx : 0 ≤ x) :
    ∫ τ in Icc 0 x, f τ = ∫ τ in (0:ℝ)..x, f τ := by
  rw [intervalIntegral.integral_of_le hx, integral_Icc_eq_integral_Ioc]

/-- The stress weight vanishes beyond `‖w‖ = 11`, so `ψ(w) ≤ 1_{‖w‖ ≤ 11}`. -/
theorem psi_le_ind (w : Pos) : stressPsi w ≤ (if ‖w‖ ≤ 11 then (1 : ℝ) else 0) := by
  obtain ⟨-, hb, -, h11, -⟩ := stressPsi_facts
  split_ifs with h
  · exact (hb w).2
  · rw [h11 w (not_le.mp h).le]

/-- Scalar bound for the `z'` remainder (endpoint and interior). -/
theorem pw_z1 {μ ψ χ V W z1 : ℝ} (hμ : 0 ≤ μ) (hψ0 : 0 ≤ ψ) (hψ1 : ψ ≤ 1)
    (hψind : ψ ≤ (if W ≤ 11 then (1 : ℝ) else 0)) (hχ : 0 ≤ χ) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hz : |z1| ≤ 3 * (1 + V + W)) :
    |μ * (ψ * χ) * z1| ≤ 36 * (μ * (if W ≤ 11 then (1 : ℝ) else 0) * χ * (1 + V)) := by
  by_cases h : W ≤ 11
  · rw [if_pos h] at hψind ⊢
    have hnn : 0 ≤ μ * (ψ * χ) := by positivity
    rw [abs_mul, abs_of_nonneg hnn]
    have hz' : 3 * (1 + V + W) ≤ 36 * (1 + V) := by linarith
    have hmχ : 0 ≤ μ * χ := mul_nonneg hμ hχ
    calc μ * (ψ * χ) * |z1| ≤ μ * χ * |z1| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          rw [mul_comm ψ χ]
          exact mul_le_of_le_one_right hmχ hψ1 |>.trans' (le_refl _) |> fun _ =>
            by nlinarith [mul_nonneg hμ hχ]
      _ ≤ μ * χ * (3 * (1 + V + W)) := mul_le_mul_of_nonneg_left hz hmχ
      _ ≤ μ * χ * (36 * (1 + V)) := mul_le_mul_of_nonneg_left hz' hmχ
      _ = 36 * (μ * 1 * χ * (1 + V)) := by ring
  · rw [if_neg h] at hψind ⊢
    have hψ : ψ = 0 := le_antisymm hψind hψ0
    simp [hψ]

/-- Scalar bound for the `m' · D · z` remainder, using `r |m'| ≤ C μ ‖W‖` and `z ≤ 2r`. -/
theorem pw_m1 {m1 r μ ψ χ W z C : ℝ} (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hz : z ≤ 2 * r)
    (hm1 : r * |m1| ≤ C * μ * W) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hψ0 : 0 ≤ ψ)
    (hψind : ψ ≤ (if W ≤ 11 then (1 : ℝ) else 0)) (hχ : 0 ≤ χ) (hW : 0 ≤ W) :
    |m1 * (ψ * χ) * z| ≤ 22 * (C * (μ * (if W ≤ 11 then (1 : ℝ) else 0) * χ)) := by
  by_cases h : W ≤ 11
  · rw [if_pos h] at hψind ⊢
    have hnn : 0 ≤ ψ * χ := mul_nonneg hψ0 hχ
    rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hz0]
    have hA : 0 ≤ C * μ * W := by positivity
    calc |m1| * (ψ * χ) * z ≤ |m1| * (ψ * χ) * (2 * r) :=
          mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) hnn)
      _ = 2 * (ψ * χ) * (r * |m1|) := by ring
      _ ≤ 2 * (ψ * χ) * (C * μ * W) := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ ≤ 2 * (1 * χ) * (C * μ * W) := by
          apply mul_le_mul_of_nonneg_right _ hA
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          exact mul_le_mul_of_nonneg_right hψind hχ
      _ ≤ 2 * (1 * χ) * (C * μ * 11) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = 22 * (C * (μ * 1 * χ)) := by ring
  · rw [if_neg h] at hψind ⊢
    have hψ : ψ = 0 := le_antisymm hψind hψ0
    simp [hψ]

/-- Scalar bound for the second derivative remainder, from `mu_second_scalar`. -/
theorem pw_m2 {m2 r μ ψ χ z Cm W A : ℝ} (hr : 0 < r) (hz0 : 0 ≤ z) (hz : z ≤ 2 * r)
    (h2 : |r * m2| ≤ 5 * Cm * ((if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) + μ * A))
    (hCm : 0 ≤ Cm) (hμ : 0 ≤ μ) (hA : 0 ≤ A) (hψ0 : 0 ≤ ψ)
    (hψind : ψ ≤ (if W ≤ 11 then (1 : ℝ) else 0)) (hχ : 0 ≤ χ) (hW : 0 ≤ W) :
    |m2 * (ψ * χ) * z| ≤
      10 * Cm * ((if W ≤ 11 then (1 : ℝ) else 0) * χ * (if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) +
        (if W ≤ 11 then (1 : ℝ) else 0) * χ * (μ * A)) := by
  have hS : 0 ≤ (if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) + μ * A := by
    have : 0 ≤ (if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) := by
      split_ifs <;> positivity
    have : 0 ≤ μ * A := mul_nonneg hμ hA
    linarith
  have hnn : 0 ≤ ψ * χ := mul_nonneg hψ0 hχ
  have hrm : |r * m2| = r * |m2| := by rw [abs_mul, abs_of_pos hr]
  have hstep : |m2 * (ψ * χ) * z| ≤ 2 * (ψ * χ) * |r * m2| := by
    have e : |m2 * (ψ * χ) * z| = |m2| * (ψ * χ) * z := by
      rw [abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg hz0]
    have h3 : |m2| * (ψ * χ) * z ≤ |m2| * (ψ * χ) * (2 * r) :=
      mul_le_mul_of_nonneg_left hz (mul_nonneg (abs_nonneg _) hnn)
    rw [e, hrm]
    calc |m2| * (ψ * χ) * z ≤ |m2| * (ψ * χ) * (2 * r) := h3
      _ = 2 * (ψ * χ) * (r * |m2|) := by ring
  calc |m2 * (ψ * χ) * z| ≤ 2 * (ψ * χ) * |r * m2| := hstep
    _ ≤ 2 * (ψ * χ) * (5 * Cm * ((if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) + μ * A)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 10 * Cm * (ψ * χ) * ((if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) + μ * A) := by ring
    _ ≤ 10 * Cm * ((if W ≤ 11 then (1 : ℝ) else 0) * χ) *
          ((if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) + μ * A) := by
        apply mul_le_mul_of_nonneg_right _ hS
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact mul_le_mul_of_nonneg_right hψind hχ
    _ = 10 * Cm * ((if W ≤ 11 then (1 : ℝ) else 0) * χ * (if 1 ≤ r then μ ^ 2 * W ^ 2 else 0) +
        (if W ≤ 11 then (1 : ℝ) else 0) * χ * (μ * A)) := by ring

/-- Scalar bound for `m' · D1 · z` with `|D1| ≤ C_w 1_{‖W‖ ≤ 11} χ A`. -/
theorem pw_m1D1 {m1 r μ χ W z C Cw D1 A : ℝ} (hr : 0 ≤ r) (hz0 : 0 ≤ z) (hz : z ≤ 2 * r)
    (hm1 : r * |m1| ≤ C * μ * W) (hC : 0 ≤ C) (hμ : 0 ≤ μ) (hχ : 0 ≤ χ) (hW : 0 ≤ W)
    (hA : 0 ≤ A) (hCw : 0 ≤ Cw)
    (hD1 : |D1| ≤ Cw * (if W ≤ 11 then (1 : ℝ) else 0) * χ * A) :
    |m1 * D1 * z| ≤ 22 * (Cw * C * (μ * (if W ≤ 11 then (1 : ℝ) else 0) * χ * A)) := by
  by_cases h : W ≤ 11
  · rw [if_pos h] at hD1 ⊢
    rw [abs_mul, abs_mul, abs_of_nonneg hz0]
    have hX : 0 ≤ Cw * (1:ℝ) * χ * A := by positivity
    calc |m1| * |D1| * z ≤ |m1| * (Cw * 1 * χ * A) * (2 * r) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hD1 (abs_nonneg _)) hz (hz0) (by positivity)
      _ = 2 * (Cw * 1 * χ * A) * (r * |m1|) := by ring
      _ ≤ 2 * (Cw * 1 * χ * A) * (C * μ * W) := mul_le_mul_of_nonneg_left hm1 (by positivity)
      _ ≤ 2 * (Cw * 1 * χ * A) * (C * μ * 11) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact mul_le_mul_of_nonneg_left h (by positivity)
      _ = 22 * (Cw * C * (μ * 1 * χ * A)) := by ring
  · rw [if_neg h] at hD1 ⊢
    have hD : |D1| = 0 := le_antisymm (by simpa using hD1) (abs_nonneg _)
    simp [hD]

/-- Scalar bound for `μ · D1 · z'` with `|D1| ≤ C_w 1_{‖W‖ ≤ 11} χ A` and `|z'| ≤ 3(1 + V + ‖W‖)`. -/
theorem pw_mD1z1 {μ χ V W z1 Cw D1 A : ℝ} (hμ : 0 ≤ μ) (hχ : 0 ≤ χ) (hV : 0 ≤ V) (hW : 0 ≤ W)
    (hA : 0 ≤ A) (hCw : 0 ≤ Cw)
    (hD1 : |D1| ≤ Cw * (if W ≤ 11 then (1 : ℝ) else 0) * χ * A)
    (hz : |z1| ≤ 3 * (1 + V + W)) :
    |μ * D1 * z1| ≤ 36 * (Cw * (μ * (if W ≤ 11 then (1 : ℝ) else 0) * χ * (1 + V) * A)) := by
  by_cases h : W ≤ 11
  · rw [if_pos h] at hD1 ⊢
    rw [abs_mul, abs_mul, abs_of_nonneg hμ]
    have hz' : 3 * (1 + V + W) ≤ 36 * (1 + V) := by linarith
    have hX : 0 ≤ Cw * 1 * χ * A := by positivity
    calc μ * |D1| * |z1| ≤ μ * (Cw * 1 * χ * A) * (3 * (1 + V + W)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hD1 hμ) hz (abs_nonneg _) (by positivity)
      _ ≤ μ * (Cw * 1 * χ * A) * (36 * (1 + V)) :=
          mul_le_mul_of_nonneg_left hz' (by positivity)
      _ = 36 * (Cw * (μ * 1 * χ * (1 + V) * A)) := by ring
  · rw [if_neg h] at hD1 ⊢
    have hD : |D1| = 0 := le_antisymm (by simpa using hD1) (abs_nonneg _)
    simp [hD]

/-- Continuity of the frame-quadratic form along the frame path `τ ↦ quad φ (frameZ k) (frameH k)`. -/
theorem quad_frame_cont {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (k : Fin n) :
    ContinuousOn (fun τ => quad φ (frameZ a P H τ b k) (frameH a P H τ b k)) (Icc 0 (H * s)) := by
  have hC2 : ContDiff ℝ (2 : ℕ∞) φ := hφ.2.1.of_le (by exact_mod_cast le_top)
  have hFD : Continuous (fderiv ℝ (gradient φ)) :=
    (chord_gradient_contDiff hC2).continuous_fderiv (by norm_num)
  have hZ := (chord_frame_facts p a ha hH hs P b k).2.1
  have hHc := (chord_frame_facts p a ha hH hs P b k).2.2.1
  have h1 := (hFD.comp_continuousOn hZ).clm_apply hHc
  unfold quad
  exact h1.inner hHc

/-- Integrability of the one-variable functions entering `ibp_core` for one pair and `u`. -/
theorem e1_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    IntervalIntegrable (fun τ => e1m a H i j τ * e1D a H b i j u τ * chordK a P H τ b φ i j u)
        volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m a H i j τ * e1D a H b i j u τ *
        ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
          u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i))) volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m a H i j τ * e1D a H b i j u τ * (2 * accelSum p a H τ i j))
        volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m a H i j τ * e1D a H b i j u τ * chordGap2 p φ a P H b i j u τ)
        volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m2 p a H i j τ * e1D a H b i j u τ * chordGap φ a P H b i j u τ)
        volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m1 a H i j τ * e1D1 p a H b i j u τ * chordGap φ a P H b i j u τ)
        volume 0 (H * s) ∧
    IntervalIntegrable (fun τ => e1m a H i j τ * e1D1 p a H b i j u τ * chordGap1 φ a P H b i j u τ)
        volume 0 (H * s) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have ic : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (H * s)) → IntervalIntegrable f volume 0 (H * s) :=
    fun f hf => ContinuousOn.intervalIntegrable (by rwa [uIcc_of_le hHs0])
  have hcu : ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 (H * s)) → ContinuousOn f (uIcc 0 (H * s)) :=
    fun f hf => by rwa [uIcc_of_le hHs0]
  have accC : ∀ f : ℝ → ℝ, AbsolutelyContinuousOnInterval f 0 (H * s) →
      ContinuousOn f (Icc 0 (H * s)) := fun f hf => by
    have h := hf.continuousOn
    rwa [uIcc_of_le hHs0] at h
  obtain ⟨Cμ, -, hμ⟩ := mu_path
  obtain ⟨h1, h2, h3, h4, -, -⟩ := hμ p a ha hH hs hij
  obtain ⟨Cw, -, hw⟩ := weight_path
  obtain ⟨hDac, hDd, -⟩ := hw p a ha hH hs b i j u hu
  obtain ⟨hzac, -, hz1ac, hz1d, hKc⟩ := chordGap_derivatives p a ha hH hs P hφ b i j u
  -- integrability of the derivatives
  have hm2i : IntervalIntegrable (e1m2 p a H i j) volume 0 (H * s) :=
    (ac_ftc (f := e1m1 a H i j) (f' := e1m2 p a H i j) hHs0 h3 h4).1
  have hD1i : IntervalIntegrable (e1D1 p a H b i j u) volume 0 (H * s) :=
    (ac_ftc (f := e1D a H b i j u) (f' := e1D1 p a H b i j u) hHs0 hDac hDd).1
  have hz2i : IntervalIntegrable (chordGap2 p φ a P H b i j u) volume 0 (H * s) :=
    (ac_ftc (f := chordGap1 φ a P H b i j u) (f' := chordGap2 p φ a P H b i j u) hHs0 hz1ac hz1d).1
  have hAi : IntervalIntegrable (fun τ => scaledAccel p a H τ i) volume 0 (H * s) :=
    scaledAccel_intervalIntegrable p a ha hH hs i
  have hAj : IntervalIntegrable (fun τ => scaledAccel p a H τ j) volume 0 (H * s) :=
    scaledAccel_intervalIntegrable p a ha hH hs j
  have hQi : IntervalIntegrable (fun τ => accelSum p a H τ i j) volume 0 (H * s) :=
    hAi.norm.add hAj.norm
  -- continuity of the frame-dependent pieces
  have cm : ContinuousOn (e1m a H i j) (Icc 0 (H * s)) := accC _ h2
  have cD : ContinuousOn (e1D a H b i j u) (Icc 0 (H * s)) := accC _ hDac
  have cz : ContinuousOn (chordGap φ a P H b i j u) (Icc 0 (H * s)) := accC _ hzac
  have cz1 : ContinuousOn (chordGap1 φ a P H b i j u) (Icc 0 (H * s)) := accC _ hz1ac
  have cm1 : ContinuousOn (e1m1 a H i j) (Icc 0 (H * s)) := accC _ h3
  have cA : ContinuousOn (fun τ => (1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
      u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i)) (Icc 0 (H * s)) :=
    (continuousOn_const.mul (quad_frame_cont p a ha P hH hs hφ b j)).add
      (continuousOn_const.mul (quad_frame_cont p a ha P hH hs hφ b i))
  have hQ2 : IntervalIntegrable (fun τ => 2 * accelSum p a H τ i j) volume 0 (H * s) :=
    hQi.const_mul 2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ic _ ((cm.mul cD).mul hKc)
  · exact ic _ ((cm.mul cD).mul cA)
  · exact hQ2.continuousOn_mul (hcu _ (cm.mul cD))
  · exact hz2i.continuousOn_mul (hcu _ (cm.mul cD))
  · convert hm2i.mul_continuousOn (hcu _ (cD.mul cz)) using 1
    funext τ
    simp only [Pi.mul_apply]
    ring
  · convert hD1i.continuousOn_mul (hcu _ (cm1.mul cz)) using 1
    funext τ
    simp only [Pi.mul_apply]
    ring
  · convert hD1i.continuousOn_mul (hcu _ (cm.mul cz1)) using 1
    funext τ
    simp only [Pi.mul_apply]
    ring

/-- An absolutely continuous real function on `[0, x]` is continuous on `Icc 0 x`. -/
theorem ac_continuousOn_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℝ → E} {x : ℝ}
    (hx : 0 ≤ x) (hf : AbsolutelyContinuousOnInterval f 0 x) : ContinuousOn f (Icc 0 x) := by
  have h := hf.continuousOn
  rwa [uIcc_of_le hx] at h

/-- Continuity of the scaled positions, on the time interval. -/
theorem scaledV_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i : Fin n) :
    ContinuousOn (fun τ => scaledV a H τ i) (Icc 0 (H * s)) :=
  (path_regularity p a ha hH hs i).2.2.2.2

/-- Extension of an interior inequality between continuous functions to the closed interval `[0, x]`. -/
theorem closure_bound {f g : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hC : ∀ τ ∈ Ioo (0 : ℝ) x, f τ ≤ g τ)
    (hf : ContinuousOn f (Icc 0 x)) (hg : ContinuousOn g (Icc 0 x)) :
    ∀ τ ∈ Icc (0 : ℝ) x, f τ ≤ g τ := by
  have hcl : closure (Ioo (0 : ℝ) x) = Icc 0 x := closure_Ioo hx.ne
  intro τ hτ
  have hτc : τ ∈ closure (Ioo (0 : ℝ) x) := by rw [hcl]; exact hτ
  exact le_on_closure hC (by rw [hcl]; exact hf) (by rw [hcl]; exact hg) hτc

/-- Kinetic majorant (E1, first term): the chord kinetic term is bounded by `e^{11}` times the endpoint kinetic
terms, weighted by `μ ψ`. -/
theorem kin_term_bound {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ τ in (0:ℝ)..(H * s), e1m a H i j τ * e1D a H b i j u τ *
        ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
          u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i))) ≤
      Real.exp 11 * ∫ τ in (0:ℝ)..(H * s), stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
        (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hH1 : 1 ≤ H := by
    obtain ⟨k, -, h1, -⟩ := hH
    exact h1
  have hAI := (e1_integrable p a ha P hH hs hφ b i j hij u hu).2.1
  have hC : ContDiff ℝ (⊤ : ℕ∞) φ := hφ.2.1
  have hconv : ConvexOn ℝ univ φ := hφ.1.1
  obtain ⟨Cμ, -, hμ⟩ := mu_path
  obtain ⟨-, hμac, -, -, -, -⟩ := hμ p a ha hH hs hij
  have cμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    ac_continuousOn_Icc hHs0 hμac
  have cψ : ContinuousOn (fun τ => stressPsi (scaledW a H τ i j)) (Icc 0 (H * s)) :=
    (stressPsi_facts.1.continuous).comp_continuousOn
      ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j))
  have cKi := kinetic_cont ha P hH1 hs b hC i
  have cKj := kinetic_cont ha P hH1 hs b hC j
  have hKin : IntervalIntegrable (fun τ => stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j)) volume 0 (H * s) :=
    ContinuousOn.intervalIntegrable (by
      rw [uIcc_of_le hHs0]
      exact (cμ.mul cψ).mul (cKi.add cKj))
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hHs0 hAI (hKin.const_mul _) ?_
  intro τ hτ
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos_le_one _).1.le
  have hψ0 : 0 ≤ stressPsi (scaledW a H τ i j) := (stressPsi_facts.2.1 _).1
  have hψ1 : stressPsi (scaledW a H τ i j) ≤ 1 := (stressPsi_facts.2.1 _).2
  have hχu : 0 ≤ chiU a H b i j u τ := (velocityWeight_facts.2.1 _).1.le
  have hχj : 0 ≤ velocityWeight (scaledV a H τ j - frameVec b) := (velocityWeight_facts.2.1 _).1.le
  have hχi : 0 ≤ velocityWeight (scaledV a H τ i - frameVec b) := (velocityWeight_facts.2.1 _).1.le
  have hqj : 0 ≤ quad φ (frameZ a P H τ b j) (frameH a P H τ b j) :=
    quad_nonneg_of_convex hconv hC _ _
  have hqi : 0 ≤ quad φ (frameZ a P H τ b i) (frameH a P H τ b i) :=
    quad_nonneg_of_convex hconv hC _ _
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 1 := hu.2
  have hEj : stressPsi (scaledW a H τ i j) ≠ 0 →
      chiU a H b i j u τ ≤ Real.exp 11 * velocityWeight (scaledV a H τ j - frameVec b) := by
    intro hψ
    have hW : ‖scaledW a H τ i j‖ ≤ 11 := by
      by_contra hc
      exact hψ (stressPsi_facts.2.2.2.1 _ (not_le.mp hc).le)
    have h1 := harnack_chord (scaledV a H τ i) (scaledV a H τ j) (frameVec b) u hu0 hu1
    have h2 : Real.exp ‖scaledV a H τ i - scaledV a H τ j‖ ≤ Real.exp 11 := Real.exp_le_exp.mpr hW
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hχj)
  have hEi : stressPsi (scaledW a H τ i j) ≠ 0 →
      chiU a H b i j u τ ≤ Real.exp 11 * velocityWeight (scaledV a H τ i - frameVec b) := by
    intro hψ
    have hW : ‖scaledW a H τ i j‖ ≤ 11 := by
      by_contra hc
      exact hψ (stressPsi_facts.2.2.2.1 _ (not_le.mp hc).le)
    have h1 := harnack_chord (scaledV a H τ j) (scaledV a H τ i) (frameVec b) (1 - u)
      (by linarith) (by linarith)
    rw [← chord_swap] at h1
    have h2 : Real.exp ‖scaledV a H τ j - scaledV a H τ i‖ ≤ Real.exp 11 :=
      Real.exp_le_exp.mpr (by rw [norm_sub_rev]; exact hW)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 hχi)
  have key := kin_pointwise hμ0 hψ0 hψ1 hqj hqi hχj hχi hχu hu0 hu1 (Real.exp_pos 11).le hEj hEi
  have e : kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j =
      velocityWeight (scaledV a H τ i - frameVec b) *
          quad φ (frameZ a P H τ b i) (frameH a P H τ b i) +
        velocityWeight (scaledV a H τ j - frameVec b) *
          quad φ (frameZ a P H τ b j) (frameH a P H τ b j) := by
    unfold kineticTerm frameChi
    ring
  show e1m a H i j τ * e1D a H b i j u τ *
      ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
        u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i)) ≤
    Real.exp 11 * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j))
  rw [e]
  calc e1m a H i j τ * e1D a H b i j u τ *
        ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
          u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i))
      = stressMu (scaledR a H τ i j) * (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) *
          ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
            u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i)) := rfl
    _ ≤ Real.exp 11 * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (velocityWeight (scaledV a H τ j - frameVec b) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
            velocityWeight (scaledV a H τ i - frameVec b) * quad φ (frameZ a P H τ b i) (frameH a P H τ b i))) :=
        key
    _ = Real.exp 11 * (stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (velocityWeight (scaledV a H τ i - frameVec b) * quad φ (frameZ a P H τ b i) (frameH a P H τ b i) +
            velocityWeight (scaledV a H τ j - frameVec b) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j))) := by
        ring

/-- Continuity of the chord velocity `V_u = chord u V_i V_j` along the path. -/
theorem vu_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (u : ℝ) :
    ContinuousOn (fun τ => Vu a H τ i j u) (Icc 0 (H * s)) := by
  unfold Vu chord
  have h1 : ContinuousOn (fun τ => (1 - u) • scaledV a H τ j) (Icc 0 (H * s)) :=
    (continuousOn_const (c := (1 - u))).smul (scaledV_cont p a ha hH hs j)
  have h2 : ContinuousOn (fun τ => u • scaledV a H τ i) (Icc 0 (H * s)) :=
    (continuousOn_const (c := u)).smul (scaledV_cont p a ha hH hs i)
  exact h1.add h2

/-- The continuous weight `μ · χ_u · (1 + ‖V_u - b‖)` on the time interval. -/
theorem weight_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) :
    ContinuousOn (fun τ => stressMu (scaledR a H τ i j) * chiU a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖)) (Icc 0 (H * s)) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨Cμ, -, hμ⟩ := mu_path
  obtain ⟨-, hμac, -, -, -, -⟩ := hμ p a ha hH hs hij
  have cμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    ac_continuousOn_Icc hHs0 hμac
  have hvu := vu_cont p a ha hH hs i j u
  have cχ : ContinuousOn (fun τ => chiU a H b i j u τ) (Icc 0 (H * s)) :=
    (velocityWeight_facts.1.continuous).comp_continuousOn
      (hvu.sub (continuousOn_const (c := frameVec b)))
  have cV : ContinuousOn (fun τ => 1 + ‖Vu a H τ i j u - frameVec b‖) (Icc 0 (H * s)) :=
    continuousOn_const.add (hvu.sub (continuousOn_const (c := frameVec b))).norm
  exact (cμ.mul cχ).mul cV

/-- The integrand `pairInd (1 + ‖V_u - b‖) accelSum` is interval integrable. -/
theorem pairInd_acc_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    (i j : Fin n) (hij : i ≠ j) (u : ℝ) :
    IntervalIntegrable (fun τ => pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
      accelSum p a H τ i j) volume 0 (H * s) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hcont := weight_cont p a ha hH hs b i j hij u
  have hacc : IntervalIntegrable (fun τ => accelSum p a H τ i j) volume 0 (H * s) :=
    (scaledAccel_intervalIntegrable p a ha hH hs i).norm.add
      (scaledAccel_intervalIntegrable p a ha hH hs j).norm
  have hh : IntervalIntegrable (fun τ => stressMu (scaledR a H τ i j) * chiU a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) volume 0 (H * s) :=
    hacc.continuousOn_mul (by rw [uIcc_of_le hHs0]; exact hcont)
  have hw : ContinuousOn (fun τ => ‖scaledW a H τ i j‖) (Icc 0 (H * s)) :=
    ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
  have key := ind_le_intervalIntegrable (c := 11) hHs0 hw hh
  convert key using 1
  funext τ
  simp only [pairInd, ind11]
  ring

/-- The large-radius weight `1_{r ≥ 1} μ² ‖W‖² · ind11 · χ_u (1 + ‖V_u - b‖)` is interval integrable. -/
theorem S_if_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    (i j : Fin n) (hij : i ≠ j) (u : ℝ) :
    IntervalIntegrable (fun τ => (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) volume 0 (H * s) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨Cμ, -, hμ⟩ := mu_path
  obtain ⟨-, hμac, -, -, -, -⟩ := hμ p a ha hH hs hij
  have cμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    ac_continuousOn_Icc hHs0 hμac
  have hvu := vu_cont p a ha hH hs i j u
  have cχ : ContinuousOn (fun τ => chiU a H b i j u τ) (Icc 0 (H * s)) :=
    (velocityWeight_facts.1.continuous).comp_continuousOn
      (hvu.sub (continuousOn_const (c := frameVec b)))
  have cV : ContinuousOn (fun τ => 1 + ‖Vu a H τ i j u - frameVec b‖) (Icc 0 (H * s)) :=
    continuousOn_const.add (hvu.sub (continuousOn_const (c := frameVec b))).norm
  have cW : ContinuousOn (fun τ => ‖scaledW a H τ i j‖) (Icc 0 (H * s)) :=
    ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
  have cR : ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H * s)) :=
    ((((path_regularity p a ha hH hs i).2.2.1 |> ac_continuousOn_Icc hHs0).sub
      (ac_continuousOn_Icc hHs0 (path_regularity p a ha hH hs j).2.2.1)).norm)
  have h0 : ContinuousOn (fun τ => stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 *
      chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) (Icc 0 (H * s)) :=
    (((cμ.pow 2).mul (cW.pow 2)).mul cχ).mul cV
  have hh0 : IntervalIntegrable (fun τ => stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 *
      chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) volume 0 (H * s) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hHs0]; exact h0)
  have hR := ind_ge_intervalIntegrable (c := 1) hHs0 cR hh0
  have key := ind_le_intervalIntegrable (c := 11) hHs0 cW hR
  convert key using 1
  funext τ
  simp only [ind11]
  split_ifs <;> ring

/-- The `accelSum` term of the chord identity (E1, third term, before the Fubini swap). -/
theorem Q_term_bound {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
    (∫ τ in (0:ℝ)..(H * s), e1m a H i j τ * e1D a H b i j u τ * (2 * accelSum p a H τ i j)) ≤
      2 * ∫ τ in (0:ℝ)..(H * s), pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
        accelSum p a H τ i j := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hQ := (e1_integrable p a ha P hH hs hφ b i j hij u hu).2.2.1
  have hS := pairInd_acc_integrable p a ha hH hs b i j hij u
  rw [← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on hHs0 hQ (hS.const_mul 2) ?_
  intro τ hτ
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos_le_one _).1.le
  have hψ : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := psi_le_ind _
  have hχ0 : 0 ≤ chiU a H b i j u τ := (velocityWeight_facts.2.1 _).1.le
  have hV1 : (1 : ℝ) ≤ 1 + ‖Vu a H τ i j u - frameVec b‖ := by linarith [norm_nonneg (Vu a H τ i j u - frameVec b)]
  have hA0 : 0 ≤ accelSum p a H τ i j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hind0 : 0 ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  have hX : 0 ≤ stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j :=
    mul_nonneg (mul_nonneg (mul_nonneg hμ0 hind0) hχ0) hA0
  show stressMu (scaledR a H τ i j) * (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) *
      (2 * accelSum p a H τ i j) ≤
    2 * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j)
  calc stressMu (scaledR a H τ i j) * (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) *
        (2 * accelSum p a H τ i j)
      = (stressMu (scaledR a H τ i j) * chiU a H b i j u τ * (2 * accelSum p a H τ i j)) *
          stressPsi (scaledW a H τ i j) := by ring
    _ ≤ (stressMu (scaledR a H τ i j) * chiU a H b i j u τ * (2 * accelSum p a H τ i j)) *
          ind11 a H τ i j :=
        mul_le_mul_of_nonneg_left hψ (mul_nonneg (mul_nonneg (mul_nonneg hμ0 hχ0)
          (by linarith [hA0])) le_rfl |>.trans' (by positivity) |> fun h => by
            exact mul_nonneg (mul_nonneg hμ0 hχ0) (by linarith [hA0]))
    _ = 2 * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j) := by
        ring
    _ ≤ 2 * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        have h := mul_nonneg hX (sub_nonneg.mpr hV1)
        nlinarith [h, hX]

/-- Pointwise bound (interior) for the remainder `‖m2 D z‖ + ‖m1 D1 z‖ + ‖m D1 z1‖` of `ibp_core`. -/
theorem G_pointwise {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (hij : i ≠ j)
    (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (Cμ Cw Cm : ℝ) (hCμ : 0 ≤ Cμ) (hCw : 0 ≤ Cw) (hCm : 0 ≤ Cm)
    (hCmf : ∀ r : ℝ, 0 ≤ r → (r ≤ 1 → stressMu r = 1 ∧ deriv stressMu r = 0 ∧
      deriv (deriv stressMu) r = 0) ∧ 1 / (1 + r) ≤ stressMu r ∧ r * stressMu r ≤ 2 ∧
      |deriv stressMu r| ≤ Cm * stressMu r ^ 2 ∧ |deriv (deriv stressMu) r| ≤ Cm * stressMu r ^ 3)
    (hμ5 : ∀ τ ∈ Ioo (0 : ℝ) (H * s), scaledR a H τ i j *
      |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤
        Cμ * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖)
    (hD1b : ∀ τ : ℝ, |fderiv ℝ stressPsi (scaledW a H τ i j)
        (scaledAccel p a H τ i - scaledAccel p a H τ j) * chiU a H b i j u τ +
      stressPsi (scaledW a H τ i j) * fderiv ℝ velocityWeight (Vu a H τ i j u - frameVec b)
        (chord u (scaledAccel p a H τ i) (scaledAccel p a H τ j))| ≤
      Cw * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j)
    (τ : ℝ) (hτ : τ ∈ Ioo (0 : ℝ) (H * s)) :
    ‖e1m2 p a H i j τ * e1D a H b i j u τ * chordGap φ a P H b i j u τ‖ +
      ‖e1m1 a H i j τ * e1D1 p a H b i j u τ * chordGap φ a P H b i j u τ‖ +
      ‖e1m a H i j τ * e1D1 p a H b i j u τ * chordGap1 φ a P H b i j u τ‖ ≤
    10 * Cm * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) +
      (10 * Cm + 22 * Cw * Cμ + 36 * Cw) * (pairInd a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) := by
  have hH0 := speedScale_pos hH
  have hτI : τ ∈ Icc (0 : ℝ) (H * s) := Ioo_subset_Icc_self hτ
  have hr : 0 < scaledR a H τ i j := (pair_radius_regularity p a ha hH hs hij).1 τ hτI
  have hφd : Differentiable ℝ φ := hφ.2.1.differentiable (by simp)
  obtain ⟨-, hz0, hz2, hz1⟩ := chordGap_bounds hφ.1 hφd a P H b i j hu τ
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos_le_one _).1.le
  have hψ0 : 0 ≤ stressPsi (scaledW a H τ i j) := (stressPsi_facts.2.1 _).1
  have hψ1 : stressPsi (scaledW a H τ i j) ≤ 1 := (stressPsi_facts.2.1 _).2
  have hψind : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := psi_le_ind _
  have hχ0 : 0 ≤ chiU a H b i j u τ := (velocityWeight_facts.2.1 _).1.le
  have hV0 : 0 ≤ ‖Vu a H τ i j u - frameVec b‖ := norm_nonneg _
  have hW0 : 0 ≤ ‖scaledW a H τ i j‖ := norm_nonneg _
  have hA0 : 0 ≤ accelSum p a H τ i j := add_nonneg (norm_nonneg _) (norm_nonneg _)
  have hind0 : 0 ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  have hV1 : (1 : ℝ) ≤ 1 + ‖Vu a H τ i j u - frameVec b‖ := by linarith
  have hN : ‖scaledN a H τ i j‖ = 1 := norm_relN_eq_one a (τ / H) i j hr.ne'
  have hq : |inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤ ‖scaledW a H τ i j‖ := by
    have h := abs_real_inner_le_norm (scaledN a H τ i j) (scaledW a H τ i j)
    rwa [hN, one_mul] at h
  have he : |inner ℝ (scaledN a H τ i j) (scaledAccel p a H τ i - scaledAccel p a H τ j)| ≤
      accelSum p a H τ i j := by
    have h := abs_real_inner_le_norm (scaledN a H τ i j)
      (scaledAccel p a H τ i - scaledAccel p a H τ j)
    rw [hN, one_mul] at h
    exact h.trans (norm_sub_le _ _)
  have h2 := mu_second_scalar hCm hCmf hr hW0 hA0 hq he
  -- the three remainder bounds
  have t1 := pw_m2 (m2 := e1m2 p a H i j τ) hr hz0 hz2 h2 hCm hμ0 hA0 hψ0 hψind hχ0 hW0
  have t2 := pw_m1D1 (m1 := e1m1 a H i j τ) (D1 := e1D1 p a H b i j u τ) hr.le hz0 hz2
    (hμ5 τ hτ) hCμ hμ0 hχ0 hW0 hA0 hCw (hD1b τ)
  have t3 := pw_mD1z1 (z1 := chordGap1 φ a P H b i j u τ) hμ0 hχ0 hV0 hW0 hA0 hCw (hD1b τ) hz1
  simp only [Real.norm_eq_abs]
  have hY0 : 0 ≤ (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
      ‖scaledW a H τ i j‖ ^ 2 else 0) := by
    split_ifs <;> positivity
  have hIχ : 0 ≤ ind11 a H τ i j * chiU a H b i j u τ := mul_nonneg hind0 hχ0
  have hμI : 0 ≤ stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ :=
    mul_nonneg (mul_nonneg hμ0 hind0) hχ0
  have g1 : ind11 a H τ i j * chiU a H b i j u τ *
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 else 0) ≤
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 else 0) *
        ind11 a H τ i j * chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) := by
    have e : (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) =
        (ind11 a H τ i j * chiU a H b i j u τ *
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0)) * (1 + ‖Vu a H τ i j u - frameVec b‖) := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg hIχ hY0) hV1
  have g2 : ind11 a H τ i j * chiU a H b i j u τ * (stressMu (scaledR a H τ i j) * accelSum p a H τ i j) ≤
      stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j := by
    have e : stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j =
        (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) := by ring
    have e' : ind11 a H τ i j * chiU a H b i j u τ * (stressMu (scaledR a H τ i j) * accelSum p a H τ i j) =
        stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j := by ring
    rw [e, e']
    exact le_mul_of_one_le_right (mul_nonneg hμI hA0) hV1
  have g3 : stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j ≤
      stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j := by
    have e : stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j =
        (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ * accelSum p a H τ i j) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg hμI hA0) hV1
  have h10 : 0 ≤ 10 * Cm := by linarith
  have h22 : 0 ≤ 22 * (Cw * Cμ) := mul_nonneg (by norm_num) (mul_nonneg hCw hCμ)
  have k1 := mul_le_mul_of_nonneg_left (add_le_add g1 g2) h10
  have k2 : 22 * (Cw * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
      accelSum p a H τ i j)) ≤ 22 * (Cw * Cμ) * (stressMu (scaledR a H τ i j) * ind11 a H τ i j *
      chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) := by
    have := mul_le_mul_of_nonneg_left g3 h22
    calc 22 * (Cw * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          accelSum p a H τ i j))
        = 22 * (Cw * Cμ) * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          accelSum p a H τ i j) := by ring
      _ ≤ _ := this
  have k3 : 36 * (Cw * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j)) =
      36 * Cw * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) := by ring
  have k1' := k1
  calc _ ≤ 10 * Cm * (ind11 a H τ i j * chiU a H b i j u τ *
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 else 0) +
          ind11 a H τ i j * chiU a H b i j u τ * (stressMu (scaledR a H τ i j) * accelSum p a H τ i j)) +
        22 * (Cw * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          accelSum p a H τ i j)) +
        36 * (Cw * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j)) :=
        add_le_add (add_le_add t1 t2) t3
    _ ≤ 10 * Cm * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) +
          stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) +
        22 * (Cw * Cμ) * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) +
        36 * Cw * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) :=
        add_le_add (add_le_add k1' k2) (le_of_eq k3)
    _ = 10 * Cm * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖)) +
        (10 * Cm + 22 * Cw * Cμ + 36 * Cw) * (pairInd a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) := by
      unfold pairInd
      ring

/-- Continuity of the radius `r = scaledR` along the path. -/
theorem scaledR_cont {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H * s)) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  exact ((ac_continuousOn_Icc hHs0 (path_regularity p a ha hH hs i).2.2.1).sub
    (ac_continuousOn_Icc hHs0 (path_regularity p a ha hH hs j).2.2.1)).norm

/-- Nonnegativity of the pair indicator weight. -/
theorem pairInd_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ)
    (hχ : 0 ≤ chiU a H b i j u τ) :
    0 ≤ pairInd a H b i j u τ := by
  unfold pairInd
  have hμ : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos_le_one _).1.le
  have hind : 0 ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  exact mul_nonneg (mul_nonneg hμ hind) hχ

/-- Endpoint estimate: both boundary contributions at a time `τ` (no position restriction needed), given the
radius-derivative bound at `τ`. -/
theorem end_bound {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame) (i j : Fin n) (H : ℝ) (u : ℝ)
    (hu : u ∈ Icc (0 : ℝ) 1) (Cμ : ℝ) (hCμ : 0 ≤ Cμ) (τ : ℝ)
    (hm1 : scaledR a H τ i j * |deriv stressMu (scaledR a H τ i j) *
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤
      Cμ * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖) :
    |stressMu (scaledR a H τ i j) * (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) *
        chordGap1 φ a P H b i j u τ| +
      |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) *
        (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) * chordGap φ a P H b i j u τ| ≤
    (36 + 22 * Cμ) * (pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
  have hφd : Differentiable ℝ φ := hφ.2.1.differentiable (by simp)
  obtain ⟨-, hz0, hz2, hz1⟩ := chordGap_bounds hφ.1 hφd a P H b i j hu τ
  have hr0 : 0 ≤ scaledR a H τ i j := norm_nonneg _
  have hμ0 : 0 ≤ stressMu (scaledR a H τ i j) := (stressMu_pos_le_one _).1.le
  have hψ0 : 0 ≤ stressPsi (scaledW a H τ i j) := (stressPsi_facts.2.1 _).1
  have hψ1 : stressPsi (scaledW a H τ i j) ≤ 1 := (stressPsi_facts.2.1 _).2
  have hψind : stressPsi (scaledW a H τ i j) ≤ ind11 a H τ i j := psi_le_ind _
  have hχ0 : 0 ≤ chiU a H b i j u τ := (velocityWeight_facts.2.1 _).1.le
  have hV0 : 0 ≤ ‖Vu a H τ i j u - frameVec b‖ := norm_nonneg _
  have hW0 : 0 ≤ ‖scaledW a H τ i j‖ := norm_nonneg _
  have hind0 : 0 ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  have hV1 : (1 : ℝ) ≤ 1 + ‖Vu a H τ i j u - frameVec b‖ := by linarith
  have t1 : |stressMu (scaledR a H τ i j) * (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) *
        chordGap1 φ a P H b i j u τ| ≤
      36 * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) :=
    pw_z1 hμ0 hψ0 hψ1 hψind hχ0 hV0 hW0 hz1
  have t2 : |deriv stressMu (scaledR a H τ i j) * inner ℝ (scaledN a H τ i j) (scaledW a H τ i j) *
        (stressPsi (scaledW a H τ i j) * chiU a H b i j u τ) * chordGap φ a P H b i j u τ| ≤
      22 * (Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ)) :=
    pw_m1 hr0 hz0 hz2 hm1 hCμ hμ0 hψ0 hψind hχ0 hW0
  have hI : 0 ≤ stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ :=
    mul_nonneg (mul_nonneg hμ0 hind0) hχ0
  have h3 : 22 * (Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ)) ≤
      22 * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
    have e : 22 * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) =
        22 * (Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ)) *
          (1 + ‖Vu a H τ i j u - frameVec b‖) := by ring
    rw [e]
    exact le_mul_of_one_le_right (mul_nonneg (by norm_num) (mul_nonneg hCμ hI)) hV1
  have e : (36 + 22 * Cμ) * (pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) =
      36 * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) +
      22 * Cμ * (stressMu (scaledR a H τ i j) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
    unfold pairInd
    ring
  rw [e]
  linarith [t1, t2, h3]

/-- Nonnegativity of the kinetic-majorant weight `pairInd (1 + ‖V_u - b‖)`. -/
theorem pairV_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) :
    0 ≤ pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) :=
  mul_nonneg (pairInd_nonneg a H b i j u τ (velocityWeight_facts.2.1 _).1.le) (by positivity)

/-- Nonnegativity of the accelerated pair integrand. -/
theorem Sacc_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n)
    (u τ : ℝ) :
    0 ≤ pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j :=
  mul_nonneg (pairV_nonneg a H b i j u τ) (add_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Nonnegativity of the large-radius integrand. -/
theorem Sif_nonneg {n : ℕ} (a : StressPaths n) (H : ℝ) (b : Frame) (i j : Fin n) (u τ : ℝ) :
    0 ≤ (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2
      else 0) * ind11 a H τ i j * chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) := by
  have hY : (0 : ℝ) ≤ (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
      ‖scaledW a H τ i j‖ ^ 2 else 0) := by
    split_ifs <;> positivity
  have hind : (0 : ℝ) ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
  have hχ : 0 ≤ chiU a H b i j u τ := (velocityWeight_facts.2.1 _).1.le
  have hV : (0 : ℝ) ≤ 1 + ‖Vu a H τ i j u - frameVec b‖ := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg hY hind) hχ) hV

/-- Constant arithmetic for the final coefficient `C = 1000 (1 + Cμ + Cw + Cm)^2`. -/
theorem const_ineq {Cμ Cw Cm : ℝ} (h0μ : 0 ≤ Cμ) (h0w : 0 ≤ Cw) (h0m : 0 ≤ Cm) :
    36 + 22 * Cμ ≤ 1000 * (1 + Cμ + Cw + Cm) ^ 2 ∧
    2 + 10 * Cm + 22 * Cw * Cμ + 36 * Cw ≤ 1000 * (1 + Cμ + Cw + Cm) ^ 2 ∧
    10 * Cm ≤ 1000 * (1 + Cμ + Cw + Cm) ^ 2 := by
  have hX1 : 1 ≤ 1 + Cμ + Cw + Cm := by linarith
  have hXsq : 1 + Cμ + Cw + Cm ≤ (1 + Cμ + Cw + Cm) ^ 2 := by nlinarith
  have hCC : Cw * Cμ ≤ (1 + Cμ + Cw + Cm) ^ 2 := by
    nlinarith [mul_le_mul (show Cw ≤ 1 + Cμ + Cw + Cm by linarith)
      (show Cμ ≤ 1 + Cμ + Cw + Cm by linarith) h0μ (by linarith)]
  refine ⟨by linarith, by nlinarith, by linarith⟩

/-- Boundary term of the integration by parts (endpoints `0` and `H s`), with the radius-derivative bound
holding on `[0, H s]`. -/
theorem bd_bound {n d : ℕ} (p : StressParams) (a : StressPaths n) (P : CoordinateProj d)
    {H s : ℝ} (hHs0 : 0 ≤ H * s) {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (b : Frame)
    (i j : Fin n) (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (Cμ : ℝ) (hCμ : 0 ≤ Cμ)
    (hm1 : ∀ τ ∈ Icc (0 : ℝ) (H * s), scaledR a H τ i j * |deriv stressMu (scaledR a H τ i j) *
        inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)| ≤
      Cμ * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖) :
    |(e1m a H i j (H * s) * e1D a H b i j u (H * s) * chordGap1 φ a P H b i j u (H * s) -
        e1m a H i j 0 * e1D a H b i j u 0 * chordGap1 φ a P H b i j u 0) -
      (e1m1 a H i j (H * s) * e1D a H b i j u (H * s) * chordGap φ a P H b i j u (H * s) -
        e1m1 a H i j 0 * e1D a H b i j u 0 * chordGap φ a P H b i j u 0)| ≤
    (36 + 22 * Cμ) * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
      pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) (H * s) := ⟨le_rfl, hHs0⟩
  have hβ : H * s ∈ Icc (0 : ℝ) (H * s) := ⟨hHs0, le_rfl⟩
  have eβ : |e1m a H i j (H * s) * e1D a H b i j u (H * s) * chordGap1 φ a P H b i j u (H * s)| +
      |e1m1 a H i j (H * s) * e1D a H b i j u (H * s) * chordGap φ a P H b i j u (H * s)| ≤
      (36 + 22 * Cμ) * (pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) :=
    end_bound p a P hφ b i j H u hu Cμ hCμ (H * s) (hm1 _ hβ)
  have eα : |e1m a H i j 0 * e1D a H b i j u 0 * chordGap1 φ a P H b i j u 0| +
      |e1m1 a H i j 0 * e1D a H b i j u 0 * chordGap φ a P H b i j u 0| ≤
      (36 + 22 * Cμ) * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖)) :=
    end_bound p a P hφ b i j H u hu Cμ hCμ 0 (hm1 _ h0)
  have key : ∀ x y z w : ℝ, |(x - y) - (z - w)| ≤ |x| + |y| + |z| + |w| := by
    intro x y z w
    rw [abs_le]
    constructor <;>
      linarith [le_abs_self x, le_abs_self y, le_abs_self z, le_abs_self w,
        neg_abs_le x, neg_abs_le y, neg_abs_le z, neg_abs_le w]
  refine (key _ _ _ _).trans ?_
  linarith [eβ, eα]

/-- (E1) The weighted integration by parts for one frame, pair and `u` (item (6)):
`∫ μ ψ χ_u K_u ≤ e^{11} ∫ μ ψ (kin_i + kin_j) + C (end terms) + C ∫ pairInd (1+‖V_u-b‖) (|V_i'|+|V_j'|)
  + C ∫ 1_{r≥1,‖W‖≤11} μ² ‖W‖² χ_u`.
Proof: `chord_jensen`, `double_ibp` with `m = μ(r)` (C5), `D = ψ χ_u` (C6), `z` (D2), the bounds
`0 ≤ z ≤ 2r`, `|z'| ≤ 3(1+‖V_u-b‖+‖W‖)` (D1), B1-B3 (Harnack for the kinetic majorant). -/
theorem pair_chord_ibp :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n), StressData p a →
      ∀ (P : CoordinateProj d) (H s : ℝ), speedScale p H → s ∈ Icc 0 p.T →
      ∀ (φ : Space (d + 1) → ℝ), AdmissibleTest φ → ∀ (b : Frame) (i j : Fin n), i ≠ j →
      ∀ u ∈ Icc (0 : ℝ) 1,
      ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b φ i j u ≤
        Real.exp 11 * (∫ τ in Icc 0 (H * s), stressMu (scaledR a H τ i j) *
            stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j)) +
          C * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) +
          C * (∫ τ in Icc 0 (H * s), pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
              accelSum p a H τ i j) +
          C * (∫ τ in Icc 0 (H * s),
            (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
              ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
              (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
  obtain ⟨Cμ, hCμ0, hμ⟩ := mu_path
  obtain ⟨Cw, hCw0, hw⟩ := weight_path
  obtain ⟨Cm, hCm0, hCmf⟩ := stressMu_facts.2
  obtain ⟨c1, c2, c3⟩ := const_ineq hCμ0 hCw0 hCm0
  refine ⟨1000 * (1 + Cμ + Cw + Cm) ^ 2, by positivity, ?_⟩
  intro n d p a ha P H s hH hs φ hφ b i j hij u hu
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  obtain ⟨hmK, hmA, hmQ, hmz2, hR1, hR2, hR3⟩ := e1_integrable p a ha P hH hs hφ b i j hij u hu
  have hibp := e1_ibp_eq p a ha P hH hs hφ b i j hij u hu
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hμ p a ha hH hs hij
  obtain ⟨hDac, hDd, hD1b⟩ := hw p a ha hH hs b i j u hu
  have hKle : ∀ τ ∈ Icc (0 : ℝ) (H * s), chordK a P H τ b φ i j u ≤
      ((1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
        u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i)) + 2 * accelSum p a H τ i j -
        chordGap2 p φ a P H b i j u τ := by
    intro τ _
    have := chord_jensen p hφ a P H b i j hu τ
    linarith
  have hm0 : ∀ τ ∈ Icc (0 : ℝ) (H * s), 0 ≤ e1m a H i j τ :=
    fun τ _ => (stressMu_pos_le_one (scaledR a H τ i j)).1.le
  have hD0 : ∀ τ ∈ Icc (0 : ℝ) (H * s), 0 ≤ e1D a H b i j u τ :=
    fun τ _ => mul_nonneg (stressPsi_facts.2.1 (scaledW a H τ i j)).1
      (velocityWeight_facts.2.1 (Vu a H τ i j u - frameVec b)).1.le
  have hcore := ibp_core (K := fun τ => chordK a P H τ b φ i j u)
    (A := fun τ => (1 - u) * quad φ (frameZ a P H τ b j) (frameH a P H τ b j) +
      u * quad φ (frameZ a P H τ b i) (frameH a P H τ b i))
    (Q := fun τ => 2 * accelSum p a H τ i j) (m := e1m a H i j) (D := e1D a H b i j u)
    (z := chordGap φ a P H b i j u) (z1 := chordGap1 φ a P H b i j u)
    (z2 := chordGap2 p φ a P H b i j u) (m1 := e1m1 a H i j) (m2 := e1m2 p a H i j)
    (D1 := e1D1 p a H b i j u) hHs0 hKle hm0 hD0 hmK hmA hmQ hmz2 hR1 hR2 hR3 hibp
  beta_reduce at hcore
  -- the endpoint term
  have hBd : |(e1m a H i j (H * s) * e1D a H b i j u (H * s) * chordGap1 φ a P H b i j u (H * s) -
        e1m a H i j 0 * e1D a H b i j u 0 * chordGap1 φ a P H b i j u 0) -
      (e1m1 a H i j (H * s) * e1D a H b i j u (H * s) * chordGap φ a P H b i j u (H * s) -
        e1m1 a H i j 0 * e1D a H b i j u 0 * chordGap φ a P H b i j u 0)| ≤
      (36 + 22 * Cμ) * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
        pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) := by
    rcases hHs0.eq_or_lt with hz | hpos
    · rw [← hz]
      simp only [sub_self, abs_zero]
      exact mul_nonneg (by linarith) (add_nonneg (pairV_nonneg a H b i j u _)
        (pairV_nonneg a H b i j u _))
    · have hf : ContinuousOn (fun τ => scaledR a H τ i j * |deriv stressMu (scaledR a H τ i j) *
          inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)|) (Icc 0 (H * s)) :=
        (scaledR_cont p a ha hH hs i j).mul
          (continuous_abs.comp_continuousOn (ac_continuousOn_Icc hHs0 h3))
      have hg : ContinuousOn (fun τ => Cμ * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖)
          (Icc 0 (H * s)) :=
        (continuousOn_const.mul
          (stressMu_facts.1.continuous.comp_continuousOn (scaledR_cont p a ha hH hs i j))).mul
          (((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm)
      have hm1 := closure_bound (f := fun τ => scaledR a H τ i j * |deriv stressMu (scaledR a H τ i j) *
          inner ℝ (scaledN a H τ i j) (scaledW a H τ i j)|)
        (g := fun τ => Cμ * stressMu (scaledR a H τ i j) * ‖scaledW a H τ i j‖) hpos h5 hf hg
      exact bd_bound p a P hHs0 hφ b i j u hu Cμ hCμ0 hm1
  -- remainder integral
  have hSif := S_if_integrable p a ha hH hs b i j hij u
  have hSacc := pairInd_acc_integrable p a ha hH hs b i j hij u
  have hGi : IntervalIntegrable (fun t => ‖e1m2 p a H i j t * e1D a H b i j u t *
        chordGap φ a P H b i j u t‖ + ‖e1m1 a H i j t * e1D1 p a H b i j u t *
        chordGap φ a P H b i j u t‖ + ‖e1m a H i j t * e1D1 p a H b i j u t *
        chordGap1 φ a P H b i j u t‖) volume 0 (H * s) :=
    (hR1.norm.add hR2.norm).add hR3.norm
  have hGb : (∫ t in (0 : ℝ)..(H * s), (‖e1m2 p a H i j t * e1D a H b i j u t *
        chordGap φ a P H b i j u t‖ + ‖e1m1 a H i j t * e1D1 p a H b i j u t *
        chordGap φ a P H b i j u t‖ + ‖e1m a H i j t * e1D1 p a H b i j u t *
        chordGap1 φ a P H b i j u t‖)) ≤
      10 * Cm * (∫ t in (0 : ℝ)..(H * s), (if 1 ≤ scaledR a H t i j then
          stressMu (scaledR a H t i j) ^ 2 * ‖scaledW a H t i j‖ ^ 2 else 0) * ind11 a H t i j *
          chiU a H b i j u t * (1 + ‖Vu a H t i j u - frameVec b‖)) +
        (10 * Cm + 22 * Cw * Cμ + 36 * Cw) * (∫ t in (0 : ℝ)..(H * s),
          pairInd a H b i j u t * (1 + ‖Vu a H t i j u - frameVec b‖) * accelSum p a H t i j) := by
    calc _ ≤ ∫ t in (0 : ℝ)..(H * s), (10 * Cm * ((if 1 ≤ scaledR a H t i j then
            stressMu (scaledR a H t i j) ^ 2 * ‖scaledW a H t i j‖ ^ 2 else 0) * ind11 a H t i j *
            chiU a H b i j u t * (1 + ‖Vu a H t i j u - frameVec b‖)) +
          (10 * Cm + 22 * Cw * Cμ + 36 * Cw) * (pairInd a H b i j u t *
            (1 + ‖Vu a H t i j u - frameVec b‖) * accelSum p a H t i j)) :=
          intervalIntegral.integral_mono_on_of_le_Ioo hHs0 hGi
            (((hSif.const_mul _).add (hSacc.const_mul _))) (fun τ hτ =>
              G_pointwise p a ha P hH hs hφ b i j hij u hu Cμ Cw Cm hCμ0 hCw0 hCm0 hCmf
                (fun t ht => h5 t ht) hD1b τ hτ)
      _ = _ := by
          rw [intervalIntegral.integral_add ((hSif.const_mul _)) (hSacc.const_mul _),
            intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hSacc0 : 0 ≤ ∫ t in (0 : ℝ)..(H * s), pairInd a H b i j u t *
      (1 + ‖Vu a H t i j u - frameVec b‖) * accelSum p a H t i j :=
    intervalIntegral.integral_nonneg hHs0 (fun τ _ => Sacc_nonneg p a H b i j u τ)
  have hSif0 : 0 ≤ ∫ t in (0 : ℝ)..(H * s), (if 1 ≤ scaledR a H t i j then
          stressMu (scaledR a H t i j) ^ 2 * ‖scaledW a H t i j‖ ^ 2 else 0) * ind11 a H t i j *
          chiU a H b i j u t * (1 + ‖Vu a H t i j u - frameVec b‖) :=
    intervalIntegral.integral_nonneg hHs0 (fun τ _ => Sif_nonneg a H b i j u τ)
  have hE0 : 0 ≤ pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
      pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖) :=
    add_nonneg (pairV_nonneg a H b i j u 0) (pairV_nonneg a H b i j u (H * s))
  have k1 := mul_le_mul_of_nonneg_right c1 hE0
  have k2 := mul_le_mul_of_nonneg_right c2 hSacc0
  have k3 := mul_le_mul_of_nonneg_right c3 hSif0
  -- the pointwise pieces of the left side
  have hLHS : (∫ τ in (0 : ℝ)..(H * s), pairWt a H b i j u τ * chordK a P H τ b φ i j u) =
      ∫ τ in (0 : ℝ)..(H * s), e1m a H i j τ * e1D a H b i j u τ * chordK a P H τ b φ i j u :=
    intervalIntegral.integral_congr (fun τ _ => by simp only [pairWt, e1m, e1D]; ring)
  have hA := kin_term_bound p a ha P hH hs hφ b i j hij u hu
  have hQ := Q_term_bound p a ha P hH hs hφ b i j hij u hu
  rw [icc_eq_interval _ hHs0, hLHS, icc_eq_interval _ hHs0, icc_eq_interval _ hHs0,
    icc_eq_interval _ hHs0]
  linarith [hcore, hA, hQ, hGb, hBd, k1, k2, k3]

/-- Integrability of the large-radius indicator `1_{r ≥ 1} μ² ‖W‖² · 1_{‖W‖ ≤ 11}` on `[0, H s]`. -/
theorem large_ind_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    IntervalIntegrable (fun τ => (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) volume 0 (H * s) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hr : ContinuousOn (fun τ => scaledR a H τ i j) (Icc 0 (H * s)) := scaledR_cont p a ha hH hs i j
  have hW : ContinuousOn (fun τ => ‖scaledW a H τ i j‖) (Icc 0 (H * s)) :=
    ((scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)).norm
  have hμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2)
      (Icc 0 (H * s)) :=
    ((stressMu_facts.1.continuous.comp_continuousOn hr).pow 2).mul (hW.pow 2)
  have hμI : IntervalIntegrable (fun τ => stressMu (scaledR a H τ i j) ^ 2 *
      ‖scaledW a H τ i j‖ ^ 2) volume 0 (H * s) :=
    ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hHs0]; exact hμ)
  have h1 := ind_ge_intervalIntegrable (c := 1) hHs0 hr hμI
  have h2 := ind_le_intervalIntegrable (c := 11) hHs0 hW h1
  convert h2 using 1
  funext τ
  unfold ind11
  by_cases h : 1 ≤ scaledR a H τ i j <;> by_cases h' : ‖scaledW a H τ i j‖ ≤ 11 <;>
    simp [h, h']

/-- Nonnegativity of `budgetW`. -/
theorem budgetW_nonneg {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a) (s : ℝ) :
    0 ≤ budgetW p a s := by
  unfold budgetW
  refine setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ =>
    Finset.sum_nonneg (fun j _ => ?_)))
  have hl : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hr : 0 ≤ relR a t i j := norm_nonneg _
  have h1 : 0 ≤ ProfileFamily.g p.N p.sigma (relR a t i j) := ProfileFamily.nonneg _ _ _ hr
  unfold dimForce
  exact mul_nonneg (mul_nonneg (mul_nonneg hl.le h1) (norm_nonneg _))
    (le_min zero_le_one (norm_nonneg _))

/-- Pointwise frame sum of the large-radius pair integrand. -/
theorem Sif_frame_sum_le {n : ℕ} (a : StressPaths n) (H : ℝ) (F : Finset Frame) (i j : Fin n)
    (u τ Cfr : ℝ) (hfr : ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b) ≤ Cfr) :
    ∑ b ∈ F, (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
      Cfr * ((if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) := by
  set X := (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
      ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j with hX
  have hX0 : 0 ≤ X := by
    rw [hX]
    have hY : (0 : ℝ) ≤ (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) := by split_ifs <;> positivity
    have hind : (0 : ℝ) ≤ ind11 a H τ i j := by unfold ind11; split_ifs <;> norm_num
    exact mul_nonneg hY hind
  have e : ∑ b ∈ F, (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) =
      X * ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b) := by
    rw [hX, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [pow_one, chiU]
    ring
  rw [e]
  calc X * ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b) ≤ X * Cfr :=
        mul_le_mul_of_nonneg_left hfr hX0
    _ = Cfr * X := by ring

/-- Pointwise frame sum of the pair-indicator weight at the two endpoints. -/
theorem Eb_frame_sum_le {n : ℕ} (a : StressPaths n) (H s : ℝ) (F : Finset Frame) (i j : Fin n)
    (u Cf : ℝ) (h0 : 0 ≤ Cf)
    (hf0 : ∑ b ∈ F, pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) ≤
      Cf * stressMu (scaledR a H 0 i j))
    (hfH : ∑ b ∈ F, pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖) ≤
      Cf * stressMu (scaledR a H (H * s) i j))
    (hμ0 : stressMu (scaledR a H 0 i j) ≤ 1) (hμH : stressMu (scaledR a H (H * s) i j) ≤ 1) :
    ∑ b ∈ F, (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
        pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) ≤ 2 * Cf := by
  rw [Finset.sum_add_distrib]
  have a1 : Cf * stressMu (scaledR a H 0 i j) ≤ Cf := mul_le_of_le_one_right h0 hμ0
  have a2 : Cf * stressMu (scaledR a H (H * s) i j) ≤ Cf := mul_le_of_le_one_right h0 hμH
  linarith

/-- Integrability of the kinetic pair integrand on `[0, H s]`. -/
theorem kin_pair_integrable {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (b : Frame)
    {φ : Space (d + 1) → ℝ} (hφ : AdmissibleTest φ) (i j : Fin n) :
    IntegrableOn (fun τ => stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
      (kineticTerm a P H τ b φ i + kineticTerm a P H τ b φ j)) (Icc 0 (H * s)) := by
  have hH1 : 1 ≤ H := by obtain ⟨-, -, h1, -⟩ := hH; exact h1
  have hk_i := kinetic_cont ha P hH1 hs b hφ.2.1 i
  have hk_j := kinetic_cont ha P hH1 hs b hφ.2.1 j
  have hμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    stressMu_facts.1.continuous.comp_continuousOn (scaledR_cont p a ha hH hs i j)
  have hW : ContinuousOn (fun τ => scaledW a H τ i j) (Icc 0 (H * s)) :=
    (scaledV_cont p a ha hH hs i).sub (scaledV_cont p a ha hH hs j)
  have hψ : ContinuousOn (fun τ => stressPsi (scaledW a H τ i j)) (Icc 0 (H * s)) :=
    stressPsi_facts.1.continuous.comp_continuousOn hW
  exact ((hμ.mul hψ).mul (hk_i.add hk_j)).integrableOn_Icc

/-- The kinetic term summed over frames and pairs, the form of `kinetic_le_action`. -/
theorem kin_sum_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (c : FrameTests d)
    (hc : c.Valid) :
    ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) ≤
      p.k * (actionFamily p a P H s c).toReal := by
  have e : ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) =
      ∑ b ∈ c.frames, ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
          (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j) := by
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      kin_pair_integrable p a ha P hH hs b (hc b hb) i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => kin_pair_integrable p a ha P hH hs b (hc b hb) i j)]
  rw [e]
  exact kinetic_le_action p a ha P hH hs c hc

/-- Integrability of `μ (|a_i| + |a_j|)` on `[0, H s]`. -/
theorem mu_accel_integrable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) :
    IntegrableOn (fun τ => stressMu (scaledR a H τ i j) *
      (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖)) (Icc 0 (H * s)) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hμ : ContinuousOn (fun τ => stressMu (scaledR a H τ i j)) (Icc 0 (H * s)) :=
    stressMu_facts.1.continuous.comp_continuousOn (scaledR_cont p a ha hH hs i j)
  have hi := (scaledAccel_intervalIntegrable p a ha hH hs i).norm.add
    (scaledAccel_intervalIntegrable p a ha hH hs j).norm
  have hI := hi.continuousOn_mul (by rw [uIcc_of_le hHs0]; exact hμ)
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le hHs0).1 hI

/-- The acceleration term summed over frames and pairs, uniformly in `u`. -/
theorem acc_sum_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (F : Finset Frame)
    (u : ℝ) (Cf : ℝ) (hCf0 : 0 ≤ Cf)
    (hf : ∀ (i j : Fin n) (τ : ℝ), ∑ b ∈ F, pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
      Cf * stressMu (scaledR a H τ i j)) :
    ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j ≤
      Cf * (1 / H * (budgetB p a s + p.k * budgetE a s)) := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hint : ∀ b ∈ F, ∀ i j : Fin n, i ≠ j → IntegrableOn (fun τ => pairInd a H b i j u τ *
      (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) (Icc 0 (H * s)) := fun b _ i j hij =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hHs0).1 (pairInd_acc_integrable p a ha hH hs b i j hij u)
  have e1 : ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j =
      ∫ τ in Icc 0 (H * s), ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
        pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j := by
    rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)))]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      hint b hb i j (Finset.mem_Ioi.mp hj).ne))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)]
  have hpt : ∀ τ : ℝ, ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
      pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j ≤
      Cf * ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (scaledR a H τ i j) *
        (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) := by
    intro τ
    have sw : ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, pairInd a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j =
        ∑ i, ∑ j ∈ Finset.Ioi i, ∑ b ∈ F, pairInd a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [sw, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum (fun j _ => ?_)
    have hA : 0 ≤ accelSum p a H τ i j := add_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← Finset.sum_mul]
    have h := mul_le_mul_of_nonneg_right (hf i j τ) hA
    calc _ ≤ Cf * stressMu (scaledR a H τ i j) * accelSum p a H τ i j := h
      _ = Cf * (stressMu (scaledR a H τ i j) * accelSum p a H τ i j) := by ring
      _ = _ := rfl
  have hL : IntegrableOn (fun τ => ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
      pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j)
      (Icc 0 (H * s)) := by
    refine integrable_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)))
  have hR : IntegrableOn (fun τ => Cf * ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (scaledR a H τ i j) *
      (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖)) (Icc 0 (H * s)) :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      mu_accel_integrable p a ha hH hs i j))).const_mul Cf
  have hmono := setIntegral_mono_on hL hR measurableSet_Icc (fun τ _ => hpt τ)
  rw [e1]
  calc _ ≤ ∫ τ in Icc 0 (H * s), Cf * ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (scaledR a H τ i j) *
        (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) := hmono
    _ = Cf * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i, stressMu (scaledR a H τ i j) *
        (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) := integral_const_mul _ _
    _ ≤ Cf * (1 / H * (budgetB p a s + p.k * budgetE a s)) :=
        mul_le_mul_of_nonneg_left (stress_chord_first p a ha H s hH hs) hCf0

/-- The large-radius term summed over frames and pairs. -/
theorem S_sum_le {n d : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (P : CoordinateProj d) {H s : ℝ} (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (F : Finset Frame)
    (u : ℝ) (Cfr : ℝ) (hCfr0 : 0 ≤ Cfr) (hfr : ∀ τ : ℝ, ∀ i j : Fin n,
      ∑ b ∈ F, (1 + ‖Vu a H τ i j u - frameVec b‖) ^ 1 *
        velocityWeight (Vu a H τ i j u - frameVec b) ≤ Cfr) :
    ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
      Cfr * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j := by
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hint : ∀ b ∈ F, ∀ i j : Fin n, i ≠ j → IntegrableOn (fun τ => (if 1 ≤ scaledR a H τ i j then
      stressMu (scaledR a H τ i j) ^ 2 * ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j *
      chiU a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖)) (Icc 0 (H * s)) := fun b _ i j hij =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le hHs0).1 (S_if_integrable p a ha hH hs b i j hij u)
  have e1 : ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) =
      ∫ τ in Icc 0 (H * s), ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) := by
    rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)))]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j hj =>
      hint b hb i j (Finset.mem_Ioi.mp hj).ne))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)]
  have hpt : ∀ τ : ℝ, ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖) ≤
      Cfr * ∑ i, ∑ j ∈ Finset.Ioi i, (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j := by
    intro τ
    have sw : ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) =
        ∑ i, ∑ j ∈ Finset.Ioi i, ∑ b ∈ F,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
          (1 + ‖Vu a H τ i j u - frameVec b‖) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Finset.sum_comm]
    rw [sw, Finset.mul_sum]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun j _ => Sif_frame_sum_le a H F i j u τ Cfr (hfr τ i j))
  have hL : IntegrableOn (fun τ => ∑ b ∈ F, ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
        (1 + ‖Vu a H τ i j u - frameVec b‖)) (Icc 0 (H * s)) :=
    integrable_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j hj => hint b hb i j (Finset.mem_Ioi.mp hj).ne)))
  have hR : IntegrableOn (fun τ => Cfr * ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) (Icc 0 (H * s)) :=
    (integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
      (intervalIntegrable_iff_integrableOn_Icc_of_le hHs0).1
        (large_ind_integrable p a ha hH hs i j)))).const_mul Cfr
  have hmono := setIntegral_mono_on hL hR measurableSet_Icc (fun τ _ => hpt τ)
  rw [e1]
  calc _ ≤ ∫ τ in Icc 0 (H * s), Cfr * ∑ i, ∑ j ∈ Finset.Ioi i,
        (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
          ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j := hmono
    _ = _ := integral_const_mul _ _


/-- (E6) **Second conjunct of D4** (item (8), the assembly). Constants absolute. From `chordBudgetU_eq`,
`pair_chord_ibp` for every `(b,i,j,u)`, summation over `b` by `pairInd_frame_sum`, over pairs
(at most `k²` pairs for the boundary terms, `ℓ ≤ λ`), `stress_chord_first` for the acceleration term
(`∑_b` first), `large_radius_budgetW`, and `kinetic_le_action`. -/
theorem chord_budget_second :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      chordBudgetU p a P H s c ≤
        C * (p.lam * p.k * (actionFamily p a P H s c).toReal +
          p.lam * ((p.k : ℝ) ^ 2 + budgetB p a s + p.k * budgetE a s) + budgetW p a s) := by
  obtain ⟨Cp, hCp0, hp⟩ := pair_chord_ibp
  obtain ⟨Cf, hCf0, hf⟩ := pairInd_frame_sum
  obtain ⟨Cfr, hCfr0, hfr⟩ := frame_sum 1
  obtain ⟨Clr, hClr0, hlr⟩ := large_radius_budgetW
  refine ⟨Real.exp 11 + 2 * Cp * Cf + Cp * Cf + Cp * Cfr * Clr + 1, by positivity, ?_⟩
  intro n d p a ha P H s hH hs c hc
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hH1 : 1 ≤ H := by obtain ⟨-, -, h1, -⟩ := hH; exact h1
  have hHpos : 0 < H := by linarith
  have hl : 0 < p.lam := by obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := ha.valid; exact hl
  have hn : (n : ℝ) ≤ p.k := by exact_mod_cast ha.count
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hk0 : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hBE : 0 ≤ budgetB p a s + p.k * budgetE a s := by
    have hnn : 0 ≤ ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) :=
      setIntegral_nonneg measurableSet_Icc (fun τ _ => Finset.sum_nonneg (fun i _ =>
        Finset.sum_nonneg (fun j _ => mul_nonneg (stressMu_pos_le_one _).1.le
          (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
    have h := le_trans hnn (stress_chord_first p a ha H s hH hs)
    exact (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hHpos)).mp h
  have hW : 0 ≤ budgetW p a s := budgetW_nonneg p a ha s
  have hA : 0 ≤ (actionFamily p a P H s c).toReal := ENNReal.toReal_nonneg
  have hell0 : 0 ≤ ell p H := by unfold ell; exact div_nonneg hl.le (sq_nonneg H)
  have hell1 : ell p H ≤ p.lam := by
    unfold ell; exact div_le_self hl.le (one_le_pow₀ hH1)
  have hell2 : ell p H * (1 / H) ≤ p.lam := by
    have h1H : 1 / H ≤ 1 := by rw [div_le_one hHpos]; exact hH1
    calc ell p H * (1 / H) ≤ ell p H * 1 := mul_le_mul_of_nonneg_left h1H hell0
      _ ≤ p.lam := by linarith
  -- integrability in u of each frame/pair term
  have hint_u : ∀ b ∈ c.frames, ∀ i j : Fin n, IntegrableOn (fun u => ∫ τ in Icc 0 (H * s),
      pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) (Icc 0 1) := by
    intro b hb i j
    have hprod : Integrable (fun q : ℝ × ℝ => pairWt a H b i j q.2 q.1 *
        chordK a P H q.1 b (c.test b) i j q.2)
        ((volume.restrict (Icc (0 : ℝ) (H * s))).prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      rw [Measure.prod_restrict]
      exact (pairWt_chordK_continuousOn p a ha P hH hs b i j (hc b hb)).integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    exact hprod.integral_prod_right
  -- uniform-in-u bounds on the four sums
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) ≤
      Real.exp 11 * ((p.k : ℝ) * (actionFamily p a P H s c).toReal) +
        Cp * ((n : ℝ) * ((n : ℝ) * (2 * Cf))) +
        Cp * (Cf * (1 / H * (budgetB p a s + p.k * budgetE a s))) +
        Cp * (Cfr * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) := by
    intro u hu
    have step1 : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
        pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) ≤
        ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (Real.exp 11 * (∫ τ in Icc 0 (H * s), stressMu (scaledR a H τ i j) *
            stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j)) +
          Cp * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) +
          Cp * (∫ τ in Icc 0 (H * s), pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
              accelSum p a H τ i j) +
          Cp * (∫ τ in Icc 0 (H * s),
            (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
              ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
              (1 + ‖Vu a H τ i j u - frameVec b‖))) := by
      refine Finset.sum_le_sum (fun b hb => Finset.sum_le_sum (fun i _ =>
        Finset.sum_le_sum (fun j hj => ?_)))
      exact hp p a ha P H s hH hs (c.test b) (hc b hb) b i j (Finset.mem_Ioi.mp hj).ne u hu
    have alg : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (Real.exp 11 * (∫ τ in Icc 0 (H * s), stressMu (scaledR a H τ i j) *
            stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j)) +
          Cp * (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) +
          Cp * (∫ τ in Icc 0 (H * s), pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) *
              accelSum p a H τ i j) +
          Cp * (∫ τ in Icc 0 (H * s),
            (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
              ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
              (1 + ‖Vu a H τ i j u - frameVec b‖)))) =
        Real.exp 11 * (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
            stressMu (scaledR a H τ i j) * stressPsi (scaledW a H τ i j) *
            (kineticTerm a P H τ b (c.test b) i + kineticTerm a P H τ b (c.test b) j)) +
        Cp * (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖))) +
        Cp * (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
          pairInd a H b i j u τ * (1 + ‖Vu a H τ i j u - frameVec b‖) * accelSum p a H τ i j) +
        Cp * (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ τ in Icc 0 (H * s),
            (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
              ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j * chiU a H b i j u τ *
              (1 + ‖Vu a H τ i j u - frameVec b‖)) := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    -- the E-term
    have bE : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖))) ≤
        (n : ℝ) * ((n : ℝ) * (2 * Cf)) := by
      have hsw : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
          (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖))) =
          ∑ i, ∑ j ∈ Finset.Ioi i, ∑ b ∈ c.frames,
          (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
      rw [hsw]
      have hEb : ∀ i j : Fin n, (∑ b ∈ c.frames,
          (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
            pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖))) ≤ 2 * Cf :=
        fun i j => Eb_frame_sum_le a H s c.frames i j u Cf hCf0 (hf a H c.frames i j u 0)
          (hf a H c.frames i j u (H * s)) (stressMu_pos_le_one _).2 (stressMu_pos_le_one _).2
      have hcard : ∀ i : Fin n, ∑ j ∈ Finset.Ioi i, (2 * Cf) ≤ (n : ℝ) * (2 * Cf) := by
        intro i
        rw [Finset.sum_const, nsmul_eq_mul]
        have hc' : ((Finset.Ioi i).card : ℝ) ≤ n := by
          exact_mod_cast (by simpa using Finset.card_le_univ (Finset.Ioi i))
        exact mul_le_mul_of_nonneg_right hc' (by linarith)
      calc ∑ i, ∑ j ∈ Finset.Ioi i, ∑ b ∈ c.frames,
            (pairInd a H b i j u 0 * (1 + ‖Vu a H 0 i j u - frameVec b‖) +
              pairInd a H b i j u (H * s) * (1 + ‖Vu a H (H * s) i j u - frameVec b‖))
          ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (2 * Cf) :=
            Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hEb i j))
        _ ≤ ∑ _i : Fin n, (n : ℝ) * (2 * Cf) := Finset.sum_le_sum (fun i _ => hcard i)
        _ = (n : ℝ) * ((n : ℝ) * (2 * Cf)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have bK := kin_sum_le p a ha P hH hs c hc
    have bA := acc_sum_le p a ha P hH hs c.frames u Cf hCf0 (fun i j τ => hf a H c.frames i j u τ)
    have bS := S_sum_le p a ha P hH hs c.frames u Cfr hCfr0 (fun τ i j => hfr c.frames _)
    have m1 := mul_le_mul_of_nonneg_left bK (Real.exp_pos 11).le
    have m2 := mul_le_mul_of_nonneg_left bE hCp0
    have m3 := mul_le_mul_of_nonneg_left bA hCp0
    have m4 := mul_le_mul_of_nonneg_left bS hCp0
    linarith
  -- integrate over u
  have hint_sum : IntegrableOn (fun u => ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
      ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) (Icc 0 1) :=
    integrable_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hint_u b hb i j)))
  have hswap : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0 : ℝ) 1,
      ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) =
      ∫ u in Icc (0 : ℝ) 1, ∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i,
        ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u := by
    rw [integral_finsetSum _ (fun b hb => integrable_finsetSum _ (fun i _ =>
      integrable_finsetSum _ (fun j _ => hint_u b hb i j)))]
    refine Finset.sum_congr rfl (fun b hb => ?_)
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hint_u b hb i j))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [integral_finsetSum _ (fun j _ => hint_u b hb i j)]
  have hTle := setIntegral_mono_on hint_sum continuous_const.integrableOn_Icc measurableSet_Icc hpt
  have hT : (∑ b ∈ c.frames, ∑ i, ∑ j ∈ Finset.Ioi i, ∫ u in Icc (0 : ℝ) 1,
      ∫ τ in Icc 0 (H * s), pairWt a H b i j u τ * chordK a P H τ b (c.test b) i j u) ≤
      Real.exp 11 * ((p.k : ℝ) * (actionFamily p a P H s c).toReal) +
        Cp * ((n : ℝ) * ((n : ℝ) * (2 * Cf))) +
        Cp * (Cf * (1 / H * (budgetB p a s + p.k * budgetE a s))) +
        Cp * (Cfr * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
          (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
            ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j) := by
    rw [hswap]
    have hv : MeasureTheory.Measure.real volume (Icc (0 : ℝ) 1) = 1 := by simp
    rw [setIntegral_const, hv, one_smul] at hTle
    exact hTle
  -- the final constant
  rw [chordBudgetU_eq p a ha P hH hs c hc]
  refine (mul_le_mul_of_nonneg_left hT hell0).trans ?_
  have hlr2 := hlr p a ha H s hH hs
  have hnn2 : (n : ℝ) * ((n : ℝ) * (2 * Cf)) ≤ (p.k : ℝ) * ((p.k : ℝ) * (2 * Cf)) := by
    have h2 : (n : ℝ) * n ≤ (p.k : ℝ) * p.k := mul_le_mul hn hn hn0 hk0
    nlinarith
  have f1 : ell p H * (Real.exp 11 * ((p.k : ℝ) * (actionFamily p a P H s c).toReal)) ≤
      Real.exp 11 * (p.lam * ((p.k : ℝ) * (actionFamily p a P H s c).toReal)) := by
    have h := mul_le_mul_of_nonneg_right hell1
      (mul_nonneg (Real.exp_pos 11).le (mul_nonneg hk0 hA))
    linarith
  have f2 : ell p H * (Cp * ((n : ℝ) * ((n : ℝ) * (2 * Cf)))) ≤
      Cp * (p.lam * ((p.k : ℝ) * ((p.k : ℝ) * (2 * Cf)))) := by
    have h := mul_le_mul hell1 hnn2 (mul_nonneg hn0 (mul_nonneg hn0 (by linarith)))
      hl.le
    have h' := mul_le_mul_of_nonneg_left h hCp0
    linarith
  have f3 : ell p H * (Cp * (Cf * (1 / H * (budgetB p a s + p.k * budgetE a s)))) ≤
      Cp * (Cf * (p.lam * (budgetB p a s + p.k * budgetE a s))) := by
    have h3 : ell p H * (1 / H) * (budgetB p a s + p.k * budgetE a s) ≤
        p.lam * (budgetB p a s + p.k * budgetE a s) :=
      mul_le_mul_of_nonneg_right hell2 hBE
    have h' := mul_le_mul_of_nonneg_left h3 (mul_nonneg hCp0 hCf0)
    linarith
  have f4 : ell p H * (Cp * (Cfr * ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
      (if 1 ≤ scaledR a H τ i j then stressMu (scaledR a H τ i j) ^ 2 *
        ‖scaledW a H τ i j‖ ^ 2 else 0) * ind11 a H τ i j)) ≤
      Cp * (Cfr * (Clr * budgetW p a s)) := by
    have h' := mul_le_mul_of_nonneg_left hlr2 (mul_nonneg hCp0 hCfr0)
    linarith
  have e0 : 0 < Real.exp 11 := Real.exp_pos 11
  have e1' : 0 ≤ Cp * Cf := mul_nonneg hCp0 hCf0
  have e2' : 0 ≤ Cp * Cfr * Clr := mul_nonneg (mul_nonneg hCp0 hCfr0) hClr0
  have eC1 : 0 ≤ Real.exp 11 + 2 * Cp * Cf + Cp * Cf + Cp * Cfr * Clr + 1 - Real.exp 11 := by linarith
  have eC2 : 0 ≤ Real.exp 11 + 2 * Cp * Cf + Cp * Cf + Cp * Cfr * Clr + 1 - 2 * Cp * Cf := by linarith
  have eC3 : 0 ≤ Real.exp 11 + 2 * Cp * Cf + Cp * Cf + Cp * Cfr * Clr + 1 - Cp * Cf := by linarith
  have eC4 : 0 ≤ Real.exp 11 + 2 * Cp * Cf + Cp * Cf + Cp * Cfr * Clr + 1 - Cp * Cfr * Clr := by linarith
  have g1 := mul_nonneg eC1 (mul_nonneg hl.le (mul_nonneg hk0 hA))
  have g2 := mul_nonneg eC2 (mul_nonneg hl.le (sq_nonneg (p.k : ℝ)))
  have g3 := mul_nonneg eC3 (mul_nonneg hl.le hBE)
  have g4 := mul_nonneg eC4 hW
  linarith [f1, f2, f3, f4, g1, g2, g3, g4]

/-- (E7) `stress_chord_bound` from `stress_chord_first` (constant `1`, so any `C ≥ 1`) and
`chord_budget_second`. -/
theorem stress_chord_bound_of :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d) H s, speedScale p H → s ∈ Icc 0 p.T →
      ∀ c : FrameTests d, c.Valid →
      (∫ τ in Icc 0 (H*s), ∑ i, ∑ j ∈ Finset.Ioi i,
        stressMu (scaledR a H τ i j)*(‖scaledAccel p a H τ i‖+‖scaledAccel p a H τ j‖)) ≤
        C/H*(budgetB p a s+p.k*budgetE a s) ∧
      chordBudgetU p a P H s c ≤
        C*(p.lam*p.k*(actionFamily p a P H s c).toReal +
          p.lam*((p.k:ℝ)^2+budgetB p a s+p.k*budgetE a s)+budgetW p a s) := by
  obtain ⟨C6, hC6, h6⟩ := chord_budget_second
  refine ⟨C6 + 1, by linarith, ?_⟩
  intro n d p a ha P H s hH hs c hc
  have hHs0 : (0 : ℝ) ≤ H * s := mul_nonneg (speedScale_pos hH).le hs.1
  have hH1 : 1 ≤ H := by obtain ⟨-, -, h1, -⟩ := hH; exact h1
  have hHpos : 0 < H := by linarith
  have hl : 0 < p.lam := by obtain ⟨-, -, -, -, -, -, -, hl, -⟩ := ha.valid; exact hl
  have hk0 : (0 : ℝ) ≤ p.k := Nat.cast_nonneg _
  have hnn : 0 ≤ ∫ τ in Icc 0 (H * s), ∑ i, ∑ j ∈ Finset.Ioi i,
      stressMu (scaledR a H τ i j) * (‖scaledAccel p a H τ i‖ + ‖scaledAccel p a H τ j‖) :=
    setIntegral_nonneg measurableSet_Icc (fun τ _ => Finset.sum_nonneg (fun i _ =>
      Finset.sum_nonneg (fun j _ => mul_nonneg (stressMu_pos_le_one _).1.le
        (add_nonneg (norm_nonneg _) (norm_nonneg _)))))
  have hfirst := stress_chord_first p a ha H s hH hs
  have hX : 0 ≤ budgetB p a s + p.k * budgetE a s :=
    (mul_nonneg_iff_of_pos_left (one_div_pos.mpr hHpos)).mp (le_trans hnn hfirst)
  have hW : 0 ≤ budgetW p a s := budgetW_nonneg p a ha s
  have hA : 0 ≤ (actionFamily p a P H s c).toReal := ENNReal.toReal_nonneg
  have hq : 0 ≤ (p.k : ℝ) ^ 2 + budgetB p a s + p.k * budgetE a s := by
    have := sq_nonneg (p.k : ℝ); linarith
  have hbr : 0 ≤ p.lam * p.k * (actionFamily p a P H s c).toReal +
      p.lam * ((p.k : ℝ) ^ 2 + budgetB p a s + p.k * budgetE a s) + budgetW p a s := by
    have h1 := mul_nonneg (mul_nonneg hl.le hk0) hA
    have h2 := mul_nonneg hl.le hq
    linarith
  constructor
  · have h1 : 1 / H ≤ (C6 + 1) / H := div_le_div_of_nonneg_right (by linarith) hHpos.le
    exact hfirst.trans (mul_le_mul_of_nonneg_right h1 hX)
  · have h6' := h6 p a ha P H s hH hs c hc
    have hC : C6 ≤ C6 + 1 := by linarith
    have h7 := mul_le_mul_of_nonneg_right hC hbr
    linarith [h6', h7]

end RepulsiveChaos.StressChord
