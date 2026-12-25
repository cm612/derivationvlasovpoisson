module

public import RepulsiveChaos.Stress.Pressure
public import RepulsiveChaos.Stress.Pressure.Dyadic
public import RepulsiveChaos.Stress.Pressure.Defs

/-! # Growing impulse: one dyadic shell of slow pairs (blueprint `G2(b)`). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter

/-- AM-GM on one indicator term: `w 1_S ≤ (θ/2) 1_S + (1/(2θ)) w² 1_Q` when `S → Q`, `w ≥ 0`. -/
theorem amgm_indicator (θ w : ℝ) (hθ : 0 < θ) (hw : 0 ≤ w) (S Q : Prop) [Decidable S] [Decidable Q]
    (hSQ : S → Q) :
    (if S then w else 0) ≤ θ/2 * (if S then (1:ℝ) else 0) + 1/(2*θ) * (if Q then w^2 else 0) := by
  by_cases hS : S
  · have hQ := hSQ hS
    simp only [if_pos hS, if_pos hQ, mul_one]
    have h : θ/2 + 1/(2*θ) * w^2 - w = (θ - w)^2 / (2*θ) := by
      field_simp
      ring
    have hnn : 0 ≤ (θ - w)^2 / (2*θ) := by positivity
    linarith
  · have h0 : (0:ℝ) ≤ (if Q then w^2 else 0) := by split_ifs <;> positivity
    have h1 : (0:ℝ) ≤ 1/(2*θ) * (if Q then w^2 else 0) := mul_nonneg (by positivity) h0
    simp only [if_neg hS, mul_zero, zero_add]
    exact h1

/-- Pointwise count: the shell pairs are at most `∑ c_i d_i`. -/
theorem shell_count_le {n : ℕ} (a : StressPaths n) (t u : ℝ) :
    (∑ i, ∑ j ∈ Finset.Ioi i,
        (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ |‖relV a t i j‖| ≤ 1 then (1:ℝ) else 0)) ≤
      ∑ i, ((slowShellCount a t u i : ℝ) * (slowCount a t u i : ℝ)) := by
  classical
  apply Finset.sum_le_sum
  intro i _
  have h1 : (∑ j ∈ Finset.Ioi i,
      (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ |‖relV a t i j‖| ≤ 1 then (1:ℝ) else 0)) ≤
      (slowShellCount a t u i : ℝ) := by
    rw [Finset.sum_boole]
    have hsub : Finset.filter (fun j => u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ |‖relV a t i j‖| ≤ 1)
        (Finset.Ioi i) ⊆ Finset.filter (fun j => i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧
          ‖relV a t i j‖ ≤ 1) Finset.univ := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_Ioi, Finset.mem_univ, true_and, abs_norm] at hj ⊢
      exact ⟨hj.1.ne, hj.2⟩
    unfold slowShellCount
    exact_mod_cast Finset.card_le_card hsub
  have h2 : (slowShellCount a t u i : ℝ) ≤ (slowShellCount a t u i : ℝ) * (slowCount a t u i : ℝ) := by
    have hcd : slowShellCount a t u i ≤ slowCount a t u i := by
      unfold slowShellCount slowCount
      apply Finset.card_le_card
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
      exact ⟨hj.1, hj.2.2.1, hj.2.2.2⟩
    rcases Nat.eq_zero_or_pos (slowShellCount a t u i) with h0 | hpos
    · rw [h0]; simp
    · have hd : (1:ℝ) ≤ (slowCount a t u i : ℝ) := by
        have : 1 ≤ slowCount a t u i := le_trans hpos hcd
        exact_mod_cast this
      have hc0 : (0:ℝ) ≤ (slowShellCount a t u i : ℝ) := Nat.cast_nonneg _
      nlinarith
  linarith

/-- Integrability of `∑ c_i d_i` on `[0,s]` (the count product of `stress_line_mix`), by clamping `t` into `[0,s]`. -/
theorem slowCD_integrableOn {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (s : ℝ) (hs : s ∈ Icc 0 p.T) (u : ℝ) :
    IntegrableOn (fun t => ∑ i, ((slowShellCount a t u i : ℝ) * (slowCount a t u i : ℝ))) (Icc 0 s) := by
  classical
  have hc : Continuous (fun t : ℝ => max 0 (min t s)) := by fun_prop
  have hm : ∀ t : ℝ, max 0 (min t s) ∈ Icc 0 p.T := fun t =>
    ⟨le_max_left _ _, max_le (by linarith [hs.1, hs.2]) ((min_le_right _ _).trans hs.2)⟩
  have hx : ∀ i, Continuous (fun t => a.x (max 0 (min t s)) i) := fun i =>
    (ha.continuous_x i).comp_continuous hc hm
  have hv : ∀ i, Continuous (fun t => a.v (max 0 (min t s)) i) := fun i =>
    (ha.continuous_v i).comp_continuous hc hm
  have hRc : ∀ i j, Continuous (fun t => relR a (max 0 (min t s)) i j) := fun i j =>
    ((hx i).sub (hx j)).norm
  have hVc : ∀ i j, Continuous (fun t => ‖relV a (max 0 (min t s)) i j‖) := fun i j =>
    ((hv i).sub (hv j)).norm
  have hcount : ∀ i : Fin n, Measurable (fun t => ((slowShellCount a (max 0 (min t s)) u i : ℕ) : ℝ)) := by
    intro i
    have e : (fun t => ((slowShellCount a (max 0 (min t s)) u i : ℕ) : ℝ)) = fun t =>
        ∑ j, (if (i ≠ j ∧ u/2 < relR a (max 0 (min t s)) i j ∧ relR a (max 0 (min t s)) i j ≤ u ∧
          ‖relV a (max 0 (min t s)) i j‖ ≤ 1) then (1:ℝ) else 0) := by
      funext t
      unfold slowShellCount
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by congr
    rw [e]
    apply Finset.measurable_sum
    intro j _
    have hset : MeasurableSet {t : ℝ | i ≠ j ∧ u/2 < relR a (max 0 (min t s)) i j ∧
        relR a (max 0 (min t s)) i j ≤ u ∧ ‖relV a (max 0 (min t s)) i j‖ ≤ 1} :=
      (MeasurableSet.const _).inter ((measurableSet_lt measurable_const (hRc i j).measurable).inter
        ((measurableSet_le (hRc i j).measurable measurable_const).inter
          (measurableSet_le (hVc i j).measurable measurable_const)))
    exact Measurable.ite hset measurable_const measurable_const
  have hcount' : ∀ i : Fin n, Measurable (fun t => ((slowCount a (max 0 (min t s)) u i : ℕ) : ℝ)) := by
    intro i
    have e : (fun t => ((slowCount a (max 0 (min t s)) u i : ℕ) : ℝ)) = fun t =>
        ∑ j, (if (i ≠ j ∧ relR a (max 0 (min t s)) i j ≤ u ∧ ‖relV a (max 0 (min t s)) i j‖ ≤ 1)
          then (1:ℝ) else 0) := by
      funext t
      unfold slowCount
      rw [Finset.card_filter]
      push_cast
      exact Finset.sum_congr rfl fun j _ => by congr
    rw [e]
    apply Finset.measurable_sum
    intro j _
    have hset : MeasurableSet {t : ℝ | i ≠ j ∧ relR a (max 0 (min t s)) i j ≤ u ∧
        ‖relV a (max 0 (min t s)) i j‖ ≤ 1} :=
      (MeasurableSet.const _).inter ((measurableSet_le (hRc i j).measurable measurable_const).inter
        (measurableSet_le (hVc i j).measurable measurable_const))
    exact Measurable.ite hset measurable_const measurable_const
  have hG : Measurable (fun t => ∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
      (slowCount a (max 0 (min t s)) u i : ℝ))) := by
    apply Finset.measurable_sum
    intro i _
    exact (hcount i).mul (hcount' i)
  have hbound : ∀ t : ℝ, ‖∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
      (slowCount a (max 0 (min t s)) u i : ℝ))‖ ≤ (n:ℝ) ^ 3 := by
    intro t
    have hle : ∀ i : Fin n, (slowShellCount a (max 0 (min t s)) u i : ℝ) ≤ n ∧
        (slowCount a (max 0 (min t s)) u i : ℝ) ≤ n := by
      intro i
      constructor
      · have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun j => i ≠ j ∧ u/2 < relR a (max 0 (min t s)) i j ∧ relR a (max 0 (min t s)) i j ≤ u ∧
            ‖relV a (max 0 (min t s)) i j‖ ≤ 1)
        unfold slowShellCount
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
      · have h1 := Finset.card_filter_le (Finset.univ : Finset (Fin n))
          (fun j => i ≠ j ∧ relR a (max 0 (min t s)) i j ≤ u ∧ ‖relV a (max 0 (min t s)) i j‖ ≤ 1)
        unfold slowCount
        rw [Finset.card_univ, Fintype.card_fin] at h1
        exact_mod_cast h1
    have hterm : ∀ i : Fin n, 0 ≤ (slowShellCount a (max 0 (min t s)) u i : ℝ) *
        (slowCount a (max 0 (min t s)) u i : ℝ) ∧ (slowShellCount a (max 0 (min t s)) u i : ℝ) *
        (slowCount a (max 0 (min t s)) u i : ℝ) ≤ (n:ℝ) ^ 2 := by
      intro i
      refine ⟨mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
      have h := hle i
      have h0 : (0:ℝ) ≤ (slowShellCount a (max 0 (min t s)) u i : ℝ) := Nat.cast_nonneg _
      have h1 : (0:ℝ) ≤ (slowCount a (max 0 (min t s)) u i : ℝ) := Nat.cast_nonneg _
      nlinarith
    have hsum0 : 0 ≤ ∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
        (slowCount a (max 0 (min t s)) u i : ℝ)) := Finset.sum_nonneg fun i _ => (hterm i).1
    have hsum : ∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
        (slowCount a (max 0 (min t s)) u i : ℝ)) ≤ (n:ℝ) ^ 3 := by
      calc ∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
            (slowCount a (max 0 (min t s)) u i : ℝ)) ≤ ∑ _i : Fin n, (n:ℝ) ^ 2 :=
          Finset.sum_le_sum fun i _ => (hterm i).2
        _ = (n:ℝ)^3 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [Real.norm_eq_abs, abs_of_nonneg hsum0]
    exact hsum
  have hGint : IntegrableOn (fun t => ∑ i, ((slowShellCount a (max 0 (min t s)) u i : ℝ) *
      (slowCount a (max 0 (min t s)) u i : ℝ))) (Icc 0 s) :=
    Measure.integrableOn_of_bounded (by simp) hG.aestronglyMeasurable
      (ae_of_all _ fun t => hbound t)
  refine hGint.congr_fun (fun t ht => ?_) measurableSet_Icc
  have hcl : max 0 (min t s) = t := by
    rw [min_eq_left ht.2, max_eq_right ht.1]
  simp only [hcl]

/-- (G2b) One dyadic shell of slow pairs: `∫ ∑ 1_{u/2<r≤u, ‖v‖≤1} ‖v‖ ≤ C J² √(u/F(u))`, where
`F = dimForce p`, `J = stressJReal`. Pointwise AM-GM with `θ = √(u F(u))` replaces Cauchy-Schwarz. -/
theorem shell_slow_bound (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma →
      StressData p a → ∀ s ∈ Icc 0 p.T, stressJ p a s < ⊤ → ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
          (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖ else 0)) ≤
        C * (stressJReal p a s)^2 * Real.sqrt (u / dimForce p u) := by
  obtain ⟨Cm, hCm, hmix⟩ := stress_line_mix sigma hσ hσ'
  obtain ⟨Cf, hCf, hfast⟩ := stress_line_fast
  refine ⟨Cm + Cf, by positivity, ?_⟩
  intro n p a hsig ha s hs hJ u hu
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hσ0' : 0 < p.sigma := hsig ▸ hσ
  have hσ1' : p.sigma < 1 := hsig ▸ hσ'
  have hF : 0 < dimForce p u := by
    exact dimForce_pos hσ0' hσ1' hlam hu
  obtain ⟨q, hq⟩ : ∃ q, q = Real.sqrt (u / dimForce p u) := ⟨_, rfl⟩
  rw [← hq]
  have hq0 : 0 ≤ q := hq ▸ Real.sqrt_nonneg _
  have hqsq : q^2 = u / dimForce p u := by
    rw [hq, Real.sq_sqrt (div_nonneg hu.le hF.le)]
  have hqF : q^2 * dimForce p u = u := by
    rw [hqsq]; field_simp
  obtain ⟨θ, hθdef⟩ : ∃ θ, θ = Real.sqrt (u * dimForce p u) := ⟨_, rfl⟩
  have hθ : 0 < θ := by
    rw [hθdef]; exact Real.sqrt_pos.2 (mul_pos hu hF)
  have hθq : θ = q * dimForce p u := by
    rw [hθdef, hq, show u * dimForce p u = (u / dimForce p u) * dimForce p u ^ 2 by field_simp]
    rw [Real.sqrt_mul (div_nonneg hu.le hF.le), Real.sqrt_sq hF.le]
  have hqθ : q * θ = u := by
    rw [hθq]; linarith [hqF]
  -- the three pair integrands
  let gS : ℝ → ℝ → ℝ := fun r v => if u/2 < r ∧ r ≤ u ∧ |v| ≤ 1 then v else 0
  let gC : ℝ → ℝ → ℝ := fun r v => if u/2 < r ∧ r ≤ u ∧ |v| ≤ 1 then 1 else 0
  let gQ : ℝ → ℝ → ℝ := fun r v => if r ≤ u ∧ |v| ≤ 1 then v^2 else 0
  have hsetS : MeasurableSet {z : ℝ × ℝ | u/2 < z.1 ∧ z.1 ≤ u ∧ |z.2| ≤ 1} :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter
        (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const))
  have hsetQ : MeasurableSet {z : ℝ × ℝ | z.1 ≤ u ∧ |z.2| ≤ 1} :=
    (measurableSet_le measurable_fst measurable_const).inter
      (measurableSet_le (continuous_abs.measurable.comp measurable_snd) measurable_const)
  have hgS : Measurable (fun z : ℝ × ℝ => gS z.1 z.2) :=
    Measurable.ite hsetS measurable_snd measurable_const
  have hgC : Measurable (fun z : ℝ × ℝ => gC z.1 z.2) :=
    Measurable.ite hsetS measurable_const measurable_const
  have hgQ : Measurable (fun z : ℝ × ℝ => gQ z.1 z.2) :=
    Measurable.ite hsetQ (measurable_snd.pow_const 2) measurable_const
  have hbS : ∀ r v, ‖gS r v‖ ≤ 1 := by
    intro r v
    simp only [gS]
    split_ifs with h
    · rw [Real.norm_eq_abs]; exact h.2.2
    · simp
  have hbC : ∀ r v, ‖gC r v‖ ≤ 1 := by
    intro r v
    simp only [gC]
    split_ifs <;> simp
  have hbQ : ∀ r v, ‖gQ r v‖ ≤ 1 := by
    intro r v
    simp only [gQ]
    split_ifs with h
    · have h1 : |v| ≤ 1 := h.2
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg v), ← sq_abs v]
      nlinarith [abs_nonneg v]
    · simp
  have hIS := pressure_pairSum_integrable p a ha s hs gS hgS 1 zero_le_one hbS
  have hIC := pressure_pairSum_integrable p a ha s hs gC hgC 1 zero_le_one hbC
  have hIQ := pressure_pairSum_integrable p a ha s hs gQ hgQ 1 zero_le_one hbQ
  have hEqS : (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
      (if u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖ else 0)) =
      ∫ t in Icc 0 s, pressurePairSum a gS t := by
    congr 1
    funext t
    simp only [pressurePairSum, gS, abs_norm]
  have hQeq : (∫ t in Icc 0 s, pressurePairSum a gQ t) =
      ∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        (if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) := by
    congr 1
    funext t
    simp only [pressurePairSum, gQ, abs_norm]
  -- pointwise AM-GM
  have hpt : ∀ t : ℝ, pressurePairSum a gS t ≤
      θ/2 * pressurePairSum a gC t + 1/(2*θ) * pressurePairSum a gQ t := by
    intro t
    unfold pressurePairSum
    calc (∑ i, ∑ j ∈ Finset.Ioi i, gS (relR a t i j) ‖relV a t i j‖)
        ≤ ∑ i, ∑ j ∈ Finset.Ioi i, (θ/2 * gC (relR a t i j) ‖relV a t i j‖ +
            1/(2*θ) * gQ (relR a t i j) ‖relV a t i j‖) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by
            simp only [gS, gC, gQ]
            exact amgm_indicator θ ‖relV a t i j‖ hθ (norm_nonneg _)
              (u/2 < relR a t i j ∧ relR a t i j ≤ u ∧ |‖relV a t i j‖| ≤ 1)
              (relR a t i j ≤ u ∧ |‖relV a t i j‖| ≤ 1) (fun h => ⟨h.2.1, h.2.2⟩)
      _ = θ/2 * ∑ i, ∑ j ∈ Finset.Ioi i, gC (relR a t i j) ‖relV a t i j‖ +
            1/(2*θ) * ∑ i, ∑ j ∈ Finset.Ioi i, gQ (relR a t i j) ‖relV a t i j‖ := by
          simp only [Finset.sum_add_distrib, Finset.mul_sum]
  have hRHS : IntegrableOn (fun t => θ/2 * pressurePairSum a gC t + 1/(2*θ) * pressurePairSum a gQ t)
      (Icc 0 s) := (Integrable.const_mul hIC (θ/2)).add (Integrable.const_mul hIQ (1/(2*θ)))
  have hint1 : (∫ t in Icc 0 s, pressurePairSum a gS t) ≤
      ∫ t in Icc 0 s, (θ/2 * pressurePairSum a gC t + 1/(2*θ) * pressurePairSum a gQ t) :=
    integral_mono hIS hRHS hpt
  rw [integral_add (Integrable.const_mul hIC (θ/2)) (Integrable.const_mul hIQ (1/(2*θ))),
    integral_const_mul, integral_const_mul] at hint1
  -- the count integral, bounded by the mix estimate
  have hCnt : (∫ t in Icc 0 s, pressurePairSum a gC t) ≤
      ∫ t in Icc 0 s, ∑ i, ((slowShellCount a t u i : ℝ) * (slowCount a t u i : ℝ)) := by
    apply integral_mono_of_nonneg
    · exact ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => by
        simp only [gC]; split_ifs <;> norm_num
    · exact slowCD_integrableOn p a ha s hs u
    · exact ae_of_all _ fun t => shell_count_le a t u
  have hmixb := hmix p a hsig ha s hs hJ u hu
  have hIC_le : (∫ t in Icc 0 s, pressurePairSum a gC t) * dimForce p u ≤
      Cm * (stressJReal p a s)^2 := by
    calc (∫ t in Icc 0 s, pressurePairSum a gC t) * dimForce p u
        ≤ (∫ t in Icc 0 s, ∑ i, ((slowShellCount a t u i : ℝ) * (slowCount a t u i : ℝ))) *
            dimForce p u := mul_le_mul_of_nonneg_right hCnt hF.le
      _ = dimForce p u * (∫ t in Icc 0 s, ∑ i, ((slowShellCount a t u i : ℝ) *
            (slowCount a t u i : ℝ))) := mul_comm _ _
      _ ≤ Cm * (stressJReal p a s)^2 := hmixb
  have hIQ_le : (∫ t in Icc 0 s, pressurePairSum a gQ t) ≤ Cf * u * (stressJReal p a s)^2 := by
    rw [hQeq]
    exact (hfast p a ha s hs hJ).1 u hu
  -- combine: θ = q F, u = q θ
  have hqJ : 0 ≤ q * (stressJReal p a s)^2 := mul_nonneg hq0 (sq_nonneg _)
  have h1 : θ/2 * (∫ t in Icc 0 s, pressurePairSum a gC t) ≤
      q/2 * (Cm * (stressJReal p a s)^2) := by
    calc θ/2 * (∫ t in Icc 0 s, pressurePairSum a gC t)
        = q/2 * ((∫ t in Icc 0 s, pressurePairSum a gC t) * dimForce p u) := by
          rw [hθq]; ring
      _ ≤ q/2 * (Cm * (stressJReal p a s)^2) :=
          mul_le_mul_of_nonneg_left hIC_le (by linarith)
  have h2 : 1/(2*θ) * (∫ t in Icc 0 s, pressurePairSum a gQ t) ≤
      q/2 * (Cf * (stressJReal p a s)^2) := by
    calc 1/(2*θ) * (∫ t in Icc 0 s, pressurePairSum a gQ t)
        ≤ 1/(2*θ) * (Cf * u * (stressJReal p a s)^2) :=
          mul_le_mul_of_nonneg_left hIQ_le (one_div_pos.2 (by linarith)).le
      _ = q/2 * (Cf * (stressJReal p a s)^2) := by
          rw [← hqθ]
          field_simp
  rw [hEqS]
  calc (∫ t in Icc 0 s, pressurePairSum a gS t)
      ≤ θ/2 * (∫ t in Icc 0 s, pressurePairSum a gC t) +
          1/(2*θ) * (∫ t in Icc 0 s, pressurePairSum a gQ t) := hint1
    _ ≤ q/2 * (Cm * (stressJReal p a s)^2) + q/2 * (Cf * (stressJReal p a s)^2) :=
        add_le_add h1 h2
    _ ≤ (Cm + Cf) * (stressJReal p a s)^2 * q := by
        nlinarith [mul_nonneg (add_nonneg hCm.le hCf.le) hqJ]

end RepulsiveChaos
