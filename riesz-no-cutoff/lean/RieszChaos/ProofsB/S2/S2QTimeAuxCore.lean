module

public import RieszChaos.ProofsB.S2.S2Uniform
public import RieszChaos.ProofsB.S2.S2Scale
public import RieszChaos.ProofsB.S2.S2Defs
public import RieszChaos.ProofsB.ShellVisits
public import RieszChaos.ProofsB.ShellTime
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Auxiliary estimates for the third conditional mean
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology ENNReal BigOperators

namespace RieszChaos

/-- Clamp a real to the profile interval `[0,T+1]`. -/
noncomputable def s2clamp (T w : ℝ) : ℝ := max 0 (min w (T + 1))

lemma s2clamp_mem {T : ℝ} (hT : 0 < T) (w : ℝ) : s2clamp T w ∈ profileTimeInterval T := by
  unfold s2clamp profileTimeInterval
  constructor
  · exact le_max_left _ _
  · have h : min w (T + 1) ≤ T + 1 := min_le_right _ _
    calc max 0 (min w (T + 1)) ≤ max 0 (T + 1) := max_le_max le_rfl h
      _ = T + 1 := max_eq_right (by linarith)

lemma s2clamp_of_mem {T w : ℝ} (hw : w ∈ profileTimeInterval T) : s2clamp T w = w := by
  rcases hw with ⟨hw0, hw1⟩
  unfold s2clamp
  rw [min_eq_left hw1, max_eq_right hw0]

lemma s2clamp_continuous (T : ℝ) : Continuous (s2clamp T) := by
  unfold s2clamp
  exact continuous_const.max (continuous_id.min continuous_const)

/-- Dyadic majorant of `max l r ^ (-α)` for `1 < α ≤ 2` and `0 < l ≤ 1`. -/
lemma s2_dyadic_max_bound {α l : ℝ} (hα1 : 1 < α) (hα2 : α ≤ 2)
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    let K : ℕ := Nat.ceil (Real.log (1 / l) / Real.log 2)
    1 ≤ l * (2 : ℝ) ^ K ∧
      ∀ r : ℝ, 0 ≤ r →
        max l r ^ (-α) ≤
          1 + 4 * ∑ k ∈ Finset.range (K + 1),
            (l * (2 : ℝ) ^ k) ^ (-α) *
              (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) := by
  intro K
  have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hKge : Real.log (1 / l) / Real.log 2 ≤ (K : ℝ) := Nat.le_ceil _
  have hlog_le : Real.log (1 / l) ≤ (K : ℝ) * Real.log 2 := by
    have := (div_le_iff₀ hlog2pos).mp hKge
    linarith
  have hK_l : 1 ≤ l * (2 : ℝ) ^ K := by
    have hpos1 : 0 < 1 / l := one_div_pos.mpr hl0
    have hpos2 : 0 < (2 : ℝ) ^ K := pow_pos (by norm_num) K
    have h2log : Real.log ((2 : ℝ) ^ K) = (K : ℝ) * Real.log 2 := by
      rw [Real.log_pow]
    have hlogin : Real.log (1 / l) ≤ Real.log ((2 : ℝ) ^ K) := by
      rw [h2log]
      exact hlog_le
    have hle : 1 / l ≤ (2 : ℝ) ^ K := (Real.log_le_log_iff hpos1 hpos2).mp hlogin
    have h := mul_le_mul_of_nonneg_left hle hl0.le
    have hleft : l * l⁻¹ = 1 := by field_simp
    rw [one_div] at h
    rwa [hleft] at h
  constructor
  · exact hK_l
  intro r hr
  have hsum_nonneg : ∀ k ∈ Finset.range (K + 1),
      0 ≤ (l * (2 : ℝ) ^ k) ^ (-α) *
        (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) := by
    intro k _
    have h1 : 0 ≤ (l * (2 : ℝ) ^ k) ^ (-α) :=
      Real.rpow_nonneg (mul_nonneg hl0.le (by positivity)) _
    split_ifs <;> nlinarith
  have hrne : 0 ≤ r := hr
  by_cases hr1 : 1 < r
  · have hmax : max l r = r := max_eq_right (by linarith)
    have hle1 : r ^ (-α) ≤ 1 := by
      have h1 : (1 : ℝ) ≤ r := by linarith
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have hsum0 : 0 ≤ ∑ k ∈ Finset.range (K + 1),
        (l * (2 : ℝ) ^ k) ^ (-α) *
          (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) :=
      Finset.sum_nonneg hsum_nonneg
    rw [hmax]
    nlinarith
  · have hr_le1 : r ≤ 1 := le_of_not_gt hr1
    by_cases hrl : r ≤ l
    · have hmax : max l r = l := max_eq_left hrl
      have hmem0 : (0 : ℕ) ∈ Finset.range (K + 1) := by simp
      have hcond0 : r ≤ min (l * (2 : ℝ) ^ 0) 1 := by
        simpa using le_min hrl (le_trans hrl hl1)
      have hterm0 : (l * (2 : ℝ) ^ 0) ^ (-α) *
          (if r ≤ min (l * (2 : ℝ) ^ 0) 1 then (1 : ℝ) else 0) = l ^ (-α) := by
        rw [if_pos hcond0]
        norm_num
      have hsingle : l ^ (-α) ≤ ∑ k ∈ Finset.range (K + 1),
          (l * (2 : ℝ) ^ k) ^ (-α) *
            (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) := by
        rw [← hterm0]
        exact Finset.single_le_sum hsum_nonneg hmem0
      have hlpow_nonneg : 0 ≤ l ^ (-α) := Real.rpow_nonneg hl0.le _
      rw [hmax]
      nlinarith
    · have hlr : l < r := lt_of_not_ge hrl
      have hrpos : 0 < r := lt_trans hl0 hlr
      let P : ℕ → Prop := fun k => r ≤ l * (2 : ℝ) ^ k
      have hexP : ∃ k, P k := by
        refine ⟨K, ?_⟩
        exact le_trans hr_le1 hK_l
      let k0 := Nat.find hexP
      have hkP : r ≤ l * (2 : ℝ) ^ k0 := Nat.find_spec hexP
      have hk_le_K : k0 ≤ K := by
        by_contra hgt
        have hPK : P K := le_trans hr_le1 hK_l
        have hle := Nat.find_min' hexP hPK
        omega
      have hk_pos : 0 < k0 := by
        by_contra h0
        have hk0 : k0 = 0 := by omega
        rw [hk0] at hkP
        norm_num at hkP
        linarith
      have hprev : ¬ P (k0 - 1) := by
        have hlt : k0 - 1 < k0 := by omega
        exact Nat.find_min hexP hlt
      have hprev' : ¬ r ≤ l * (2 : ℝ) ^ (k0 - 1) := hprev
      have hprev_lt : l * (2 : ℝ) ^ (k0 - 1) < r := lt_of_not_ge hprev'
      have hpow_step : (2 : ℝ) ^ k0 = 2 * (2 : ℝ) ^ (k0 - 1) := by
        conv_lhs => rw [show k0 = (k0 - 1) + 1 by omega]
        rw [pow_succ]
        ring
      have hk_lt_two : l * (2 : ℝ) ^ k0 < 2 * r := by
        rw [hpow_step]
        nlinarith [hl0]
      have hmemk : k0 ∈ Finset.range (K + 1) :=
        Finset.mem_range.mpr (Nat.lt_succ_of_le hk_le_K)
      have hindtrue : r ≤ min (l * (2 : ℝ) ^ k0) 1 := le_min hkP hr_le1
      have htermk : (l * (2 : ℝ) ^ k0) ^ (-α) *
          (if r ≤ min (l * (2 : ℝ) ^ k0) 1 then (1 : ℝ) else 0) =
          (l * (2 : ℝ) ^ k0) ^ (-α) := by
        rw [if_pos hindtrue, mul_one]
      have hsingle : (l * (2 : ℝ) ^ k0) ^ (-α) ≤ ∑ k ∈ Finset.range (K + 1),
          (l * (2 : ℝ) ^ k) ^ (-α) *
            (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) := by
        rw [← htermk]
        exact Finset.single_le_sum hsum_nonneg hmemk
      have hbase_pos : 0 < l * (2 : ℝ) ^ k0 :=
        mul_pos hl0 (pow_pos (by norm_num) k0)
      have hpow_ge : (2 * r) ^ (-α) ≤ (l * (2 : ℝ) ^ k0) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos hbase_pos hk_lt_two.le (by linarith)
      have h2rpow : (2 * r) ^ (-α) = (2 : ℝ) ^ (-α) * r ^ (-α) :=
        Real.mul_rpow (by norm_num) hrpos.le
      have h2ge : (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (-α) := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by linarith : (-2 : ℝ) ≤ -α)
        have hval : (2 : ℝ) ^ (-2 : ℝ) = 1 / 4 := by
          rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
          norm_num [Real.rpow_natCast]
        rwa [hval] at h
      have hrpow_nonneg : 0 ≤ r ^ (-α) := Real.rpow_nonneg hrpos.le _
      have hmax : max l r = r := max_eq_right hlr.le
      rw [hmax]
      have hterm_ge : (1 / 4 : ℝ) * r ^ (-α) ≤
          (l * (2 : ℝ) ^ k0) ^ (-α) := by
        calc (1 / 4 : ℝ) * r ^ (-α)
            ≤ (2 : ℝ) ^ (-α) * r ^ (-α) :=
              mul_le_mul_of_nonneg_right h2ge hrpow_nonneg
          _ = (2 * r) ^ (-α) := h2rpow.symm
          _ ≤ (l * (2 : ℝ) ^ k0) ^ (-α) := hpow_ge
      have hsum_ge : (1 / 4 : ℝ) * r ^ (-α) ≤ ∑ k ∈ Finset.range (K + 1),
          (l * (2 : ℝ) ^ k) ^ (-α) *
            (if r ≤ min (l * (2 : ℝ) ^ k) 1 then (1 : ℝ) else 0) :=
        le_trans hterm_ge hsingle
      nlinarith [hrpow_nonneg]

/-- Continuity of the clamped characteristic in time and phase. -/
lemma s2Phase_clamp_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (hT : 0 < T) (s : ℝ) :
    Continuous (fun q : ℝ × Phase => Φ (s2clamp T (s + q.1)) 0 q.2) := by
  have hΦcont : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hg : Continuous (fun q : ℝ × Phase => (s2clamp T (s + q.1), q.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    exact (s2clamp_continuous T).comp (continuous_const.add continuous_fst)
  exact hΦcont.comp_continuous hg (fun q => ⟨s2clamp_mem hT _, mem_univ _⟩)

/-- Continuity of the two-point separation with clamped times. -/
lemma s2VisSet_continuous {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (hT : 0 < T) (s r : ℝ) (w' : Phase) :
    Continuous (fun q : ℝ × Phase =>
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖) := by
  have hΦcont : ContinuousOn (fun p : ℝ × Phase => Φ p.1 0 p.2)
      (profileTimeInterval T ×ˢ (univ : Set Phase)) :=
    hframe.characteristics.contDiffOn.continuousOn
  have hg1 : Continuous (fun q : ℝ × Phase => (s2clamp T (s + q.1), q.2)) := by
    refine Continuous.prodMk ?_ continuous_snd
    exact (s2clamp_continuous T).comp (continuous_const.add continuous_fst)
  have hΦ1 : Continuous (fun q : ℝ × Phase => Φ (s2clamp T (s + q.1)) 0 q.2) :=
    hΦcont.comp_continuous hg1 (fun q => ⟨s2clamp_mem hT _, mem_univ _⟩)
  have hg2 : Continuous (fun q : ℝ × Phase => (s2clamp T (s + q.1), w')) := by
    refine Continuous.prodMk ?_ continuous_const
    exact (s2clamp_continuous T).comp (continuous_const.add continuous_fst)
  have hΦ2 : Continuous (fun q : ℝ × Phase => Φ (s2clamp T (s + q.1)) 0 w') :=
    hΦcont.comp_continuous hg2 (fun q => ⟨s2clamp_mem hT _, mem_univ _⟩)
  exact ((continuous_fst.comp hΦ1).sub (continuous_fst.comp hΦ2)).norm

/-- The visit set `A_r(u)` at offset `u`, with clamped time. -/
noncomputable def s2VisSet (T : ℝ) (Φ : ℝ → ℝ → Phase → Phase) (s r : ℝ) (w' : Phase)
    (u : ℝ) : Set Phase :=
  {w : Phase | ‖position (Φ (s2clamp T (s + u)) 0 w) -
      position (Φ (s2clamp T (s + u)) 0 w')‖ ≤ r}

lemma s2VisSet_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (hT : 0 < T) (s r : ℝ) (w' : Phase) (u : ℝ) :
    MeasurableSet (s2VisSet T Φ s r w' u) := by
  have hcont := s2VisSet_continuous hframe hT s r w'
  have hmeas : Measurable (fun q : ℝ × Phase =>
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖) := hcont.measurable
  have hpre : MeasurableSet {q : ℝ × Phase |
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} :=
    hmeas measurableSet_Iic
  have hmap : Measurable (fun w : Phase => (u, w)) :=
    measurable_const.prodMk measurable_id
  have hset : s2VisSet T Φ s r w' u =
      (fun w : Phase => (u, w)) ⁻¹' {q : ℝ × Phase |
        ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
          position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
    ext w
    simp [s2VisSet]
  rw [hset]
  exact hpre.preimage hmap

lemma s2VisSet_joint_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) (hT : 0 < T) (s r : ℝ) (w' : Phase) :
    MeasurableSet {q : ℝ × Phase |
      ‖position (Φ (s2clamp T (s + q.1)) 0 q.2) -
        position (Φ (s2clamp T (s + q.1)) 0 w')‖ ≤ r} := by
  exact (s2VisSet_continuous hframe hT s r w').measurable measurableSet_Iic


end RieszChaos
