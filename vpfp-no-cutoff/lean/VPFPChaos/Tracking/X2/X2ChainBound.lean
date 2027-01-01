module

public import VPFPChaos.Tracking.X2.X2ChainTail

/-!
# X2: dyadic chaining tail and moment bounds

From marginal exponential-moment bounds of the increments of a path `M` on
`[0,T]`, this file proves a Gaussian tail bound for the dyadic supremum
`trkX2_dyadicMax` and the corresponding `L^r` moment bound.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open MeasureTheory Set Classical Filter Topology
open scoped BigOperators NNReal ENNReal

/-- The squared chaining weight. -/
lemma trkX2_chainWeight_sq (n : ℕ) :
    (trkX2_chainWeight n) ^ 2 =
      ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 1)) / 225 := by
  unfold trkX2_chainWeight
  have hx : (0 : ℝ) ≤ (n : ℝ) + 2 := by positivity
  have hy : (0 : ℝ) ≤ (2 : ℝ) ^ (-((n : ℝ) + 1) / 2) := Real.rpow_nonneg (by norm_num) _
  have hsqx : (Real.sqrt ((n : ℝ) + 2)) ^ 2 = (n : ℝ) + 2 := Real.sq_sqrt hx
  have hsqy : ((2 : ℝ) ^ (-((n : ℝ) + 1) / 2)) ^ 2 = (2 : ℝ) ^ (-((n : ℝ) + 1)) := by
    rw [sq, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1
    ring
  calc ((Real.sqrt ((n : ℝ) + 2)) * (2 : ℝ) ^ (-((n : ℝ) + 1) / 2) / 15) ^ 2
      = ((Real.sqrt ((n : ℝ) + 2)) ^ 2 *
          ((2 : ℝ) ^ (-((n : ℝ) + 1) / 2)) ^ 2) / 225 := by
        field_simp
        ring
    _ = ((n : ℝ) + 2) * (2 : ℝ) ^ (-((n : ℝ) + 1)) / 225 := by rw [hsqx, hsqy]

/-- The exponent of the level-`n` increment tail simplifies to `v²(n+2)/(3600VT)`. -/
lemma trkX2_chain_exp_algebra (V T v : ℝ) (n : ℕ) :
    ((v / 2) * trkX2_chainWeight n) ^ 2 / (4 * V * (T / (2 : ℝ) ^ (n + 1)))
      = v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T) := by
  rw [mul_pow, trkX2_chainWeight_sq]
  have hpow : (2 : ℝ) ^ (-((n : ℝ) + 1)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    have h1 : (2 : ℝ) ^ (-((n : ℝ) + 1)) = (2 : ℝ) ^ (-((n + 1 : ℕ) : ℝ)) := by
      congr 1
      push_cast
      ring
    rw [h1, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [hpow]
  have h2 : (2 : ℝ) ^ (n + 1) ≠ 0 := by positivity
  field_simp [h2]
  ring

/-- Sum of the level-`n` finite union bound over `Fin (2^n)`. -/
lemma trkX2_sum_fin_ofReal_exp (V T v : ℝ) (n : ℕ) :
    (∑ _i : Fin (2 ^ n),
        ENNReal.ofReal (2 * Real.exp (-(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T)))))
      = ENNReal.ofReal (trkX2_chainTerm V T v n) := by
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold trkX2_chainTerm
  push_cast
  ring

/-- Monotonicity of the dyadic grid in its index. -/
lemma trkX2_dyTime_mono_k {T : ℝ} (hT : 0 ≤ T) (m : ℕ) {k1 k2 : ℕ} (hk : k1 ≤ k2) :
    trkX2_dyTime T m k1 ≤ trkX2_dyTime T m k2 := by
  unfold trkX2_dyTime
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hT

/-- Open-threshold chaining tail bound. -/
theorem trkX2_chain_tail_open {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {M : ℝ → Ω → ℝ} {T V : ℝ} (hT : 0 < T) (hV : 0 < V)
    (hM0 : ∀ ω, M 0 ω = 0)
    (hmgf : ∀ s t : ℝ, 0 ≤ s → s ≤ t → t ≤ T → ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M t ω - M s ω))) P ∧
      ∫ ω, Real.exp (lam * (M t ω - M s ω)) ∂P ≤ Real.exp (V * lam ^ 2 * (t - s)))
    (hmeas : ∀ t : ℝ, 0 ≤ t → t ≤ T → AEStronglyMeasurable (fun ω => M t ω) P)
    {v : ℝ} (hv : 0 < v) :
    P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω} ≤
      ENNReal.ofReal (8 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))) := by
  classical
  let Eend : Set Ω := {ω | v / 2 ≤ |M T ω|}
  let En : ℕ → Set Ω := fun n => ⋃ i : Fin (2 ^ n),
    {ω | (v / 2) * trkX2_chainWeight n ≤ |trkX2_chainInc M T n i ω|}
  -- subset of the union of the deterministic bad events
  have hsubset : {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω} ⊆
      Eend ∪ ⋃ n : ℕ, En n := by
    intro ω hω
    change ENNReal.ofReal v < trkX2_dyadicMax M T ω at hω
    have hlt := lt_iSup_iff.mp hω
    obtain ⟨⟨m, k⟩, hk⟩ := hlt
    have hkval : (k : ℕ) ≤ 2 ^ m := Nat.lt_succ_iff.mp k.isLt
    have hval : v ≤ |M (trkX2_dyTime T m (k : ℕ)) ω| := by
      have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hv.le).mp hk
      exact le_of_lt h
    rcases trkX2_chain_det_event M T (hM0 ω) hv hkval hval with hend' | ⟨n, _, i, hi⟩
    · left
      change v / 2 ≤ |M T ω|
      have h1 : M (trkX2_dyTime T 0 1) ω = M T ω := by rw [trkX2_dyTime_one_zero]
      rwa [h1] at hend'
    · right
      refine Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
      exact hi
  -- end-point bound
  have hmeas0 : AEStronglyMeasurable (fun ω => M 0 ω) P := hmeas 0 le_rfl hT.le
  have hZend : AEStronglyMeasurable (fun ω => M T ω - M 0 ω) P :=
    (hmeas T hT.le le_rfl).sub hmeas0
  have hmgfEnd : ∀ lam : ℝ,
      Integrable (fun ω => Real.exp (lam * (M T ω - M 0 ω))) P ∧
      ∫ ω, Real.exp (lam * (M T ω - M 0 ω)) ∂P ≤ Real.exp (V * lam ^ 2 * T) := by
    intro lam
    have h := hmgf 0 T le_rfl hT.le le_rfl lam
    simpa [sub_zero] using h
  have hend := trkX2_abs_tail_of_mgf hV hT hZend hmgfEnd (show 0 < v / 2 by positivity)
  have hEend : P Eend ≤ ENNReal.ofReal (2 * Real.exp (-(v ^ 2 / (16 * V * T)))) := by
    have hE : Eend = {ω | v / 2 ≤ |M T ω - M 0 ω|} := by
      ext ω
      change (v / 2 ≤ |M T ω|) ↔ (v / 2 ≤ |M T ω - M 0 ω|)
      rw [hM0 ω, sub_zero]
    rw [hE]
    refine hend.trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hexp : -(v / 2) ^ 2 / (4 * V * T) = -(v ^ 2 / (16 * V * T)) := by
      field_simp
      ring
    rw [hexp]
  -- level-n bounds
  have hlevel : ∀ n : ℕ, P (En n) ≤
      ENNReal.ofReal (trkX2_chainTerm V T v n) := by
    intro n
    refine (measure_iUnion_fintype_le P _).trans ?_
    have hterm : ∀ i : Fin (2 ^ n),
        P {ω | (v / 2) * trkX2_chainWeight n ≤ |trkX2_chainInc M T n i ω|}
          ≤ ENNReal.ofReal
              (2 * Real.exp (-(v ^ 2 * ((n : ℝ) + 2) / (3600 * V * T)))) := by
      intro i
      let te : ℝ := trkX2_dyTime T (n + 1) (2 * (i : ℕ))
      let to' : ℝ := trkX2_dyTime T (n + 1) (2 * (i : ℕ) + 1)
      have hi : (i : ℕ) < 2 ^ n := i.isLt
      have hidx1 : 2 * (i : ℕ) + 1 ≤ 2 ^ (n + 1) := by
        have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ']
        omega
      have hidx0 : 2 * (i : ℕ) ≤ 2 ^ (n + 1) := by omega
      have hte0 : 0 ≤ te := trkX2_dyTime_nonneg hT.le _ _
      have hteT : te ≤ T := trkX2_dyTime_le hT.le hidx0
      have hto0 : 0 ≤ to' := trkX2_dyTime_nonneg hT.le _ _
      have htoT : to' ≤ T := trkX2_dyTime_le hT.le hidx1
      have hst : te ≤ to' :=
        trkX2_dyTime_mono_k hT.le (n + 1) (by omega : 2 * (i : ℕ) ≤ 2 * (i : ℕ) + 1)
      have hdiff : to' - te = T / (2 : ℝ) ^ (n + 1) := by
        unfold te to'
        exact trkX2_dyTime_odd_sub T n (i : ℕ)
      have hincZ : AEStronglyMeasurable (fun ω => M to' ω - M te ω) P :=
        (hmeas to' hto0 htoT).sub (hmeas te hte0 hteT)
      have hmgfInc : ∀ lam : ℝ,
          Integrable (fun ω => Real.exp (lam * (M to' ω - M te ω))) P ∧
          ∫ ω, Real.exp (lam * (M to' ω - M te ω)) ∂P
            ≤ Real.exp (V * lam ^ 2 * (T / (2 : ℝ) ^ (n + 1))) := by
        intro lam
        have h := hmgf te to' hte0 hst htoT lam
        rwa [hdiff] at h
      have htail := trkX2_abs_tail_of_mgf hV (by positivity) hincZ hmgfInc
        (show 0 < (v / 2) * trkX2_chainWeight n by
          have hw : 0 < trkX2_chainWeight n := by
            unfold trkX2_chainWeight; positivity
          positivity)
      have hseteq : {ω | (v / 2) * trkX2_chainWeight n ≤ |trkX2_chainInc M T n i ω|}
          = {ω | (v / 2) * trkX2_chainWeight n ≤ |M to' ω - M te ω|} := by
        ext ω
        simp only [Set.mem_setOf_eq]
        unfold trkX2_chainInc te to'
        rfl
      rw [hseteq]
      refine htail.trans ?_
      apply ENNReal.ofReal_le_ofReal
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      exact neg_le_neg (le_of_eq (trkX2_chain_exp_algebra V T v n).symm)
    refine (Finset.sum_le_sum fun i _ => hterm i).trans ?_
    rw [trkX2_sum_fin_ofReal_exp]
  -- two regimes
  by_cases hbig : 3600 * V * T * Real.log 4 ≤ v ^ 2
  · have hsumm := trkX2_summable_chainTerm hV hT hbig
    have htsum : (∑' n : ℕ, P (En n)) ≤
        ENNReal.ofReal (4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))) := by
      calc ∑' n : ℕ, P (En n)
          ≤ ∑' n : ℕ, ENNReal.ofReal (trkX2_chainTerm V T v n) :=
            ENNReal.tsum_le_tsum hlevel
        _ = ENNReal.ofReal (∑' n : ℕ, trkX2_chainTerm V T v n) :=
            (ENNReal.ofReal_tsum_of_nonneg (trkX2_chainTerm_nonneg V T v) hsumm).symm
        _ ≤ ENNReal.ofReal
              (4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))) :=
            ENNReal.ofReal_le_ofReal (trkX2_tsum_chainTerm_le hV hT hv hbig)
    have hsplit : P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω}
        ≤ P Eend + ∑' n : ℕ, P (En n) := by
      calc P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω}
          ≤ P (Eend ∪ ⋃ n : ℕ, En n) := measure_mono hsubset
        _ ≤ P Eend + P (⋃ n : ℕ, En n) := measure_union_le _ _
        _ ≤ P Eend + ∑' n : ℕ, P (En n) := by
            gcongr
            exact measure_iUnion_le _
    have hexpcomp : 2 * Real.exp (-(v ^ 2 / (16 * V * T))) ≤
        4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
      have hA : 0 < trkX2_chainA V T := trkX2_chainA_pos hV hT
      have hle : trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)
          ≤ v ^ 2 / (16 * V * T) := by
        have h1 : trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)
            ≤ trkX2_chainA V T * v ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ hA.le
          linarith [sq_nonneg (trkX2_chainU0 V T)]
        have h2 : trkX2_chainA V T * v ^ 2 = v ^ 2 / (3600 * V * T) := by
          unfold trkX2_chainA
          field_simp
        have h3 : v ^ 2 / (3600 * V * T) ≤ v ^ 2 / (16 * V * T) := by
          have hpos : 0 < V * T := mul_pos hV hT
          gcongr
          norm_num
        linarith
      have he := Real.exp_le_exp.mpr (neg_le_neg hle)
      have hposE : 0 < Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) :=
        Real.exp_pos _
      linarith
    have hsumle : ENNReal.ofReal (2 * Real.exp (-(v ^ 2 / (16 * V * T)))) +
        ENNReal.ofReal (4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))))
        ≤ ENNReal.ofReal
            (8 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))) := by
      have hAe : 0 ≤ Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) :=
        (Real.exp_pos _).le
      rw [← ENNReal.ofReal_add (by positivity)
        (by positivity : (0 : ℝ) ≤ 4 * Real.exp _)]
      apply ENNReal.ofReal_le_ofReal
      linarith
    calc P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω}
        ≤ P Eend + ∑' n : ℕ, P (En n) := hsplit
      _ ≤ ENNReal.ofReal (2 * Real.exp (-(v ^ 2 / (16 * V * T)))) +
            ENNReal.ofReal (4 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)))) :=
          add_le_add hEend htsum
      _ ≤ _ := hsumle
  · -- small-v regime: the probability is at most one
    have h1 : P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω} ≤ 1 := by
      calc P {ω | ENNReal.ofReal v < trkX2_dyadicMax M T ω} ≤ P univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    refine h1.trans ?_
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    have hu0 : Real.sqrt (3600 * V * T * Real.log 4) ≤ trkX2_chainU0 V T :=
      trkX2_sqrt_le_chainU0 V T
    have hle_sq : 3600 * V * T * Real.log 4 ≤ (trkX2_chainU0 V T) ^ 2 := by
      calc 3600 * V * T * Real.log 4 =
          (Real.sqrt (3600 * V * T * Real.log 4)) ^ 2 := by
            rw [Real.sq_sqrt]
            positivity
        _ ≤ (trkX2_chainU0 V T) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hu0 2
    have hv2 : v ^ 2 < (trkX2_chainU0 V T) ^ 2 := lt_of_lt_of_le (not_le.mp hbig) hle_sq
    have hA : 0 < trkX2_chainA V T := trkX2_chainA_pos hV hT
    have hpos : 0 < trkX2_chainA V T * ((trkX2_chainU0 V T) ^ 2 - v ^ 2) :=
      mul_pos hA (by linarith)
    have hexp : (1 : ℝ) ≤ Real.exp (trkX2_chainA V T * ((trkX2_chainU0 V T) ^ 2 - v ^ 2)) := by
      rw [← Real.exp_zero]
      exact Real.exp_le_exp.mpr hpos.le
    have hgoal : (1 : ℝ) ≤
        8 * Real.exp (-(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2))) := by
      have heq : -(trkX2_chainA V T * (v ^ 2 - (trkX2_chainU0 V T) ^ 2)) =
          trkX2_chainA V T * ((trkX2_chainU0 V T) ^ 2 - v ^ 2) := by ring
      rw [heq]
      linarith
    exact hgoal

end VPFPChaos.Tracking.X2
