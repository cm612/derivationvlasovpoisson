module

public import VPFPChaos.Tracking.F3.KaBound
public import VPFPChaos.Tracking.S3.Holder
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Block F3: modulus of continuity before exit

This file proves the modulus conjunct of `trkF3All`, independent of the unproved
F2/H4 inputs.  The key inputs are the kernel Lipschitz bound from `KaBound`, the
uniform Holder modulus in time of the reference field (`trkS3Holder_proved`), and
the stopping time definition.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A4
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The cube of the scale `a`: `a^3 = L^2 / N`. -/
lemma trkF3_a_cube_eq (N : ℕ) (hN : 0 < N) :
    (trkF1_a N) ^ 3 = (trkF1_L N) ^ 2 / (N : ℝ) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : 0 < trkF1_L N := by
    rw [trkF1_L]
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.log_pos (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hx : 0 ≤ (trkF1_L N) ^ 2 / (N : ℝ) := by positivity
  unfold trkF1_a
  rw [← Real.rpow_natCast (((trkF1_L N) ^ 2 / (N : ℝ)) ^ (1 / 3 : ℝ)) 3,
    ← Real.rpow_mul hx]
  norm_num

/-- Uniform bound `a^3 = L² / N ≤ 2 e + 4` for `N ≥ 2`. -/
lemma trkF3_a_cube_le (N : ℕ) (hN : 2 ≤ N) :
    (trkF1_a N) ^ 3 ≤ 2 * Real.exp 1 + 4 := by
  have hN0 : 0 < N := by omega
  rw [trkF3_a_cube_eq N hN0]
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN0
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have harg_nonneg : 0 ≤ Real.exp 1 + (N : ℝ) := by positivity
  have hlog0 := Real.log_le_rpow_div (x := Real.exp 1 + (N : ℝ)) harg_nonneg
    (by norm_num : (0 : ℝ) < 1 / 2)
  have hlog : Real.log (Real.exp 1 + (N : ℝ)) ≤
      2 * Real.sqrt (Real.exp 1 + (N : ℝ)) := by
    rw [Real.sqrt_eq_rpow]
    have hhalf : (Real.exp 1 + (N : ℝ)) ^ (1 / 2 : ℝ) / (1 / 2 : ℝ) =
        2 * (Real.exp 1 + (N : ℝ)) ^ (1 / 2 : ℝ) := by ring
    rw [hhalf] at hlog0
    exact hlog0
  have hL_nonneg : 0 ≤ trkF1_L N := by
    rw [trkF1_L]
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact Real.log_nonneg (by linarith [(Nat.cast_nonneg N : (0 : ℝ) ≤ N)])
  have hsqrt_nonneg : 0 ≤ Real.sqrt (Real.exp 1 + (N : ℝ)) := Real.sqrt_nonneg _
  have hL_sq : (trkF1_L N) ^ 2 ≤ 4 * (Real.exp 1 + (N : ℝ)) := by
    have hsq := pow_le_pow_left₀ hL_nonneg hlog 2
    have hsqrt_sq : (Real.sqrt (Real.exp 1 + (N : ℝ))) ^ 2 =
        Real.exp 1 + (N : ℝ) := Real.sq_sqrt harg_nonneg
    have hsq' : (2 * Real.sqrt (Real.exp 1 + (N : ℝ))) ^ 2 =
        4 * (Real.exp 1 + (N : ℝ)) := by
      rw [mul_pow, hsqrt_sq]
      norm_num
    rwa [hsq'] at hsq
  rw [div_le_iff₀ hNpos]
  nlinarith [Real.exp_pos 1, hN2, hL_sq]

/-- If `t < τ` and `t ∈ [0,T]`, then the non-initial stopping conditions do not hold at `t`. -/
lemma trkF3_bad_false_of_lt_tau {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {t : ℝ}
    (hlt : t < trkF1_tau φ m N b M0 T E Z) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ¬ trkF1_bad φ m N b E Z t := by
  classical
  intro hbad
  let S : Set ℝ := {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ trkF1_bad φ m N b E Z t}
  have hS : S.Nonempty := ⟨t, ht0, htT, hbad⟩
  have hbdd : BddBelow S := ⟨0, fun x hx => hx.1⟩
  have hle : sInf S ≤ t := csInf_le hbdd ⟨ht0, htT, hbad⟩
  unfold trkF1_tau at hlt
  by_cases hinit : trkF1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · rw [if_neg (not_not.mpr hinit)] at hlt
    by_cases hne : S.Nonempty
    · rw [dif_pos hne] at hlt
      exact (not_lt_of_ge hle) hlt
    · exact hne hS
  · rw [if_pos (by simpa using hinit)] at hlt
    linarith

/-- Before the stopping time, velocities are bounded by `N`. -/
lemma trkF3_vel_lt_of_lt_tau {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {Z : ℝ → Config n} {t : ℝ} {i : Fin n}
    (hlt : t < trkF1_tau φ m N b M0 T E Z) (ht0 : 0 ≤ t) (htT : t ≤ T) :
    ‖(Z t i).2‖ < (N : ℝ) := by
  have hnot := trkF3_bad_false_of_lt_tau hlt ht0 htT
  unfold trkF1_bad at hnot
  push_neg at hnot
  exact hnot.2.1 i

/-- Position increment bound from the integral equation and the velocity bound. -/
lemma trkF3_pos_diff_le {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {ν b M0 T : ℝ}
    {E : ℝ → Pos → Pos} {n : ℕ} {z0 : Config n} {w : Noise n} {Z : ℝ → Config n}
    (hZs : trkF1_IsSolN N ν T z0 w Z)
    {s t : ℝ} (hs0 : 0 ≤ s) (hsT : s ≤ T) (ht0 : 0 ≤ t) (htT : t ≤ T)
    (hst : s ≤ t) (_hsτ : s < trkF1_tau φ m N b M0 T E Z)
    (htτ : t < trkF1_tau φ m N b M0 T E Z) (i : Fin n) :
    ‖(Z t i).1 - (Z s i).1‖ ≤ (N : ℝ) * (t - s) := by
  have hVcont : ContinuousOn (fun u : ℝ => (Z u i).2) (Icc (0 : ℝ) T) :=
    continuous_snd.comp_continuousOn ((continuous_apply i).comp_continuousOn hZs.continuousOn)
  have hint0s : IntervalIntegrable (fun u : ℝ => (Z u i).2) volume 0 s :=
    (hVcont.mono (Icc_subset_Icc le_rfl hsT)).intervalIntegrable_of_Icc hs0
  have hst_sub : Icc s t ⊆ Icc (0 : ℝ) T := Icc_subset_Icc hs0 htT
  have hintst : IntervalIntegrable (fun u : ℝ => (Z u i).2) volume s t :=
    (hVcont.mono hst_sub).intervalIntegrable_of_Icc hst
  have hsplit := intervalIntegral.integral_add_adjacent_intervals hint0s hintst
  have hpt := hZs.position t ⟨ht0, htT⟩ i
  have hps := hZs.position s ⟨hs0, hsT⟩ i
  have hdiff : (Z t i).1 - (Z s i).1 = ∫ u in s..t, (Z u i).2 := by
    calc (Z t i).1 - (Z s i).1
        = ((z0 i).1 + ∫ u in (0 : ℝ)..t, (Z u i).2) -
            ((z0 i).1 + ∫ u in (0 : ℝ)..s, (Z u i).2) := by rw [hpt, hps]
      _ = (∫ u in (0 : ℝ)..t, (Z u i).2) - ∫ u in (0 : ℝ)..s, (Z u i).2 := by abel
      _ = ∫ u in s..t, (Z u i).2 := by
        rw [← hsplit]
        abel
  rw [hdiff]
  have hnorm_le : ‖∫ u in s..t, (Z u i).2‖ ≤
      ∫ u in s..t, ‖(Z u i).2‖ :=
    intervalIntegral.norm_integral_le_integral_norm hst
  have hbound : ∫ u in s..t, ‖(Z u i).2‖ ≤ ∫ u in s..t, (N : ℝ) := by
    refine intervalIntegral.integral_mono_on hst ?_ intervalIntegrable_const fun u hu => ?_
    · exact (hVcont.mono hst_sub).norm.intervalIntegrable_of_Icc hst
    · have huτ : u < trkF1_tau φ m N b M0 T E Z := lt_of_le_of_lt hu.2 htτ
      exact (trkF3_vel_lt_of_lt_tau huτ (le_trans hs0 hu.1) (le_trans hu.2 htT) (i := i)).le
  calc ‖∫ u in s..t, (Z u i).2‖
      ≤ ∫ u in s..t, ‖(Z u i).2‖ := hnorm_le
    _ ≤ ∫ u in s..t, (N : ℝ) := hbound
    _ = (N : ℝ) * (t - s) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul, mul_comm]


/-- **Modulus before exit** (the modulus conjunct of `trkF3All`): there is a constant
`C` depending only on `T,C0,m,κ,φ` such that for every admissible data and solution,
almost surely `‖c_i(t) - c_i(s)‖ ≤ C (N a^{-3} |t-s| + |t-s|^{1/4})` whenever
`s,t < τ`. -/
theorem trkF3_modulus_bound
    (T C0 m κ : ℝ) (hT : 0 < T) (hm : 3 < m) (hκ : 0 < κ)
    (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → 0 ≤ ν → ν ≤ 1 →
        ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
          (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
          IsData T C0 m κ ν fIn W E γ →
          ∀ (n : ℕ), (n : ℝ) ≤ (N : ℝ) →
          ∀ (b M0 : ℝ), 0 < b → 0 < M0 →
          ∀ Z : Config n × Noise n → ℝ → Config n,
            (∀ᵐ ω ∂(sampleLaw n fIn W), trkF1_IsSolN N ν T ω.1 ω.2 (Z ω)) →
            ∀ᵐ ω ∂(sampleLaw n fIn W), trkF3_modulusOK φ m N b M0 T E C (Z ω) := by
  obtain ⟨CK, hCK0, hCK⟩ := trkF3_Ka_lipschitz φ hφ
  obtain ⟨CS, hCSpos, hSH⟩ := VPFPChaos.Tracking.S3.trkS3Holder_proved T C0 m κ hT hm hκ
  let K0 : ℝ := 2 * Real.exp 1 + 4
  have hK0pos : 0 < K0 := by
    dsimp [K0]
    linarith [Real.exp_pos 1]
  let C : ℝ := max CS (2 * CK + K0 * max C0 0 + 1)
  have hCpos : 0 < C := lt_of_lt_of_le hCSpos (le_max_left _ _)
  refine ⟨C, hCpos, ?_⟩
  intro N ν hN hν0 hν1 fIn W E γ hData n hnN b M0 hb hM0 Z hZ
  have hS3 := (hSH ν hν0 hν1 fIn W E γ hData).1
  have hC0nn : 0 ≤ C0 := by
    have h := hData.field_le 0 ⟨le_rfl, hT.le⟩ 0
    exact (norm_nonneg _).trans h
  have hC0max : 0 ≤ max C0 0 := le_max_right _ _
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hapos : 0 < trkF1_a N := VPFPChaos.Tracking.F2.trkF2_a_pos N hN
  have ha_cube := trkF3_a_cube_le N hN
  have hC_ge_CS : CS ≤ C := le_max_left _ _
  have hC_ge_K : 2 * CK + K0 * max C0 0 + 1 ≤ C := le_max_right _ _
  have hC_nn : 0 ≤ C := hCpos.le
  filter_upwards [hZ] with ω hsol
  intro i s t hs ht hsτ htτ
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have ht0 : 0 ≤ t := ht.1
  have htT : t ≤ T := ht.2
  let a : ℝ := trkF1_a N
  have ha_ne : a ≠ 0 := hapos.ne'
  -- position increments at uniform rate `N`
  have hposdiff : ∀ j : Fin n,
      ‖(Z ω t j).1 - (Z ω s j).1‖ ≤ (N : ℝ) * |t - s| := by
    intro j
    rcases le_total s t with hst | hts
    · have h := trkF3_pos_diff_le (φ := φ) (m := m) (N := N) (ν := ν) (b := b)
        (M0 := M0) (T := T) (E := E) hsol hs0 hsT ht0 htT hst hsτ htτ j
      have habs : |t - s| = t - s := abs_of_nonneg (by linarith)
      rw [habs]
      exact h
    · have h := trkF3_pos_diff_le (φ := φ) (m := m) (N := N) (ν := ν) (b := b)
        (M0 := M0) (T := T) (E := E) hsol ht0 htT hs0 hsT hts htτ hsτ j
      have habs : |t - s| = s - t := by
        rw [abs_of_nonpos (by linarith)]
        ring
      rw [habs, norm_sub_rev]
      exact h
  have hxt_xs := hposdiff i
  -- split the difference of the regular fields
  let xt : Pos := (Z ω t i).1
  let xs : Pos := (Z ω s i).1
  have hc_split : trkF1_c φ a N E (Z ω) t i - trkF1_c φ a N E (Z ω) s i =
      ((N : ℝ)⁻¹ • ∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)))
        - (E t xt - E s xs) := by
    dsimp only [a, xt, xs]
    unfold trkF1_c trkF1_D
    rw [Finset.sum_sub_distrib, smul_sub]
    abel
  -- bound the kernel sum
  have hKa_bound : ∀ j : Fin n,
      ‖trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)‖ ≤
        CK * a ^ (-(3 : ℝ)) * (2 * ((N : ℝ) * |t - s|)) := by
    intro j
    have hlip := hCK a hapos (xt - (Z ω t j).1) (xs - (Z ω s j).1)
    have hdist : ‖(xt - (Z ω t j).1) - (xs - (Z ω s j).1)‖ ≤
        ‖xt - xs‖ + ‖(Z ω t j).1 - (Z ω s j).1‖ := by
      have heq : (xt - (Z ω t j).1) - (xs - (Z ω s j).1) =
          (xt - xs) - ((Z ω t j).1 - (Z ω s j).1) := by abel
      rw [heq]
      exact norm_sub_le _ _
    have hsum_le : ‖xt - xs‖ + ‖(Z ω t j).1 - (Z ω s j).1‖ ≤
        2 * ((N : ℝ) * |t - s|) := by
      have h := hposdiff j
      dsimp only [xt, xs]
      linarith [hxt_xs]
    exact hlip.trans (mul_le_mul_of_nonneg_left (hdist.trans hsum_le)
      (mul_nonneg hCK0 (Real.rpow_nonneg hapos.le _)))
  have hsum_norm : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ ≤
      2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
    let c0 : ℝ := CK * a ^ (-(3 : ℝ)) * (2 * ((N : ℝ) * |t - s|))
    have hc0_nn : 0 ≤ c0 := by
      dsimp [c0]
      have h1 : 0 ≤ CK * a ^ (-(3 : ℝ)) :=
        mul_nonneg hCK0 (Real.rpow_nonneg hapos.le _)
      positivity
    have hstep1 : ‖∑ j : Fin n,
        (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ ≤
        (n : ℝ) * c0 := by
      calc ‖∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖
          ≤ ∑ j : Fin n,
              ‖trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _j : Fin n, c0 := Finset.sum_le_sum fun j _ => hKa_bound j
        _ = (n : ℝ) * c0 := by simp
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * ‖∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖
        ≤ (N : ℝ)⁻¹ * ((n : ℝ) * c0) :=
          mul_le_mul_of_nonneg_left hstep1 (inv_pos.mpr hNpos).le
      _ = ((n : ℝ) / (N : ℝ)) * c0 := by field_simp [hNpos.ne']
      _ ≤ 1 * c0 := by
          refine mul_le_mul_of_nonneg_right ?_ hc0_nn
          rw [div_le_one hNpos]
          exact hnN
      _ = 2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
          dsimp [c0]
          ring
  -- bound the field difference
  have hE_time : ‖E t xt - E s xt‖ ≤ CS * |t - s| ^ (1 / 4 : ℝ) := by
    have h := hS3 s hs t ht xt
    rw [abs_sub_comm] at h
    have hneg : E t xt - E s xt = -(E s xt - E t xt) := by abel
    rw [hneg, norm_neg]
    exact h
  have hE_space : ‖E s xt - E s xs‖ ≤ C0 * ‖xt - xs‖ :=
    hData.field_lip s hs xt xs
  have hE_bound : ‖E t xt - E s xs‖ ≤
      CS * |t - s| ^ (1 / 4 : ℝ) + K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
    have hsplit : E t xt - E s xs = (E t xt - E s xt) + (E s xt - E s xs) := by abel
    rw [hsplit]
    have h1 := norm_add_le (E t xt - E s xt) (E s xt - E s xs)
    have h2 : ‖E s xt - E s xs‖ ≤ max C0 0 * ‖xt - xs‖ := by
      have hC0le : C0 ≤ max C0 0 := le_max_left _ _
      exact hE_space.trans (mul_le_mul_of_nonneg_right hC0le (norm_nonneg _))
    have h3 : ‖xt - xs‖ ≤ (N : ℝ) * |t - s| := by
      dsimp only [xt, xs]
      exact hxt_xs
    have hsp : max C0 0 * ‖xt - xs‖ ≤
        max C0 0 * ((N : ℝ) * |t - s|) :=
      mul_le_mul_of_nonneg_left h3 hC0max
    have hNa : (N : ℝ) * |t - s| ≤
        K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
      have hrpow : (a) ^ 3 * a ^ (-(3 : ℝ)) = 1 := by
        rw [← Real.rpow_natCast a 3, ← Real.rpow_add hapos]
        norm_num
      have habs_nn : 0 ≤ |t - s| := abs_nonneg _
      calc (N : ℝ) * |t - s|
          = (a ^ 3 * a ^ (-(3 : ℝ))) * ((N : ℝ) * |t - s|) := by
            rw [hrpow, one_mul]
        _ = a ^ 3 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by ring
        _ ≤ K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
            refine mul_le_mul_of_nonneg_right ha_cube ?_
            positivity
    have hsp2 : max C0 0 * ((N : ℝ) * |t - s|) ≤
        K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
      calc max C0 0 * ((N : ℝ) * |t - s|)
          ≤ max C0 0 * (K0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) :=
            mul_le_mul_of_nonneg_left hNa hC0max
        _ = K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by ring
    calc ‖(E t xt - E s xt) + (E s xt - E s xs)‖
        ≤ ‖E t xt - E s xt‖ + ‖E s xt - E s xs‖ := h1
      _ ≤ CS * |t - s| ^ (1 / 4 : ℝ) +
            max C0 0 * ((N : ℝ) * |t - s|) := by
          exact add_le_add hE_time (h2.trans hsp)
      _ ≤ CS * |t - s| ^ (1 / 4 : ℝ) +
            K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) := by
          exact add_le_add_right hsp2 _
  -- assemble
  rw [hc_split]
  have hsub := norm_sub_le
    ((N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)))
    (E t xt - E s xs)
  have hA_nn : 0 ≤ (N : ℝ) * a ^ (-(3 : ℝ)) * |t - s| := by
    have := Real.rpow_nonneg hapos.le (-(3 : ℝ))
    positivity
  have hB_nn : 0 ≤ |t - s| ^ (1 / 4 : ℝ) := Real.rpow_nonneg (abs_nonneg _) _
  have hcoefA : 2 * CK + K0 * max C0 0 ≤ C := by
    have hprod : 0 ≤ K0 * max C0 0 := mul_nonneg hK0pos.le hC0max
    linarith [hC_ge_K]
  have hcoefB : CS ≤ C := hC_ge_CS
  have htotal : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
      (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ +
      ‖E t xt - E s xs‖ ≤
      2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        (CS * |t - s| ^ (1 / 4 : ℝ) +
          K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) :=
    add_le_add hsum_norm hE_bound
  have hsumle : ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
        (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1)) -
        (E t xt - E s xs)‖ ≤
      C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        C * |t - s| ^ (1 / 4 : ℝ) := by
    refine hsub.trans ?_
    have h1 : (2 * CK + K0 * max C0 0) * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        CS * |t - s| ^ (1 / 4 : ℝ) ≤
        C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
          C * |t - s| ^ (1 / 4 : ℝ) := by
      have hleA := mul_le_mul_of_nonneg_right hcoefA hA_nn
      have hleB := mul_le_mul_of_nonneg_right hcoefB hB_nn
      linarith
    calc ‖(N : ℝ)⁻¹ • ∑ j : Fin n,
          (trkF1_Ka φ a (xt - (Z ω t j).1) - trkF1_Ka φ a (xs - (Z ω s j).1))‖ +
          ‖E t xt - E s xs‖
        ≤ 2 * CK * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            (CS * |t - s| ^ (1 / 4 : ℝ) +
              K0 * max C0 0 * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|)) := htotal
      _ = (2 * CK + K0 * max C0 0) * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            CS * |t - s| ^ (1 / 4 : ℝ) := by ring
      _ ≤ C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
            C * |t - s| ^ (1 / 4 : ℝ) := h1
  have hEq : C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s|) +
        C * |t - s| ^ (1 / 4 : ℝ) =
      C * ((N : ℝ) * a ^ (-(3 : ℝ)) * |t - s| + |t - s| ^ (1 / 4 : ℝ)) := by
    ring
  exact hsumle.trans (le_of_eq hEq)

end VPFPChaos.Tracking.F3
