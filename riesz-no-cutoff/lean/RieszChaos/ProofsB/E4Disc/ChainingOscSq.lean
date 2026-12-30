module

public import RieszChaos.ProofsB.E4Disc.ProductFinal
public import RieszChaos.ProofsB.M3QuadMeasurable

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

lemma min_sqrt_div_mono {d : ℝ} (hd : 0 < d) {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) :
    min (Real.sqrt u) (u / Real.sqrt d) ≤ min (Real.sqrt v) (v / Real.sqrt d) := by
  apply min_le_min
  · exact Real.sqrt_le_sqrt huv
  · exact div_le_div_of_nonneg_right huv (Real.sqrt_nonneg d)

/-- Weighted second-moment bound on the dyadic oscillation of the norm of a
centred sum. -/
theorem weighted_dyadOsc_sq_le {N : ℕ} (hN : 3 ≤ N) {μ : Measure X}
    [IsProbabilityMeasure μ]
    {L s A d : ℝ} (hL : 0 < L) (hd : 0 < d) (hA : 0 ≤ A)
    (g : ℝ → X → X → Pos)
    (hg_meas : ∀ t, Measurable (Function.uncurry (g t)))
    {Mg : ℝ} (hMg0 : 0 ≤ Mg) (hg_bd : ∀ t x y, ‖g t x y‖ ≤ Mg)
    (hcent : ∀ t x, ∫ y, g t x y ∂μ = 0)
    (hinc : ∀ t t', s ≤ t → t ≤ t' → t' ≤ s + L →
      ∫ x : X, ∫ y : X, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤
        (A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    (hh_nonneg : ∀ x y, 0 ≤ h x y) {Mh AL : ℝ} (hMh0 : 0 ≤ Mh)
    (hh_bd : ∀ x y, h x y ≤ Mh) (hAL0 : 0 ≤ AL) (hrow : ∀ x, ∫ y, h x y ∂μ ≤ AL)
    {i k : Fin N} (hik : i ≠ k) (n : ℕ) :
    ∫ W : Fin N → X,
        (dyadOsc (fun (W : Fin N → X) t =>
          ‖∑ j ∈ (Finset.univ.erase i).erase k, g t (W i) (W j)‖) L s n W) ^ 2 *
          h (W i) (W k) ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ) * AL *
        (A * Real.sqrt (2 * (2 : ℝ) ^ n) *
          min (Real.sqrt (dyadLen L n)) (dyadLen L n / Real.sqrt d)) ^ 2 := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  let E : (Fin N → X) → ℝ → ℝ := fun W t =>
    ‖∑ j ∈ S, g t (W i) (W j)‖
  have hdL : 0 < dyadLen L n := dyadLen_pos hL n
  let dL : ℝ := dyadLen L n
  let Θ : ℝ := min (Real.sqrt dL) (dL / Real.sqrt d)
  have hΘ0 : 0 ≤ Θ := le_min (Real.sqrt_nonneg _) (div_nonneg hdL.le (Real.sqrt_nonneg d))
  -- per-increment L² bound
  have hinc_le : ∀ t t', s ≤ t → t ≤ t' → t' - t ≤ dL → t' ≤ s + L →
      ∫ x : X, ∫ y : X, ‖g t' x y - g t x y‖ ^ 2 ∂μ ∂μ ≤ (A * Θ) ^ 2 := by
    intro t t' hst htt' hΔle ht'L
    have hΔ0 : 0 ≤ t' - t := by linarith
    have hmono := min_sqrt_div_mono hd hΔ0 hΔle
    have hΘle : min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d) ≤ Θ := hmono
    have hsq : (A * min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt d)) ^ 2 ≤
        (A * Θ) ^ 2 := by
      apply pow_le_pow_left₀ (mul_nonneg hA (le_min (Real.sqrt_nonneg _)
        (div_nonneg hΔ0 (Real.sqrt_nonneg d))))
      exact mul_le_mul_of_nonneg_left hΘle hA
    exact (hinc t t' hst htt' ht'L).trans hsq
  -- the increment kernels
  have hstep_each : ∀ (t t' : ℝ), s ≤ t → t ≤ t' → t' - t ≤ dL → t' ≤ s + L →
      ∫ W : Fin N → X,
          ‖∑ l ∈ S, (g t' (W i) (W l) - g t (W i) (W l))‖ ^ 2 * h (W i) (W k) ∂ν ≤
        ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by
    intro t t' hst htt' hΔle ht'L
    let Ainc : X → X → Pos := fun x y => g t' x y - g t x y
    have hAinc_meas : Measurable (Function.uncurry Ainc) := by
      have heq : Function.uncurry Ainc =
          Function.uncurry (g t') - Function.uncurry (g t) := by
        funext p; simp [Ainc, Function.uncurry]
      rw [heq]
      exact (hg_meas t').sub (hg_meas t)
    have hAinc_bd : ∀ x y, ‖Ainc x y‖ ≤ 2 * Mg := by
      intro x y
      calc ‖Ainc x y‖ = ‖g t' x y - g t x y‖ := rfl
        _ ≤ ‖g t' x y‖ + ‖g t x y‖ := norm_sub_le _ _
        _ ≤ Mg + Mg := add_le_add (hg_bd t' x y) (hg_bd t x y)
        _ = 2 * Mg := by ring
    have hAinc_cent : ∀ x, ∫ y, Ainc x y ∂μ = 0 := by
      intro x
      have hint' : Integrable (fun y : X => g t' x y) μ := by
        have hm : Measurable (fun y : X => g t' x y) := by
          have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
            measurable_const.prodMk measurable_id
          exact (hg_meas t').comp hp
        exact integrable_pos_bdd hm (fun y => hg_bd t' x y)
      have hint : Integrable (fun y : X => g t x y) μ := by
        have hm : Measurable (fun y : X => g t x y) := by
          have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
            measurable_const.prodMk measurable_id
          exact (hg_meas t).comp hp
        exact integrable_pos_bdd hm (fun y => hg_bd t x y)
      have hsub : ∫ y : X, Ainc x y ∂μ =
          ∫ y : X, g t' x y ∂μ - ∫ y : X, g t x y ∂μ :=
        integral_sub hint' hint
      rw [hsub, hcent t' x, hcent t x, sub_self]
    have hAinc_sq : ∫ x : X, ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ∂μ ≤ (A * Θ) ^ 2 :=
      hinc_le t t' hst htt' hΔle ht'L
    have hbase := weighted_centred_sum_sq_eq (N := N) hN (μ := μ) Ainc hAinc_meas
      (MA := 2 * Mg) (by positivity) hAinc_bd hAinc_cent h hh
      (Mh := Mh) (fun x y => by
        rw [abs_of_nonneg (hh_nonneg x y)]; exact hh_bd x y) hik
    have heqfun : (fun W : Fin N → X => ‖∑ l ∈ S, Ainc (W i) (W l)‖ ^ 2 *
        h (W i) (W k)) =
        (fun W : Fin N → X => ‖∑ l ∈ S, (g t' (W i) (W l) - g t (W i) (W l))‖ ^ 2 *
          h (W i) (W k)) := rfl
    rw [← heqfun, hbase]
    have hint_le : (∫ x : X, (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ) ≤
        AL * (A * Θ) ^ 2 := by
      have hA2_meas : Measurable (fun p : X × X => ‖Ainc p.1 p.2‖ ^ 2) := by
        have hid : Measurable (fun p : X × X => ((p.1, p.2) : X × X)) := measurable_id
        exact ((hAinc_meas.comp hid).norm).pow_const 2
      have ha1_meas : Measurable (fun x : X => ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) :=
        hA2_meas.stronglyMeasurable.integral_prod_right'.measurable
      have ha2_meas : Measurable (fun x : X => ∫ z : X, h x z ∂μ) :=
        hh.stronglyMeasurable.integral_prod_right'.measurable
      have hRg0 : 0 ≤ ∫ x : X, ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ∂μ :=
        integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
      have hf1_int : Integrable (fun x : X =>
          (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ)) μ := by
        refine integrable_bdd_prob (ha1_meas.mul ha2_meas) (C := (2 * Mg) ^ 2 * Mh)
          (fun x => ?_)
        rw [abs_of_nonneg (mul_nonneg (integral_nonneg fun y => sq_nonneg _)
          (integral_nonneg fun z => hh_nonneg _ _))]
        have h1 : ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ≤ (2 * Mg) ^ 2 := by
          have hslice : Integrable (fun y : X => ‖Ainc x y‖ ^ 2) μ := by
            have hm : Measurable (fun y : X => ‖Ainc x y‖ ^ 2) := by
              have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
                measurable_const.prodMk measurable_id
              exact ((hAinc_meas.comp hp).norm).pow_const 2
            refine integrable_bdd_prob hm (C := (2 * Mg) ^ 2) (fun y => ?_)
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hAinc_bd x y) 2
          calc ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ≤ ∫ _y : X, (2 * Mg) ^ 2 ∂μ :=
                integral_mono hslice (integrable_const _)
                  (fun y => pow_le_pow_left₀ (norm_nonneg _) (hAinc_bd x y) 2)
            _ = (2 * Mg) ^ 2 := by simp
        have h2 : ∫ z : X, h x z ∂μ ≤ Mh := by
          have hslice : Integrable (fun z : X => h x z) μ := by
            have hm : Measurable (fun z : X => h x z) := by
              have hp : Measurable (fun z : X => ((x, z) : X × X)) :=
                measurable_const.prodMk measurable_id
              exact hh.comp hp
            exact integrable_bdd_prob hm (fun z => by
              rw [abs_of_nonneg (hh_nonneg _ _)]; exact hh_bd x z)
          calc ∫ z : X, h x z ∂μ ≤ ∫ _z : X, Mh ∂μ :=
                integral_mono hslice (integrable_const _) (fun z => hh_bd x z)
            _ = Mh := by simp
        exact mul_le_mul h1 h2 (integral_nonneg fun z => hh_nonneg _ _) (sq_nonneg _)
      have hf2_int : Integrable (fun x : X => AL * (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ)) μ := by
        refine integrable_bdd_prob (ha1_meas.const_mul AL) (C := AL * (2 * Mg) ^ 2)
          (fun x => ?_)
        rw [abs_of_nonneg (mul_nonneg hAL0 (integral_nonneg fun y => sq_nonneg _))]
        have h1 : ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ≤ (2 * Mg) ^ 2 := by
          have hslice : Integrable (fun y : X => ‖Ainc x y‖ ^ 2) μ := by
            have hm : Measurable (fun y : X => ‖Ainc x y‖ ^ 2) := by
              have hp : Measurable (fun y : X => ((x, y) : X × X)) :=
                measurable_const.prodMk measurable_id
              exact ((hAinc_meas.comp hp).norm).pow_const 2
            refine integrable_bdd_prob hm (C := (2 * Mg) ^ 2) (fun y => ?_)
            rw [abs_of_nonneg (sq_nonneg _)]
            exact pow_le_pow_left₀ (norm_nonneg _) (hAinc_bd x y) 2
          calc ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ≤ ∫ _y : X, (2 * Mg) ^ 2 ∂μ :=
                integral_mono hslice (integrable_const _)
                  (fun y => pow_le_pow_left₀ (norm_nonneg _) (hAinc_bd x y) 2)
            _ = (2 * Mg) ^ 2 := by simp
        exact mul_le_mul_of_nonneg_left h1 hAL0
      have hpt : ∀ x : X, (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ≤
          AL * (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) := by
        intro x
        rw [mul_comm (AL : ℝ)]
        exact mul_le_mul_of_nonneg_left (hrow x)
          (integral_nonneg fun y => sq_nonneg _)
      have h1 := integral_mono hf1_int hf2_int hpt
      have h2 : ∫ x : X, AL * (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) ∂μ =
          AL * ∫ x : X, ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ∂μ := by
        rw [integral_const_mul]
      rw [h2] at h1
      calc ∫ x : X, (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ
          ≤ AL * ∫ x : X, ∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ ∂μ := h1
        _ ≤ AL * (A * Θ) ^ 2 := mul_le_mul_of_nonneg_left hAinc_sq hAL0
    calc ((N : ℝ) - 2) *
          ∫ x : X, (∫ y : X, ‖Ainc x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ
        ≤ ((N : ℝ) - 2) * (AL * (A * Θ) ^ 2) :=
          mul_le_mul_of_nonneg_left hint_le (by
            have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
            linarith)
      _ = ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by ring
  -- pointwise expansion of the oscillation
  let va : Fin (2 ^ n) → ℝ := fun j => s + (j : ℝ) * dyadLen L n
  let vb : Fin (2 ^ n) → ℝ := fun j => va j + dyadLen L (n + 1)
  let vc : Fin (2 ^ n) → ℝ := fun j => va j + 2 * dyadLen L (n + 1)
  have hcell_key : ∀ (W : Fin N → X) (t t' : ℝ),
      (E W t' - E W t) ^ 2 ≤
        ‖∑ l ∈ S, (g t' (W i) (W l) - g t (W i) (W l))‖ ^ 2 := by
    intro W t t'
    have h1 : |E W t' - E W t| ≤
        ‖(∑ l ∈ S, g t' (W i) (W l)) - (∑ l ∈ S, g t (W i) (W l))‖ :=
      abs_norm_sub_norm_le _ _
    have h2 : (∑ l ∈ S, g t' (W i) (W l)) - (∑ l ∈ S, g t (W i) (W l)) =
        ∑ l ∈ S, (g t' (W i) (W l) - g t (W i) (W l)) := by
      rw [Finset.sum_sub_distrib]
    rw [h2] at h1
    have h3 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h3
    exact h3
  have hcell_bounds : ∀ (j : Fin (2 ^ n)),
      s ≤ va j ∧ va j ≤ vb j ∧ vb j ≤ s + L ∧
      s ≤ va j ∧ va j ≤ vc j ∧ vc j ≤ s + L := by
    intro j
    have hjle : ((j : ℝ) + 1) ≤ (2 : ℝ) ^ n := by
      have hlt : (j : ℕ) < 2 ^ n := j.2
      have hcast : ((j : ℕ) : ℝ) + 1 ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hlt
      have h2 : ((2 ^ n : ℕ) : ℝ) = (2 : ℝ) ^ n := by push_cast; ring
      linarith
    have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg _
    have hdLpos : 0 < dyadLen L n := dyadLen_pos hL n
    have hlen2 : (2 : ℝ) ^ n * dyadLen L n = L := by
      unfold dyadLen; field_simp
    have hlen : 2 * dyadLen L (n + 1) = dyadLen L n := (dyadLen_two_mul L n).symm
    have hdL1pos : 0 < dyadLen L (n + 1) := dyadLen_pos hL (n + 1)
    have hbase : s ≤ va j := by
      have : 0 ≤ (j : ℝ) * dyadLen L n := mul_nonneg hj0 hdLpos.le
      simp only [va]; linarith
    have hmul : (j : ℝ) * dyadLen L n ≤ (2 : ℝ) ^ n * dyadLen L n :=
      mul_le_mul_of_nonneg_right (by linarith) hdLpos.le
    have hvb_le : vb j ≤ s + L := by
      have hle : dyadLen L (n + 1) ≤ dyadLen L n := by
        rw [dyadLen_succ]; linarith [hdLpos]
      simp only [vb, va]
      nlinarith
    have hvc_eq : vc j = va j + dyadLen L n := by
      simp only [vc]; linarith [hlen]
    have hvc_le : vc j ≤ s + L := by
      rw [hvc_eq]; simp only [va]; nlinarith
    exact ⟨hbase, by simp only [vb, va]; linarith [hdL1pos], hvb_le,
      hbase, by rw [hvc_eq]; linarith [hdLpos], hvc_le⟩
  -- measurability of E
  have hEmeas : ∀ t : ℝ, Measurable (fun W : Fin N → X => E W t) := by
    intro t
    have hsum : Measurable (fun W : Fin N → X => ∑ j ∈ S, g t (W i) (W j)) := by
      refine Finset.measurable_fun_sum S (fun j _ => ?_)
      have hp : Measurable (fun W : Fin N → X => ((W i, W j) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      simpa [Function.comp_def, Function.uncurry] using (hg_meas t).comp hp
    exact hsum.norm
  -- boundedness of E
  have hEbd : ∀ (W : Fin N → X) (t : ℝ), |E W t| ≤ (N : ℝ) * Mg := by
    intro W t
    rw [abs_of_nonneg (norm_nonneg _)]
    calc E W t = ‖∑ j ∈ S, g t (W i) (W j)‖ := rfl
      _ ≤ ∑ j ∈ S, ‖g t (W i) (W j)‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ S, Mg := Finset.sum_le_sum (fun j _ => hg_bd t _ _)
      _ = (S.card : ℝ) * Mg := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N : ℝ) * Mg := by
          apply mul_le_mul_of_nonneg_right _ hMg0
          have hc : S.card ≤ N := by
            have h2 : S.card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
            have h3 : (Finset.univ.erase i).card ≤ N := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                Fintype.card_fin]
              omega
            omega
          exact_mod_cast hc
  -- the per-cell term is bounded measurable and integrable
  let cell : Fin (2 ^ n) → (Fin N → X) → ℝ := fun j W =>
    ((E W (vb j) - E W (va j)) ^ 2 + (E W (vc j) - E W (va j)) ^ 2) * h (W i) (W k)
  have hcell_meas : ∀ j, Measurable (cell j) := by
    intro j
    have h1 : Measurable (fun W : Fin N → X =>
        (E W (vb j) - E W (va j)) ^ 2 + (E W (vc j) - E W (va j)) ^ 2) :=
      (((hEmeas (vb j)).sub (hEmeas (va j))).pow_const 2).add
        (((hEmeas (vc j)).sub (hEmeas (va j))).pow_const 2)
    have hh2 : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
      have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply k)
      simpa [Function.comp_def, Function.uncurry] using hh.comp hp
    exact h1.mul hh2
  have hcell_int : ∀ j, Integrable (cell j) ν := by
    intro j
    refine integrable_bdd_prob (hcell_meas j)
      (C := (2 * (2 * ((N : ℝ) * Mg)) ^ 2) * Mh) (fun W => ?_)
    have hE1 : |E W (vb j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
      calc |E W (vb j) - E W (va j)| ≤ |E W (vb j)| + |E W (va j)| := abs_sub _ _
        _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
        _ = 2 * ((N : ℝ) * Mg) := by ring
    have hE2 : |E W (vc j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
      calc |E W (vc j) - E W (va j)| ≤ |E W (vc j)| + |E W (va j)| := abs_sub _ _
        _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
        _ = 2 * ((N : ℝ) * Mg) := by ring
    have hsq : (E W (vb j) - E W (va j)) ^ 2 + (E W (vc j) - E W (va j)) ^ 2 ≤
        2 * (2 * ((N : ℝ) * Mg)) ^ 2 := by
      have a := pow_le_pow_left₀ (abs_nonneg _) hE1 2
      have b := pow_le_pow_left₀ (abs_nonneg _) hE2 2
      rw [sq_abs] at a b
      nlinarith
    have hnn : 0 ≤ (E W (vb j) - E W (va j)) ^ 2 + (E W (vc j) - E W (va j)) ^ 2 := by positivity
    have hh_le : h (W i) (W k) ≤ Mh := hh_bd _ _
    have hh_nn : 0 ≤ h (W i) (W k) := hh_nonneg _ _
    calc |cell j W|
        = ((E W (vb j) - E W (va j)) ^ 2 + (E W (vc j) - E W (va j)) ^ 2) * h (W i) (W k) := by
          simp only [cell]
          rw [abs_of_nonneg (mul_nonneg hnn hh_nn)]
      _ ≤ (2 * (2 * ((N : ℝ) * Mg)) ^ 2) * Mh :=
          mul_le_mul hsq hh_le hh_nn (by positivity)
  -- assemble the oscillation expansion
  have hosc_eq : ∀ W : Fin N → X,
      (dyadOsc E L s n W) ^ 2 * h (W i) (W k) = ∑ j : Fin (2 ^ n), cell j W := by
    intro W
    rw [dyadOsc_sq, Finset.sum_mul]
  have hmain : ∫ W : Fin N → X, (dyadOsc E L s n W) ^ 2 * h (W i) (W k) ∂ν ≤
      (2 * (2 : ℝ) ^ n) * (((N : ℝ) - 2) * AL * (A * Θ) ^ 2) := by
    have h1 : ∫ W : Fin N → X, (dyadOsc E L s n W) ^ 2 * h (W i) (W k) ∂ν =
        ∑ j : Fin (2 ^ n), ∫ W : Fin N → X, cell j W ∂ν := by
      rw [show (fun W : Fin N → X => (dyadOsc E L s n W) ^ 2 * h (W i) (W k)) =
          fun W => ∑ j : Fin (2 ^ n), cell j W from funext hosc_eq]
      exact integral_finsetSum _ (fun j _ => hcell_int j)
    rw [h1]
    calc ∑ j : Fin (2 ^ n), ∫ W : Fin N → X, cell j W ∂ν
        ≤ ∑ j : Fin (2 ^ n), (2 * (((N : ℝ) - 2) * AL * (A * Θ) ^ 2)) := by
          apply Finset.sum_le_sum
          intro j _
          have hb1 := hcell_bounds j
          have hpiece1 : ∫ W : Fin N → X, (E W (vb j) - E W (va j)) ^ 2 *
              h (W i) (W k) ∂ν ≤ ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by
            have hpt : ∀ W : Fin N → X, (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k) ≤
                ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                  h (W i) (W k) := by
              intro W
              have hsq := hcell_key W (va j) (vb j)
              have hhn : 0 ≤ h (W i) (W k) := hh_nonneg _ _
              exact mul_le_mul_of_nonneg_right hsq hhn
            have hm_le : ∫ W : Fin N → X, (E W (vb j) - E W (va j)) ^ 2 *
                h (W i) (W k) ∂ν ≤
                ∫ W : Fin N → X,
                  ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k) ∂ν := by
              have hm1 : Measurable (fun W : Fin N → X =>
                  (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k)) := by
                have hh2 : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
                  have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
                    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
                  simpa [Function.comp_def, Function.uncurry] using hh.comp hp
                exact (((hEmeas (vb j)).sub (hEmeas (va j))).pow_const 2).mul hh2
              have hm2 : Measurable (fun W : Fin N → X =>
                  ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k)) := by
                have hsum : Measurable (fun W : Fin N → X =>
                    ∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))) := by
                  refine Finset.measurable_fun_sum S (fun l _ => ?_)
                  have hp : Measurable (fun W : Fin N → X => ((W i, W l) : X × X)) :=
                    (measurable_pi_apply i).prodMk (measurable_pi_apply l)
                  have hm' : Measurable (fun W : Fin N → X => g (vb j) (W i) (W l)) := by
                    simpa [Function.comp_def, Function.uncurry] using (hg_meas (vb j)).comp hp
                  have hm'' : Measurable (fun W : Fin N → X => g (va j) (W i) (W l)) := by
                    simpa [Function.comp_def, Function.uncurry] using (hg_meas (va j)).comp hp
                  exact hm'.sub hm''
                have hh2 : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
                  have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
                    (measurable_pi_apply i).prodMk (measurable_pi_apply k)
                  simpa [Function.comp_def, Function.uncurry] using hh.comp hp
                exact (hsum.norm.pow_const 2).mul hh2
              have hi1 : Integrable (fun W : Fin N → X =>
                  (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k)) ν :=
                integrable_bdd_prob hm1 (fun W => by
                  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                  have := hEbd W (vb j); have := hEbd W (va j)
                  have hsq : (E W (vb j) - E W (va j)) ^ 2 ≤ (2 * ((N : ℝ) * Mg)) ^ 2 := by
                    have h1 := abs_sub (E W (vb j)) (E W (va j))
                    have h2 : |E W (vb j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
                      calc |E W (vb j) - E W (va j)| ≤ |E W (vb j)| + |E W (va j)| := h1
                        _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
                        _ = 2 * ((N : ℝ) * Mg) := by ring
                    have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                    rwa [sq_abs] at h3
                  exact mul_le_mul hsq (hh_bd _ _) (hh_nonneg _ _) (sq_nonneg _))
              have hi2 : Integrable (fun W : Fin N → X =>
                  ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k)) ν := by
                refine integrable_bdd_prob hm2 (C := (2 * ((N : ℝ) * Mg)) ^ 2 * Mh)
                  (fun W => ?_)
                rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                have hbd : ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ≤
                    2 * ((N : ℝ) * Mg) := by
                  calc ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖
                      ≤ ∑ l ∈ S, ‖g (vb j) (W i) (W l) - g (va j) (W i) (W l)‖ := norm_sum_le _ _
                    _ ≤ ∑ _l ∈ S, (2 * Mg) := Finset.sum_le_sum (fun l _ => by
                        calc ‖g (vb j) (W i) (W l) - g (va j) (W i) (W l)‖
                            ≤ ‖g (vb j) (W i) (W l)‖ + ‖g (va j) (W i) (W l)‖ := norm_sub_le _ _
                          _ ≤ Mg + Mg := add_le_add (hg_bd _ _ _) (hg_bd _ _ _)
                          _ = 2 * Mg := by ring)
                    _ = (S.card : ℝ) * (2 * Mg) := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (N : ℝ) * (2 * Mg) := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        have hc : S.card ≤ N := by
                          have h2 : S.card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
                          have h3 : (Finset.univ.erase i).card ≤ N := by
                            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                              Fintype.card_fin]
                            omega
                          omega
                        exact_mod_cast hc
                    _ = 2 * ((N : ℝ) * Mg) := by ring
                exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (hh_bd _ _)
                  (hh_nonneg _ _) (sq_nonneg _)
              exact integral_mono hi1 hi2 hpt
            calc ∫ W : Fin N → X, (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k) ∂ν
                ≤ ∫ W : Fin N → X,
                    ‖∑ l ∈ S, (g (vb j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                      h (W i) (W k) ∂ν := hm_le
              _ ≤ ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by
                  refine hstep_each (va j) (vb j) hb1.1 hb1.2.1 ?_ hb1.2.2.1
                  rw [show vb j - va j = dyadLen L (n + 1) by simp only [vb]; ring]
                  rw [dyadLen_succ]
                  linarith [dyadLen_pos hL n]
          have hpiece2 : ∫ W : Fin N → X, (E W (vc j) - E W (va j)) ^ 2 *
              h (W i) (W k) ∂ν ≤ ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by
            have hpt : ∀ W : Fin N → X, (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k) ≤
                ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                  h (W i) (W k) := by
              intro W
              exact mul_le_mul_of_nonneg_right (hcell_key W (va j) (vc j)) (hh_nonneg _ _)
            have hm_le : ∫ W : Fin N → X, (E W (vc j) - E W (va j)) ^ 2 *
                h (W i) (W k) ∂ν ≤
                ∫ W : Fin N → X,
                  ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k) ∂ν := by
              have hh2 : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
                have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
                  (measurable_pi_apply i).prodMk (measurable_pi_apply k)
                simpa [Function.comp_def, Function.uncurry] using hh.comp hp
              have hm1 : Measurable (fun W : Fin N → X =>
                  (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k)) :=
                (((hEmeas (vc j)).sub (hEmeas (va j))).pow_const 2).mul hh2
              have hm2 : Measurable (fun W : Fin N → X =>
                  ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k)) := by
                have hsum : Measurable (fun W : Fin N → X =>
                    ∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))) := by
                  refine Finset.measurable_fun_sum S (fun l _ => ?_)
                  have hp : Measurable (fun W : Fin N → X => ((W i, W l) : X × X)) :=
                    (measurable_pi_apply i).prodMk (measurable_pi_apply l)
                  have hm' : Measurable (fun W : Fin N → X => g (vc j) (W i) (W l)) := by
                    simpa [Function.comp_def, Function.uncurry] using (hg_meas (vc j)).comp hp
                  have hm'' : Measurable (fun W : Fin N → X => g (va j) (W i) (W l)) := by
                    simpa [Function.comp_def, Function.uncurry] using (hg_meas (va j)).comp hp
                  exact hm'.sub hm''
                exact (hsum.norm.pow_const 2).mul hh2
              have hi1 : Integrable (fun W : Fin N → X =>
                  (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k)) ν :=
                integrable_bdd_prob hm1 (fun W => by
                  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                  have h2 : |E W (vc j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
                    calc |E W (vc j) - E W (va j)| ≤ |E W (vc j)| + |E W (va j)| := abs_sub _ _
                      _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
                      _ = 2 * ((N : ℝ) * Mg) := by ring
                  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                  have hsq : (E W (vc j) - E W (va j)) ^ 2 ≤ (2 * ((N : ℝ) * Mg)) ^ 2 := by
                    rwa [sq_abs] at h3
                  exact mul_le_mul hsq (hh_bd _ _) (hh_nonneg _ _) (sq_nonneg _))
              have hi2 : Integrable (fun W : Fin N → X =>
                  ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                    h (W i) (W k)) ν := by
                refine integrable_bdd_prob hm2 (C := (2 * ((N : ℝ) * Mg)) ^ 2 * Mh)
                  (fun W => ?_)
                rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                have hbd : ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ≤
                    2 * ((N : ℝ) * Mg) := by
                  calc ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖
                      ≤ ∑ l ∈ S, ‖g (vc j) (W i) (W l) - g (va j) (W i) (W l)‖ := norm_sum_le _ _
                    _ ≤ ∑ _l ∈ S, (2 * Mg) := Finset.sum_le_sum (fun l _ => by
                        calc ‖g (vc j) (W i) (W l) - g (va j) (W i) (W l)‖
                            ≤ ‖g (vc j) (W i) (W l)‖ + ‖g (va j) (W i) (W l)‖ := norm_sub_le _ _
                          _ ≤ Mg + Mg := add_le_add (hg_bd _ _ _) (hg_bd _ _ _)
                          _ = 2 * Mg := by ring)
                    _ = (S.card : ℝ) * (2 * Mg) := by rw [Finset.sum_const, nsmul_eq_mul]
                    _ ≤ (N : ℝ) * (2 * Mg) := by
                        apply mul_le_mul_of_nonneg_right _ (by positivity)
                        have hc : S.card ≤ N := by
                          have h2 : S.card ≤ (Finset.univ.erase i).card := Finset.card_erase_le
                          have h3 : (Finset.univ.erase i).card ≤ N := by
                            rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
                              Fintype.card_fin]
                            omega
                          omega
                        exact_mod_cast hc
                    _ = 2 * ((N : ℝ) * Mg) := by ring
                exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hbd 2) (hh_bd _ _)
                  (hh_nonneg _ _) (sq_nonneg _)
              exact integral_mono hi1 hi2 hpt
            calc ∫ W : Fin N → X, (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k) ∂ν
                ≤ ∫ W : Fin N → X,
                    ‖∑ l ∈ S, (g (vc j) (W i) (W l) - g (va j) (W i) (W l))‖ ^ 2 *
                      h (W i) (W k) ∂ν := hm_le
              _ ≤ ((N : ℝ) - 2) * AL * (A * Θ) ^ 2 := by
                  refine hstep_each (va j) (vc j) hb1.2.2.2.1 hb1.2.2.2.2.1 ?_ hb1.2.2.2.2.2
                  have hlen : 2 * dyadLen L (n + 1) = dyadLen L n := (dyadLen_two_mul L n).symm
                  rw [show vc j - va j = 2 * dyadLen L (n + 1) by simp only [vc]; ring, hlen]
          have hcell_eq : ∫ W : Fin N → X, cell j W ∂ν =
              (∫ W : Fin N → X, (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k) ∂ν) +
                (∫ W : Fin N → X, (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k) ∂ν) := by
            have hfun : cell j = fun W : Fin N → X =>
                (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k) +
                  (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k) := by
              funext W; simp only [cell]; ring
            rw [hfun]
            have hh2 : Measurable (fun W : Fin N → X => h (W i) (W k)) := by
              have hp : Measurable (fun W : Fin N → X => ((W i, W k) : X × X)) :=
                (measurable_pi_apply i).prodMk (measurable_pi_apply k)
              simpa [Function.comp_def, Function.uncurry] using hh.comp hp
            have hi1 : Integrable (fun W : Fin N → X =>
                (E W (vb j) - E W (va j)) ^ 2 * h (W i) (W k)) ν :=
              integrable_bdd_prob
                ((((hEmeas (vb j)).sub (hEmeas (va j))).pow_const 2).mul hh2)
                (fun W => by
                  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                  have h2 : |E W (vb j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
                    calc |E W (vb j) - E W (va j)| ≤ |E W (vb j)| + |E W (va j)| := abs_sub _ _
                      _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
                      _ = 2 * ((N : ℝ) * Mg) := by ring
                  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                  have hsq : (E W (vb j) - E W (va j)) ^ 2 ≤ (2 * ((N : ℝ) * Mg)) ^ 2 := by
                    rwa [sq_abs] at h3
                  exact mul_le_mul hsq (hh_bd _ _) (hh_nonneg _ _) (sq_nonneg _))
            have hi2 : Integrable (fun W : Fin N → X =>
                (E W (vc j) - E W (va j)) ^ 2 * h (W i) (W k)) ν :=
              integrable_bdd_prob
                ((((hEmeas (vc j)).sub (hEmeas (va j))).pow_const 2).mul hh2)
                (fun W => by
                  rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hh_nonneg _ _))]
                  have h2 : |E W (vc j) - E W (va j)| ≤ 2 * ((N : ℝ) * Mg) := by
                    calc |E W (vc j) - E W (va j)| ≤ |E W (vc j)| + |E W (va j)| := abs_sub _ _
                      _ ≤ (N : ℝ) * Mg + (N : ℝ) * Mg := add_le_add (hEbd W _) (hEbd W _)
                      _ = 2 * ((N : ℝ) * Mg) := by ring
                  have h3 := pow_le_pow_left₀ (abs_nonneg _) h2 2
                  have hsq : (E W (vc j) - E W (va j)) ^ 2 ≤ (2 * ((N : ℝ) * Mg)) ^ 2 := by
                    rwa [sq_abs] at h3
                  exact mul_le_mul hsq (hh_bd _ _) (hh_nonneg _ _) (sq_nonneg _))
            exact integral_add hi1 hi2
          rw [hcell_eq]
          linarith
      _ = (2 * (2 : ℝ) ^ n) * (((N : ℝ) - 2) * AL * (A * Θ) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hgoal : (N : ℝ) * AL *
        (A * Real.sqrt (2 * (2 : ℝ) ^ n) * Θ) ^ 2 =
      (N : ℝ) * AL * (A ^ 2 * (2 * (2 : ℝ) ^ n) * Θ ^ 2) := by
    have hsq : Real.sqrt (2 * (2 : ℝ) ^ n) ^ 2 = 2 * (2 : ℝ) ^ n := by
      rw [Real.sq_sqrt]; positivity
    rw [mul_pow, mul_pow, hsq]
  have hfin : (2 * (2 : ℝ) ^ n) * (((N : ℝ) - 2) * AL * (A * Θ) ^ 2) ≤
      (N : ℝ) * AL * (A * Real.sqrt (2 * (2 : ℝ) ^ n) * Θ) ^ 2 := by
    rw [hgoal]
    have hNge : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    have hnn : 0 ≤ AL * (A ^ 2 * Θ ^ 2) := by positivity
    have h1 : (2 * (2 : ℝ) ^ n) * ((N : ℝ) - 2) ≤ (N : ℝ) * (2 * (2 : ℝ) ^ n) := by
      rw [mul_comm ((N : ℝ)) (2 * (2 : ℝ) ^ n)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : (2 * (2 : ℝ) ^ n) * (((N : ℝ) - 2) * AL * (A * Θ) ^ 2) =
        ((2 * (2 : ℝ) ^ n) * ((N : ℝ) - 2)) * (AL * (A ^ 2 * Θ ^ 2)) := by ring
    have h3 : (N : ℝ) * AL * (A ^ 2 * (2 * (2 : ℝ) ^ n) * Θ ^ 2) =
        ((N : ℝ) * (2 * (2 : ℝ) ^ n)) * (AL * (A ^ 2 * Θ ^ 2)) := by ring
    rw [h2, h3]
    exact mul_le_mul_of_nonneg_right h1 hnn
  exact hmain.trans hfin

end RieszChaos.ProofsB.E4Disc
