module

public import ChaosF.Section3.Proofs.WkPrefix
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Algebra.Order.Chebyshev

/-! # Part F, `refine:row` in the units (prefix `wk_`)

`∫ ∑_i (∑_{j ≠ i, r_ij ≥ ρ} μ(r_ij))² ≤ C L^{18/σ+2} k²/λ`, `ρ = L^{-18/σ}`: dyadic shells for the slow companions (`III:eq:mix`),
the line bound for the fast ones (`III:eq:fast`). -/

@[expose] public section

namespace ChaosF.Proofs

open RepulsiveChaos MeasureTheory Set Finset
open scoped ENNReal
open Classical

variable [ProfileFamily]

theorem wk_mu_le_stressMu {r : ℝ} (hr : 0 ≤ r) : (1 + r)⁻¹ ≤ stressMu r := by
  unfold stressMu
  have h := smoothSwitch_mem_Icc (r - 1)
  have h1 : smoothSwitch (r - 1) * (r - 1) ≤ r := by
    rcases le_total r 1 with h1 | h1
    · have : smoothSwitch (r - 1) = 0 := by unfold smoothSwitch; rw [if_pos (by linarith)]
      rw [this]; linarith
    · have := mul_le_mul_of_nonneg_right h.2 (show (0:ℝ) ≤ r - 1 by linarith)
      linarith
  have h2 : 0 < 1 + smoothSwitch (r - 1) * (r - 1) := by
    rcases le_total r 1 with h1' | h1'
    · have : smoothSwitch (r - 1) = 0 := by unfold smoothSwitch; rw [if_pos (by linarith)]
      rw [this]; norm_num
    · have := mul_nonneg h.1 (show (0:ℝ) ≤ r - 1 by linarith)
      linarith
  exact inv_anti₀ h2 (by linarith)

/-- A symmetric sum over ordered pairs is twice the sum over unordered pairs. -/
theorem wk_sum_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hf : ∀ i j, f i j = f j i) :
    ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), f i j = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
  have h1 : ∀ i : Fin n, ∑ j ∈ univ.filter (fun j => i ≠ j), f i j = (∑ j ∈ Finset.Ioi i, f i j) + ∑ j ∈ Finset.Iio i, f i j := by
    intro i
    have e : univ.filter (fun j => i ≠ j) = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_Ioi, Finset.mem_Iio]
      omega
    rw [e, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro j hj hj'
    exact absurd (Finset.mem_Ioi.1 hj) (not_lt.2 (Finset.mem_Iio.1 hj').le)
  have h2 : ∑ i, ∑ j ∈ Finset.Iio i, f i j = ∑ i, ∑ j ∈ Finset.Ioi i, f i j := by
    rw [Finset.sum_comm' (t' := univ) (s' := fun j => Finset.Ioi j)]
    · exact Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun i _ => hf i j))
    · intro x y; simp
  rw [Finset.sum_congr rfl (fun i _ => h1 i), Finset.sum_add_distrib, h2]
  ring

/-- Bounded measurable functions of the distance and the relative speed of one pair are integrable in time. -/
theorem wk_int_pair {n : ℕ} {p : StressParams} {a : StressPaths n}
    (hx : ∀ i, ContinuousOn (fun t => a.x t i) (Icc 0 p.T)) (hv : ∀ i, ContinuousOn (fun t => a.v t i) (Icc 0 p.T))
    (F : ℝ → ℝ → ℝ) (hF : Measurable (fun z : ℝ × ℝ => F z.1 z.2)) (B : ℝ) (hB : ∀ r v, 0 ≤ r → |F r v| ≤ B) (i j : Fin n) :
    IntegrableOn (fun t => F (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) := by
  have hr : ContinuousOn (fun t => relR a t i j) (Icc 0 p.T) := ((hx i).sub (hx j)).norm
  have hw : ContinuousOn (fun t => ‖relV a t i j‖) (Icc 0 p.T) := ((hv i).sub (hv j)).norm
  have hm : AEStronglyMeasurable (fun t => F (relR a t i j) ‖relV a t i j‖) (volume.restrict (Icc 0 p.T)) :=
    (hF.comp_aemeasurable ((hr.aemeasurable measurableSet_Icc).prodMk (hw.aemeasurable measurableSet_Icc))).aestronglyMeasurable
  refine Integrable.of_bound hm B (Filter.Eventually.of_forall (fun t => ?_))
  rw [Real.norm_eq_abs]
  exact hB _ _ (norm_nonneg _)

/-- The row of `μ` above `ρ` in `L²`. -/
theorem wk_row (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (D Cj : ℝ) (hD : 0 < D) (hCj : 0 < Cj) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n), p.sigma = sigma → p.D = D → N₀ ≤ p.N →
    StressData p a → stressJ p a p.T < ⊤ → stressJReal p a p.T ≤ Cj * p.k →
    (∫ t in Icc 0 p.T, ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
        (if RepulsiveChaos.logScale p.N ^ (-(18/sigma)) ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2) ≤
      C * RepulsiveChaos.logScale p.N ^ (18/sigma + 2) * (p.k:ℝ) ^ 2 / p.lam := by
  obtain ⟨Cf, hCf, hfast⟩ := stress_line_fast
  obtain ⟨Cm, hCm, hmix⟩ := stress_line_mix sigma hσ (by linarith)
  have hCg : (0:ℝ) < ProfileFamily.Cg := zero_lt_one.trans_le ProfileFamily.one_le
  set K : ℝ := (D + 18/sigma) / Real.log 2 + 2 with hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hK2 : 2 ≤ K := by
    have : 0 ≤ (D + 18/sigma) / Real.log 2 := div_nonneg (add_nonneg hD.le (by positivity)) hlog2.le
    linarith
  refine ⟨4 * Cf * Cj^2 * Cj + 8 * K^2 * ProfileFamily.Cg * Cm * Cj^2, by positivity, 2, ?_⟩
  intro n p a hpσ hpD hN ha hJ hJk
  set L := RepulsiveChaos.logScale p.N with hLdef
  have hN2 : 2 ≤ p.N := ha.valid.1
  have hNr : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hN0 : (0:ℝ) < p.N := by linarith
  have hL1 : 1 ≤ L := pressure_logScale_one_le p ha.valid
  have hL0 : 0 < L := by linarith
  have hlam : 0 < p.lam := ha.valid.2.2.2.2.2.2.2.1
  have hk1 : (1:ℝ) ≤ p.k := by exact_mod_cast ha.valid.2.1
  have hk0 : (0:ℝ) < p.k := by linarith
  have hT : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT, le_rfl⟩
  have hdelta : 0 < p.delta := ha.valid.2.2.2.2.1
  have hklam : (p.k:ℝ) * p.lam ≤ 1 := by
    refine ha.valid.2.2.2.2.2.2.2.2.2.2.trans ?_
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hJ0 : 0 ≤ stressJReal p a p.T := ENNReal.toReal_nonneg
  have hJsq : stressJReal p a p.T ^ 2 ≤ Cj^2 * (p.k:ℝ)^2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hJ0 hJk 2
  set ρ := L ^ (-(18/sigma)) with hρdef
  have hρ0 : 0 < ρ := Real.rpow_pos_of_pos hL0 _
  have hρ1 : ρ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by
    have : 0 ≤ 18/sigma := by positivity
    linarith)
  have hρinv : ρ⁻¹ = L ^ (18/sigma) := by rw [hρdef, Real.rpow_neg hL0.le, inv_inv]
  -- the number of shells
  set M : ℕ := ⌈Real.logb 2 ((p.N:ℝ)^D / ρ)⌉₊ with hM
  have hND : (1:ℝ) ≤ (p.N:ℝ)^D := Real.one_le_rpow (by linarith) hD.le
  have hMpow : (p.N:ℝ)^D ≤ ρ * 2^M := by
    have h1 : (p.N:ℝ)^D / ρ ≤ 2^M := by
      rw [← Real.rpow_natCast]
      refine (Real.logb_le_iff_le_rpow (by norm_num) (div_pos (by linarith) hρ0)).1 ?_
      exact Nat.le_ceil _
    rw [div_le_iff₀ hρ0] at h1
    linarith
  have hMle : (M:ℝ) + 1 ≤ K * L := by
    have h0 : 0 ≤ Real.logb 2 ((p.N:ℝ)^D / ρ) := by
      refine Real.logb_nonneg (by norm_num) ?_
      rw [le_div_iff₀ hρ0]; linarith
    have h1 := Nat.ceil_lt_add_one h0
    have h2 : Real.logb 2 ((p.N:ℝ)^D / ρ) = (D * Real.log p.N + (18/sigma) * Real.log L) / Real.log 2 := by
      unfold Real.logb
      rw [Real.log_div (by positivity) hρ0.ne', Real.log_rpow hN0, hρdef, Real.log_rpow hL0]
      ring
    have h3 : Real.log p.N ≤ L := by
      rw [hLdef]; unfold RepulsiveChaos.logScale
      exact Real.log_le_log hN0 (by linarith)
    have h4 : Real.log L ≤ L := (Real.log_le_sub_one_of_pos hL0).trans (by linarith)
    have h5 : Real.logb 2 ((p.N:ℝ)^D / ρ) ≤ (D + 18/sigma) / Real.log 2 * L := by
      rw [h2, div_mul_eq_mul_div (D + 18/sigma)]
      refine div_le_div_of_nonneg_right ?_ hlog2.le
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h3 hD.le) (mul_le_mul_of_nonneg_left h4 (by positivity))
    calc (M:ℝ) + 1 ≤ Real.logb 2 ((p.N:ℝ)^D / ρ) + 2 := by rw [hM]; linarith
      _ ≤ (D + 18/sigma) / Real.log 2 * L + 2 * L := by linarith
      _ = K * L := by rw [hK]; ring
  let u : ℕ → ℝ := fun m => ρ * 2^m
  have hu0 : ∀ m, 0 < u m := fun m => mul_pos hρ0 (by positivity)
  let sh : ℝ → ℝ → ℝ → ℝ := fun w r v => if w/2 < r ∧ r ≤ w ∧ v ≤ 1 then 1 else 0
  let cu : ℝ → ℝ → ℝ → ℝ := fun w r v => if r ≤ w ∧ v ≤ 1 then 1 else 0
  let fm : ℝ → ℝ → ℝ := fun r v => if 1 < v then stressMu r ^ 2 else 0
  let X : ℕ → Fin n → ℝ → ℝ := fun m i t => (slowShellCount a t (u m) i : ℝ) * (slowCount a t (u m) i : ℝ)
  have hsh : ∀ m i t, (slowShellCount a t (u m) i : ℝ) = ∑ j ∈ univ.filter (fun j => i ≠ j), sh (u m) (relR a t i j) ‖relV a t i j‖ := by
    intro m i t
    unfold slowShellCount
    rw [Finset.sum_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : i ≠ j
    · simp only [sh, if_pos h]
      exact if_congr (and_iff_right h) rfl rfl
    · simp [h]
  have hcu : ∀ m i t, (slowCount a t (u m) i : ℝ) = ∑ j ∈ univ.filter (fun j => i ≠ j), cu (u m) (relR a t i j) ‖relV a t i j‖ := by
    intro m i t
    unfold slowCount
    rw [Finset.sum_filter, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases h : i ≠ j
    · simp only [cu, if_pos h]
      exact if_congr (and_iff_right h) rfl rfl
    · simp [h]
  have hmeas1 : ∀ w : ℝ, Measurable (fun z : ℝ × ℝ => sh w z.1 z.2) := by
    intro w
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const))
  have hmeas2 : ∀ w : ℝ, Measurable (fun z : ℝ × ℝ => cu w z.1 z.2) := by
    intro w
    refine Measurable.ite ?_ measurable_const measurable_const
    exact (measurableSet_le measurable_fst measurable_const).inter (measurableSet_le measurable_snd measurable_const)
  have hmeas3 : Measurable (fun z : ℝ × ℝ => fm z.1 z.2) := by
    refine Measurable.ite (measurableSet_lt measurable_const measurable_snd) ?_ measurable_const
    have : Measurable stressMu := by
      unfold stressMu
      exact ((measurable_const.add (((smoothSwitch_continuous.comp (continuous_id.sub continuous_const)).mul
        (continuous_id.sub continuous_const)).measurable)).inv)
    exact (this.comp measurable_fst).pow_const 2
  have hfmB : ∀ r v, 0 ≤ r → |fm r v| ≤ 1 := by
    intro r v hr
    simp only [fm]
    split_ifs
    · have h := smoothSwitch_mem_Icc (r - 1)
      have h2 : 1 ≤ 1 + smoothSwitch (r - 1) * (r - 1) := by
        rcases le_total r 1 with h1 | h1
        · have : smoothSwitch (r - 1) = 0 := by unfold smoothSwitch; rw [if_pos (by linarith)]
          rw [this]; norm_num
        · have := mul_nonneg h.1 (show (0:ℝ) ≤ r - 1 by linarith)
          linarith
      have h3 : stressMu r ≤ 1 := by unfold stressMu; exact inv_le_one_of_one_le₀ h2
      have h4 : 0 ≤ stressMu r := le_trans (by positivity) (wk_mu_le_stressMu hr)
      rw [abs_of_nonneg (sq_nonneg _)]
      exact pow_le_one₀ h4 h3
    · simp
  have hfi : ∀ i j, IntegrableOn (fun t => fm (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) := fun i j =>
    wk_int_pair ha.continuous_x ha.continuous_v fm hmeas3 1 hfmB i j
  have hXint : ∀ m i, IntegrableOn (X m i) (Icc 0 p.T) := by
    intro m i
    have h : X m i = fun t => ∑ j ∈ univ.filter (fun j => i ≠ j), ∑ l ∈ univ.filter (fun j => i ≠ j),
        sh (u m) (relR a t i j) ‖relV a t i j‖ * cu (u m) (relR a t i l) ‖relV a t i l‖ := by
      funext t
      simp only [X, hsh, hcu, Finset.sum_mul_sum]
    rw [h]
    refine integrable_finsetSum _ (fun j _ => integrable_finsetSum _ (fun l _ => ?_))
    have h1 := wk_int_pair ha.continuous_x ha.continuous_v (sh (u m)) (hmeas1 _) 1 (fun r v _ => by
      simp only [sh]; split_ifs <;> simp) i j
    have h2 := wk_int_pair ha.continuous_x ha.continuous_v (cu (u m)) (hmeas2 _) 1 (fun r v _ => by
      simp only [cu]; split_ifs <;> simp) i l
    refine h1.mul_bdd (c := 1) h2.aestronglyMeasurable (Filter.Eventually.of_forall (fun t => ?_))
    simp only [cu]; split_ifs <;> simp
  -- pointwise bound
  set G : ℝ → ℝ := fun t => 2 * (p.k:ℝ) * (∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) +
    8 * ((M:ℝ) + 1) * ∑ m ∈ Finset.range (M+1), (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t with hG
  have hpt : ∀ t ∈ Icc 0 p.T, ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
      (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2 ≤ G t := by
    intro t ht
    have hrow : ∀ i, (∑ j ∈ univ.filter (fun j => i ≠ j), (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2 ≤
        2 * (p.k:ℝ) * (∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) +
        8 * ((M:ℝ) + 1) * ∑ m ∈ Finset.range (M+1), (1 + u m)⁻¹ ^ 2 * X m i t := by
      intro i
      set S := univ.filter (fun j : Fin n => i ≠ j) with hS
      set g1 : Fin n → ℝ := fun j => if 1 < ‖relV a t i j‖ then stressMu (relR a t i j) else 0 with hg1
      set g2 : ℕ → ℝ := fun m => (slowShellCount a t (u m) i : ℝ) * (1 + u m / 2)⁻¹ with hg2
      have hr0 : ∀ j, 0 ≤ relR a t i j := fun j => norm_nonneg _
      have hbound : (∑ j ∈ S, (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ≤
          (∑ j ∈ S, g1 j) + ∑ m ∈ Finset.range (M+1), g2 m := by
        have h2 : ∑ m ∈ Finset.range (M+1), g2 m = ∑ j ∈ S, ∑ m ∈ Finset.range (M+1),
            sh (u m) (relR a t i j) ‖relV a t i j‖ * (1 + u m / 2)⁻¹ := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun m _ => ?_)
          rw [hg2]
          dsimp only
          rw [hsh, Finset.sum_mul]
        rw [h2, ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum (fun j hj => ?_)
        have hnn : ∀ m ∈ Finset.range (M+1), 0 ≤ sh (u m) (relR a t i j) ‖relV a t i j‖ * (1 + u m / 2)⁻¹ := by
          intro m _
          have := hu0 m
          refine mul_nonneg ?_ (by positivity)
          simp only [sh]; split_ifs <;> norm_num
        have hg10 : 0 ≤ g1 j := by
          simp only [hg1]; split_ifs
          · exact le_trans (by have := hr0 j; positivity) (wk_mu_le_stressMu (hr0 j))
          · exact le_rfl
        split_ifs with hρr
        swap
        · exact add_nonneg hg10 (Finset.sum_nonneg hnn)
        by_cases hv : 1 < ‖relV a t i j‖
        · have : (1 + relR a t i j)⁻¹ ≤ g1 j := by
            simp only [hg1, if_pos hv]; exact wk_mu_le_stressMu (hr0 j)
          exact this.trans (le_add_of_nonneg_right (Finset.sum_nonneg hnn))
        · have hrmax : relR a t i j ≤ u M := by
            have h := ha.polyBound t ht i j
            rw [hpD] at h
            have : relR a t i j ≤ (p.N:ℝ)^D := by
              have := norm_nonneg (a.v t i)
              linarith
            exact this.trans hMpow
          have hex : ∃ m, relR a t i j ≤ u m := ⟨M, hrmax⟩
          set m₀ := Nat.find hex with hm₀
          have hm₀M : m₀ ≤ M := Nat.find_min' hex hrmax
          have hup : relR a t i j ≤ u m₀ := Nat.find_spec hex
          have hlow : u m₀ / 2 < relR a t i j := by
            rcases Nat.eq_zero_or_pos m₀ with h0 | h0
            · have : u m₀ = ρ := by rw [h0]; simp [u]
              rw [this]; linarith
            · have h1 := Nat.find_min hex (show m₀ - 1 < Nat.find hex by omega)
              have h2 : u m₀ = 2 * u (m₀ - 1) := by
                have : u m₀ = u (m₀ - 1 + 1) := by congr 1; omega
                rw [this]; simp only [u]; ring
              rw [h2]; linarith [not_le.1 h1]
          have h1 : (1 + relR a t i j)⁻¹ ≤ sh (u m₀) (relR a t i j) ‖relV a t i j‖ * (1 + u m₀ / 2)⁻¹ := by
            simp only [sh, if_pos (And.intro hlow (And.intro hup (not_lt.1 hv))), one_mul]
            have := hu0 m₀
            exact inv_anti₀ (by positivity) (by linarith)
          refine (h1.trans (Finset.single_le_sum hnn (Finset.mem_range.2 (by omega)))).trans ?_
          exact le_add_of_nonneg_left hg10
      have hL0' : 0 ≤ ∑ j ∈ S, (if ρ ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0) :=
        Finset.sum_nonneg (fun j _ => by split_ifs <;> first | exact le_rfl | (have := hr0 j; positivity))
      have hfastsq : (∑ j ∈ S, g1 j)^2 ≤ (p.k:ℝ) * ∑ j ∈ S, fm (relR a t i j) ‖relV a t i j‖ := by
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        have e : ∑ j ∈ S, g1 j ^ 2 = ∑ j ∈ S, fm (relR a t i j) ‖relV a t i j‖ := by
          refine Finset.sum_congr rfl (fun j _ => ?_)
          simp only [hg1, fm]; split_ifs <;> simp
        rw [e]
        refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg (fun j _ => ?_))
        · exact_mod_cast ((Finset.card_le_univ S).trans (by simpa using ha.count))
        · simp only [fm]; split_ifs <;> positivity
      have hslowsq : (∑ m ∈ Finset.range (M+1), g2 m)^2 ≤ ((M:ℝ)+1) * ∑ m ∈ Finset.range (M+1), 4 * ((1 + u m)⁻¹ ^ 2 * X m i t) := by
        refine sq_sum_le_card_mul_sum_sq.trans ?_
        rw [Finset.card_range]
        push_cast
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m _ => ?_)) (by positivity)
        have hum := hu0 m
        have hab : slowShellCount a t (u m) i ≤ slowCount a t (u m) i := by
          unfold slowShellCount slowCount
          refine Finset.card_le_card (fun j hj => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1, hj.2.2.1, hj.2.2.2⟩
        have hab' : (slowShellCount a t (u m) i : ℝ) ≤ (slowCount a t (u m) i : ℝ) := by exact_mod_cast hab
        have h1 : (1 + u m / 2)⁻¹ ≤ 2 * (1 + u m)⁻¹ := by
          rw [show 2 * (1 + u m)⁻¹ = ((1 + u m)/2)⁻¹ by rw [inv_div]; ring]
          exact inv_anti₀ (by positivity) (by linarith)
        have h2 : (1 + u m / 2)⁻¹ ^ 2 ≤ 4 * (1 + u m)⁻¹ ^ 2 := by
          refine (pow_le_pow_left₀ (by positivity) h1 2).trans_eq ?_
          ring
        have ha0 : (0:ℝ) ≤ slowShellCount a t (u m) i := Nat.cast_nonneg _
        calc g2 m ^ 2 = (slowShellCount a t (u m) i : ℝ) * (slowShellCount a t (u m) i : ℝ) * (1 + u m / 2)⁻¹ ^ 2 := by
              simp only [hg2]; ring
          _ ≤ (slowShellCount a t (u m) i : ℝ) * (slowCount a t (u m) i : ℝ) * (4 * (1 + u m)⁻¹ ^ 2) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hab' ha0) h2 (by positivity) (by positivity)
          _ = 4 * ((1 + u m)⁻¹ ^ 2 * X m i t) := by simp only [X]; ring
      have htot := pow_le_pow_left₀ hL0' hbound 2
      have h2ab : ((∑ j ∈ S, g1 j) + ∑ m ∈ Finset.range (M+1), g2 m)^2 ≤
          2 * (∑ j ∈ S, g1 j)^2 + 2 * (∑ m ∈ Finset.range (M+1), g2 m)^2 := by
        nlinarith [sq_nonneg ((∑ j ∈ S, g1 j) - ∑ m ∈ Finset.range (M+1), g2 m)]
      refine (htot.trans h2ab).trans ?_
      rw [← Finset.mul_sum] at hslowsq
      nlinarith
    refine (Finset.sum_le_sum (fun i _ => hrow i)).trans (le_of_eq ?_)
    rw [hG]
    dsimp only
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm (s := univ) (t := Finset.range (M+1))]
    congr 2
    exact Finset.sum_congr rfl (fun m _ => by rw [Finset.mul_sum])
  -- integration
  have hFint : IntegrableOn (fun t => ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) (Icc 0 p.T) :=
    integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hfi i j))
  have hSint : ∀ m, IntegrableOn (fun t => ∑ i, X m i t) (Icc 0 p.T) := fun m =>
    integrable_finsetSum _ (fun i _ => hXint m i)
  have hGint : IntegrableOn G (Icc 0 p.T) := by
    refine (hFint.const_mul _).add (Integrable.const_mul ?_ _)
    exact integrable_finsetSum _ (fun m _ => (hSint m).const_mul _)
  have hmono := integral_mono_of_nonneg (μ := volume.restrict (Icc 0 p.T))
    (Filter.Eventually.of_forall (fun t => Finset.sum_nonneg (fun i _ => sq_nonneg _))) hGint
    ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hpt))
  refine hmono.trans ?_
  have hfastI : (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) ≤
      2 * (Cf * stressJReal p a p.T ^ 2) := by
    have e : ∀ t, (∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) =
        2 * ∑ i, ∑ j ∈ Finset.Ioi i, fm (relR a t i j) ‖relV a t i j‖ := by
      intro t
      refine wk_sum_symm _ (fun i j => ?_)
      have e1 : relR a t i j = relR a t j i := norm_sub_rev _ _
      have e2 : ‖relV a t i j‖ = ‖relV a t j i‖ := norm_sub_rev _ _
      rw [e1, e2]
    rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hfast p a ha p.T hTmem hJ).2.2 (by norm_num)
  have hslowI : ∀ m, (∫ t in Icc 0 p.T, (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t) ≤
      ProfileFamily.Cg * L ^ (18/sigma) * Cm * stressJReal p a p.T ^ 2 / p.lam := by
    intro m
    have hum := hu0 m
    have h := hmix p a hpσ ha p.T hTmem hJ (u m) hum
    have hI0 : 0 ≤ ∫ t in Icc 0 p.T, ∑ i, X m i t :=
      setIntegral_nonneg measurableSet_Icc (fun t _ => Finset.sum_nonneg (fun i _ => by simp only [X]; positivity))
    have hσ1 : p.sigma < 1 := by rw [hpσ]; linarith
    have hσ0 : 0 < p.sigma := by rw [hpσ]; exact hσ
    have henv := env_le_dimForce hσ0 hσ1 hlam.le hum
    have hmin : ρ * (1 + u m)⁻¹ ^ 2 ≤ min (u m ^ (1 - p.sigma)) (u m ^ (-2 : ℝ)) := by
      have hmu1 : (1 + u m)⁻¹ ^ 2 ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (by linarith))
      refine le_min ?_ ?_
      · have h1 : ρ ≤ u m ^ (1 - p.sigma) := by
          have hρu : ρ ≤ u m := le_mul_of_one_le_right hρ0.le (one_le_pow₀ (by norm_num))
          have h2 : ρ ≤ ρ ^ (1 - p.sigma) := by
            have := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1 (show 1 - p.sigma ≤ 1 by linarith)
            rwa [Real.rpow_one] at this
          exact h2.trans (Real.rpow_le_rpow hρ0.le hρu (by linarith))
        calc ρ * (1 + u m)⁻¹ ^ 2 ≤ ρ * 1 := mul_le_mul_of_nonneg_left hmu1 hρ0.le
          _ ≤ _ := by rw [mul_one]; exact h1
      · have h1 : (1 + u m)⁻¹ ^ 2 ≤ u m ^ (-2 : ℝ) := by
          rw [Real.rpow_neg hum.le, Real.rpow_two, inv_pow]
          exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hum.le (by linarith) 2)
        calc ρ * (1 + u m)⁻¹ ^ 2 ≤ 1 * u m ^ (-2 : ℝ) := mul_le_mul hρ1 h1 (by positivity) zero_le_one
          _ = _ := one_mul _
    have hmu : (1 + u m)⁻¹ ^ 2 * p.lam ≤ ProfileFamily.Cg * ρ⁻¹ * dimForce p (u m) := by
      have h1 : (ProfileFamily.Cg)⁻¹ * (p.lam * (ρ * (1 + u m)⁻¹ ^ 2)) ≤ dimForce p (u m) :=
        le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmin hlam.le) (inv_nonneg.2 hCg.le)) henv
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hCg.le (inv_nonneg.2 hρ0.le))
      refine le_trans (le_of_eq ?_) h2
      field_simp
    rw [integral_const_mul, le_div_iff₀ hlam, ← hρinv]
    calc (1 + u m)⁻¹ ^ 2 * (∫ t in Icc 0 p.T, ∑ i, X m i t) * p.lam
        = ((1 + u m)⁻¹ ^ 2 * p.lam) * ∫ t in Icc 0 p.T, ∑ i, X m i t := by ring
      _ ≤ (ProfileFamily.Cg * ρ⁻¹ * dimForce p (u m)) * ∫ t in Icc 0 p.T, ∑ i, X m i t :=
          mul_le_mul_of_nonneg_right hmu hI0
      _ = ProfileFamily.Cg * ρ⁻¹ * (dimForce p (u m) * ∫ t in Icc 0 p.T, ∑ i, X m i t) := by ring
      _ ≤ ProfileFamily.Cg * ρ⁻¹ * (Cm * stressJReal p a p.T ^ 2) :=
          mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by ring
  have hIG : (∫ t in Icc 0 p.T, G t) = 2 * (p.k:ℝ) * (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) +
      8 * ((M:ℝ) + 1) * ∑ m ∈ Finset.range (M+1), ∫ t in Icc 0 p.T, (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t := by
    have h2 : IntegrableOn (fun t => ∑ m ∈ Finset.range (M+1), (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t) (Icc 0 p.T) :=
      integrable_finsetSum _ (fun m _ => (hSint m).const_mul _)
    rw [hG]
    rw [integral_add (hFint.const_mul _) (h2.const_mul _), integral_const_mul (2 * (p.k:ℝ)), integral_const_mul (8 * ((M:ℝ) + 1))]
    congr 2
    exact integral_finsetSum _ (fun m _ => (hSint m).const_mul _)
  rw [hIG]
  set Y := ProfileFamily.Cg * L ^ (18/sigma) * Cm * stressJReal p a p.T ^ 2 / p.lam with hY
  have hY0 : 0 ≤ Y := by positivity
  have hLpow : L ^ (18/sigma + 2) = L ^ (18/sigma) * L^2 := by
    rw [Real.rpow_add hL0, Real.rpow_two]
  have hA : (1:ℝ) ≤ L ^ (18/sigma + 2) := Real.one_le_rpow hL1 (by positivity)
  have hfirst : 2 * (p.k:ℝ) * (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) ≤
      (4 * Cf * Cj^2 * Cj) * L ^ (18/sigma + 2) * (p.k:ℝ)^2 / p.lam := by
    have h1 : (p.k:ℝ)^3 ≤ (p.k:ℝ)^2 / p.lam := by
      rw [le_div_iff₀ hlam]
      calc (p.k:ℝ)^3 * p.lam = (p.k:ℝ)^2 * ((p.k:ℝ) * p.lam) := by ring
        _ ≤ (p.k:ℝ)^2 * 1 := mul_le_mul_of_nonneg_left hklam (sq_nonneg _)
        _ = _ := mul_one _
    -- `k J² ≤ Cj² k³`
    have h2 : 2 * (p.k:ℝ) * (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), fm (relR a t i j) ‖relV a t i j‖) ≤
        4 * Cf * Cj^2 * (p.k:ℝ)^3 := by
      refine (mul_le_mul_of_nonneg_left (hfastI.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hJsq hCf.le)
        (by norm_num))) (by positivity)).trans_eq ?_
      ring
    have h3 : 4 * Cf * Cj^2 * (p.k:ℝ)^3 ≤ 4 * Cf * Cj^2 * ((p.k:ℝ)^2 / p.lam) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    have h4 : (p.k:ℝ)^2 / p.lam ≤ Cj * (L ^ (18/sigma + 2) * ((p.k:ℝ)^2 / p.lam)) := by
      have hJ1 : (p.k:ℝ) ≤ stressJReal p a p.T := by
        unfold stressJReal
        have := ENNReal.toReal_mono hJ.ne (show (p.k:ℝ≥0∞) ≤ stressJ p a p.T from le_self_add)
        simpa using this
      have hCj1 : 1 ≤ Cj := by
        have : 1 * (p.k:ℝ) ≤ Cj * p.k := by rw [one_mul]; exact hJ1.trans hJk
        exact le_of_mul_le_mul_right this hk0
      calc (p.k:ℝ)^2 / p.lam = 1 * (1 * ((p.k:ℝ)^2 / p.lam)) := by ring
        _ ≤ Cj * (L ^ (18/sigma + 2) * ((p.k:ℝ)^2 / p.lam)) :=
            mul_le_mul hCj1 (mul_le_mul_of_nonneg_right hA (by positivity)) (by positivity) hCj.le
    refine h2.trans (h3.trans ((mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_))
    ring
  have hsecond : 8 * ((M:ℝ) + 1) * (∑ m ∈ Finset.range (M+1), ∫ t in Icc 0 p.T, (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t) ≤
      (8 * K^2 * ProfileFamily.Cg * Cm * Cj^2) * L ^ (18/sigma + 2) * (p.k:ℝ)^2 / p.lam := by
    have h1 : (∑ m ∈ Finset.range (M+1), ∫ t in Icc 0 p.T, (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t) ≤ ((M:ℝ)+1) * Y := by
      refine (Finset.sum_le_sum (fun m _ => hslowI m)).trans_eq ?_
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; rfl
    have h2 : Y ≤ ProfileFamily.Cg * L ^ (18/sigma) * Cm * (Cj^2 * (p.k:ℝ)^2) / p.lam :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJsq (by positivity)) hlam.le
    have h3 : ((M:ℝ)+1)^2 ≤ (K * L)^2 := pow_le_pow_left₀ (by positivity) hMle 2
    calc 8 * ((M:ℝ) + 1) * (∑ m ∈ Finset.range (M+1), ∫ t in Icc 0 p.T, (1 + u m)⁻¹ ^ 2 * ∑ i, X m i t)
        ≤ 8 * ((M:ℝ) + 1) * (((M:ℝ)+1) * Y) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 8 * ((M:ℝ)+1)^2 * Y := by ring
      _ ≤ 8 * (K*L)^2 * (ProfileFamily.Cg * L ^ (18/sigma) * Cm * (Cj^2 * (p.k:ℝ)^2) / p.lam) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 (by norm_num)) h2 hY0 (by positivity)
      _ = _ := by rw [hLpow]; ring
  refine (add_le_add hfirst hsecond).trans_eq ?_
  ring

end ChaosF.Proofs
