module

public import ChaosF.Section3.Proofs.MxLineT
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Part F, Section 3: line test of `mixed_impulse`, file A (prefix `mx_ln_`, `mx_ga_`)

Notation: for `v ≠ 0`, `N v = ‖v‖⁻¹ • v`, `σ x v = ⟪x, N v⟫`, `p x v = x − σ • N v`.
`mx_ga U hh B' s2 x v` is the line profile. -/

@[expose] public section
namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology

/-- `N v = v / ‖v‖` (junk value `0` at `v = 0`). -/
noncomputable def mx_N (v : Pos) : Pos := ‖v‖⁻¹ • v

/-- `σ(x,v) = ⟪x, N v⟫`. -/
noncomputable def mx_sig (x v : Pos) : ℝ := inner ℝ x (mx_N v)

/-- `p(x,v) = x − σ N v`. -/
noncomputable def mx_p (x v : Pos) : Pos := x - mx_sig x v • mx_N v

/-- The line profile `ga(x,v) = −(s2/U) r(‖v‖²/U²) h(‖p‖²/(50B')²) t1(σ/hh) t2(σ/B')`. -/
noncomputable def mx_ga (U hh B' s2 : ℝ) (x v : Pos) : ℝ :=
  -(s2 / U) * mx_r (‖v‖ ^ 2 / U ^ 2) * mx_h (‖mx_p x v‖ ^ 2 / (50 * B') ^ 2) *
    mx_t1 (mx_sig x v / hh) * mx_t2 (mx_sig x v / B')

lemma mx_N_contDiffAt {v : Pos} (hv : v ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) mx_N v := by
  unfold mx_N
  exact (((contDiff_id.contDiffAt (x := v)).norm ℝ hv).inv (norm_ne_zero_iff.2 hv)).smul
    contDiff_id.contDiffAt

lemma mx_N_smul_pos {c : ℝ} (hc : 0 < c) (v : Pos) : mx_N (c • v) = mx_N v := by
  unfold mx_N
  rw [norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  rw [mul_inv, show c⁻¹ * ‖v‖⁻¹ * c = ‖v‖⁻¹ * (c⁻¹ * c) by ring, inv_mul_cancel₀ hc.ne', mul_one]

lemma mx_N_norm {v : Pos} (hv : v ≠ 0) : ‖mx_N v‖ = 1 := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  simp [mx_N, norm_smul, hn]

/-- (l1) `N` has derivatives of order `≤ 3` bounded by `C ‖v‖^(-m)` on `v ≠ 0`. -/
theorem mx_ln_N_bound : ∃ C : ℝ, ∀ m : ℕ, m ≤ 3 → ∀ v : Pos, v ≠ 0 →
    ‖iteratedFDeriv ℝ m mx_N v‖ ≤ C * (‖v‖ ^ m)⁻¹ := by
  have hΩ : IsOpen {w : Pos | w ≠ 0} := isOpen_ne
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) mx_N {w : Pos | w ≠ 0} :=
    fun w hw => (mx_N_contDiffAt hw).contDiffWithinAt
  have hsph : ∀ m : ℕ, ∃ K : ℝ, ∀ u : Pos, ‖u‖ = 1 → ‖iteratedFDeriv ℝ m mx_N u‖ ≤ K := by
    intro m
    have hsub : Metric.sphere (0 : Pos) 1 ⊆ {w : Pos | w ≠ 0} := by
      intro u hu hu0
      rw [mem_sphere_zero_iff_norm, hu0, norm_zero] at hu
      norm_num at hu
    have hc : ContinuousOn (fun u : Pos => ‖iteratedFDeriv ℝ m mx_N u‖) (Metric.sphere (0 : Pos) 1) :=
      ContinuousOn.norm ((ContinuousOn.continuousOn_iteratedFDeriv hdiff hΩ
        (by exact_mod_cast le_top)).mono hsub)
    obtain ⟨K, hK⟩ := (isCompact_sphere (0 : Pos) 1).exists_bound_of_continuousOn hc
    exact ⟨K, fun u hu => by have := hK u (mem_sphere_zero_iff_norm.2 hu); rwa [norm_norm] at this⟩
  choose K hK using hsph
  refine ⟨∑ i ∈ Finset.range 4, |K i|, fun m hm v hv => ?_⟩
  have hv' : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  set c : ℝ := ‖v‖⁻¹ with hcdef
  have hcpos : 0 < c := inv_pos.2 hvpos
  let L : Pos ≃L[ℝ] Pos := (LinearEquiv.smulOfNeZero ℝ Pos c hcpos.ne').toContinuousLinearEquiv
  have hL : ∀ w : Pos, L w = c • w := fun w => rfl
  have hNL : mx_N ∘ L = mx_N := funext fun w => by
    simp only [Function.comp, hL]; exact mx_N_smul_pos hcpos w
  have hLv : L v ∈ {w : Pos | w ≠ 0} := by
    rw [Set.mem_setOf_eq, hL]; exact smul_ne_zero hcpos.ne' hv
  have hLvn : ‖L v‖ = 1 := by
    rw [hL, norm_smul, Real.norm_of_nonneg hcpos.le, hcdef, inv_mul_cancel₀ hv']
  have hE := ContinuousLinearEquiv.iteratedFDerivWithin_comp_right (𝕜 := ℝ) L mx_N
    hΩ.uniqueDiffOn hLv m
  rw [hNL] at hE
  have e1 : iteratedFDerivWithin ℝ m mx_N (L ⁻¹' {w : Pos | w ≠ 0}) v =
      iteratedFDeriv ℝ m mx_N v :=
    iteratedFDerivWithin_of_isOpen m (hΩ.preimage L.continuous) hLv
  have e2 : iteratedFDerivWithin ℝ m mx_N {w : Pos | w ≠ 0} (L v) =
      iteratedFDeriv ℝ m mx_N (L v) := iteratedFDerivWithin_of_isOpen m hΩ hLv
  rw [e1, e2] at hE
  have hnorm : ‖iteratedFDeriv ℝ m mx_N v‖ ≤ ‖iteratedFDeriv ℝ m mx_N (L v)‖ * c ^ m := by
    rw [hE]
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact ContinuousLinearMap.opNorm_le_bound _ hcpos.le
      (fun w => by simp [hL, norm_smul, abs_of_pos hcpos])
  have hKm : ‖iteratedFDeriv ℝ m mx_N (L v)‖ ≤ ∑ i ∈ Finset.range 4, |K i| :=
    (hK m (L v) hLvn).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun i => |K i|) (fun i _ => abs_nonneg _)
        (Finset.mem_range.2 (by omega))))
  calc ‖iteratedFDeriv ℝ m mx_N v‖ ≤ ‖iteratedFDeriv ℝ m mx_N (L v)‖ * c ^ m := hnorm
    _ ≤ (∑ i ∈ Finset.range 4, |K i|) * c ^ m :=
        mul_le_mul_of_nonneg_right hKm (pow_nonneg hcpos.le m)
    _ = (∑ i ∈ Finset.range 4, |K i|) * (‖v‖ ^ m)⁻¹ := by rw [hcdef, inv_pow]

/-- (l2) `σ` and `p` have `v`-derivatives of order `≤ 3` bounded by `C ‖x‖ ‖v‖^(-m)`. -/
theorem mx_ln_sp_bound : ∃ C : ℝ, ∀ (x v : Pos), v ≠ 0 → ∀ m : ℕ, m ≤ 3 →
    ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_sig x v') v‖ ≤ C * ‖x‖ * (‖v‖ ^ m)⁻¹ ∧
    ‖iteratedFDeriv ℝ m (fun v' : Pos => mx_p x v') v‖ ≤ C * ‖x‖ * (‖v‖ ^ m)⁻¹ := by
  obtain ⟨CN, hCN⟩ := mx_ln_N_bound
  set K : ℝ := |CN| with hKdef
  have hK0 : 0 ≤ K := abs_nonneg _
  refine ⟨2 + K + 8 * K * K, fun x v hv m hm => ?_⟩
  have hΩ : IsOpen {w : Pos | w ≠ 0} := isOpen_ne
  have hvΩ : v ∈ {w : Pos | w ≠ 0} := hv
  have hdiff : ContDiffOn ℝ (⊤ : ℕ∞) mx_N {w : Pos | w ≠ 0} :=
    fun w hw => (mx_N_contDiffAt hw).contDiffWithinAt
  have hσdiff : ContDiffOn ℝ (⊤ : ℕ∞) (fun w : Pos => mx_sig x w) {w : Pos | w ≠ 0} :=
    (innerSL ℝ x).contDiff.comp_contDiffOn hdiff
  have hvpos : 0 < ‖v‖ := norm_pos_iff.2 hv
  have hNb : ∀ j, j ≤ 3 → ‖iteratedFDeriv ℝ j mx_N v‖ ≤ K * (‖v‖ ^ j)⁻¹ := fun j hj =>
    (hCN j hj v hv).trans (mul_le_mul_of_nonneg_right (le_abs_self CN) (by positivity))
  have hσb : ∀ j, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun w : Pos => mx_sig x w) v‖ ≤
      K * ‖x‖ * (‖v‖ ^ j)⁻¹ := by
    intro j hj
    rw [show (fun w : Pos => mx_sig x w) = (innerSL ℝ x) ∘ mx_N from
      funext fun w => by simp [mx_sig]]
    refine (ContinuousLinearMap.norm_iteratedFDeriv_comp_left (innerSL ℝ x)
      (mx_N_contDiffAt hv) (by exact_mod_cast le_top)).trans ?_
    rw [innerSL_apply_norm]
    have := mul_le_mul_of_nonneg_left (hNb j hj) (norm_nonneg x)
    linarith
  have hσW : ∀ i : ℕ, iteratedFDerivWithin ℝ i (fun w : Pos => mx_sig x w) {w : Pos | w ≠ 0} v =
      iteratedFDeriv ℝ i (fun w : Pos => mx_sig x w) v :=
    fun i => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun w : Pos => mx_sig x w) i hΩ hvΩ
  have hNW : ∀ i : ℕ, iteratedFDerivWithin ℝ i mx_N {w : Pos | w ≠ 0} v =
      iteratedFDeriv ℝ i mx_N v :=
    fun i => iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := mx_N) i hΩ hvΩ
  have hFb : ∀ j, j ≤ 3 → ‖iteratedFDeriv ℝ j (fun w : Pos => mx_sig x w • mx_N w) v‖ ≤
      8 * K * K * ‖x‖ * (‖v‖ ^ j)⁻¹ := by
    intro j hj
    have hW := norm_iteratedFDerivWithin_smul_le (𝕜 := ℝ) hσdiff hdiff hΩ.uniqueDiffOn hvΩ
      (n := j) (by exact_mod_cast le_top)
    have eF := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun w : Pos => mx_sig x w • mx_N w) j hΩ hvΩ
    rw [eF] at hW
    simp only [hσW, hNW] at hW
    have hsum : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) = 2 ^ j := by
      exact_mod_cast Nat.sum_range_choose j
    have h8 : (2 : ℝ) ^ j ≤ 8 := by interval_cases j <;> norm_num
    have hterm : ∀ i ∈ Finset.range (j + 1),
        (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : Pos => mx_sig x w) v‖ *
          ‖iteratedFDeriv ℝ (j - i) mx_N v‖ ≤ (j.choose i : ℝ) * (K * K * ‖x‖ * (‖v‖ ^ j)⁻¹) := by
      intro i hi
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      have hab : (‖v‖ ^ i)⁻¹ * (‖v‖ ^ (j - i))⁻¹ = (‖v‖ ^ j)⁻¹ := by
        rw [← mul_inv, ← pow_add, Nat.add_sub_cancel' hij]
      have h1 := mul_le_mul (hσb i (by omega)) (hNb (j - i) (by omega))
        (norm_nonneg _) (by positivity)
      have hc : (0 : ℝ) ≤ j.choose i := by positivity
      calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun w : Pos => mx_sig x w) v‖ *
            ‖iteratedFDeriv ℝ (j - i) mx_N v‖
          ≤ (j.choose i : ℝ) * ((K * ‖x‖ * (‖v‖ ^ i)⁻¹) * (K * (‖v‖ ^ (j - i))⁻¹)) :=
            by have := mul_le_mul_of_nonneg_left h1 hc; simp only [mul_assoc] at this ⊢; exact this
        _ = (j.choose i : ℝ) * (K * K * ‖x‖ * (‖v‖ ^ j)⁻¹) := by
            rw [← hab]; ring
    calc ‖iteratedFDeriv ℝ j (fun w : Pos => mx_sig x w • mx_N w) v‖
        ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) *
            ‖iteratedFDeriv ℝ i (fun w : Pos => mx_sig x w) v‖ *
            ‖iteratedFDeriv ℝ (j - i) mx_N v‖ := hW
      _ ≤ ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * (K * K * ‖x‖ * (‖v‖ ^ j)⁻¹) :=
          Finset.sum_le_sum hterm
      _ = 2 ^ j * (K * K * ‖x‖ * (‖v‖ ^ j)⁻¹) := by rw [← Finset.sum_mul, hsum]
      _ ≤ 8 * K * K * ‖x‖ * (‖v‖ ^ j)⁻¹ := by
          have hnn : 0 ≤ K * K * ‖x‖ * (‖v‖ ^ j)⁻¹ := by positivity
          nlinarith
  have hpt : 0 ≤ ‖x‖ * (‖v‖ ^ m)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · have := hσb m hm
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + 8 * K * K) hpt]
  · rcases Nat.eq_zero_or_pos m with h0 | h1
    · subst h0
      rw [norm_iteratedFDeriv_zero]
      have h2 : ‖mx_sig x v‖ ≤ K * ‖x‖ := by
        have := hσb 0 (Nat.zero_le _)
        simp only [norm_iteratedFDeriv_zero, pow_zero, inv_one, mul_one] at this
        exact (Real.norm_eq_abs _).symm ▸ this
      have h3 : ‖mx_p x v‖ ≤ ‖x‖ + ‖mx_sig x v • mx_N v‖ := by
        unfold mx_p; exact norm_sub_le _ _
      rw [norm_smul, mx_N_norm hv, mul_one] at h3
      simp only [pow_zero, inv_one, mul_one]
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + 8 * K * K) (norm_nonneg x)]
    · have hfun2 : (fun w : Pos => mx_p x w) =
          -(fun w : Pos => mx_sig x w • mx_N w - x) := by
        funext w; simp [mx_p, neg_sub]
      rw [hfun2, iteratedFDeriv_neg_apply, iteratedFDeriv_sub_const_apply h1, norm_neg]
      have := hFb m hm
      nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 2 + K) hpt]

/-- (l4) joint smoothness of `mx_ga` in `(x,v)`. -/
theorem mx_ga_contDiff (U hh B' s2 : ℝ) (hU : 0 < U) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_ga U hh B' s2 q.1 q.2) := by
  rw [contDiff_iff_contDiffAt]
  rintro ⟨x0, v0⟩
  by_cases hv0 : v0 = 0
  · subst hv0
    have hopen : ∀ᶠ q : Pos × Pos in 𝓝 (x0, (0 : Pos)), ‖q.2‖ < U / 4 := by
      have hc : ContinuousAt (fun q : Pos × Pos => ‖q.2‖) (x0, 0) :=
        continuous_snd.norm.continuousAt
      exact hc.eventually_lt continuousAt_const
        (by show ‖(0 : Pos)‖ < U / 4; rw [norm_zero]; linarith)
    refine ContDiffAt.congr_of_eventuallyEq (f := fun _ => (0 : ℝ)) contDiffAt_const ?_
    filter_upwards [hopen] with q hq
    have hs : ‖q.2‖ ^ 2 / U ^ 2 ≤ 1 / 16 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg q.2]
    simp [mx_ga, mx_r_zero_of_le hs]
  · have h2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => q.2) (x0, v0) :=
      (contDiff_snd).contDiffAt
    have h1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => q.1) (x0, v0) :=
      (contDiff_fst).contDiffAt
    have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖q.2‖) (x0, v0) :=
      h2.norm ℝ hv0
    have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖q.2‖⁻¹) (x0, v0) :=
      hnorm.inv (norm_ne_zero_iff.2 hv0)
    have hN : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_N q.2) (x0, v0) :=
      hinv.smul h2
    have hsig : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_sig q.1 q.2) (x0, v0) :=
      h1.inner ℝ hN
    have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_p q.1 q.2) (x0, v0) :=
      h1.sub (hsig.smul hN)
    have hpn : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖mx_p q.1 q.2‖ ^ 2 / (50 * B') ^ 2)
        (x0, v0) := (hp.norm_sq ℝ).div_const _
    have hrr : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_r (‖q.2‖ ^ 2 / U ^ 2)) (x0, v0) :=
      mx_r_contDiff.contDiffAt.comp _ (((h2.norm_sq ℝ)).div_const _)
    have hh2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_t1 (mx_sig q.1 q.2 / hh)) (x0, v0) :=
      (mx_t1_contDiff.contDiffAt).comp _ (hsig.div_const _)
    have hb2 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_t2 (mx_sig q.1 q.2 / B')) (x0, v0) :=
      (mx_t2_contDiff.contDiffAt).comp _ (hsig.div_const _)
    have hh1 : ContDiffAt ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => mx_h (‖mx_p q.1 q.2‖ ^ 2 / (50 * B') ^ 2))
        (x0, v0) := (mx_h_contDiff.contDiffAt).comp _ hpn
    unfold mx_ga
    exact (((contDiffAt_const.mul hrr).mul hh1).mul hh2).mul hb2

lemma mx_r_ne {s : ℝ} (h : mx_r s ≠ 0) : 1 / 16 < s ∧ s < 16 := by
  unfold mx_r at h
  constructor
  · by_contra hc
    have h16 : mx_h (16 * s) = 1 := mx_h_one (by linarith [not_lt.1 hc])
    exact h (by rw [h16]; simp)
  · by_contra hc
    have h4 : mx_h (s / 4) = 0 := mx_h_zero (by linarith [not_lt.1 hc])
    exact h (by rw [h4]; simp)

lemma mx_h_ne {s : ℝ} (h : mx_h s ≠ 0) : s < 4 := by
  by_contra hc
  exact h (mx_h_zero (not_lt.1 hc))

lemma mx_t1_ne {s : ℝ} (h : mx_t1 s ≠ 0) : -2 < s := by
  by_contra hc
  exact h (Real.smoothTransition.zero_of_nonpos (by linarith [not_lt.1 hc]))

lemma mx_t2_ne {s : ℝ} (h : mx_t2 s ≠ 0) : s < 60 := by
  by_contra hc
  exact h (mx_t2_zero (not_lt.1 hc))

/-- (l5) support of `mx_ga` (pointwise). -/
theorem mx_ga_supp (U hh B' s2 : ℝ) (x v : Pos) (hU : 0 < U) (hB : 0 < B')
    (hhB : 1000 * B' ≤ hh) (hs : 0 ≤ s2) (hne : mx_ga U hh B' s2 x v ≠ 0) :
    U / 4 ≤ ‖v‖ ∧ ‖v‖ ≤ 4 * U ∧ ‖mx_p x v‖ ≤ 100 * B' ∧
      -2 * hh ≤ mx_sig x v ∧ mx_sig x v ≤ 60 * B' ∧ ‖x‖ ≤ 3 * hh := by
  have hA : mx_r (‖v‖ ^ 2 / U ^ 2) ≠ 0 := fun h => hne (by simp [mx_ga, h])
  have hB' : mx_h (‖mx_p x v‖ ^ 2 / (50 * B') ^ 2) ≠ 0 := fun h => hne (by simp [mx_ga, h])
  have hC : mx_t1 (mx_sig x v / hh) ≠ 0 := fun h => hne (by simp [mx_ga, h])
  have hD : mx_t2 (mx_sig x v / B') ≠ 0 := fun h => hne (by simp [mx_ga, h])
  have hh0 : 0 < hh := by linarith
  obtain ⟨r1, r2⟩ := mx_r_ne hA
  have hv1 : U ^ 2 / 16 < ‖v‖ ^ 2 := by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < U ^ 2)).1 r1
    linarith
  have hv2 : ‖v‖ ^ 2 < 16 * U ^ 2 := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < U ^ 2)).1 r2
    linarith
  have hvL : U / 4 ≤ ‖v‖ := by nlinarith [norm_nonneg v]
  have hvU : ‖v‖ ≤ 4 * U := by nlinarith [norm_nonneg v]
  have hvn : v ≠ 0 := by
    intro h; rw [h, norm_zero] at hvL; linarith
  have hp1 : ‖mx_p x v‖ ^ 2 / (50 * B') ^ 2 < 4 := mx_h_ne hB'
  have hp2 : ‖mx_p x v‖ ^ 2 < 4 * (50 * B') ^ 2 := by
    have := (div_lt_iff₀ (by positivity : (0:ℝ) < (50 * B') ^ 2)).1 hp1
    linarith
  have hpB : ‖mx_p x v‖ ≤ 100 * B' := by nlinarith [norm_nonneg (mx_p x v)]
  have hs1 : -2 < mx_sig x v / hh := mx_t1_ne hC
  have hs2 : mx_sig x v / B' < 60 := mx_t2_ne hD
  have hsL : -2 * hh < mx_sig x v := by
    have := (lt_div_iff₀ hh0).1 hs1
    linarith
  have hsU : mx_sig x v < 60 * B' := (div_lt_iff₀ hB).1 hs2
  have hxdec : x = mx_p x v + mx_sig x v • mx_N v := by simp [mx_p]
  have hxn : ‖x‖ ≤ ‖mx_p x v‖ + |mx_sig x v| := by
    calc ‖x‖ = ‖mx_p x v + mx_sig x v • mx_N v‖ := by rw [← hxdec]
      _ ≤ ‖mx_p x v‖ + ‖mx_sig x v • mx_N v‖ := norm_add_le _ _
      _ = ‖mx_p x v‖ + |mx_sig x v| := by rw [norm_smul, mx_N_norm hvn, mul_one, Real.norm_eq_abs]
  have habs : |mx_sig x v| ≤ 2 * hh := abs_le.2 ⟨by linarith, by linarith⟩
  refine ⟨hvL, hvU, hpB, by linarith, by linarith, by linarith⟩

end ChaosF.Proofs
