module

public import RepulsiveChaos.Step.Exterior.Count
public import CoulombCutoff.Long.S4Pair.SecondMomentLeafAux

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

variable {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- Signed coordinate functional selected by a direction `d = (j, s)`. -/
noncomputable def dirFn (d : Fin 3 × Bool) (v : Pos) : ℝ :=
  if d.2 then v.ofLp d.1 else -v.ofLp d.1

lemma abs_dirFn_le (d : Fin 3 × Bool) (v : Pos) : |dirFn d v| ≤ ‖v‖ := by
  have h := PiLp.norm_apply_le v d.1
  rw [Real.norm_eq_abs] at h
  unfold dirFn
  split_ifs <;> simpa [abs_neg] using h

lemma measurable_dirFn (d : Fin 3 × Bool) : Measurable (dirFn d) := by
  unfold dirFn
  have hc : Continuous (fun v : Pos => v.ofLp d.1) := by fun_prop
  cases hd : d.2
  · simp only [Bool.false_eq_true, if_false]
    exact (hc.measurable).neg
  · simp only [if_true]
    exact hc.measurable

lemma dirFn_integrable {μ : Measure Phase} {g : Phase → Pos} (hg : Integrable g μ)
    (d : Fin 3 × Bool) : Integrable (fun w => dirFn d (g w)) μ := by
  have hL := (EuclideanSpace.proj d.1 : Pos →L[ℝ] ℝ).integrable_comp hg
  unfold dirFn
  cases hd : d.2
  · simp only [Bool.false_eq_true, if_false]
    exact hL.neg
  · simp only [if_true]
    exact hL

lemma dirFn_centred (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) (x : Pos)
    (d : Fin 3 × Bool) :
    ∫ w, dirFn d (cenVec χ ε σ r f t c x w) ∂(phaseLaw f t) = 0 := by
  unfold dirFn
  cases hd : d.2
  · simp only [Bool.false_eq_true, if_false]
    rw [integral_neg, cenVec_centred hχ hf ht hr hr0 c x d.1, neg_zero]
  · simp only [if_true]
    exact cenVec_centred hχ hf ht hr hr0 c x d.1

/-- Scalar combination of the centred kernels at centres `x k` with directions `d k`. -/
noncomputable def phiFn (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t c : ℝ) {q : ℕ}
    (x : Fin q → Pos) (d : Fin q → Fin 3 × Bool) (z : Phase) : ℝ :=
  ∑ k, dirFn (d k) (cenVec χ ε σ r f t c (x k) z)

lemma phiFn_centred (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r) (c : ℝ) {q : ℕ}
    (x : Fin q → Pos) (d : Fin q → Fin 3 × Bool) :
    ∫ z, phiFn χ ε σ r f t c x d z ∂(phaseLaw f t) = 0 := by
  classical
  haveI := phaseLaw_isProb hf ht
  unfold phiFn
  rw [integral_finsetSum]
  · exact Finset.sum_eq_zero fun k _ => dirFn_centred hχ hf ht hr hr0 c (x k) (d k)
  · intro k _
    exact dirFn_integrable (cenVec_integrable hχ hf ht hr hr0 c (x k)) (d k)

lemma measurable_phiFn (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c : ℝ) {q : ℕ} (d : Fin q → Fin 3 × Bool) :
    Measurable (fun p : (Fin q → Pos) × Phase => phiFn χ ε σ r f t c p.1 d p.2) := by
  have hterm : ∀ k : Fin q, Measurable (fun p : (Fin q → Pos) × Phase =>
      dirFn (d k) (cenVec χ ε σ r f t c (p.1 k) p.2)) := by
    intro k
    have h1 : Measurable (fun p : (Fin q → Pos) × Phase => (p.1 k, p.2)) :=
      ((measurable_pi_apply k).comp measurable_fst).prodMk measurable_snd
    have hJ := cenVec_joint_measurable hχ hf ht ε σ r c
    have hcv : Measurable (fun p : (Fin q → Pos) × Phase => cenVec χ ε σ r f t c (p.1 k) p.2) :=
      Measurable.comp (g := fun p : Pos × Phase => cenVec χ ε σ r f t c p.1 p.2)
        (f := fun p : (Fin q → Pos) × Phase => (p.1 k, p.2)) hJ h1
    exact (measurable_dirFn (d k)).comp hcv
  have hsum : Measurable (fun p : (Fin q → Pos) × Phase =>
      ∑ k, dirFn (d k) (cenVec χ ε σ r f t c (p.1 k) p.2)) :=
    Finset.measurable_sum _ fun k _ => hterm k
  exact hsum

/-- Separated centres: at most one of them lies within `ρs/2` of a given point, so the sum of
the truncated kernels is bounded by one near term plus far terms. -/
lemma nearCut_sum_le {ε σ r ρs : ℝ} (hχ : RadialCutoff χ) (hε : ε ≤ r) (hr0 : 0 < r)
    (hρ : 2 * r < ρs) {q : ℕ} (x : Fin q → Pos) (hsep : ∀ k l, k ≠ l → ρs < ‖x k - x l‖)
    (z : Pos) :
    ∑ k, ‖nearCut χ ε σ r (x k - z)‖ ≤ (r ^ 2)⁻¹ + (q : ℝ) * ((ρs / 2) ^ 2)⁻¹ := by
  classical
  have hρs : 0 < ρs := by linarith
  have hpt : ∀ k, ‖nearCut χ ε σ r (x k - z)‖ ≤
      (if ‖x k - z‖ < ρs / 2 then (r ^ 2)⁻¹ else 0) + ((ρs / 2) ^ 2)⁻¹ := by
    intro k
    by_cases hc : ‖x k - z‖ < ρs / 2
    · rw [if_pos hc]
      have h0 : 0 ≤ ((ρs / 2) ^ 2)⁻¹ := by positivity
      linarith [nearCut_le_const (σ := σ) hχ hε hr0 (x k - z)]
    · rw [if_neg hc, zero_add]
      have hge : ρs / 2 ≤ ‖x k - z‖ := not_lt.mp hc
      refine (nearCut_norm_le hχ hε hr0 _).trans ?_
      rw [if_pos (by linarith)]
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hge 2)
  have hcard : (Finset.univ.filter (fun k => ‖x k - z‖ < ρs / 2)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    rw [Finset.mem_filter] at ha hb
    have h1 := hsep a b hab
    have e : x a - x b = (x a - z) - (x b - z) := by abel
    have h2 : ‖x a - x b‖ ≤ ‖x a - z‖ + ‖x b - z‖ := by
      rw [e]; exact norm_sub_le _ _
    linarith [ha.2, hb.2]
  have hite : ∑ k, (if ‖x k - z‖ < ρs / 2 then (r ^ 2)⁻¹ else 0) =
      ((Finset.univ.filter (fun k => ‖x k - z‖ < ρs / 2)).card : ℝ) * (r ^ 2)⁻¹ := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard' : ((Finset.univ.filter (fun k => ‖x k - z‖ < ρs / 2)).card : ℝ) ≤ 1 := by
    exact_mod_cast hcard
  have hr2 : 0 ≤ (r ^ 2)⁻¹ := by positivity
  calc ∑ k, ‖nearCut χ ε σ r (x k - z)‖
      ≤ ∑ k, ((if ‖x k - z‖ < ρs / 2 then (r ^ 2)⁻¹ else 0) + ((ρs / 2) ^ 2)⁻¹) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (((Finset.univ.filter (fun k => ‖x k - z‖ < ρs / 2)).card : ℝ) * (r ^ 2)⁻¹) +
          (q : ℝ) * ((ρs / 2) ^ 2)⁻¹ := by
        rw [Finset.sum_add_distrib, hite]
        simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (r ^ 2)⁻¹ + (q : ℝ) * ((ρs / 2) ^ 2)⁻¹ := by
        have := mul_le_mul_of_nonneg_right hcard' hr2
        linarith

/-- Uniform sup bound for the scalar combination `phiFn` at separated centres. -/
lemma phiFn_bound (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r)
    (hρ : 2 * r < ρs) (c : ℝ) {q : ℕ} (x : Fin q → Pos) (hsep : ∀ k l, k ≠ l → ρs < ‖x k - x l‖)
    (d : Fin q → Fin 3 × Bool) (z : Phase) :
    |phiFn χ ε σ r f t c x d z| ≤
      |c| * ((r ^ 2)⁻¹ + (q : ℝ) * ((ρs / 2) ^ 2)⁻¹ +
        (q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1)) := by
  classical
  have hM : ∀ y : Pos, ‖meanCut χ ε σ r f t y‖ ≤ rhoBound Cd cd * (3 * ballVol) + 1 :=
    fun y => meanCut_norm_le hχ hf ht hε hr0 y
  have hterm : ∀ k, ‖cenVec χ ε σ r f t c (x k) z‖ ≤
      |c| * (‖nearCut χ ε σ r (x k - z.1)‖ + (rhoBound Cd cd * (3 * ballVol) + 1)) := by
    intro k
    unfold cenVec
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
    exact (norm_sub_le _ _).trans (add_le_add_right (hM (x k)) _)
  unfold phiFn
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun k _ => (abs_dirFn_le (d k) _).trans (hterm k)).trans ?_
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hs := nearCut_sum_le (χ := χ) (ε := ε) (σ := σ) hχ hε hr0 hρ x hsep z.1
  have hq : ∑ _k : Fin q, (rhoBound Cd cd * (3 * ballVol) + 1) =
      (q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1) := by
    simp [Finset.sum_const, nsmul_eq_mul]; ring
  rw [hq]
  have habs := abs_nonneg c
  nlinarith [hs, habs]

lemma dirFn_smul_sub (d : Fin 3 × Bool) (c : ℝ) (a b : Pos) :
    dirFn d (c • (a - b)) = c * (dirFn d a - dirFn d b) := by
  unfold dirFn
  cases hd : d.2 <;> simp [PiLp.smul_apply, PiLp.sub_apply] <;> ring

/-- Variance of the scalar combination: the centred kernel moments give
`∫ phiFn² ≤ c² (q D₁ + q² D₂)` with `D₁ = ρ̄ 3 vol / r` (diagonal) and `D₂ = ρ̄ 24 vol / ρs`
(cross terms between centres at mutual distance `> ρs`). -/
lemma phiFn_sq_integral_le (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r)
    (hρ : 2 * r < ρs) (c : ℝ) {q : ℕ} (x : Fin q → Pos)
    (hsep : ∀ k l, k ≠ l → ρs < ‖x k - x l‖) (d : Fin q → Fin 3 × Bool) :
    ∫ z, phiFn χ ε σ r f t c x d z ^ 2 ∂(phaseLaw f t) ≤
      c ^ 2 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) +
        (q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / ρs))) := by
  classical
  have hρs : 0 < ρs := by linarith
  haveI := phaseLaw_isProb hf ht
  have hC : 0 ≤ Cd := hf.C_pos.le
  have hrb : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hC
  have hvol := ballVol_nonneg
  set g : Fin q → Phase → ℝ := fun k z => ‖nearCut χ ε σ r (x k - z.1)‖ with hg
  set W : Phase → ℝ := fun z => ∑ k, c * dirFn (d k) (nearCut χ ε σ r (x k - z.1)) with hW
  set K : ℝ := ∑ k, c * dirFn (d k) (meanCut χ ε σ r f t (x k)) with hK
  have hpt : ∀ z, phiFn χ ε σ r f t c x d z = W z - K := by
    intro z
    unfold phiFn
    rw [hW, hK, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    unfold cenVec
    rw [dirFn_smul_sub, mul_sub]
  have hWm : Measurable W :=
    Finset.measurable_sum _ fun k _ =>
      measurable_const.mul ((measurable_dirFn (d k)).comp (nearCut_comp_measurable hχ ε σ r (x k)))
  have hWb : ∀ z, |W z| ≤ ∑ _k : Fin q, |c| * (r ^ 2)⁻¹ := by
    intro z
    refine (Finset.abs_sum_le_sum_abs (fun k => c * dirFn (d k) (nearCut χ ε σ r (x k - z.1)))
      Finset.univ).trans (Finset.sum_le_sum fun k _ => ?_)
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_dirFn_le (d k) _).trans ?_) (abs_nonneg c)
    exact nearCut_le_const (σ := σ) hχ hε hr0 _
  have hWint : Integrable W (phaseLaw f t) := integrable_of_bdd_real hWm hWb
  have hWK : ∫ z, W z ∂(phaseLaw f t) = K := by
    have h0 := phiFn_centred (σ := σ) hχ hf ht hε hr0 c x d
    simp only [hpt] at h0
    rw [integral_sub hWint (integrable_const K), integral_const, real_univ_one, one_smul] at h0
    linarith
  have hW2int : Integrable (fun z => W z ^ 2) (phaseLaw f t) := by
    refine integrable_of_bdd_real (hWm.pow_const 2) (B := (∑ _k : Fin q, |c| * (r ^ 2)⁻¹) ^ 2) ?_
    intro z
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hWb z) 2
  have hsq : ∫ z, phiFn χ ε σ r f t c x d z ^ 2 ∂(phaseLaw f t) =
      ∫ z, W z ^ 2 ∂(phaseLaw f t) - K ^ 2 := by
    have e : ∀ z, phiFn χ ε σ r f t c x d z ^ 2 = (W z ^ 2 - 2 * K * W z) + K ^ 2 := fun z => by
      rw [hpt]; ring
    simp only [e]
    have I1 : Integrable (fun z => W z ^ 2 - 2 * K * W z) (phaseLaw f t) :=
      hW2int.sub (hWint.const_mul (2 * K))
    rw [integral_add I1 (integrable_const _), integral_sub hW2int (hWint.const_mul (2 * K)),
      integral_const_mul, hWK, integral_const, real_univ_one, one_smul]
    ring
  have hgm : ∀ k, Measurable (g k) := fun k => (nearCut_comp_measurable hχ ε σ r (x k)).norm
  have hgb : ∀ k z, 0 ≤ g k z ∧ g k z ≤ (r ^ 2)⁻¹ := fun k z =>
    ⟨norm_nonneg _, nearCut_le_const (σ := σ) hχ hε hr0 _⟩
  have hWsq : ∀ z, W z ^ 2 ≤ ∑ k, ∑ l, c ^ 2 * (g k z * g l z) := by
    intro z
    have hc2 : |c| * |c| = c ^ 2 := by rw [abs_mul_abs_self]; ring
    have h1 : W z ^ 2 ≤ (∑ k, |c| * g k z) ^ 2 := by
      rw [← sq_abs (W z)]
      refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
      refine (Finset.abs_sum_le_sum_abs (fun k => c * dirFn (d k) (nearCut χ ε σ r (x k - z.1)))
        Finset.univ).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left ((abs_dirFn_le (d k) _)) (abs_nonneg c)
    refine h1.trans (le_of_eq ?_)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    linear_combination (g k z * g l z) * hc2
  have hpair : ∀ k l, ∫ z, g k z * g l z ∂(phaseLaw f t) ≤
      (if k = l then rhoBound Cd cd * (3 * ballVol * r⁻¹) else 0) +
        rhoBound Cd cd * (24 * ballVol / ρs) := by
    intro k l
    have hD2 : 0 ≤ rhoBound Cd cd * (24 * ballVol / ρs) := by positivity
    by_cases hkl : k = l
    · subst hkl
      rw [if_pos rfl]
      have e : ∀ z, g k z * g k z = ‖nearCut χ ε σ r (x k - z.1)‖ ^ 2 := fun z => by
        simp only [hg]; ring
      simp only [e]
      linarith [second_moment (σ := σ) hχ hf ht hε hr0 (x k)]
    · rw [if_neg hkl, zero_add]
      have hne : x k ≠ x l := by
        intro h
        have := hsep k l hkl
        rw [h, sub_self, norm_zero] at this
        linarith
      have hdist : ρs ≤ ‖x k - x l‖ := (hsep k l hkl).le
      have hdiv : 24 * ballVol / ‖x k - x l‖ ≤ 24 * ballVol / ρs :=
        div_le_div_of_nonneg_left (by positivity) hρs hdist
      have hx := cross_moment (σ := σ) hχ hf ht hε hr0 hne
      have e : ∀ z, g k z * g l z = ‖nearCut χ ε σ r (x k - z.1)‖ *
          ‖nearCut χ ε σ r (x l - z.1)‖ := fun z => rfl
      simp only [e]
      have hmul : rhoBound Cd cd * (24 * ballVol / ‖x k - x l‖) ≤
          rhoBound Cd cd * (24 * ballVol / ρs) := mul_le_mul_of_nonneg_left hdiv hrb
      linarith
  have hsum_int : ∫ z, W z ^ 2 ∂(phaseLaw f t) ≤
      ∫ z, ∑ k, ∑ l, c ^ 2 * (g k z * g l z) ∂(phaseLaw f t) := by
    refine integral_mono hW2int ?_ hWsq
    refine integrable_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => ?_
    refine Integrable.const_mul ?_ _
    refine integrable_of_bdd_real ((hgm k).mul (hgm l)) (B := (r ^ 2)⁻¹ * (r ^ 2)⁻¹) fun z => ?_
    rw [abs_mul, abs_of_nonneg (hgb k z).1, abs_of_nonneg (hgb l z).1]
    exact mul_le_mul (hgb k z).2 (hgb l z).2 (hgb l z).1 (by positivity)
  have hrhs : ∫ z, ∑ k, ∑ l, c ^ 2 * (g k z * g l z) ∂(phaseLaw f t) =
      ∑ k, ∑ l, c ^ 2 * ∫ z, g k z * g l z ∂(phaseLaw f t) := by
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum]
      · refine Finset.sum_congr rfl fun l _ => ?_
        rw [integral_const_mul]
      · intro l _
        refine Integrable.const_mul ?_ _
        refine integrable_of_bdd_real ((hgm k).mul (hgm l)) (B := (r ^ 2)⁻¹ * (r ^ 2)⁻¹) fun z => ?_
        rw [abs_mul, abs_of_nonneg (hgb k z).1, abs_of_nonneg (hgb l z).1]
        exact mul_le_mul (hgb k z).2 (hgb l z).2 (hgb l z).1 (by positivity)
    · intro k _
      refine integrable_finsetSum _ fun l _ => ?_
      refine Integrable.const_mul ?_ _
      refine integrable_of_bdd_real ((hgm k).mul (hgm l)) (B := (r ^ 2)⁻¹ * (r ^ 2)⁻¹) fun z => ?_
      rw [abs_mul, abs_of_nonneg (hgb k z).1, abs_of_nonneg (hgb l z).1]
      exact mul_le_mul (hgb k z).2 (hgb l z).2 (hgb l z).1 (by positivity)
  have hbound : ∑ k, ∑ l, c ^ 2 * ∫ z, g k z * g l z ∂(phaseLaw f t) ≤
      c ^ 2 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) +
        (q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / ρs))) := by
    have h1 : ∑ k : Fin q, ∑ l : Fin q, c ^ 2 * ∫ z, g k z * g l z ∂(phaseLaw f t) ≤
        ∑ k : Fin q, ∑ l : Fin q, c ^ 2 * ((if k = l then rhoBound Cd cd * (3 * ballVol * r⁻¹) else 0) +
          rhoBound Cd cd * (24 * ballVol / ρs)) :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_left (hpair k l) (sq_nonneg c)
    refine h1.trans (le_of_eq ?_)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]
    ring
  rw [hsq]
  linarith [hsum_int, hrhs, hbound, sq_nonneg K]

/-- The labels `i k` of a tuple are pairwise separated by more than `ρs`. -/
def SepTuple {N q : ℕ} (i : Fin q → Fin N) (ρs : ℝ) (Z : Fin N → Phase) : Prop :=
  ∀ k l, k ≠ l → ρs < ‖(Z (i k)).1 - (Z (i l)).1‖

lemma measurableSet_sepTuple {N q : ℕ} (i : Fin q → Fin N) (ρs : ℝ) :
    MeasurableSet {Z : Fin N → Phase | SepTuple i ρs Z} := by
  have hset : {Z : Fin N → Phase | SepTuple i ρs Z} =
      ⋂ k, ⋂ l, {Z : Fin N → Phase | k ≠ l → ρs < ‖(Z (i k)).1 - (Z (i l)).1‖} := by
    ext Z
    simp only [SepTuple, Set.mem_setOf_eq, Set.mem_iInter]
  rw [hset]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun l => ?_
  by_cases hkl : k = l
  · have : {Z : Fin N → Phase | k ≠ l → ρs < ‖(Z (i k)).1 - (Z (i l)).1‖} = Set.univ := by
      ext Z; simp [hkl]
    rw [this]; exact MeasurableSet.univ
  · have : {Z : Fin N → Phase | k ≠ l → ρs < ‖(Z (i k)).1 - (Z (i l)).1‖} =
        {Z : Fin N → Phase | ρs < ‖(Z (i k)).1 - (Z (i l)).1‖} := by
      ext Z; simp [hkl]
    rw [this]
    refine measurableSet_lt measurable_const ?_
    have hk : Measurable (fun Z : Fin N → Phase => (Z (i k)).1) :=
      measurable_fst.comp (measurable_pi_apply (i k))
    have hl : Measurable (fun Z : Fin N → Phase => (Z (i l)).1) :=
      measurable_fst.comp (measurable_pi_apply (i l))
    exact (hk.sub hl).norm

/-- **Conditional Bernstein for one separated tuple.** Conditioning on the marks of the `q`
centres (Fubini inside `smla_mgf_cond`), the free labels contribute a mean-zero sum of the
scalar `phiFn`, bounded by `b` and of variance `≤ v / N`; its upper tail beyond `s` is at most
`exp(-s/b + v/b²)`. -/
lemma tuple_bernstein (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r) (c : ℝ) {N q : ℕ}
    (i : Fin q → Fin N) (d : Fin q → Fin 3 × Bool) (S : Finset (Fin N))
    {b V v s : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvN : (N : ℝ) * V ≤ v)
    (hbsep : ∀ x : Fin q → Pos, (∀ k l, k ≠ l → ρs < ‖x k - x l‖) →
      ∀ z : Phase, |phiFn χ ε σ r f t c x d z| ≤ b)
    (hVsep : ∀ x : Fin q → Pos, (∀ k l, k ≠ l → ρs < ‖x k - x l‖) →
      ∫ z, phiFn χ ε σ r f t c x d z ^ 2 ∂(phaseLaw f t) ≤ V) :
    Measure.pi (fun _ : Fin N => phaseLaw f t)
        {Z | SepTuple i ρs Z ∧ s ≤ ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image i),
          phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j)} ≤
      ENNReal.ofReal (Real.exp (-(b⁻¹ * s) + b⁻¹ ^ 2 * v)) := by
  classical
  haveI := phaseLaw_isProb hf ht
  set J := S.filter (fun j => j ∉ Finset.univ.image i) with hJ
  set Ψ : (Fin N → Phase) → Phase → ℝ := fun Z z =>
    if SepTuple i ρs Z then phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d z else 0 with hΨ
  have hΨm : Measurable fun p : (Fin N → Phase) × Phase => Ψ p.1 p.2 := by
    have hk : ∀ k : Fin q, Measurable fun p : (Fin N → Phase) × Phase => (p.1 (i k)).1 := by
      intro k
      have h1 : Measurable fun p : (Fin N → Phase) × Phase => p.1 (i k) :=
        (measurable_pi_apply (i k)).comp measurable_fst
      exact measurable_fst.comp h1
    have hmap : Measurable fun p : (Fin N → Phase) × Phase =>
        ((fun k => (p.1 (i k)).1), p.2) :=
      Measurable.prodMk (measurable_pi_iff.mpr hk) measurable_snd
    have hPhi := measurable_phiFn hχ hf ht ε σ r c d
    have hA : Measurable fun p : (Fin N → Phase) × Phase =>
        phiFn χ ε σ r f t c (fun k => (p.1 (i k)).1) d p.2 :=
      Measurable.comp (g := fun q : (Fin q → Pos) × Phase => phiFn χ ε σ r f t c q.1 d q.2)
        (f := fun p : (Fin N → Phase) × Phase => ((fun k => (p.1 (i k)).1), p.2)) hPhi hmap
    have hpre : MeasurableSet ((fun p : (Fin N → Phase) × Phase => p.1) ⁻¹'
        {Z : Fin N → Phase | SepTuple i ρs Z}) :=
      measurableSet_preimage measurable_fst (measurableSet_sepTuple i ρs)
    have hset : MeasurableSet {p : (Fin N → Phase) × Phase | SepTuple i ρs p.1} := hpre
    exact Measurable.ite hset hA measurable_const
  have hΨJ : ∀ Z Z' : Fin N → Phase, (∀ m, m ∉ J → Z m = Z' m) → Ψ Z = Ψ Z' := by
    intro Z Z' h
    have hEq : ∀ k, Z (i k) = Z' (i k) := fun k =>
      h (i k) (fun hJk => (Finset.mem_filter.mp hJk).2 (Finset.mem_image_of_mem i (Finset.mem_univ k)))
    have hS : SepTuple i ρs Z ↔ SepTuple i ρs Z' := by
      unfold SepTuple
      simp only [hEq]
    have hfun : (fun k => (Z (i k)).1) = fun k => (Z' (i k)).1 := by
      funext k; rw [hEq k]
    funext z
    simp only [hΨ]
    by_cases hZ : SepTuple i ρs Z
    · have hZ' : SepTuple i ρs Z' := hS.mp hZ
      rw [if_pos hZ, if_pos hZ', hfun]
    · have hZ' : ¬ SepTuple i ρs Z' := fun h' => hZ (hS.mpr h')
      rw [if_neg hZ, if_neg hZ']
  have hcent : ∀ Z, ∫ z, Ψ Z z ∂(phaseLaw f t) = 0 := by
    intro Z
    by_cases hZ : SepTuple i ρs Z
    · simp only [hΨ, if_pos hZ]
      exact phiFn_centred (σ := σ) hχ hf ht hε hr0 c _ d
    · simp only [hΨ, if_neg hZ, integral_zero]
  have hB : ∀ Z z, |Ψ Z z| ≤ (fun _ => b) Z := by
    intro Z z
    by_cases hZ : SepTuple i ρs Z
    · simp only [hΨ, if_pos hZ]
      exact hbsep _ hZ z
    · simp only [hΨ, if_neg hZ, abs_zero]
      exact hb.le
  have hvar : ∀ Z, (J.card : ℝ) * ∫ z, Ψ Z z ^ 2 ∂(phaseLaw f t) ≤ v := by
    intro Z
    by_cases hZ : SepTuple i ρs Z
    · simp only [hΨ, if_pos hZ]
      have hI0 : 0 ≤ ∫ z, phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d z ^ 2 ∂(phaseLaw f t) :=
        integral_nonneg fun z => sq_nonneg _
      have hIV := hVsep _ hZ
      have hcard : (J.card : ℝ) ≤ (N : ℝ) := by
        have h1 : J.card ≤ Fintype.card (Fin N) :=
          (Finset.card_le_univ J).trans (le_of_eq rfl)
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1
      calc (J.card : ℝ) * ∫ z, phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d z ^ 2 ∂(phaseLaw f t)
          ≤ (N : ℝ) * ∫ z, phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d z ^ 2 ∂(phaseLaw f t) :=
            mul_le_mul_of_nonneg_right hcard hI0
        _ ≤ (N : ℝ) * V := mul_le_mul_of_nonneg_left hIV (by positivity)
        _ ≤ v := hvN
    · simp only [hΨ, if_neg hZ]
      simp only [sq, mul_zero, integral_zero]
      exact hv0
  have hlam : 0 ≤ b⁻¹ := (inv_pos.mpr hb).le
  have hb1 : b⁻¹ * b ≤ 1 := (inv_mul_cancel₀ hb.ne').le
  have key := CoulombCutoff.smla_mgf_cond (phaseLaw f t) J Ψ hΨm hΨJ (fun _ => b) hB hcent
    hlam hb1 (s := s) (v := v)
  refine le_trans (measure_mono ?_) key
  intro Z hZ
  obtain ⟨hsep, hsum⟩ := hZ
  refine ⟨hvar Z, fun j _ => ?_, ?_⟩
  · exact (le_abs_self _).trans (hB Z (Z j))
  · have e : ∑ j ∈ J, Ψ Z (Z j) = ∑ j ∈ J, phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) :=
      Finset.sum_congr rfl fun j _ => by simp only [hΨ, if_pos hsep]
    rw [e]
    exact hsum

/-- The signed coordinate functional as a linear map. -/
noncomputable def dirLin (d : Fin 3 × Bool) : Pos →ₗ[ℝ] ℝ :=
  (if d.2 then (1 : ℝ) else -1) • (EuclideanSpace.proj d.1 : Pos →L[ℝ] ℝ).toLinearMap

lemma dirFn_eq_dirLin (d : Fin 3 × Bool) (v : Pos) : dirFn d v = dirLin d v := by
  unfold dirFn dirLin
  cases hd : d.2 <;> simp

lemma dirFn_sum' {ι : Type*} (d : Fin 3 × Bool) (A : Finset ι) (v : ι → Pos) :
    dirFn d (∑ j ∈ A, v j) = ∑ j ∈ A, dirFn d (v j) := by
  simp only [dirFn_eq_dirLin, map_sum]

lemma dirFn_sub' (d : Fin 3 × Bool) (a b : Pos) : dirFn d (a - b) = dirFn d a - dirFn d b := by
  simp only [dirFn_eq_dirLin, map_sub]

/-- Some coordinate direction captures at least a third of the norm. -/
lemma exists_dir_ge (v : Pos) : ∃ d : Fin 3 × Bool, ‖v‖ / 3 ≤ dirFn d v := by
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image Finset.univ (fun j : Fin 3 => |v.ofLp j|)
    ⟨0, Finset.mem_univ _⟩
  have hj0 := hj 0 (Finset.mem_univ _)
  have hj1 := hj 1 (Finset.mem_univ _)
  have hj2 := hj 2 (Finset.mem_univ _)
  have hnorm : ‖v‖ ≤ |v.ofLp 0| + |v.ofLp 1| + |v.ofLp 2| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
    simp only [Real.norm_eq_abs, sq_abs]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith [abs_nonneg (v.ofLp 0), abs_nonneg (v.ofLp 1), abs_nonneg (v.ofLp 2),
      sq_abs (v.ofLp 0), sq_abs (v.ofLp 1), sq_abs (v.ofLp 2),
      mul_nonneg (abs_nonneg (v.ofLp 0)) (abs_nonneg (v.ofLp 1)),
      mul_nonneg (abs_nonneg (v.ofLp 0)) (abs_nonneg (v.ofLp 2)),
      mul_nonneg (abs_nonneg (v.ofLp 1)) (abs_nonneg (v.ofLp 2))]
  have hmain : ‖v‖ / 3 ≤ |v.ofLp j| := by linarith
  by_cases h0 : 0 ≤ v.ofLp j
  · refine ⟨(j, true), ?_⟩
    simp only [dirFn, ite_true]
    rw [abs_of_nonneg h0] at hmain
    exact hmain
  · refine ⟨(j, false), ?_⟩
    simp only [dirFn, Bool.false_eq_true, if_false]
    rw [abs_of_neg (not_le.mp h0)] at hmain
    linarith

/-- Centred sum of the kernels of label `m` against the labels in `S`. -/
noncomputable def cenSum (χ : ℝ → ℝ) (ε σ r : ℝ) (f : ℝ → Phase → ℝ) (t c : ℝ) {N : ℕ}
    (S : Finset (Fin N)) (Z : Fin N → Phase) (m : Fin N) : Pos :=
  ∑ j ∈ S.filter (fun j => j ≠ m), cenVec χ ε σ r f t c (Z m).1 (Z j)

lemma nearCut_far_le {ε σ r ρs : ℝ} (hχ : RadialCutoff χ) (hε : ε ≤ r) (hr0 : 0 < r)
    (hρ : 2 * r < ρs) {y : Pos} (hy : ρs ≤ ‖y‖) : ‖nearCut χ ε σ r y‖ ≤ ((ρs) ^ 2)⁻¹ := by
  have hρs : 0 < ρs := by linarith
  refine (nearCut_norm_le hχ hε hr0 y).trans ?_
  rw [if_pos (by linarith)]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hy 2)

/-- **Deterministic step.** If every centre of a separated tuple has centred row sum larger than
`τ`, then for suitable directions the free part of the scalar combination is at least `q τ / 6`. -/
lemma bad_tuple_sum (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r) (hρ : 2 * r < ρs)
    (c : ℝ) {N q : ℕ} (i : Fin q → Fin N) (S : Finset (Fin N)) (Z : Fin N → Phase)
    (hsep : SepTuple i ρs Z) {τ : ℝ}
    (hbad : ∀ k, τ < ‖cenSum χ ε σ r f t c S Z (i k)‖)
    (hq : (q : ℝ) * (|c| * (((ρs) ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1))) ≤ τ / 6) :
    ∃ d : Fin q → Fin 3 × Bool, (q : ℝ) * (τ / 6) ≤
      ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image i),
        phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) := by
  classical
  have hρs : 0 < ρs := by linarith
  have hM : ∀ y : Pos, ‖meanCut χ ε σ r f t y‖ ≤ rhoBound Cd cd * (3 * ballVol) + 1 :=
    fun y => meanCut_norm_le hχ hf ht hε hr0 y
  have hrb : 0 ≤ rhoBound Cd cd := rhoBound_nonneg hf.C_pos.le
  have hvol := ballVol_nonneg
  set Bd : ℝ := |c| * (((ρs) ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1)) with hBd
  have hBd0 : 0 ≤ Bd := by
    refine mul_nonneg (abs_nonneg c) (add_nonneg (by positivity) ?_)
    have : 0 ≤ rhoBound Cd cd * (3 * ballVol) := mul_nonneg hrb (by linarith)
    linarith
  set Jt := S.filter (fun j => j ∉ Finset.univ.image i) with hJt
  choose d hd using fun k => exists_dir_ge (cenSum χ ε σ r f t c S Z (i k))
  refine ⟨d, ?_⟩
  set Rest : Fin q → Pos := fun k => ∑ j ∈ (S.filter (fun j => j ≠ i k)).filter
    (fun j => j ∈ Finset.univ.image i), cenVec χ ε σ r f t c (Z (i k)).1 (Z j) with hRest
  have hsplit : ∀ k, cenSum χ ε σ r f t c S Z (i k) =
      (∑ j ∈ Jt, cenVec χ ε σ r f t c (Z (i k)).1 (Z j)) + Rest k := by
    intro k
    have key := Finset.sum_filter_add_sum_filter_not (S.filter (fun j => j ≠ i k))
      (fun j => j ∈ Finset.univ.image i) (fun j => cenVec χ ε σ r f t c (Z (i k)).1 (Z j))
    have hJeq : (S.filter (fun j => j ≠ i k)).filter (fun j => ¬ (j ∈ Finset.univ.image i)) = Jt := by
      ext j
      simp only [Finset.mem_filter, hJt, Finset.mem_univ, true_and, ne_eq]
      constructor
      · rintro ⟨⟨hS, _⟩, hnot⟩
        exact ⟨hS, hnot⟩
      · rintro ⟨hS, hnot⟩
        refine ⟨⟨hS, ?_⟩, hnot⟩
        intro h
        apply hnot
        rw [h]
        exact Finset.mem_image_of_mem i (Finset.mem_univ k)
    unfold cenSum
    rw [← key, hJeq, hRest, add_comm]
  have hRestb : ∀ k, ‖Rest k‖ ≤ (q : ℝ) * Bd := by
    intro k
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ j ∈ (S.filter (fun j => j ≠ i k)).filter (fun j => j ∈ Finset.univ.image i),
        ‖cenVec χ ε σ r f t c (Z (i k)).1 (Z j)‖ ≤ Bd := by
      intro j hj
      obtain ⟨hjS, hjimg⟩ := Finset.mem_filter.mp hj
      have hjne : j ≠ i k := (Finset.mem_filter.mp hjS).2
      obtain ⟨l, _, hl⟩ := Finset.mem_image.mp hjimg
      have hlk : k ≠ l := fun h => hjne (by rw [← hl, h])
      have hfar : ρs ≤ ‖(Z (i k)).1 - (Z j).1‖ := by
        rw [← hl]; exact (hsep k l hlk).le
      unfold cenVec
      rw [norm_smul, Real.norm_eq_abs]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
      exact (norm_sub_le _ _).trans (add_le_add (nearCut_far_le hχ hε hr0 hρ hfar) (hM _))
    refine (Finset.sum_le_card_nsmul _ _ Bd hterm).trans ?_
    rw [nsmul_eq_mul]
    have hcard : (((S.filter (fun j => j ≠ i k)).filter
        (fun j => j ∈ Finset.univ.image i)).card : ℝ) ≤ (q : ℝ) := by
      have h1 : ((S.filter (fun j => j ≠ i k)).filter
          (fun j => j ∈ Finset.univ.image i)).card ≤ (Finset.univ.image i).card :=
        Finset.card_le_card fun j hj => (Finset.mem_filter.mp hj).2
      have h2 : (Finset.univ.image i).card ≤ q :=
        Finset.card_image_le.trans (by simp)
      exact_mod_cast h1.trans h2
    exact mul_le_mul_of_nonneg_right hcard hBd0
  have hk : ∀ k, τ / 6 ≤ dirFn (d k) (∑ j ∈ Jt, cenVec χ ε σ r f t c (Z (i k)).1 (Z j)) := by
    intro k
    have hA : (∑ j ∈ Jt, cenVec χ ε σ r f t c (Z (i k)).1 (Z j)) =
        cenSum χ ε σ r f t c S Z (i k) - Rest k := by
      rw [hsplit k]; abel
    rw [hA, dirFn_sub']
    have h1 := hd k
    have h2 : dirFn (d k) (Rest k) ≤ ‖Rest k‖ := (le_abs_self _).trans (abs_dirFn_le (d k) _)
    have h3 := hbad k
    have h4 := hRestb k
    linarith
  have hsum_eq : ∑ j ∈ Jt, phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) =
      ∑ k, dirFn (d k) (∑ j ∈ Jt, cenVec χ ε σ r f t c (Z (i k)).1 (Z j)) := by
    simp only [phiFn]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dirFn_sum']
  rw [hsum_eq]
  calc (q : ℝ) * (τ / 6) = ∑ _k : Fin q, τ / 6 := by simp
    _ ≤ ∑ k, dirFn (d k) (∑ j ∈ Jt, cenVec χ ε σ r f t c (Z (i k)).1 (Z j)) :=
        Finset.sum_le_sum fun k _ => hk k

lemma measurable_tupleTerm (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) (ε σ r c : ℝ) {N q : ℕ} (i : Fin q → Fin N)
    (d : Fin q → Fin 3 × Bool) (j : Fin N) :
    Measurable fun Z : Fin N → Phase =>
      phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) := by
  have hk : ∀ k : Fin q, Measurable fun Z : Fin N → Phase => (Z (i k)).1 :=
    fun k => measurable_fst.comp (measurable_pi_apply (i k))
  have hmap : Measurable fun Z : Fin N → Phase => ((fun k => (Z (i k)).1), Z j) :=
    Measurable.prodMk (measurable_pi_iff.mpr hk) (measurable_pi_apply j)
  exact Measurable.comp (g := fun p : (Fin q → Pos) × Phase => phiFn χ ε σ r f t c p.1 d p.2)
    (f := fun Z : Fin N → Phase => ((fun k => (Z (i k)).1), Z j))
    (measurable_phiFn hχ hf ht ε σ r c d) hmap

/-- **Separated-centre good event.** Outside a set of probability `card(tuples) · exp(-s/b + v/b²)`,
no separated tuple has free scalar combination `≥ s`. -/
lemma sep_good_event (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r) (c : ℝ) {N q : ℕ}
    (S : Finset (Fin N)) {b V v s : ℝ} (hb : 0 < b) (hv0 : 0 ≤ v) (hvN : (N : ℝ) * V ≤ v)
    (hbsep : ∀ (d : Fin q → Fin 3 × Bool) (x : Fin q → Pos),
      (∀ k l, k ≠ l → ρs < ‖x k - x l‖) → ∀ z : Phase, |phiFn χ ε σ r f t c x d z| ≤ b)
    (hVsep : ∀ (d : Fin q → Fin 3 × Bool) (x : Fin q → Pos),
      (∀ k l, k ≠ l → ρs < ‖x k - x l‖) →
        ∫ z, phiFn χ ε σ r f t c x d z ^ 2 ∂(phaseLaw f t) ≤ V) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤
        (Fintype.card ((Fin q → Fin N) × (Fin q → Fin 3 × Bool)) : ENNReal) *
          ENNReal.ofReal (Real.exp (-(b⁻¹ * s) + b⁻¹ ^ 2 * v)) ∧
      ∀ Z ∈ G, ∀ (i : Fin q → Fin N) (d : Fin q → Fin 3 × Bool), SepTuple i ρs Z →
        ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image i),
          phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) < s := by
  classical
  haveI := phaseLaw_isProb hf ht
  let A : (Fin q → Fin N) × (Fin q → Fin 3 × Bool) → Set (Fin N → Phase) := fun p =>
    {Z | SepTuple p.1 ρs Z ∧ s ≤ ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image p.1),
      phiFn χ ε σ r f t c (fun k => (Z (p.1 k)).1) p.2 (Z j)}
  have hAm : ∀ p, MeasurableSet (A p) := by
    intro p
    have h1 := measurableSet_sepTuple p.1 ρs
    have h2 : MeasurableSet {Z : Fin N → Phase | s ≤ ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image p.1),
        phiFn χ ε σ r f t c (fun k => (Z (p.1 k)).1) p.2 (Z j)} :=
      measurableSet_le measurable_const
        (Finset.measurable_sum _ fun j _ => measurable_tupleTerm hχ hf ht ε σ r c p.1 p.2 j)
    exact h1.inter h2
  refine ⟨(⋃ p, A p)ᶜ, (MeasurableSet.iUnion hAm).compl, ?_, ?_⟩
  · rw [compl_compl]
    calc Measure.pi (fun _ : Fin N => phaseLaw f t) (⋃ p, A p)
        ≤ ∑ p, Measure.pi (fun _ : Fin N => phaseLaw f t) (A p) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p, ENNReal.ofReal (Real.exp (-(b⁻¹ * s) + b⁻¹ ^ 2 * v)) := by
          refine Finset.sum_le_sum fun p _ => ?_
          exact tuple_bernstein hχ hf ht hε hr0 c p.1 p.2 S hb hv0 hvN
            (fun x hx z => hbsep p.2 x hx z) (fun x hx => hVsep p.2 x hx)
      _ = (Fintype.card ((Fin q → Fin N) × (Fin q → Fin 3 × Bool)) : ENNReal) *
          ENNReal.ofReal (Real.exp (-(b⁻¹ * s) + b⁻¹ ^ 2 * v)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · intro Z hZ i d hsep
    by_contra hcon
    rw [not_lt] at hcon
    apply hZ
    rw [Set.mem_iUnion]
    exact ⟨(i, d), hsep, hcon⟩

/-- Concrete constants of the separated-tuple estimate. -/
noncomputable def sepB (Cd cd : ℝ) (r ρs c : ℝ) (q : ℕ) : ℝ :=
  |c| * ((r ^ 2)⁻¹ + (q : ℝ) * ((ρs / 2) ^ 2)⁻¹ + (q : ℝ) * (rhoBound Cd cd * (3 * ballVol) + 1))

noncomputable def sepV (Cd cd : ℝ) (r ρs c : ℝ) (q : ℕ) : ℝ :=
  c ^ 2 * ((q : ℝ) * (rhoBound Cd cd * (3 * ballVol * r⁻¹)) +
    (q : ℝ) ^ 2 * (rhoBound Cd cd * (24 * ballVol / ρs)))

/-- **E5 (separated centres), concrete form.** With `b = sepB`, `V = sepV` and any `s ≥ 0`
with `N V ≤ s b / 2`, outside a set of probability `card · exp(-s/(2b))` no separated tuple
has free scalar combination `≥ s`. -/
lemma sep_good_half (hχ : RadialCutoff χ) (hf : RepulsiveData T pad Cd cd f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r)
    (hρ : 2 * r < ρs) (c : ℝ) {N q : ℕ} (S : Finset (Fin N)) {s : ℝ} (hs : 0 ≤ s)
    (hb : 0 < sepB Cd cd r ρs c q) (hNV : (N : ℝ) * sepV Cd cd r ρs c q ≤ s * sepB Cd cd r ρs c q / 2) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤
        (Fintype.card ((Fin q → Fin N) × (Fin q → Fin 3 × Bool)) : ENNReal) *
          ENNReal.ofReal (Real.exp (-(s / (2 * sepB Cd cd r ρs c q)))) ∧
      ∀ Z ∈ G, ∀ (i : Fin q → Fin N) (d : Fin q → Fin 3 × Bool), SepTuple i ρs Z →
        ∑ j ∈ S.filter (fun j => j ∉ Finset.univ.image i),
          phiFn χ ε σ r f t c (fun k => (Z (i k)).1) d (Z j) < s := by
  have hv0 : 0 ≤ s * sepB Cd cd r ρs c q / 2 := by positivity
  obtain ⟨G, hG, hmeas, hdet⟩ := sep_good_event hχ hf ht hε hr0 c S (V := sepV Cd cd r ρs c q)
    (v := s * sepB Cd cd r ρs c q / 2) hb hv0 hNV
    (fun d x hx z => phiFn_bound hχ hf ht hε hr0 hρ c x hx d z)
    (fun d x hx => phiFn_sq_integral_le hχ hf ht hε hr0 hρ c x hx d)
    (s := s)
  refine ⟨G, hG, ?_, hdet⟩
  have e : -((sepB Cd cd r ρs c q)⁻¹ * s) + (sepB Cd cd r ρs c q)⁻¹ ^ 2 *
      (s * sepB Cd cd r ρs c q / 2) = -(s / (2 * sepB Cd cd r ρs c q)) := by
    field_simp
    ring
  rw [e] at hmeas
  exact hmeas

end RepulsiveChaos
