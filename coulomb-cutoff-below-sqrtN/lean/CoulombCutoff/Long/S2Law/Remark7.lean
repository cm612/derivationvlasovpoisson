module

public import CoulombCutoff.Long.S2Law.Deduction
public import CoulombCutoff.MainTheoremLong
public import CoulombCutoff.Long.S1Intro.EntropyAux

/-!
# Remark 7 of rev3: entropy bound for data with moments of any order

Realises Remark 7 of rev3 (L766-775; node B.2.3): for positive data with moments of any order and
`|∇ log f_in(z)| ≲ ⟨z⟩^b`, `b ≥ 0`, the entropy bound holds relative to `f_t^{⊗N}` as well.

Reading (L766-775, Q: "the entropy bound"): the bound of Remark 2(ii) (L229-231),
`sup_{t ≤ T} Ent(F_N(t) | f_t^{⊗N}) ≲ N^{α_β + ν}`, with `Ent(P|Q) = klDiv P Q` (`+∞` when `P`
is not absolutely continuous, as printed). Hypotheses: the assumptions of Theorem 1 (datum of
`eq:data`, `f` a classical solution with `f 0 = f_in`, extended range), `f_in > 0`,
`∫ ⟨z⟩^q f_in < ∞` for every `q ≥ 0` (moments of any order, with `⟨z⟩ = 1 + |z|`), and
`|∇ log f_in(z)| ≤ C_b ⟨z⟩^b`. The constant depends on `ν` and the data (including `b`, `C_b`
and the moments, which are part of the datum `fin`).
Differs from the paper: the paper says "the entropy bound" without a statement; the reading above
follows Remark 2(ii) (Q: unspecified exponent); D3, D6, D17, D19.

Main declarations: `remark7_holds`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory Set

/-- Differentiability of `f_in` from `(f_in/W)^{1/2} ∈ C¹` and `W ∈ C²` (rev3 B.2.3). -/
theorem differentiable_fin_of_isLongDatum {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) : Differentiable ℝ fin := by
  obtain ⟨h1, -, -⟩ := h.holder (1 / 2) (by norm_num) (by norm_num) (1 / 2) (by norm_num)
    (by norm_num)
  have hc : ContDiff ℝ 1 (fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2) :=
    (h.W_contDiff.of_le (by norm_num)).mul (h1.pow 2)
  have key : (fun z => W z * ((fin z / W z) ^ (1 / 2 : ℝ)) ^ 2) = fin := by
    funext z
    have hW := h.W_pos z
    have hq : 0 ≤ fin z / W z := div_nonneg (h.nonneg z) hW.le
    rw [← Real.rpow_natCast, ← Real.rpow_mul hq]
    norm_num
    field_simp
  rw [← key]
  exact hc.differentiable (by norm_num)

/-- Integrability of `(1 + ‖z‖)^q` against the one-particle initial measure. -/
theorem integrable_initialMeasure_pow {fin : Phase → ℝ} (hfin0 : ∀ z, 0 ≤ fin z)
    (hfm : Measurable fin)
    (hmom : ∀ q : ℝ, 0 ≤ q → Integrable (fun z : Phase => (1 + ‖z‖) ^ q * fin z))
    {q : ℝ} (hq : 0 ≤ q) :
    Integrable (fun z : Phase => (1 + ‖z‖) ^ q) (initialMeasure fin) := by
  unfold initialMeasure
  rw [integrable_withDensity_iff_integrable_smul' hfm.ennreal_ofReal
    (ae_of_all _ fun z => ENNReal.ofReal_lt_top)]
  refine (hmom q hq).congr (ae_of_all _ fun z => ?_)
  simp [smul_eq_mul, ENNReal.toReal_ofReal (hfin0 z), mul_comm]

/-- Marginal integrability: a function of one coordinate, under the product initial law. -/
theorem integrable_marginal {N : ℕ} {fin : Phase → ℝ}
    (hprob : IsProbabilityMeasure (initialMeasure fin)) (i : Fin N) {g : Phase → ℝ}
    (hg : Integrable g (initialMeasure fin)) :
    Integrable (fun Z : Config N => g (Z i)) (initialLaw fin N) := by
  unfold initialLaw
  have hmp := measurePreserving_eval (fun _ : Fin N => initialMeasure fin) i
  exact hmp.integrable_comp_of_integrable hg

/-- Marginal integral: `∫ g(Z_i) dP = ∫ g d(f_in dz)` for the product initial law. -/
theorem integral_marginal {N : ℕ} {fin : Phase → ℝ}
    (hprob : IsProbabilityMeasure (initialMeasure fin)) (i : Fin N) {g : Phase → ℝ}
    (hg : Measurable g) :
    ∫ Z : Config N, g (Z i) ∂(initialLaw fin N) = ∫ z, g z ∂(initialMeasure fin) := by
  have hmp : MeasurePreserving (fun Z : Config N => Z i) (initialLaw fin N)
      (initialMeasure fin) := by
    unfold initialLaw
    exact measurePreserving_eval (fun _ : Fin N => initialMeasure fin) i
  calc ∫ Z : Config N, g (Z i) ∂(initialLaw fin N)
      = ∫ z, g z ∂(Measure.map (fun Z : Config N => Z i) (initialLaw fin N)) :=
        (integral_map (measurable_pi_apply i).aemeasurable hg.aestronglyMeasurable).symm
    _ = ∫ z, g z ∂(initialMeasure fin) := by rw [hmp.map_eq]

/-- Mean value bound for `log f_in` on a ball of radius `D` around `z`, with polynomial gradient
bound `|∇ log f_in(y)| ≤ C_b (1 + ‖y‖)^b`. -/
theorem log_fin_lipschitz_ball {fin : Phase → ℝ} {Cb b D : ℝ} (hd : Differentiable ℝ fin)
    (hpos : ∀ z, 0 < fin z) (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hgrad : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ Cb * (1 + ‖z‖) ^ b)
    (z w : Phase) (hzw : ‖z - w‖ ≤ D) :
    |Real.log (fin z) - Real.log (fin w)| ≤ Cb * (1 + ‖z‖ + D) ^ b * ‖z - w‖ := by
  have hCb : 0 ≤ Cb := by
    have h0 := (norm_nonneg _).trans (hgrad 0)
    simpa using h0
  have hdiff : Differentiable ℝ (fun y => Real.log (fin y)) := fun y =>
    ((hd y).hasFDerivAt.log (hpos y).ne').differentiableAt
  have hbd : ∀ x ∈ Metric.closedBall z D,
      ‖fderiv ℝ (fun y => Real.log (fin y)) x‖ ≤ Cb * (1 + ‖z‖ + D) ^ b := by
    intro x hx
    have hxz : ‖x - z‖ ≤ D := by
      have := Metric.mem_closedBall.1 hx
      rwa [dist_eq_norm] at this
    have hxn : ‖x‖ ≤ ‖z‖ + D := by
      have := norm_sub_norm_le x z
      linarith
    refine (hgrad x).trans (mul_le_mul_of_nonneg_left ?_ hCb)
    exact Real.rpow_le_rpow (by positivity) (by linarith) hb
  have hwmem : w ∈ Metric.closedBall z D := by
    rw [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev]
    exact hzw
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hdiff y) hbd
    (convex_closedBall z D) hwmem (Metric.mem_closedBall_self hD)
  rw [Real.norm_eq_abs] at this
  exact this

/-- **Remark 7 of rev3** (L766-775; B.2.3). -/
theorem remark7_holds :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ c : ℝ,
    0 < c → ∀ C₀ ν : ℝ, 0 < ν → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    IsLongDatum W n fin → (∀ z, 0 < fin z) →
    (∀ q : ℝ, 0 ≤ q → Integrable (fun z : Phase => (1 + ‖z‖) ^ q * fin z)) →
    ∀ b Cb : ℝ, 0 ≤ b → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ Cb * (1 + ‖z‖) ^ b) →
    ∃ C : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
      ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∀ t ∈ Set.Icc (0 : ℝ) T,
        InformationTheory.klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (alphaBeta β + ν)) := by
  intro ω hωmem T hT β hβ c hc C₀ ν hν W n fin hdata hfpos hmom b Cb hb hgrad
  have hω : ω = 1 ∨ ω = -1 := by simpa using hωmem
  have hfd : Differentiable ℝ fin := differentiable_fin_of_isLongDatum hdata
  have hfinm : Measurable fin := hfd.continuous.measurable
  have hfnn : ∀ z, 0 ≤ fin z := fun z => (hfpos z).le
  have hprobM : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hdata.integrable (Filter.Eventually.of_forall hfnn),
      hdata.integral_eq_one]
    simp
  have hCb : 0 ≤ Cb := by
    have h0 := (norm_nonneg _).trans (hgrad 0)
    simpa using h0
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = 2 + 4 * β * (1 + b) := ⟨_, rfl⟩
  have hp0 : 0 < p := by
    rw [hp]
    nlinarith [mul_nonneg (by linarith [hβ.1] : (0 : ℝ) ≤ β) (by linarith : (0 : ℝ) ≤ 1 + b)]
  obtain ⟨Cp, hCp⟩ := long_main_holds ω hωmem T hT β hβ c hc C₀ p ν hp0 hν W n fin hdata
  obtain ⟨Cw, αw, hvb⟩ := vp_bounds_long ω hωmem T hT W n fin hdata
  obtain ⟨Gw, hGw⟩ : ∃ G : ℝ, G = |Cw| * ((1 + |C₀| + |Cw|) * Real.exp T) := ⟨_, rfl⟩
  obtain ⟨Kc, hKc⟩ : ∃ K : ℝ, K = Cb * Gw * (1 + Gw) ^ b := ⟨_, rfl⟩
  obtain ⟨M2, hM2⟩ : ∃ M : ℝ, M = ∫ z, (1 + ‖z‖) ^ (2 * b) ∂(initialMeasure fin) := ⟨_, rfl⟩
  have hM2int : Integrable (fun z : Phase => (1 + ‖z‖) ^ (2 * b)) (initialMeasure fin) :=
    integrable_initialMeasure_pow hfnn hfinm hmom (by linarith)
  have hM20 : 0 ≤ M2 := by
    rw [hM2]
    exact integral_nonneg fun z => by positivity
  refine ⟨|Cp| + |Cp| / 2 + Kc ^ 2 * M2 / 2, ?_⟩
  intro f hf hf0 hdisp N hN Kε hKε Φ hΦ t ht
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hC₀ : 0 ≤ C₀ := by
    have h := hKε.lipConst_nonneg
    exact (mul_nonneg_iff_of_pos_right (by positivity)).1 h
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = (N : ℝ) ^ (2 * β) := ⟨_, rfl⟩
  have he : (cutoffScale β N)⁻¹ ^ 2 = X := by
    rw [hX]
    unfold cutoffScale
    rw [← Real.rpow_neg hN0.le, neg_neg, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    ring_nf
  have hX1 : 1 ≤ X := by
    rw [hX]
    exact Real.one_le_rpow hNr (by linarith [hβ.1])
  have hXpos : 0 < X := by linarith
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω hf
  have hvbf := hvb f hf hf0 φ hφ
  have hI0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by norm_num, by linarith⟩
  have hCw0 : 0 ≤ Cw := (norm_nonneg _).trans (((hvbf.flow_bounds 0 hI0 0 hI0).2 0).1)
  have hCwabs : |Cw| = Cw := abs_of_nonneg hCw0
  have hGw0 : 0 ≤ Gw := by rw [hGw]; positivity
  have hfm_t : Measurable (f t) :=
    (hf.contDiff.continuous.comp (Continuous.prodMk_right t)).measurable
  have hfpos_t : ∀ z, 0 < f t z := fun z => by
    rw [← vpSolution_comp_characteristic hω hf hφ 0 t z, hf0]
    exact hfpos _
  have hmass : ∫ z, f t z = 1 := vp_mass_eq_one_of_isLongDatum hω hdata hf hf0 t
  have hΦc := continuous_particleFlow_of_isCutoffKernel hKε hΦ
  have hprob := isProbabilityMeasure_initialLaw_of_isLongDatum hdata N
  obtain ⟨-, hbad, -⟩ := hCp f hf hf0 hdisp φ hφ N hN Kε hKε Φ hΦ
  -- displacement and the polynomial bound on the particle gradients
  obtain ⟨D0, hD0⟩ : ∃ D : ℝ, D = Cw * (((1 + |C₀|) * X + Cw) * Real.exp t) := ⟨_, rfl⟩
  have hD0nn : 0 ≤ D0 := by
    rw [hD0]
    have h1 : 0 ≤ (1 + |C₀|) * X + Cw := by nlinarith [abs_nonneg C₀]
    exact mul_nonneg hCw0 (mul_nonneg h1 (Real.exp_nonneg t))
  have hdist : ∀ (Z : Config N) (i : Fin N), ‖Z i - φ 0 t (Φ t Z i)‖ ≤ D0 := by
    intro Z i
    have h := particle_char_dist_le hω hε hKε hΦ hf hφ hvbf ht Z i
    rw [he] at h
    rw [hD0]
    exact h
  have hGD : D0 ≤ Gw * X := by
    rw [hD0, hGw, hCwabs]
    have hexp : Real.exp t ≤ Real.exp T := Real.exp_le_exp.2 ht.2
    have hXle : (1 + |C₀|) * X + Cw ≤ (1 + |C₀| + Cw) * X := by
      nlinarith [mul_nonneg hCw0 (sub_nonneg.2 hX1), abs_nonneg C₀]
    calc Cw * (((1 + |C₀|) * X + Cw) * Real.exp t)
        ≤ Cw * (((1 + |C₀| + Cw) * X) * Real.exp T) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hXle hexp (Real.exp_nonneg t)
            (mul_nonneg (by linarith [abs_nonneg C₀]) (by linarith))) hCw0
      _ = Cw * ((1 + |C₀| + Cw) * Real.exp T) * X := by ring
  obtain ⟨K1, hK1⟩ : ∃ K : ℝ, K = Cb * (1 + D0) ^ b * D0 := ⟨_, rfl⟩
  have hK1nn : 0 ≤ K1 := by
    rw [hK1]
    exact mul_nonneg (mul_nonneg hCb (Real.rpow_nonneg (by linarith) _)) hD0nn
  obtain ⟨Zp, hZp⟩ : ∃ Z : ℝ, Z = (N : ℝ) ^ (2 * β * (1 + b)) := ⟨_, rfl⟩
  have hK1Z : K1 ≤ Kc * Zp := by
    have hZX : Zp = X * X ^ b := by
      have h1 : (N : ℝ) ^ (2 * β * (1 + b)) = X ^ (1 + b) := by
        rw [hX, ← Real.rpow_mul hN0.le]
      rw [hZp, h1, Real.rpow_add hXpos, Real.rpow_one]
    have hA : (1 + D0) ^ b ≤ ((1 + Gw) * X) ^ b :=
      Real.rpow_le_rpow (by linarith) (by nlinarith) hb
    calc K1 = Cb * (1 + D0) ^ b * D0 := hK1
      _ ≤ Cb * ((1 + Gw) * X) ^ b * (Gw * X) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hCb) hGD hD0nn
            (mul_nonneg hCb (Real.rpow_nonneg (by nlinarith) _))
      _ = Kc * (X * X ^ b) := by
          rw [hKc, Real.mul_rpow (by linarith) (by linarith)]
          ring
      _ = Kc * Zp := by rw [hZX]
  -- pointwise bounds on the particle terms
  have hpt_a : ∀ (Z : Config N) (i : Fin N),
      |Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))| ≤ K1 * (1 + ‖Z i‖) ^ b := by
    intro Z i
    have h := log_fin_lipschitz_ball hfd hfpos hb hD0nn hgrad (Z i) (φ 0 t (Φ t Z i))
      (hdist Z i)
    have hr : (1 + ‖Z i‖ + D0) ^ b ≤ (1 + D0) ^ b * (1 + ‖Z i‖) ^ b := by
      rw [← Real.mul_rpow (x := 1 + D0) (y := 1 + ‖Z i‖) (by linarith)
        (by positivity)]
      exact Real.rpow_le_rpow (by linarith [norm_nonneg (Z i)])
        (by nlinarith [mul_nonneg hD0nn (norm_nonneg (Z i))]) hb
    calc _ ≤ Cb * (1 + ‖Z i‖ + D0) ^ b * ‖Z i - φ 0 t (Φ t Z i)‖ := h
      _ ≤ Cb * ((1 + D0) ^ b * (1 + ‖Z i‖) ^ b) * D0 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr hCb) (hdist Z i) (norm_nonneg _)
            (mul_nonneg hCb (mul_nonneg (Real.rpow_nonneg (by linarith) _) (by positivity)))
      _ = K1 * (1 + ‖Z i‖) ^ b := by rw [hK1]; ring
  have hsq_pow : ∀ z : Phase, (1 + ‖z‖) ^ (2 * b) = ((1 + ‖z‖) ^ b) ^ 2 := by
    intro z
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  have hpt_sq : ∀ (Z : Config N) (i : Fin N),
      (Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))) ^ 2 ≤
        K1 ^ 2 * (1 + ‖Z i‖) ^ (2 * b) := by
    intro Z i
    rw [hsq_pow]
    calc (Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))) ^ 2
        = |Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))| ^ 2 := (sq_abs _).symm
      _ ≤ (K1 * (1 + ‖Z i‖) ^ b) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hpt_a Z i) 2
      _ = K1 ^ 2 * ((1 + ‖Z i‖) ^ b) ^ 2 := mul_pow _ _ _
  have hlam2 : ∀ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * (1 + ‖Z i‖) ^ (2 * b) := by
    intro Z
    rw [logRatio_eq_sum hω hC₀ hε hKε hΦ hf hf0 hφ hfpos Z]
    have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin N)))
      (f := fun i => Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i))))
    rw [Finset.card_univ, Fintype.card_fin] at hcs
    calc _ ≤ (N : ℝ) * ∑ i : Fin N,
          (Real.log (fin (Z i)) - Real.log (fin (φ 0 t (Φ t Z i)))) ^ 2 := by
          exact_mod_cast hcs
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hpt_sq Z i)
          (Nat.cast_nonneg N)
  -- integrability and the integral of `λ²`
  have hgm : Measurable (fun z : Phase => (1 + ‖z‖) ^ (2 * b)) :=
    (Continuous.rpow_const (continuous_const.add continuous_norm)
      (fun _ => Or.inr (by linarith))).measurable
  have hmarg : ∀ i : Fin N,
      Integrable (fun Z : Config N => (1 + ‖Z i‖) ^ (2 * b)) (initialLaw fin N) :=
    fun i => integrable_marginal hprobM i hM2int
  have hRHSint : Integrable (fun Z : Config N =>
      (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * (1 + ‖Z i‖) ^ (2 * b)) (initialLaw fin N) :=
    ((integrable_finsetSum _ fun i _ => (hmarg i).const_mul (K1 ^ 2))).const_mul (N : ℝ)
  have hlammeas : Measurable (logRatio Φ f fin t) := logRatio_measurable hΦc hfinm hfm_t
  have hlam2int : Integrable (fun Z : Config N => (logRatio Φ f fin t Z) ^ 2)
      (initialLaw fin N) := by
    refine Integrable.mono' hRHSint (hlammeas.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hlam2 Z
  have hlamint : Integrable (logRatio Φ f fin t) (initialLaw fin N) := by
    refine Integrable.mono' ((integrable_const (1 : ℝ)).add hlam2int) hlammeas.aestronglyMeasurable
      (ae_of_all _ fun Z => ?_)
    rw [Real.norm_eq_abs]
    show |logRatio Φ f fin t Z| ≤ 1 + (logRatio Φ f fin t Z) ^ 2
    nlinarith [sq_abs (logRatio Φ f fin t Z), sq_nonneg (|logRatio Φ f fin t Z| - 1)]
  have hlam2_le : ∫ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ∂(initialLaw fin N) ≤
      (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * M2 := by
    calc ∫ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ∂(initialLaw fin N)
        ≤ ∫ Z : Config N, (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * (1 + ‖Z i‖) ^ (2 * b)
            ∂(initialLaw fin N) := integral_mono hlam2int hRHSint (fun Z => hlam2 Z)
      _ = (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * M2 := by
          rw [integral_const_mul, integral_finsetSum _ fun i _ => (hmarg i).const_mul _]
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_const_mul, integral_marginal hprobM i hgm, ← hM2]
  have hsum : (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * M2 = (N : ℝ) ^ 2 * (K1 ^ 2 * M2) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = (N : ℝ) ^ p := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by
    rw [hθ]
    exact Real.rpow_pos_of_pos hN0 p
  have hNp : θ = (N : ℝ) ^ 2 * Zp ^ 2 := by
    rw [hθ, hp, hZp, ← Real.rpow_natCast ((N : ℝ) ^ (2 * β * (1 + b))) 2,
      ← Real.rpow_mul hN0.le, ← Real.rpow_natCast (N : ℝ) 2, ← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have hK1sq : K1 ^ 2 ≤ Kc ^ 2 * Zp ^ 2 := by
    calc K1 ^ 2 ≤ (Kc * Zp) ^ 2 := pow_le_pow_left₀ hK1nn hK1Z 2
      _ = Kc ^ 2 * Zp ^ 2 := mul_pow _ _ _
  have hlam2' : ∫ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ∂(initialLaw fin N) ≤
      Kc ^ 2 * M2 * θ := by
    calc _ ≤ (N : ℝ) * ∑ i : Fin N, K1 ^ 2 * M2 := hlam2_le
      _ = (N : ℝ) ^ 2 * (K1 ^ 2 * M2) := hsum
      _ ≤ (N : ℝ) ^ 2 * ((Kc ^ 2 * Zp ^ 2) * M2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hK1sq hM20) (sq_nonneg _)
      _ = Kc ^ 2 * M2 * θ := by rw [hNp]; ring
  have hint_bound : (2 * θ)⁻¹ * ∫ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ∂(initialLaw fin N)
      ≤ Kc ^ 2 * M2 / 2 := by
    have h2θ : (0 : ℝ) ≤ (2 * θ)⁻¹ := inv_nonneg.2 (by linarith)
    calc _ ≤ (2 * θ)⁻¹ * (Kc ^ 2 * M2 * θ) := mul_le_mul_of_nonneg_left hlam2' h2θ
      _ = Kc ^ 2 * M2 / 2 := by field_simp
  -- the bad set and the good threshold
  have hα : 0 ≤ alphaBeta β + ν := by
    have h1 : 0 ≤ alphaBeta β := by
      unfold alphaBeta
      exact le_max_of_le_left (by linarith [hβ.1])
    linarith
  have hNa : (1 : ℝ) ≤ (N : ℝ) ^ (alphaBeta β + ν) := Real.one_le_rpow hNr hα
  have hNa0 : (0 : ℝ) ≤ (N : ℝ) ^ (alphaBeta β + ν) := by linarith
  obtain ⟨S, hS⟩ : ∃ S : Set (Config N),
      S = {Z : Config N | |Cp| * (N : ℝ) ^ (alphaBeta β + ν) < logRatio Φ f fin t Z} :=
    ⟨_, rfl⟩
  have hSm : MeasurableSet S := by
    rw [hS]
    exact measurableSet_lt measurable_const hlammeas
  have hSbad : initialLaw fin N S ≤ ENNReal.ofReal (Cp * (N : ℝ) ^ (-p)) := by
    refine le_trans (measure_mono ?_) hbad
    intro Z₀ hZ
    simp only [hS, Set.mem_ofPred_eq] at hZ
    simp only [Set.mem_ofPred_eq]
    intro hgood
    have h1 := (hgood.2 t ht).2.2
    have h2 : Cp * (N : ℝ) ^ (alphaBeta β + ν) ≤ |Cp| * (N : ℝ) ^ (alphaBeta β + ν) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) hNa0
    linarith [le_abs_self (logRatio Φ f fin t Z₀)]
  have hμS : (initialLaw fin N S).toReal ≤ |Cp| * (N : ℝ) ^ (-p) := by
    refine ENNReal.toReal_le_of_le_ofReal (by positivity)
      (hSbad.trans (ENNReal.ofReal_le_ofReal ?_))
    exact mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)
  have hθinv : θ * (N : ℝ) ^ (-p) = 1 := by
    rw [hθ, Real.rpow_neg hN0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hN0 p).ne']
  -- AM-GM splitting of `λ` on the threshold set
  have hamgm : ∀ Z : Config N, logRatio Φ f fin t Z ≤
      |Cp| * (N : ℝ) ^ (alphaBeta β + ν) + (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2 +
        S.indicator (fun _ => θ / 2) Z := by
    intro Z
    by_cases hZ : Z ∈ S
    · rw [Set.indicator_of_mem hZ]
      have key : logRatio Φ f fin t Z ≤ (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2 + θ / 2 := by
        have e : (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2 + θ / 2 - logRatio Φ f fin t Z =
            (logRatio Φ f fin t Z - θ) ^ 2 / (2 * θ) := by
          field_simp
          ring
        have : 0 ≤ (logRatio Φ f fin t Z - θ) ^ 2 / (2 * θ) :=
          div_nonneg (sq_nonneg _) (by linarith)
        linarith
      have := mul_nonneg (abs_nonneg Cp) hNa0
      linarith
    · rw [Set.indicator_of_notMem hZ]
      rw [hS] at hZ
      simp only [Set.mem_ofPred_eq, not_lt] at hZ
      have : 0 ≤ (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2 :=
        mul_nonneg (inv_nonneg.2 (by linarith)) (sq_nonneg _)
      have h3 : 0 ≤ θ / 2 := by linarith
      linarith [h3]
  have hθμ : θ / 2 * (initialLaw fin N S).toReal ≤ |Cp| / 2 := by
    calc θ / 2 * (initialLaw fin N S).toReal ≤ θ / 2 * (|Cp| * (N : ℝ) ^ (-p)) :=
          mul_le_mul_of_nonneg_left hμS (by linarith)
      _ = |Cp| / 2 * (θ * (N : ℝ) ^ (-p)) := by ring
      _ = |Cp| / 2 := by rw [hθinv, mul_one]
  -- the entropy identity and the final estimate
  have hSind : Integrable (S.indicator (fun _ => θ / 2)) (initialLaw fin N) :=
    (integrable_const _).indicator hSm
  have hintegral : ∫ Z : Config N, logRatio Φ f fin t Z ∂(initialLaw fin N) ≤
      |Cp| * (N : ℝ) ^ (alphaBeta β + ν) + (2 * θ)⁻¹ *
        ∫ Z : Config N, (logRatio Φ f fin t Z) ^ 2 ∂(initialLaw fin N) +
        θ / 2 * (initialLaw fin N S).toReal := by
    calc ∫ Z : Config N, logRatio Φ f fin t Z ∂(initialLaw fin N)
        ≤ ∫ Z : Config N, (|Cp| * (N : ℝ) ^ (alphaBeta β + ν) +
            (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2 + S.indicator (fun _ => θ / 2) Z)
            ∂(initialLaw fin N) :=
          integral_mono hlamint
            (((integrable_const _).add (hlam2int.const_mul _)).add hSind) hamgm
      _ = _ := by
          have hA : Integrable (fun Z : Config N => |Cp| * (N : ℝ) ^ (alphaBeta β + ν) +
              (2 * θ)⁻¹ * (logRatio Φ f fin t Z) ^ 2) (initialLaw fin N) :=
            (integrable_const _).add (hlam2int.const_mul _)
          rw [integral_add hA hSind,
            integral_add (integrable_const _) (hlam2int.const_mul _), integral_const,
            integral_const_mul, integral_indicator_const _ hSm]
          simp [measureReal_def, smul_eq_mul]
          ring
  have hfin : (|Cp| + |Cp| / 2 + Kc ^ 2 * M2 / 2) * (N : ℝ) ^ (alphaBeta β + ν) =
      |Cp| * (N : ℝ) ^ (alphaBeta β + ν) + |Cp| / 2 * (N : ℝ) ^ (alphaBeta β + ν) +
        Kc ^ 2 * M2 / 2 * (N : ℝ) ^ (alphaBeta β + ν) := by ring
  have hK2 : 0 ≤ Kc ^ 2 * M2 / 2 := div_nonneg (mul_nonneg (sq_nonneg _) hM20) (by norm_num)
  have h1 : |Cp| / 2 ≤ |Cp| / 2 * (N : ℝ) ^ (alphaBeta β + ν) :=
    le_mul_of_one_le_right (by positivity) hNa
  have h2 : Kc ^ 2 * M2 / 2 ≤ Kc ^ 2 * M2 / 2 * (N : ℝ) ^ (alphaBeta β + ν) :=
    le_mul_of_one_le_right hK2 hNa
  have hbound : ∫ Z : Config N, logRatio Φ f fin t Z ∂(initialLaw fin N) ≤
      (|Cp| + |Cp| / 2 + Kc ^ 2 * M2 / 2) * (N : ℝ) ^ (alphaBeta β + ν) := by
    rw [hfin]
    linarith [hintegral, hint_bound, hθμ]
  show InformationTheory.klDiv ((initialLaw fin N).map (Φ t))
      (Measure.pi (fun _ : Fin N => vlasovMeasure f t)) ≤ _
  rw [klDiv_map_eq_ofReal_integral_logRatio hε hC₀ hKε hΦ hfinm hfnn hfm_t hfpos_t hmass hlamint]
  exact ENNReal.ofReal_le_ofReal hbound

end CoulombCutoff
