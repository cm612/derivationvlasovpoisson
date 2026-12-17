module

public import CoulombCutoff.Long.S2Law.ReferenceDensity
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Infra.Flow.Density
public import CoulombCutoff.Infra.VP.Transport
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-!
# Pieces of the vacuum estimate (rev3 L737-751, step 6 of the proof of Theorem 1; B.1.8, Q9)

Auxiliary lemmas for `vacuum_estimate` (`Long/S1Intro/Vacuum.lean`), with `a_in = f_in/W`:

* `vacuum_initialLaw_prod_ge_le`: the exponential moment (Markov) bound
  `P(∏_i (1 + K/(N a_in(z_i))) ≥ e^λ) ≤ e^{K - λ}` under `(f_in dz)^{⊗N}`; the expectation of the
  product is `(1 + K/N ∫_{f_in > 0} W)^N ≤ e^K` by independence of the `z_i`;
* `vacuum_initialLaw_exists_ratio_lt_le`: `P(min_i a_in(z_i) < b) ≤ N b`
  (`∫_{a_in < b} f_in ≤ b ∫ W = b`);
* `vacuum_ratio_ge_of_rpow_lipschitz`: if `a^s` is `L`-Lipschitz, `a(z) ≥ b` and
  `2 L |y - z| ≤ b^s`, then `a(y) ≥ 2^{-1/s} a(z)`;
* `vacuum_initialReference_pos`, `vacuum_log_initialReference_bounds`: `g_0 > 0` and
  `-C_g/N ≤ log g_0(y) - log f_in(y) ≤ log(1 + 2 C_g W(y)/(N f_in(y)))` where `f_in(y) > 0`
  (from `|φ_h ∗ f_in - f_in| ≤ C_g h W/2`);
* `vacuum_rpow_ratio_lipschitz`, `vacuum_flow_lipschitz`, `vacuum_norm_sub_le_phaseDist`,
  `vacuum_mul_etaScale_rpow`: `a_in^s` and `φ_{0,t}` are Lipschitz, `‖z - z'‖ ≤ d(z, z')`, and
  `N η^{1/s} = N^{-D}` for `s = (1 - β)/(2(D + 1))`.

Differs from the paper: the threshold on `a_in(z_i)` is `b = (K₀ η)^{1/s}` with
`s = (1 - β)/(2(D + 1))` rather than `N^{-D-2}` (so that no restriction to large `N` is needed:
`N b = K₀^{1/s} N^{-D}`); this changes nothing in the argument.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Exponential moment bound** (rev3 L748-750; B.1.8): for a probability density `f_in`, a
nonnegative integrable `W` of mass one and `K ≥ 0`,
`P(∏_i (1 + K/N · W(z_i)/f_in(z_i)) ≥ e^λ) ≤ e^{K - λ}` under `(f_in dz)^{⊗N}` (Markov, with the
expectation `(1 + K/N ∫_{f_in > 0} W)^N ≤ e^K` by independence; `x/0 = 0`). -/
theorem vacuum_initialLaw_prod_ge_le {W fin : Phase → ℝ} (hWm : Measurable W)
    (hWnn : ∀ z, 0 ≤ W z) (hWi : Integrable W) (hW1 : ∫ z, W z = 1) (hfm : Measurable fin)
    (hfnn : ∀ z, 0 ≤ fin z) (hfi : Integrable fin) (hf1 : ∫ z, fin z = 1) (N : ℕ) {K : ℝ}
    (hK : 0 ≤ K) (lam : ℝ) :
    initialLaw fin N {Z | Real.exp lam ≤ ∏ i, (1 + K / N * (W (Z i) / fin (Z i)))} ≤
      ENNReal.ofReal (Real.exp (K - lam)) := by
  set u : Phase → ℝ := fun z => 1 + K / N * (W z / fin z) with hudef
  have hu0 : ∀ z, 0 ≤ u z := fun z => by
    have : 0 ≤ K / N * (W z / fin z) :=
      mul_nonneg (div_nonneg hK (Nat.cast_nonneg _)) (div_nonneg (hWnn z) (hfnn z))
    simp only [hudef]; linarith
  have hum : Measurable u := measurable_const.add (measurable_const.mul (hWm.div hfm))
  have hUm : Measurable (fun z => ENNReal.ofReal (u z)) := ENNReal.measurable_ofReal.comp hum
  set F : Config N → ENNReal := fun Z => ∏ i, ENNReal.ofReal (u (Z i)) with hFdef
  have hFm : Measurable F :=
    Finset.measurable_prod _ fun i _ => hUm.comp (measurable_pi_apply i)
  have hsub : {Z : Config N | Real.exp lam ≤ ∏ i, (1 + K / N * (W (Z i) / fin (Z i)))} ⊆
      {Z | ENNReal.ofReal (Real.exp lam) ≤ F Z} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq, hFdef] at hZ ⊢
    rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hu0 (Z i))]
    exact ENNReal.ofReal_le_ofReal hZ
  have hone : ∫⁻ z, ENNReal.ofReal (u z) ∂(initialMeasure fin) ≤ ENNReal.ofReal (1 + K / N) := by
    unfold initialMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _
      (show Measurable (fun z => ENNReal.ofReal (fin z)) from ENNReal.measurable_ofReal.comp hfm) hUm]
    calc ∫⁻ z, ((fun z => ENNReal.ofReal (fin z)) * fun z => ENNReal.ofReal (u z)) z
        ≤ ∫⁻ z, ENNReal.ofReal (fin z + K / N * W z) := by
          refine lintegral_mono fun z => ?_
          simp only [Pi.mul_apply]
          rw [← ENNReal.ofReal_mul (hfnn z)]
          refine ENNReal.ofReal_le_ofReal ?_
          simp only [hudef]
          rcases (hfnn z).eq_or_lt with h0 | hpos
          · rw [← h0]; simp only [zero_mul]
            have : 0 ≤ K / N * W z := mul_nonneg (div_nonneg hK (Nat.cast_nonneg _)) (hWnn z)
            linarith [hfnn z]
          · field_simp
            rfl
      _ = ENNReal.ofReal (∫ z, (fin z + K / N * W z)) :=
          (ofReal_integral_eq_lintegral_ofReal (hfi.add (hWi.const_mul _))
            (Filter.Eventually.of_forall fun z =>
              add_nonneg (hfnn z) (mul_nonneg (div_nonneg hK (Nat.cast_nonneg _)) (hWnn z)))).symm
      _ = ENNReal.ofReal (1 + K / N) := by
          rw [integral_add hfi (hWi.const_mul _), integral_const_mul, hf1, hW1, mul_one]
  have hint : ∫⁻ Z, F Z ∂(initialLaw fin N) ≤ ENNReal.ofReal (Real.exp K) := by
    have : SigmaFinite (initialMeasure fin) := by unfold initialMeasure; infer_instance
    unfold initialLaw
    rw [hFdef, lintegral_fin_prod_pi (fun _ => fun z => ENNReal.ofReal (u z)) (fun _ => hUm)]
    calc ∏ i : Fin N, ∫⁻ z, ENNReal.ofReal (u z) ∂(initialMeasure fin)
        ≤ ∏ i : Fin N, ENNReal.ofReal (1 + K / N) := Finset.prod_le_prod fun i _ => hone
      _ = ENNReal.ofReal ((1 + K / N) ^ N) := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ENNReal.ofReal_pow (by positivity)]
      _ ≤ ENNReal.ofReal (Real.exp K) :=
          ENNReal.ofReal_le_ofReal (Real.one_add_div_pow_le_exp (by
            have := (Nat.cast_nonneg N : (0 : ℝ) ≤ N); linarith))
  have hM := mul_meas_ge_le_lintegral₀ hFm.aemeasurable (ENNReal.ofReal (Real.exp lam))
    (μ := initialLaw fin N)
  have hpos : ENNReal.ofReal (Real.exp lam) ≠ 0 := by
    rw [ENNReal.ofReal_ne_zero_iff]; exact Real.exp_pos lam
  calc initialLaw fin N {Z | Real.exp lam ≤ ∏ i, (1 + K / N * (W (Z i) / fin (Z i)))}
      ≤ initialLaw fin N {Z | ENNReal.ofReal (Real.exp lam) ≤ F Z} := measure_mono hsub
    _ ≤ ENNReal.ofReal (Real.exp K) / ENNReal.ofReal (Real.exp lam) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact hM.trans hint
    _ = ENNReal.ofReal (Real.exp (K - lam)) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos lam), Real.exp_sub]

/-- **Small values of `a_in`** (rev3 L741; B.1.8): `P(∃ i, f_in(z_i)/W(z_i) < b) ≤ N b` under
`(f_in dz)^{⊗N}`, since `∫_{f_in < b W} f_in ≤ b ∫ W = b`. -/
theorem vacuum_initialLaw_exists_ratio_lt_le {W fin : Phase → ℝ} (hWm : Measurable W)
    (hWpos : ∀ z, 0 < W z) (hWi : Integrable W) (hW1 : ∫ z, W z = 1) (hfm : Measurable fin)
    (hfnn : ∀ z, 0 ≤ fin z) (hfi : Integrable fin) (hf1 : ∫ z, fin z = 1) (N : ℕ) {b : ℝ}
    (hb : 0 ≤ b) :
    initialLaw fin N {Z | ∃ i, fin (Z i) / W (Z i) < b} ≤ ENNReal.ofReal (N * b) := by
  have hprob : IsProbabilityMeasure (initialMeasure fin) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hfi (Filter.Eventually.of_forall hfnn), hf1]
    simp
  set A : Set Phase := {z | fin z / W z < b} with hAdef
  have hA : MeasurableSet A := measurableSet_lt (hfm.div hWm) measurable_const
  have hset : {Z : Config N | ∃ i, fin (Z i) / W (Z i) < b} = ⋃ i, (Function.eval i) ⁻¹' A := by
    ext Z; simp [A]
  have hone : initialMeasure fin A ≤ ENNReal.ofReal b := by
    unfold initialMeasure
    rw [withDensity_apply _ hA]
    calc ∫⁻ z in A, ENNReal.ofReal (fin z) ≤ ∫⁻ z in A, ENNReal.ofReal (b * W z) := by
          refine setLIntegral_mono (ENNReal.measurable_ofReal.comp (hWm.const_mul b)) ?_
          intro z hz
          refine ENNReal.ofReal_le_ofReal ?_
          have h1 : fin z / W z < b := hz
          rw [div_lt_iff₀ (hWpos z)] at h1
          linarith
      _ ≤ ∫⁻ z, ENNReal.ofReal (b * W z) := setLIntegral_le_lintegral _ _
      _ = ENNReal.ofReal (∫ z, b * W z) :=
          (ofReal_integral_eq_lintegral_ofReal (hWi.const_mul b)
            (Filter.Eventually.of_forall fun z => mul_nonneg hb (hWpos z).le)).symm
      _ = ENNReal.ofReal b := by rw [integral_const_mul, hW1, mul_one]
  rw [hset]
  calc initialLaw fin N (⋃ i, Function.eval i ⁻¹' A)
      ≤ ∑ i, initialLaw fin N (Function.eval i ⁻¹' A) := measure_iUnion_fintype_le _ _
    _ = ∑ i : Fin N, initialMeasure fin A := by
        congr 1; funext i
        exact (measurePreserving_eval (fun _ : Fin N => initialMeasure fin) i).measure_preimage
          hA.nullMeasurableSet
    _ ≤ ∑ i : Fin N, ENNReal.ofReal b := Finset.sum_le_sum fun i _ => hone
    _ = ENNReal.ofReal (N * b) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-- **Comparison of `a_in` at nearby points** (rev3 L742-743; B.1.8): if `a ≥ 0`, `a^s` is
`L`-Lipschitz (`s > 0`), `a(z) ≥ b > 0` and `2 L ‖y - z‖ ≤ b^s`, then
`a(y)^s ≥ a(z)^s - L ‖y - z‖ ≥ a(z)^s/2`, so `a(y) ≥ (1/2)^{1/s} a(z)`. -/
theorem vacuum_ratio_ge_of_rpow_lipschitz {a : Phase → ℝ} (ha : ∀ z, 0 ≤ a z) {s L : ℝ}
    (hs : 0 < s) (hL : ∀ y z, |a y ^ s - a z ^ s| ≤ L * ‖y - z‖) {y z : Phase} {b : ℝ}
    (hb : 0 < b) (hz : b ≤ a z) (hyz : 2 * (L * ‖y - z‖) ≤ b ^ s) :
    (1 / 2 : ℝ) ^ (1 / s) * a z ≤ a y := by
  have hbs : b ^ s ≤ a z ^ s := Real.rpow_le_rpow hb.le hz hs.le
  have h1 := (abs_le.1 (hL y z)).1
  have h2 : a z ^ s / 2 ≤ a y ^ s := by linarith
  have hzs : 0 ≤ a z ^ s / 2 := by have := Real.rpow_nonneg (ha z) s; linarith
  have h3 := Real.rpow_le_rpow hzs h2 (show 0 ≤ 1 / s by positivity)
  have e1 : (a y ^ s) ^ (1 / s) = a y := by
    rw [one_div]; exact Real.rpow_rpow_inv (ha y) hs.ne'
  have e2 : (a z ^ s / 2) ^ (1 / s) = (1 / 2 : ℝ) ^ (1 / s) * a z := by
    rw [div_eq_mul_inv, Real.mul_rpow (Real.rpow_nonneg (ha z) s) (by norm_num), mul_comm,
      one_div s, Real.rpow_rpow_inv (ha z) hs.ne', one_div]
  rw [e1, e2] at h3
  exact h3

/-- **Positivity of `g_0`** (rev3 `eq:g`; B.1.8): `g_0 ≥ (f_in + C_g h W/2)/(1 + C_g h) > 0`. -/
theorem vacuum_initialReference_pos {ϕ : Phase → ℝ} {Cg : ℝ} {W fin : Phase → ℝ}
    (hCg : MollifierConstant ϕ Cg W fin) (hW : ∀ z, 0 < W z) (hfnn : ∀ z, 0 ≤ fin z) {N : ℕ}
    (hN : 1 ≤ N) (y : Phase) : 0 < initialReference ϕ Cg W fin N y := by
  have hm := hCg.2 N hN y
  have hC := hCg.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh : 0 < Cg * (N : ℝ)⁻¹ := by positivity
  have hWy := hW y
  have hfy := hfnn y
  unfold initialReference
  have := (abs_le.1 hm).1
  apply div_pos _ (by linarith)
  nlinarith [mul_pos hh hWy]

/-- **Logarithmic comparison of `g_0` and `f_in`** (rev3 L744-746; B.1.8): where `f_in(y) > 0`,
`-C_g/N ≤ log g_0(y) - log f_in(y) ≤ log(1 + 2 C_g/N · W(y)/f_in(y))` (lower:
`g_0 ≥ f_in/(1 + C_g h)` and `log(1 + x) ≤ x`; upper: `g_0 ≤ f_in + 2 C_g h W`). -/
theorem vacuum_log_initialReference_bounds {ϕ : Phase → ℝ} {Cg : ℝ} {W fin : Phase → ℝ}
    (hCg : MollifierConstant ϕ Cg W fin) (hW : ∀ z, 0 < W z) {N : ℕ}
    (hN : 1 ≤ N) {y : Phase} (hy : 0 < fin y) :
    -(Cg / N) ≤ Real.log (initialReference ϕ Cg W fin N y) - Real.log (fin y) ∧
      Real.log (initialReference ϕ Cg W fin N y) - Real.log (fin y) ≤
        Real.log (1 + 2 * Cg / N * (W y / fin y)) := by
  have hm := hCg.2 N hN y
  have hC := hCg.1
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  set h : ℝ := Cg * (N : ℝ)⁻¹ with hhdef
  have hh : 0 < h := by positivity
  have hWy := hW y
  set m := mollify ϕ (N : ℝ)⁻¹ fin y
  have hm1 := (abs_le.1 hm).1
  have hm2 := (abs_le.1 hm).2
  have hg : initialReference ϕ Cg W fin N y = (m + h * W y) / (1 + h) := rfl
  have hgpos : 0 < (m + h * W y) / (1 + h) := by
    apply div_pos _ (by linarith); nlinarith [mul_pos hh hWy]
  have hCN : Cg / N = h := by rw [hhdef, div_eq_mul_inv]
  rw [hg, ← Real.log_div hgpos.ne' hy.ne']
  constructor
  · have hlow : fin y / (1 + h) ≤ (m + h * W y) / (1 + h) := by
      apply div_le_div_of_nonneg_right _ (by linarith); nlinarith [mul_pos hh hWy]
    have hq : 1 / (1 + h) ≤ (m + h * W y) / (1 + h) / fin y := by
      rw [le_div_iff₀ hy]; calc 1 / (1 + h) * fin y = fin y / (1 + h) := by ring
        _ ≤ _ := hlow
    have h1 := Real.log_le_log (by positivity) hq
    rw [one_div, Real.log_inv] at h1
    have h2 := Real.log_le_sub_one_of_pos (show 0 < 1 + h by linarith)
    rw [hCN]; linarith
  · apply Real.log_le_log (div_pos hgpos hy)
    rw [div_le_iff₀ hy]
    have e : (1 + 2 * Cg / N * (W y / fin y)) * fin y = fin y + 2 * h * W y := by
      rw [hhdef]; field_simp
    rw [e, div_le_iff₀ (by linarith)]
    nlinarith [mul_pos hh hWy, mul_pos hh hh]

/-- **`a_in^s` is Lipschitz** (rev3 `eq:data`, L742; B.1.8): for `0 < s < 1`, `(f_in/W)^s ∈ C¹` with
bounded derivative, hence `|a(y)^s - a(z)^s| ≤ L ‖y - z‖` (mean value inequality). -/
theorem vacuum_rpow_ratio_lipschitz {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (h : IsLongDatum W n fin) {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ y z, |(fin y / W y) ^ s - (fin z / W z) ^ s| ≤ L * ‖y - z‖ := by
  obtain ⟨hcd, ⟨C, hC⟩, -⟩ := h.holder s hs0 hs1 (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max C 0, le_max_right _ _, fun y z => ?_⟩
  have hd := hcd.differentiable (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun z => (fin z / W z) ^ s) (s := Set.univ) (x := z) (y := y) (C := max C 0)
    (fun x _ => hd x) (fun x _ => (hC x).2.trans (le_max_left _ _)) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)
  rwa [Real.norm_eq_abs] at this

/-- **The characteristic flow is Lipschitz** (rev3 R3.2.1, L519; B.1.8): `‖φ_{s,t} y - φ_{s,t} z‖ ≤
C ‖y - z‖` for `s, t ∈ [-1, T+1]`, from the derivative bound of `VPBoundsLong`. -/
theorem vacuum_flow_lipschitz {ω : ℝ} {W : Phase → ℝ} {n : ℝ}
    {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase} {T C α : ℝ}
    (hB : VPBoundsLong ω W n f φ T C α) {s t : ℝ} (hs : s ∈ Set.Icc (-1 : ℝ) (T + 1))
    (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1)) (y z : Phase) :
    ‖φ s t y - φ s t z‖ ≤ C * ‖y - z‖ := by
  obtain ⟨hcd, hbd⟩ := hB.flow_bounds s hs t ht
  have hd := hcd.differentiable (by norm_num)
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ s t) (s := Set.univ)
    (x := z) (y := y) (fun x _ => hd x) (fun x _ => (hbd x).1) convex_univ
    (Set.mem_univ _) (Set.mem_univ _)

/-- The (max) norm of `Phase` is at most the paper's distance `d(z, z') = |x - x'| + |v - v'|`
(B.1.8). -/
theorem vacuum_norm_sub_le_phaseDist (z z' : Phase) : ‖z - z'‖ ≤ phaseDist z z' := by
  rw [Prod.norm_def, phaseDist, Prod.fst_sub, Prod.snd_sub]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))

/-- **Exponent arithmetic** (B.1.8): with `s (2(D + 1)) = 1 - β`, `η = N^{-(1-β)/2}` gives
`N η^{1/s} = N^{-D}`. -/
theorem vacuum_mul_etaScale_rpow {β D s : ℝ} (hss : s * (2 * (D + 1)) = 1 - β) (hs0 : 0 < s)
    {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) * etaScale β N ^ (1 / s) = (N : ℝ) ^ (-D) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  unfold etaScale cutoffScale
  have e1 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
    rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one]
  rw [e1, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le]
  have e2 : (1 - β) * -(1 / 2 : ℝ) * (1 / s) = -(D + 1) := by
    rw [← hss]; field_simp
  rw [e2]
  have e3 : (N : ℝ) * (N : ℝ) ^ (-(D + 1)) = (N : ℝ) ^ (1 + -(D + 1)) := by
    rw [Real.rpow_add hN0, Real.rpow_one]
  rw [e3]; congr 1; ring

end CoulombCutoff
