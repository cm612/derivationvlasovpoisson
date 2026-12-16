module

public import CoulombCutoff.Short.S4Average.TwoPartnersAux
public import CoulombCutoff.Short.S4Average.Exponents
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Infra.Probability.Laplace

/-!
# Two partners: the Laplace trick on the product space

Auxiliary results for rev4 L713-728 (node A.S4.20; R4.4.17b; Q11, Q16), used by `LaplaceTail.lean`.
* `lintegral_pi_prod_le`: under `μ^{⊗N}`, for a kernel `G(Z, w) ≥ 0` depending on `Z` only through
  the coordinates in `I` and with `∫ G(Z, w) dμ(w) ≤ c` for every `Z`, and `S` disjoint from `I`,
  `∫ ∏_{j∈S} G(Z, z_j) dμ^{⊗N}(Z) ≤ c^{|S|}` ("integrate the `J` variables one at a time";
  `lintegral_pi_centre` and Tonelli at each step).
* `pi_laplace_le`: the Laplace trick for one sign.  For `X(Z, ·)` depending on `Z` through the
  coordinates in `I`, centred with `N ∫ X(Z, ·)² ≤ V` on an event `A` of the `I` variables,
  `0 ≤ λ`, `λ b ≤ 1`: `μ^{⊗N}{θ < ∑_{j∈J} X(Z, z_j), Z ∈ A, |X(Z, z_j)| ≤ b ∀ j ∈ J} ≤
  exp(2 λ² V - λ θ)`.  Proof: on the event `e^{λ ∑ X_j} ≤ ∏ (1 + λ X_j + 2 λ² X_j²)`
  (`exp_le_one_add_add_two_mul_sq`, A.I6.11; the polynomial is positive); each factor integrates
  to `1 + 2 λ² ∫ X² ≤ exp(2 λ² V/N)` (centring kills the linear term); `|J| ≤ N`; Markov.
* `eventually_log_rpow_mul_le`: `K (log N)^κ N^e ≤ 1` eventually, for `e < 0`.
* `AvgCtx.measurable_Xfun`, `AvgCtx.Xfun_congr`, `AvgCtx.aVec_congr`: joint measurability of
  `(Z, z) ↦ X(z)` and its dependence on the variables in `I` only.

Differs from the paper: the conditional integral is taken against a truncated kernel (`1` off the
event of the `I`-variables bounds) rather than conditionally on that event.

Main declarations: `lintegral_pi_prod_le`, `pi_laplace_le`, `eventually_log_rpow_mul_le`,
`AvgCtx.measurable_Xfun`, `AvgCtx.Xfun_congr`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Integrating the `S` variables one at a time** (A.S4.20): for `G(Z, w)` depending on `Z`
only through the coordinates in `I`, `∫ G(Z, w) dμ(w) ≤ c` for all `Z`, and `S ∩ I = ∅`,
`∫ ∏_{j∈S} G(Z, z_j) dμ^{⊗N} ≤ c^{|S|}`. -/
theorem lintegral_pi_prod_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (I : Finset (Fin N)) (G : (Fin N → α) → α → ENNReal)
    (hG : Measurable (Function.uncurry G))
    (hGI : ∀ Z Z' : Fin N → α, (∀ i ∈ I, Z i = Z' i) → G Z = G Z')
    (c : ENNReal) (hc : ∀ Z, ∫⁻ w, G Z w ∂μ ≤ c) (S : Finset (Fin N)) (hS : Disjoint S I) :
    ∫⁻ Z, ∏ j ∈ S, G Z (Z j) ∂Measure.pi (fun _ : Fin N => μ) ≤ c ^ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j S hjS ih =>
    have hjI : j ∉ I := Finset.disjoint_left.1 hS (Finset.mem_insert_self j S)
    have ih' := ih (Finset.disjoint_of_subset_left (Finset.subset_insert j S) hS)
    have hHm : Measurable (fun Z : Fin N → α => ∏ k ∈ S, G Z (Z k)) :=
      Finset.measurable_prod S fun k _ =>
        hG.comp (measurable_id.prodMk (measurable_pi_apply k))
    have hupd : ∀ (Z : Fin N → α) (z : α), ∀ i ∈ I, Function.update Z j z i = Z i :=
      fun Z z i hi => Function.update_of_ne (by rintro rfl; exact hjI hi) _ _
    have hHupd : ∀ (Z : Fin N → α) (z : α),
        ∏ k ∈ S, G (Function.update Z j z) (Function.update Z j z k) = ∏ k ∈ S, G Z (Z k) := by
      intro Z z
      refine Finset.prod_congr rfl fun k hk => ?_
      rw [hGI _ _ (hupd Z z), Function.update_of_ne (by rintro rfl; exact hjS hk)]
    have hm2 : Measurable (Function.uncurry
        fun (z : α) (Z : Fin N → α) => G Z z * ∏ k ∈ S, G Z (Z k)) :=
      (hG.comp (measurable_snd.prodMk measurable_fst)).mul (hHm.comp measurable_snd)
    have hm3 : Measurable (Function.uncurry
        fun (Z : Fin N → α) (z : α) => G Z z * ∏ k ∈ S, G Z (Z k)) :=
      hG.mul (hHm.comp measurable_fst)
    have hGZ : ∀ Z : Fin N → α, Measurable (G Z) := fun Z =>
      hG.comp (measurable_const.prodMk measurable_id)
    simp_rw [Finset.prod_insert hjS]
    rw [Finset.card_insert_of_notMem hjS, pow_succ]
    calc ∫⁻ Z, G Z (Z j) * ∏ k ∈ S, G Z (Z k) ∂Measure.pi (fun _ : Fin N => μ)
        = ∫⁻ z, ∫⁻ Z, G (Function.update Z j z) z *
            ∏ k ∈ S, G (Function.update Z j z) (Function.update Z j z k)
              ∂Measure.pi (fun _ : Fin N => μ) ∂μ :=
          lintegral_pi_centre μ j (fun z Z => G Z z * ∏ k ∈ S, G Z (Z k)) hm2
      _ = ∫⁻ z, ∫⁻ Z, G Z z * ∏ k ∈ S, G Z (Z k) ∂Measure.pi (fun _ : Fin N => μ) ∂μ := by
          refine lintegral_congr fun z => lintegral_congr fun Z => ?_
          rw [hHupd Z z, hGI _ _ (hupd Z z)]
      _ = ∫⁻ Z, ∫⁻ z, G Z z * ∏ k ∈ S, G Z (Z k) ∂μ ∂Measure.pi (fun _ : Fin N => μ) :=
          (lintegral_lintegral_swap hm3.aemeasurable).symm
      _ = ∫⁻ Z, (∫⁻ z, G Z z ∂μ) * ∏ k ∈ S, G Z (Z k) ∂Measure.pi (fun _ : Fin N => μ) := by
          refine lintegral_congr fun Z => ?_
          rw [lintegral_mul_const _ (hGZ Z)]
      _ ≤ ∫⁻ Z, c * ∏ k ∈ S, G Z (Z k) ∂Measure.pi (fun _ : Fin N => μ) :=
          lintegral_mono fun Z => by gcongr; exact hc Z
      _ = c * ∫⁻ Z, ∏ k ∈ S, G Z (Z k) ∂Measure.pi (fun _ : Fin N => μ) :=
          lintegral_const_mul _ hHm
      _ ≤ c * c ^ S.card := by gcongr
      _ = c ^ S.card * c := mul_comm _ _

/-- `1 + x + 2 x² > 0`. -/
theorem one_add_add_two_mul_sq_pos (x : ℝ) : 0 < 1 + x + 2 * x ^ 2 := by
  have h : 1 + x + 2 * x ^ 2 = 2 * (x + 1 / 4) ^ 2 + 7 / 8 := by ring
  rw [h]
  have := sq_nonneg (x + 1 / 4)
  linarith

/-- **The Laplace trick for one sign** (A.S4.20; R4.4.17b): see the module docstring. -/
theorem pi_laplace_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (hN : 1 ≤ N) (I J : Finset (Fin N)) (hJI : Disjoint J I)
    (X : (Fin N → α) → α → ℝ) (hXm : Measurable (Function.uncurry X))
    (hXI : ∀ Z Z' : Fin N → α, (∀ i ∈ I, Z i = Z' i) → X Z = X Z')
    (A : Set (Fin N → α)) (hAm : MeasurableSet A)
    (hAI : ∀ Z Z' : Fin N → α, (∀ i ∈ I, Z i = Z' i) → Z ∈ A → Z' ∈ A)
    (V : ℝ) (hV : 0 ≤ V)
    (hX : ∀ Z ∈ A, Integrable (X Z) μ ∧ Integrable (fun w => X Z w ^ 2) μ ∧
      ∫ w, X Z w ∂μ = 0 ∧ (N : ℝ) * ∫ w, X Z w ^ 2 ∂μ ≤ V)
    (lam b θ : ℝ) (hlam : 0 ≤ lam) (hlb : lam * b ≤ 1) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | θ < ∑ j ∈ J, X Z (Z j) ∧ Z ∈ A ∧ ∀ j ∈ J, |X Z (Z j)| ≤ b} ≤
      ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V - lam * θ)) := by
  classical
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  -- the polynomial `q = 1 + λX + 2λ²X²` and the truncated kernel `G`
  obtain ⟨q, hq⟩ : ∃ q : (Fin N → α) → α → ℝ,
      q = fun Z w => 1 + lam * X Z w + 2 * lam ^ 2 * X Z w ^ 2 := ⟨_, rfl⟩
  have hq0 : ∀ Z w, 0 < q Z w := fun Z w => by
    have h := one_add_add_two_mul_sq_pos (lam * X Z w)
    rw [hq]
    have e : 1 + lam * X Z w + 2 * (lam * X Z w) ^ 2 =
        1 + lam * X Z w + 2 * lam ^ 2 * X Z w ^ 2 := by ring
    rw [e] at h
    exact h
  have hqm : Measurable (Function.uncurry q) := by
    rw [hq]
    exact (measurable_const.add (measurable_const.mul hXm)).add
      (measurable_const.mul (hXm.pow_const 2))
  obtain ⟨G, hG⟩ : ∃ G : (Fin N → α) → α → ENNReal,
      G = fun Z w => if Z ∈ A then ENNReal.ofReal (q Z w) else 1 := ⟨_, rfl⟩
  have hGm : Measurable (Function.uncurry G) := by
    rw [hG]
    exact Measurable.ite (hAm.preimage measurable_fst) (ENNReal.measurable_ofReal.comp hqm)
      measurable_const
  have hGI : ∀ Z Z' : Fin N → α, (∀ i ∈ I, Z i = Z' i) → G Z = G Z' := by
    intro Z Z' hZ
    have hA : Z ∈ A ↔ Z' ∈ A := ⟨hAI Z Z' hZ, hAI Z' Z fun i hi => (hZ i hi).symm⟩
    rw [hG, hq]
    funext w
    simp only [hXI Z Z' hZ, hA]
  -- one factor
  have hc : ∀ Z, ∫⁻ w, G Z w ∂μ ≤ ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V / N)) := by
    intro Z
    by_cases hZ : Z ∈ A
    · obtain ⟨hi1, hi2, hc0, hv⟩ := hX Z hZ
      have hGZ : G Z = fun w => ENNReal.ofReal (q Z w) := by
        rw [hG]; funext w; simp only [hZ, ↓reduceIte]
      have hqi : Integrable (q Z) μ := by
        rw [hq]
        exact ((integrable_const 1).add (hi1.const_mul lam)).add (hi2.const_mul _)
      rw [hGZ, ← ofReal_integral_eq_lintegral_ofReal hqi
        (Filter.Eventually.of_forall fun w => (hq0 Z w).le)]
      refine ENNReal.ofReal_le_ofReal ?_
      have e : ∫ w, q Z w ∂μ = 1 + 2 * lam ^ 2 * ∫ w, X Z w ^ 2 ∂μ := by
        have i1 : Integrable (fun w => 1 + lam * X Z w) μ :=
          (integrable_const 1).add (hi1.const_mul lam)
        have i2 : Integrable (fun w => 2 * lam ^ 2 * X Z w ^ 2) μ := hi2.const_mul _
        have i3 : Integrable (fun w => lam * X Z w) μ := hi1.const_mul lam
        simp only [hq]
        rw [integral_add i1 i2, integral_add (integrable_const 1) i3, integral_const_mul,
          integral_const_mul, hc0]
        simp
      rw [e]
      have h1 : ∫ w, X Z w ^ 2 ∂μ ≤ V / N := by
        rw [le_div_iff₀ hNpos, mul_comm]; exact hv
      have h2 : 2 * lam ^ 2 * ∫ w, X Z w ^ 2 ∂μ ≤ 2 * lam ^ 2 * V / N := by
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left h1 (by positivity)
      have h3 := Real.add_one_le_exp (2 * lam ^ 2 * V / N)
      linarith
    · have hGZ : G Z = fun _ => 1 := by
        rw [hG]; funext w; simp only [hZ, ↓reduceIte]
      rw [hGZ, lintegral_const, measure_univ, mul_one]
      exact ENNReal.one_le_ofReal.2 (Real.one_le_exp (by positivity))
  have hprod := lintegral_pi_prod_le μ I G hGm hGI _ hc J hJI
  have hcJ : ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V / N)) ^ J.card ≤
      ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V)) := by
    rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
    refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
    have hJ : (J.card : ℝ) ≤ N := by
      have := Finset.card_le_univ J
      rw [Fintype.card_fin] at this
      exact_mod_cast this
    have h0 : 0 ≤ 2 * lam ^ 2 * V / N := by positivity
    calc (J.card : ℝ) * (2 * lam ^ 2 * V / N) ≤ N * (2 * lam ^ 2 * V / N) :=
          mul_le_mul_of_nonneg_right hJ h0
      _ = 2 * lam ^ 2 * V := by field_simp
  -- the event is inside `{e^{λθ} ≤ ∏ G}`
  have hFm : Measurable (fun Z : Fin N → α => ∏ j ∈ J, G Z (Z j)) :=
    Finset.measurable_prod J fun j _ => hGm.comp (measurable_id.prodMk (measurable_pi_apply j))
  have hsub : {Z | θ < ∑ j ∈ J, X Z (Z j) ∧ Z ∈ A ∧ ∀ j ∈ J, |X Z (Z j)| ≤ b} ⊆
      {Z | ENNReal.ofReal (Real.exp (lam * θ)) ≤ ∏ j ∈ J, G Z (Z j)} := by
    intro Z hZ
    obtain ⟨hθ, hA, hb⟩ := hZ
    simp only [Set.mem_ofPred_eq]
    have h1 : ∀ j ∈ J, G Z (Z j) = ENNReal.ofReal (q Z (Z j)) := fun j _ => by
      rw [hG]; simp only [hA, ↓reduceIte]
    rw [Finset.prod_congr rfl h1, ← ENNReal.ofReal_prod_of_nonneg (fun j _ => (hq0 _ _).le)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Real.exp (lam * θ) ≤ Real.exp (lam * ∑ j ∈ J, X Z (Z j)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hθ.le hlam)
    have h3 : Real.exp (lam * ∑ j ∈ J, X Z (Z j)) = ∏ j ∈ J, Real.exp (lam * X Z (Z j)) := by
      rw [Finset.mul_sum, Real.exp_sum]
    have h4 : ∏ j ∈ J, Real.exp (lam * X Z (Z j)) ≤ ∏ j ∈ J, q Z (Z j) := by
      refine Finset.prod_le_prod₀ (fun j _ => (Real.exp_pos _).le) fun j hj => ?_
      have hx : |lam * X Z (Z j)| ≤ 1 := by
        rw [abs_mul, abs_of_nonneg hlam]
        exact (mul_le_mul_of_nonneg_left (hb j hj) hlam).trans hlb
      have h5 := exp_le_one_add_add_two_mul_sq _ hx
      rw [hq]
      have e : 1 + lam * X Z (Z j) + 2 * (lam * X Z (Z j)) ^ 2 =
          1 + lam * X Z (Z j) + 2 * lam ^ 2 * X Z (Z j) ^ 2 := by ring
      rw [e] at h5
      exact h5
    rw [h3] at h2
    exact h2.trans h4
  -- Markov
  have hne : ENNReal.ofReal (Real.exp (lam * θ)) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  calc Measure.pi (fun _ : Fin N => μ)
        {Z | θ < ∑ j ∈ J, X Z (Z j) ∧ Z ∈ A ∧ ∀ j ∈ J, |X Z (Z j)| ≤ b}
      ≤ Measure.pi (fun _ : Fin N => μ)
          {Z | ENNReal.ofReal (Real.exp (lam * θ)) ≤ ∏ j ∈ J, G Z (Z j)} := measure_mono hsub
    _ ≤ (∫⁻ Z, ∏ j ∈ J, G Z (Z j) ∂Measure.pi (fun _ : Fin N => μ)) /
          ENNReal.ofReal (Real.exp (lam * θ)) :=
        meas_ge_le_lintegral_div hFm.aemeasurable hne ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V)) / ENNReal.ofReal (Real.exp (lam * θ)) :=
        ENNReal.div_le_div_right (hprod.trans hcJ) _
    _ = ENNReal.ofReal (Real.exp (2 * lam ^ 2 * V - lam * θ)) := by
        rw [← ENNReal.ofReal_div_of_pos (Real.exp_pos _), ← Real.exp_sub]

/-- `K (log N)^κ N^e ≤ 1` for `N` large, if `e < 0`. -/
theorem eventually_log_rpow_mul_le (K κ e : ℝ) (he : e < 0) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → K * (Real.log N ^ κ * (N : ℝ) ^ e) ≤ 1 := by
  have h := tendsto_log_mul_of_eq_rpow_aux4 κ he (g := fun N : ℕ => (N : ℝ) ^ e)
    (fun N _ => rfl)
  have h2 : ∀ᶠ N : ℕ in Filter.atTop, Real.log N ^ κ * (N : ℝ) ^ e < 1 / (|K| + 1) :=
    h.eventually (gt_mem_nhds (by positivity))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 (h2.and (Filter.eventually_ge_atTop 1))
  refine ⟨N₀, fun N hN => ?_⟩
  obtain ⟨h3, h4⟩ := hN₀ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h4
  have h0 : 0 ≤ Real.log N ^ κ * (N : ℝ) ^ e :=
    mul_nonneg (Real.rpow_nonneg (Real.log_nonneg hN1) _) (Real.rpow_nonneg (by linarith) _)
  calc K * (Real.log N ^ κ * (N : ℝ) ^ e) ≤ |K| * (Real.log N ^ κ * (N : ℝ) ^ e) :=
        mul_le_mul_of_nonneg_right (le_abs_self K) h0
    _ ≤ |K| * (1 / (|K| + 1)) := mul_le_mul_of_nonneg_left h3.le (abs_nonneg K)
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (by positivity)]
        linarith

/-- `Z ↦ C_{ik}(Z)` is measurable (continuous for `i ≠ k`; `N ≥ 1`). -/
theorem measurable_Cik_config {ω : ℝ} {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (i k : Fin N) :
    Measurable (fun Z : Config N => Cik ω f t Z i k) := by
  by_cases h : i = k
  · simp only [Cik, h, ↓reduceIte]
    exact measurable_const
  · simp only [Cik, h, ↓reduceIte]
    have hE : Continuous (selfField ω f t) :=
      (hf.field_continuous.comp (continuous_const.prodMk continuous_id) :
        Continuous ((fun p : ℝ × Pos => selfField ω f p.1 p.2) ∘ fun x : Pos => (t, x)))
    refine Continuous.measurable ?_
    have hi : Continuous (fun Z : Config N => (Z i).1) :=
      continuous_fst.comp (continuous_apply i)
    have hk : Continuous (fun Z : Config N => (Z k).1) :=
      continuous_fst.comp (continuous_apply k)
    exact (((continuous_maxCutoffKernel ω (shortCutoff_pos hN)).comp (hi.sub hk)).const_smul
      ((N : ℝ)⁻¹)).sub ((hE.comp hi).const_smul (((N : ℝ) - 1)⁻¹))

/-- `Z ↦ a_i(Z)` is measurable. -/
theorem AvgCtx.measurable_aVec {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) (I : Finset (Fin N)) (i : Fin N) :
    Measurable (fun Z : Config N => c.aVec N t Z I i) := by
  unfold AvgCtx.aVec
  exact Finset.measurable_sum I fun k _ => measurable_Cik_config hf hN t i k

/-- `a_i` depends only on the variables in `I` (for `i ∈ I`). -/
theorem AvgCtx.aVec_congr (c : AvgCtx) (N : ℕ) (t : ℝ) {Z Z' : Config N} {I : Finset (Fin N)}
    (hZ : ∀ i ∈ I, Z i = Z' i) {i : Fin N} (hi : i ∈ I) :
    c.aVec N t Z I i = c.aVec N t Z' I i := by
  unfold AvgCtx.aVec
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold Cik
  rw [hZ i hi, hZ k hk]

/-- `X = X_Z` depends on `Z` only through the variables in `I`. -/
theorem AvgCtx.Xfun_congr (c : AvgCtx) (N : ℕ) (t : ℝ) {Z Z' : Config N} {I : Finset (Fin N)}
    (𝒢 : Finset (Fin N)) (hZ : ∀ i ∈ I, Z i = Z' i) :
    c.Xfun N t Z I 𝒢 = c.Xfun N t Z' I 𝒢 := by
  funext z
  unfold AvgCtx.Xfun
  refine Finset.sum_congr rfl fun i hi => ?_
  have hiI := (Finset.mem_inter.1 hi).1
  rw [hZ i hiI, c.aVec_congr N t hZ hiI]

/-- `(Z, z) ↦ X_Z(z)` is jointly measurable. -/
theorem AvgCtx.measurable_Xfun {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc' : 0 < c') {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T)
    (I 𝒢 : Finset (Fin N)) :
    Measurable (fun p : Config N × Phase => c.Xfun N t p.1 I 𝒢 p.2) := by
  have hgm := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  unfold AvgCtx.Xfun
  refine Finset.measurable_sum _ fun i _ => ?_
  refine Measurable.inner ?_ ?_
  · exact (hgm.comp (((measurable_pi_apply i).comp measurable_fst).prodMk measurable_snd) :
      Measurable ((fun q : Phase × Phase => c.gP N (tauScale N) t q.1 q.2) ∘
        fun p : Config N × Phase => (p.1 i, p.2)))
  · exact (c.measurable_aVec hc.2.2.sol hN t I i).comp measurable_fst

/-- For `N` large, `X_Z` and `X_Z²` are `μ_t`-integrable (bounded and measurable). -/
theorem Xfun_integrable :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ (Z : Config N) (I 𝒢 : Finset (Fin N)),
      Integrable (c.Xfun N t Z I 𝒢) (vlasovMeasure c.f t) ∧
      Integrable (fun z => c.Xfun N t Z I 𝒢 z ^ 2) (vlasovMeasure c.f t) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, κs, Ns, hs⟩ := gP_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max Ns 1, fun N hN c hc t ht Z I 𝒢 => ?_⟩
  have hNs : Ns ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hXm : Measurable (c.Xfun N t Z I 𝒢) :=
    ((c.measurable_Xfun hχ hω hT hc' hc hN1 ht I 𝒢).comp (measurable_prodMk_left (x := Z)) :
      Measurable ((fun p : Config N × Phase => c.Xfun N t p.1 I 𝒢 p.2) ∘ Prod.mk Z))
  obtain ⟨K, hK⟩ : ∃ K : ℝ, K = ∑ i ∈ I ∩ 𝒢,
      (Cs * Real.log N ^ κs * tauScale N * Mscale N) * ‖c.aVec N t Z I i‖ := ⟨_, rfl⟩
  have hb : ∀ z, |c.Xfun N t Z I 𝒢 z| ≤ K := by
    intro z
    rw [hK]
    unfold AvgCtx.Xfun
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (hs N hNs c hc t ht _ _) (norm_nonneg _))
  refine ⟨Integrable.of_bound hXm.aestronglyMeasurable K
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hb z),
    Integrable.of_bound (hXm.pow_const 2).aestronglyMeasurable (K ^ 2)
      (Filter.Eventually.of_forall fun z => ?_)⟩
  rw [Real.norm_eq_abs, abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hb z) 2

/-- **Numerology of the Laplace trick** (A.S4.20, `averaging_exponent_inequalities`): for `N`
large, with `λ = N^{0.002}`, `λ K₄ (log N)^κ D₀² τ M² ≤ 1`, and
`2 λ² max(K₃ (log N)^κ D₀ τ³ M, 0) max(K₂/ε, 0) - λ N^{-0.001} p ≤ -N^{0.141}/2`. -/
theorem laplace_tail_numerics (K₂ K₃ K₄ κ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (N : ℝ) ^ (2 / 1000 : ℝ) *
          (K₄ * Real.log N ^ κ * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) ≤ 1 ∧
      2 * ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 *
          (max (K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) 0 *
            max (K₂ * (shortCutoff N)⁻¹) 0) -
        (N : ℝ) ^ (2 / 1000 : ℝ) * ((N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N) ≤
        -(1 / 2 * (N : ℝ) ^ (141 / 1000 : ℝ)) := by
  obtain ⟨N₃, h3⟩ := eventually_log_rpow_mul_le K₄ κ (2 / 1000 + -(1 / 12)) (by norm_num)
  obtain ⟨N₄, h4⟩ := eventually_log_rpow_mul_le (4 * (|K₂| * |K₃|)) κ (-(2 / 1000))
    (by norm_num)
  obtain ⟨-, -, -, -, -, -, -, hexp8, -, hexp10, -⟩ := averaging_exponent_inequalities
  refine ⟨max (max N₃ N₄) 1, fun N hN => ?_⟩
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog0 : 0 ≤ Real.log N ^ κ :=
    Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _
  obtain ⟨e135, e12⟩ := hexp8 N hN1
  obtain ⟨-, e139, e141⟩ := hexp10 N hN1
  refine ⟨?_, ?_⟩
  · have e : (N : ℝ) ^ (2 / 1000 : ℝ) *
        (K₄ * Real.log N ^ κ * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) =
        K₄ * (Real.log N ^ κ * (N : ℝ) ^ (2 / 1000 + -(1 / 12) : ℝ)) := by
      rw [Real.rpow_add hNpos, ← e12]
      ring
    rw [e]
    exact h3 N hN3
  · rw [e141]
    have hε := shortCutoff_pos hN1
    have hτ := tauScale_pos hN1
    have hM : 0 < Mscale N := lt_of_lt_of_le one_pos (one_le_Mscale hN1)
    have hD : 0 < D0Scale N := Real.rpow_pos_of_pos hNpos _
    have hL : 0 ≤ Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N := by positivity
    have hB : max (K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) 0 ≤
        |K₃| * (Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) := by
      refine max_le ?_ (by positivity)
      have e : K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N =
          K₃ * (Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (le_abs_self _) hL
    have hS : max (K₂ * (shortCutoff N)⁻¹) 0 ≤ |K₂| * (shortCutoff N)⁻¹ :=
      max_le (mul_le_mul_of_nonneg_right (le_abs_self _) (inv_nonneg.2 hε.le)) (by positivity)
    have hV : max (K₃ * Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N) 0 *
          max (K₂ * (shortCutoff N)⁻¹) 0 ≤
        |K₂| * |K₃| * Real.log N ^ κ * (N : ℝ) ^ (135 / 1000 : ℝ) := by
      calc _ ≤ (|K₃| * (Real.log N ^ κ * D0Scale N * tauScale N ^ 3 * Mscale N)) *
            (|K₂| * (shortCutoff N)⁻¹) := mul_le_mul hB hS (le_max_right _ _) (by positivity)
        _ = |K₂| * |K₃| * Real.log N ^ κ *
            (D0Scale N * tauScale N ^ 3 * Mscale N / shortCutoff N) := by ring
        _ = _ := by rw [e135]
    have hl2 : 0 ≤ 2 * ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 := by positivity
    have h5 := mul_le_mul_of_nonneg_left hV hl2
    have e3 : ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 * (N : ℝ) ^ (135 / 1000 : ℝ) =
        (N : ℝ) ^ (141 / 1000 : ℝ) * (N : ℝ) ^ (-(2 / 1000) : ℝ) := by
      rw [e139, ← Real.rpow_add hNpos]
      norm_num
    have e2 : 2 * ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 *
        (|K₂| * |K₃| * Real.log N ^ κ * (N : ℝ) ^ (135 / 1000 : ℝ)) =
        (1 / 2 * (N : ℝ) ^ (141 / 1000 : ℝ)) *
          (4 * (|K₂| * |K₃|) * (Real.log N ^ κ * (N : ℝ) ^ (-(2 / 1000) : ℝ))) := by
      calc _ = 2 * (|K₂| * |K₃| * Real.log N ^ κ) *
            (((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 * (N : ℝ) ^ (135 / 1000 : ℝ)) := by ring
        _ = _ := by rw [e3]; ring
    have hP : 0 ≤ 1 / 2 * (N : ℝ) ^ (141 / 1000 : ℝ) := by positivity
    have h7 := mul_le_mul_of_nonneg_left (h4 N hN4) hP
    linarith

end CoulombCutoff
