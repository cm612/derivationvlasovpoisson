module

public import VPFPChaos.Endgame.Transfer
public import VPFPChaos.Endgame.Statements
public import VPFPChaos.Setting.Sanity
public import VPFPChaos.Endgame.IidBound
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.Hahn

/-! # The entropy case and the empirical measures (end of the proof of `theo:main`, paper L964-1000)

Abstract block transfer (any measurable space `α`, any `P_1`): if `Q_N` is exchangeable with `Q_N^{(2k)}` close to `P_1^{⊗2k}`
and `P_N` is exchangeable with `KL(P_N | Q_N) ≤ H_0`, then `P_N^{(k)}` is close to `P_1^{⊗k}`, uniformly. Then the entropy case, the
empirical measures; the rate is a parameter, so that the same proof gives the range `k = o(N^{1/3})` of the companion note. -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set InformationTheory Asymptotics
open VPFPChaos
open scoped NNReal ENNReal

/-! ## Elementary tools -/

/-- **Transfer, uniformly in the space.** The constant `δ` of `transfer_small` does not depend on the measurable space
(same proof, with the quantifier over the space inside). -/
theorem transfer_small_uniform (H0 ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {β : Type} [MeasurableSpace β] (μ ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      klDiv μ ν ≤ ENNReal.ofReal H0 → ∀ W : β → ℝ, Measurable W → (∀ x, 0 ≤ W x) → (∀ x, W x ≤ 1) →
        ∫ x, W x ∂ν ≤ δ → ∫ x, W x ∂μ ≤ ε := by
  let A := (max H0 0 + Real.log 2) / ε + 1
  refine ⟨Real.exp (-A), Real.exp_pos _, ?_⟩
  intro β _ μ ν _ _ hkl W hW h0 h1 hm
  have hfin : klDiv μ ν ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkl
  let m : ℝ := ∫ x, W x ∂ν
  have hm0 : 0 ≤ m := integral_nonneg h0
  rcases hm0.eq_or_lt with hz | hp
  · rw [integral_eq_zero_of_transfer_zero hW h0 h1 hfin hz.symm]
    exact hε.le
  · have hA : 0 < A := by
      dsimp only [A]
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      positivity
    have hm' : m ≤ (Real.exp A)⁻¹ := by
      rw [← Real.exp_neg]
      exact hm
    have he : Real.exp A ≤ 1 / m := by
      rw [le_div_iff₀ hp]
      calc
        _ ≤ Real.exp A * (Real.exp A)⁻¹ := mul_le_mul_of_nonneg_left hm' (Real.exp_pos _).le
        _ = 1 := mul_inv_cancel₀ (Real.exp_pos A).ne'
    have hlog : A ≤ Real.log (1 + 1 / m) := by
      rw [← Real.log_exp A]
      exact Real.log_le_log (Real.exp_pos A) (by linarith)
    have hto : (klDiv μ ν).toReal ≤ max H0 0 := by
      simpa only [ENNReal.toReal_ofReal'] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hkl
    have hAe : A * ε = max H0 0 + Real.log 2 + ε := by
      dsimp only [A]
      rw [add_mul, div_mul_cancel₀ _ hε.ne', one_mul]
    refine (transfer_le hW h0 h1 hfin hp).trans ?_
    apply (div_le_iff₀ (hA.trans_le hlog)).2
    have hprod := mul_le_mul_of_nonneg_right hlog hε.le
    linarith only [hto, hAe, hprod, hε]

/-- The total variation distance is controlled by the bounded tests (the Hahn set is the test). -/
theorem tvDist_le_of_tests {β : Type*} [MeasurableSpace β] (μ ν : Measure β) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] {ε : ℝ}
    (h : ∀ ψ : β → ℝ, Measurable ψ → (∀ x, |ψ x| ≤ 1) → ∫ x, ψ x ∂ν - ∫ x, ψ x ∂μ ≤ ε) : tvDist μ ν ≤ ε := by
  obtain ⟨s, hs⟩ := exists_isHahnDecomposition μ ν
  have hv := hs.tvDist_eq
  rw [probReal_compl_eq_one_sub hs.measurableSet, probReal_compl_eq_one_sub hs.measurableSet] at hv
  classical
  let ψ : β → ℝ := fun x => 2 * s.indicator (fun _ => (1 : ℝ)) x - 1
  have hψm : Measurable ψ := ((measurable_const.indicator hs.measurableSet).const_mul 2).sub_const 1
  have hψ1 : ∀ x, |ψ x| ≤ 1 := by
    intro x
    by_cases hx : x ∈ s
    · simp [ψ, hx]; norm_num
    · simp [ψ, hx]
  have hint : ∀ (ρ : Measure β) [IsProbabilityMeasure ρ], ∫ x, ψ x ∂ρ = 2 * ρ.real s - 1 := by
    intro ρ _
    have h1 : Integrable (fun x => s.indicator (fun _ => (1 : ℝ)) x) ρ :=
      (integrable_const (1 : ℝ)).indicator hs.measurableSet
    change ∫ x, (2 * s.indicator (fun _ => (1 : ℝ)) x - 1) ∂ρ = _
    rw [integral_sub (h1.const_mul 2) (integrable_const _), integral_const_mul, integral_indicator_const _ hs.measurableSet]
    simp
  have := h ψ hψm hψ1
  rw [hint ν, hint μ] at this
  linarith

/-- Cauchy-Schwarz for a probability measure. -/
theorem sq_integral_le {β : Type*} [MeasurableSpace β] (Q : Measure β) [IsProbabilityMeasure Q] {W : β → ℝ}
    (hW : Measurable W) (hb : ∀ x, |W x| ≤ 1) : (∫ x, W x ∂Q) ^ 2 ≤ ∫ x, W x ^ 2 ∂Q := by
  have hi : Integrable W Q := integrable_of_measurable_bound hW hb
  have hi2 : Integrable (fun x => W x ^ 2) Q :=
    integrable_of_measurable_bound (C := 1) (hW.pow_const 2) (fun x => by
      rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hb x))
  set a := ∫ x, W x ∂Q with ha
  have h0 : 0 ≤ ∫ x, (W x - a) ^ 2 ∂Q := integral_nonneg fun x => sq_nonneg _
  have : ∫ x, (W x - a) ^ 2 ∂Q = ∫ x, W x ^ 2 ∂Q - a ^ 2 := by
    have : (fun x => (W x - a) ^ 2) = fun x => (W x ^ 2 - 2 * a * W x) + a ^ 2 := by
      funext x; ring
    have e1 : Integrable (fun x => W x ^ 2 - 2 * a * W x) Q := hi2.sub (hi.const_mul _)
    rw [this, integral_add e1 (integrable_const _), integral_sub hi2 (hi.const_mul _),
      integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [← ha]; ring
  linarith

/-! ## Exchangeability and block averages -/

/-- Exchangeability of a law on `α^N`. -/
def Exch {α : Type*} [MeasurableSpace α] {N : ℕ} (Q : Measure (Fin N → α)) : Prop :=
  ∀ σ : Equiv.Perm (Fin N), Q.map (fun ω i => ω (σ i)) = Q

/-- Two ordered tuples of distinct labels have the same law under an exchangeable law. -/
theorem exch_marginal_eq {α : Type*} [MeasurableSpace α] {J : Type*} [Finite J] {N : ℕ} {Q : Measure (Fin N → α)}
    (hQ : Exch Q) (f g : J → Fin N) (hf : Function.Injective f) (hg : Function.Injective g) :
    Q.map (fun ω j => ω (f j)) = Q.map (fun ω j => ω (g j)) := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair f g hf hg
  calc
    _ = (Q.map (fun ω i => ω (σ i))).map (fun ω j => ω (f j)) := by rw [hQ σ]
    _ = _ := by
      have h₁ : Measurable (fun ω : Fin N → α => fun j => ω (f j)) :=
        Measurable.of_eval (fun _ => measurable_pi_apply _)
      have h₂ : Measurable (fun ω : Fin N → α => fun i => ω (σ i)) :=
        Measurable.of_eval (fun _ => measurable_pi_apply _)
      rw [Measure.map_map h₁ h₂]
      simp only [Function.comp_def, hσ]

/-- An i.i.d. law is exchangeable. -/
theorem exch_pi {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] (N : ℕ) :
    Exch (Measure.pi fun _ : Fin N => P) := by
  intro σ
  have he : (MeasurableEquiv.piCongrLeft (fun _ : Fin N => α) σ.symm : (Fin N → α) → (Fin N → α)) =
      fun ω i => ω (σ i) := by
    funext w i
    simpa using (MeasurableEquiv.piCongrLeft_apply_apply σ.symm (β := fun _ => α) w (σ i))
  rw [← he]
  exact Measure.pi_map_piCongrLeft σ.symm (fun _ => P)

/-- The block average is measurable. -/
theorem measurable_blockAvg {α : Type*} [MeasurableSpace α] {N n k : ℕ} {ψ : (Fin k → α) → ℝ} (hψ : Measurable ψ)
    (e : Fin n × Fin k → Fin N) : Measurable (blockAvg ψ e) := by
  unfold blockAvg
  exact (Finset.measurable_sum _ fun b _ => hψ.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).const_mul _

/-- A bounded test has block average bounded by the same constant. -/
theorem abs_blockAvg_le {α : Type*} {N n k : ℕ} (hn : 0 < n) {ψ : (Fin k → α) → ℝ} (hψ1 : ∀ z, |ψ z| ≤ 1)
    (e : Fin n × Fin k → Fin N) (ω : Fin N → α) : |blockAvg ψ e ω| ≤ 1 := by
  unfold blockAvg
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [abs_mul, abs_inv, Nat.abs_cast]
  calc (n : ℝ)⁻¹ * |∑ b : Fin n, ψ (fun i => ω (e (b, i)))|
      ≤ (n : ℝ)⁻¹ * ∑ b : Fin n, |ψ (fun i => ω (e (b, i)))| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (n : ℝ)⁻¹ * ∑ _b : Fin n, (1 : ℝ) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun b _ => hψ1 _) (by positivity)
    _ = 1 := by simp [hn'.ne']

/-- Under an exchangeable law the mean of the block average is the mean of the test under the `k`-marginal. -/
theorem integral_blockAvg {α : Type*} [MeasurableSpace α] {N n k : ℕ} (hn : 0 < n) (hk : k ≤ N)
    (Pn : Measure (Fin N → α)) [IsProbabilityMeasure Pn] (hP : Exch Pn) {ψ : (Fin k → α) → ℝ} (hψ : Measurable ψ)
    (hψ1 : ∀ z, |ψ z| ≤ 1) (e : Fin n × Fin k → Fin N) (he : Function.Injective e) :
    ∫ ω, blockAvg ψ e ω ∂Pn = ∫ z, ψ z ∂(firstMarginal hk Pn) := by
  have hmeas : ∀ b : Fin n, Measurable (fun ω : Fin N → α => ψ (fun i => ω (e (b, i)))) := fun b =>
    hψ.comp (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hb : ∀ b : Fin n, ∫ ω, ψ (fun i => ω (e (b, i))) ∂Pn = ∫ z, ψ z ∂(firstMarginal hk Pn) := by
    intro b
    have hinj : Function.Injective (fun i : Fin k => e (b, i)) := fun i j h => by
      have := he h; simpa using this
    have hsame := exch_marginal_eq hP (fun i : Fin k => e (b, i)) (fun i : Fin k => Fin.castLE hk i) hinj
      (Fin.castLE_injective hk)
    have hfm : Measurable (fun ω : Fin N → α => fun j : Fin k => ω (e (b, j))) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    rw [show firstMarginal hk Pn = Pn.map (fun ω j => ω (Fin.castLE hk j)) from rfl, ← hsame,
      integral_map hfm.aemeasurable hψ.aestronglyMeasurable]
  have hi : ∀ b : Fin n, Integrable (fun ω : Fin N → α => ψ (fun i => ω (e (b, i)))) Pn := fun b =>
    integrable_of_measurable_bound (hmeas b) (fun ω => hψ1 _)
  unfold blockAvg
  rw [integral_const_mul, integral_finsetSum _ (fun b _ => hi b)]
  simp only [hb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-! ## The block transfer -/

/-- **Block transfer, in the form of a bound on the mean deviation of the block average.** `Q` exchangeable, `Q^{(2k)}` close to
`P_1^{⊗2k}` and `n` large give `E_Q (ψ̄ - P_1^{⊗k}ψ)² ≤ ·` (`block_variance`), so `E_Q |ψ̄ - P_1^{⊗k}ψ|/2 ≤ δ` (Cauchy-Schwarz); and
`transfer_small_uniform` brings it to `P_N` with `KL(P_N | Q) ≤ H_0`. Uniform in `ψ`, `N`, `n`, `k`. -/
theorem blockAvg_small {α : Type} [MeasurableSpace α] (P1 : Measure α) [IsProbabilityMeasure P1] (H0 ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N n k : ℕ) (Q Pn : Measure (Fin N → α)) [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      Exch Q → Exch Pn → klDiv Pn Q ≤ ENNReal.ofReal H0 → 0 < k → ∀ (hn : 2 ≤ n) (hnk : n * k ≤ N)
      (e : Fin n × Fin k → Fin N), Function.Injective e → ∀ ψ : (Fin k → α) → ℝ, Measurable ψ → (∀ z, |ψ z| ≤ 1) →
      1 / (n : ℝ) + tvDist (firstMarginal (le_trans (Nat.mul_le_mul_right k hn) hnk : 2 * k ≤ N) Q)
          (Measure.pi fun _ : Fin (2 * k) => P1) ≤ η →
      ∫ ω, |blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin k => P1)| ∂Pn ≤ ε := by
  obtain ⟨δ, hδ, htr⟩ := transfer_small_uniform H0 (ε / 2) (half_pos hε)
  refine ⟨δ ^ 2, by positivity, ?_⟩
  intro N n k Q Pn _ _ hQ hP hkl hk hn hnk e he ψ hψ hψ1 hsmall
  set m := ∫ z, ψ z ∂(Measure.pi fun _ : Fin k => P1) with hm
  have hn0 : 0 < n := by omega
  have hm1 : |m| ≤ 1 := by
    have hψ' : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin k => P1), ‖ψ ζ‖ ≤ (1 : ℝ) :=
      Filter.Eventually.of_forall (fun ζ => by simpa only [Real.norm_eq_abs] using hψ1 ζ)
    simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
      (MeasureTheory.norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin k => P1) hψ')
  let Wf : (Fin N → α) → ℝ := fun ω => |blockAvg ψ e ω - m| / 2
  have hWm : Measurable Wf := (continuous_abs.measurable.comp ((measurable_blockAvg hψ e).sub_const m)).div_const 2
  have hW0 : ∀ ω, 0 ≤ Wf ω := fun ω => by positivity
  have hW1 : ∀ ω, Wf ω ≤ 1 := fun ω => by
    have := abs_blockAvg_le hn0 hψ1 e ω
    have h2 : |blockAvg ψ e ω - m| ≤ 2 := (abs_sub _ _).trans (by linarith)
    simp only [Wf]; linarith
  have hWabs : ∀ ω, |Wf ω| ≤ 1 := fun ω => by rw [abs_of_nonneg (hW0 ω)]; exact hW1 ω
  have hvar := block_variance Q hQ P1 hn hk hnk e he ψ hψ hψ1
  have hint2 : ∫ ω, Wf ω ^ 2 ∂Q ≤ δ ^ 2 := by
    have : ∀ ω, Wf ω ^ 2 = (blockAvg ψ e ω - m) ^ 2 / 4 := fun ω => by
      simp only [Wf]; rw [div_pow, sq_abs]; norm_num
    simp_rw [this]
    rw [integral_div]
    have h1 : 1 / (n : ℝ) = (n : ℝ)⁻¹ := one_div _
    have : 4 / (n : ℝ) = 4 * (n : ℝ)⁻¹ := div_eq_mul_inv _ _
    linarith
  have hcs := sq_integral_le Q hWm hWabs
  have hnn : 0 ≤ ∫ ω, Wf ω ∂Q := integral_nonneg hW0
  have hint1 : ∫ ω, Wf ω ∂Q ≤ δ := by
    by_contra hcon
    push Not at hcon
    have := pow_lt_pow_left₀ hcon hδ.le two_ne_zero
    linarith
  have hres := htr Pn Q hkl Wf hWm hW0 hW1 hint1
  have : ∫ ω, |blockAvg ψ e ω - m| ∂Pn = 2 * ∫ ω, Wf ω ∂Pn := by
    simp only [Wf]; rw [integral_div]; ring
  linarith

/-- **Block transfer for the total variation of the `k`-marginals**: `tvDist(P_N^{(k)}, P_1^{⊗k}) ≤ ε` as soon as
`1/n + tvDist(Q^{(2k)}, P_1^{⊗2k})` is small (the threshold depends only on `P_1`, `H_0`, `ε`). -/
theorem block_transfer {α : Type} [MeasurableSpace α] (P1 : Measure α) [IsProbabilityMeasure P1] (H0 ε : ℝ) (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ (N n k : ℕ) (Q Pn : Measure (Fin N → α)) [IsProbabilityMeasure Q] [IsProbabilityMeasure Pn],
      Exch Q → Exch Pn → klDiv Pn Q ≤ ENNReal.ofReal H0 → 0 < k → ∀ (hn : 2 ≤ n) (hnk : n * k ≤ N) (hk : k ≤ N),
      1 / (n : ℝ) + tvDist (firstMarginal (le_trans (Nat.mul_le_mul_right k hn) hnk : 2 * k ≤ N) Q)
          (Measure.pi fun _ : Fin (2 * k) => P1) ≤ η →
      tvDist (firstMarginal hk Pn) (Measure.pi fun _ : Fin k => P1) ≤ ε := by
  obtain ⟨η, hη, h⟩ := blockAvg_small P1 H0 ε hε
  refine ⟨η, hη, ?_⟩
  intro N n k Q Pn _ _ hQ hP hkl hk0 hn hnk hk hsmall
  have hn0 : 0 < n := by omega
  let e : Fin n × Fin k → Fin N := fun p => Fin.castLE hnk (finProdFinEquiv p)
  have he : Function.Injective e := (Fin.castLE_injective hnk).comp finProdFinEquiv.injective
  have hfm : IsProbabilityMeasure (firstMarginal hk Pn) :=
    firstMarginal_isProbabilityMeasure hk Pn
  have hPk : IsProbabilityMeasure (Measure.pi fun _ : Fin k => P1) := inferInstance
  refine tvDist_le_of_tests _ _ ?_
  intro ψ hψ hψ1
  set m := ∫ z, ψ z ∂(Measure.pi fun _ : Fin k => P1) with hm
  have hb := h N n k Q Pn hQ hP hkl hk0 hn hnk e he ψ hψ hψ1 hsmall
  have hint := integral_blockAvg hn0 hk Pn hP hψ hψ1 e he
  have hi : Integrable (blockAvg ψ e) Pn :=
    integrable_of_measurable_bound (measurable_blockAvg hψ e) (abs_blockAvg_le hn0 hψ1 e)
  have h1 : ∫ ω, (blockAvg ψ e ω - m) ∂Pn = ∫ z, ψ z ∂(firstMarginal hk Pn) - m := by
    rw [integral_sub hi (integrable_const _), hint]; simp
  have h2 : |∫ ω, (blockAvg ψ e ω - m) ∂Pn| ≤ ∫ ω, |blockAvg ψ e ω - m| ∂Pn := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := Pn) (fun ω => blockAvg ψ e ω - m)
  rw [h1] at h2
  have := neg_abs_le (∫ z, ψ z ∂(firstMarginal hk Pn) - m)
  linarith

/-! ## The abstract entropy limit -/

/-- Two probability measures on a subsingleton space coincide, so their distance is `0`. -/
theorem tvDist_zero_of_card_zero {α : Type*} [MeasurableSpace α] {j : ℕ} (hj : j = 0)
    (μ ν : Measure (Fin j → α)) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] : tvDist μ ν = 0 := by
  subst hj
  have : μ = ν := by
    ext s hs
    by_cases hne : s.Nonempty
    · have : s = Set.univ := by
        ext x
        simp only [Set.mem_univ, iff_true]
        obtain ⟨y, hy⟩ := hne
        rwa [Subsingleton.elim x y]
      rw [this, measure_univ, measure_univ]
    · rw [Set.not_nonempty_iff_eq_empty.1 hne]; simp
  rw [this, tvDist_self]

/-- **The cemetery limit.** `Q_N(D_N) → 0` and `KL(μ_N | Q_N) ≤ H_0` give `μ_N(D_N) → 0`. -/
theorem entropy_limit_dagger {α : Type} [MeasurableSpace α]
    (Q : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (Q N)]
    (D : ∀ N : ℕ, Set (Fin N → α)) (hD : ∀ N, MeasurableSet (D N)) (qd : ℕ → ℝ)
    (hdag : Tendsto qd atTop (𝓝 0)) (hqd : ∀ᶠ N in atTop, Q N (D N) ≤ ENNReal.ofReal (qd N))
    (H0 : ℝ) (μ : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (μ N)]
    (hkl : ∀ N, klDiv (μ N) (Q N) ≤ ENNReal.ofReal H0) :
    Tendsto (fun N => μ N (D N)) atTop (𝓝 0) := by
  have key : ∀ ε : ℝ, 0 < ε → ∀ᶠ N in atTop, μ N (D N) ≤ ENNReal.ofReal ε := by
    intro ε hε
    obtain ⟨δ, hδ, htr⟩ := transfer_small_uniform H0 ε hε
    filter_upwards [hqd, hdag.eventually (gt_mem_nhds hδ)] with N h1 h2
    have hDm := hD N
    let Wf : (Fin N → α) → ℝ := (D N).indicator (fun _ => (1 : ℝ))
    have hWm : Measurable Wf := measurable_const.indicator hDm
    have hW0 : ∀ x, 0 ≤ Wf x := fun x => Set.indicator_nonneg (fun _ _ => zero_le_one) x
    have hW1 : ∀ x, Wf x ≤ 1 := fun x => Set.indicator_le_self' (fun _ _ => zero_le_one) x
    have hint : ∀ ρm : Measure (Fin N → α), ∫ x, Wf x ∂ρm = ρm.real (D N) := fun ρm => by
      simp only [Wf]; rw [integral_indicator_const _ hDm]; simp
    have hQ' : ∫ x, Wf x ∂(Q N) ≤ δ := by
      rw [hint]
      refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top h1).trans ?_
      rw [ENNReal.toReal_ofReal']
      exact max_le h2.le hδ.le
    have := htr (μ N) (Q N) (hkl N) Wf hWm hW0 hW1 hQ'
    rw [hint] at this
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le).2 this
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  rcases eq_or_ne ε ⊤ with rfl | hεt
  · exact Filter.Eventually.of_forall fun _ => le_top
  · have hpos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεt
    filter_upwards [key _ hpos] with N hN
    rwa [ENNReal.ofReal_toReal hεt] at hN

/-- **The entropy limit, with an abstract rate.** `Q_N` exchangeable probabilities on `α^N` such that the `k`-marginal of `Q_N` is close
to `P_1^{⊗k}` (`≤ R N k`, with `R N (2 k_N) → 0` whenever `k_N = o(N^ρ)`, `ρ ≤ 1`); `μ_N` exchangeable
probabilities with `KL(μ_N | Q_N) ≤ H_0`. Then `‖μ_N^{(k_N)} - P_1^{⊗k_N}‖_TV → 0` for `k_N = o(N^ρ)`. -/
theorem entropy_limit_tv {α : Type} [MeasurableSpace α] (P1 : Measure α) [IsProbabilityMeasure P1] (ρ : ℝ) (hρ : ρ ≤ 1)
    (Q : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (Q N)] (hQ : ∀ N, Exch (Q N))
    (R : ℕ → ℕ → ℝ)
    (htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (Q N)) (Measure.pi fun _ : Fin k => P1) ≤ R N k)
    (hR : ∀ k : ℕ → ℕ, (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ρ) →
      Tendsto (fun N => R N (2 * k N)) atTop (𝓝 0))
    (H0 : ℝ) (μ : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, Exch (μ N))
    (hkl : ∀ N, klDiv (μ N) (Q N) ≤ ENNReal.ofReal H0)
    (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N) (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ρ)) :
    Tendsto (fun N => tvDist (firstMarginal (hk N) (μ N)) (Measure.pi fun _ : Fin (k N) => P1)) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨η, hη, hbt⟩ := block_transfer P1 H0 (ε / 2) (half_pos hε)
  -- the number of blocks
  obtain ⟨m, hm2, hmη⟩ : ∃ m : ℕ, 2 ≤ m ∧ 2 / η ≤ m := ⟨max 2 ⌈2 / η⌉₊, le_max_left _ _,
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hsmallk : ∀ᶠ N : ℕ in atTop, (k N : ℝ) ≤ (1 / m : ℝ) * N := by
    have := hko.def (c := (1 / m : ℝ)) (by positivity)
    filter_upwards [this, eventually_ge_atTop 1] with N h1 h2
    have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h2
    have hNr : (N : ℝ) ^ ρ ≤ N := by
      calc (N : ℝ) ^ ρ ≤ (N : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 hρ
        _ = N := Real.rpow_one _
    rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hNr (by positivity))
  have hRsmall : ∀ᶠ N in atTop, R N (2 * k N) < η / 2 := (hR k hko).eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hsmallk, hRsmall, htv, eventually_ge_atTop 1] with N h1 h2 h3 hN1
  have hdist : dist (tvDist (firstMarginal (hk N) (μ N)) (Measure.pi fun _ : Fin (k N) => P1)) 0 =
      tvDist (firstMarginal (hk N) (μ N)) (Measure.pi fun _ : Fin (k N) => P1) := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg tvDist_nonneg]
  rw [hdist]
  have hfm := firstMarginal_isProbabilityMeasure (hk N) (μ N)
  by_cases h0 : k N = 0
  · rw [tvDist_zero_of_card_zero h0]; exact hε
  · have hk1 : 1 ≤ k N := Nat.one_le_iff_ne_zero.2 h0
    have hmk : m * k N ≤ N := by
      have : (m : ℝ) * k N ≤ N := by
        calc (m : ℝ) * k N ≤ m * ((1 / m : ℝ) * N) := mul_le_mul_of_nonneg_left h1 hm0.le
          _ = N := by field_simp
      exact_mod_cast this
    set n := N / k N with hn
    have hnm : m ≤ n := (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero h0)).2 hmk
    have hnk : n * k N ≤ N := Nat.div_mul_le_self _ _
    have hn2 : 2 ≤ n := hm2.trans hnm
    have h2k : 2 * k N ≤ N := by nlinarith
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1n : 1 / (n : ℝ) ≤ η / 2 := by
      rw [div_le_div_iff₀ hn0 (by norm_num)]
      have : (2 : ℝ) / η ≤ n := hmη.trans (by exact_mod_cast hnm)
      rw [div_le_iff₀ hη] at this
      linarith
    have hQN := h3 (2 * k N) h2k (by omega)
    have hmain := hbt N n (k N) (Q N) (μ N) (hQ N) (hμ N) (hkl N) hk1 hn2 hnk (hk N)
      (by linarith)
    linarith

/-- **The empirical measure limit.** The block average with `k = 1`, `n = N` is the empirical average of `φ`; Chebyshev (Markov for
the mean deviation of `blockAvg_small`) under `Q_N`, then `transfer_small_uniform`. Only the `2`-marginal of `Q_N` is used. -/
theorem empirical_limit {α : Type} [MeasurableSpace α] (P1 : Measure α) [IsProbabilityMeasure P1]
    (Q : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (Q N)] (hQ : ∀ N, Exch (Q N)) (R : ℕ → ℕ → ℝ)
    (htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (Q N)) (Measure.pi fun _ : Fin k => P1) ≤ R N k)
    (hR : Tendsto (fun N => R N (2 * 1)) atTop (𝓝 0))
    (H0 : ℝ) (μ : ∀ N : ℕ, Measure (Fin N → α)) [∀ N, IsProbabilityMeasure (μ N)] (hμ : ∀ N, Exch (μ N))
    (hkl : ∀ N, klDiv (μ N) (Q N) ≤ ENNReal.ofReal H0)
    (φ : α → ℝ) (hφ : Measurable φ) (M : ℝ) (hM : ∀ x, |φ x| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => μ N {ω | ε < |(N : ℝ)⁻¹ * ∑ i : Fin N, φ (ω i) - ∫ x, φ x ∂P1|}) atTop (𝓝 0) := by
  set M' : ℝ := max M 1 with hM'
  have hM'0 : 0 < M' := lt_of_lt_of_le one_pos (le_max_right _ _)
  let ψ : (Fin 1 → α) → ℝ := fun z => φ (z 0) / M'
  have hψm : Measurable ψ := (hφ.comp (measurable_pi_apply 0)).div_const M'
  have hψ1 : ∀ z, |ψ z| ≤ 1 := fun z => by
    simp only [ψ]
    rw [abs_div, abs_of_pos hM'0, div_le_one hM'0]
    exact (hM _).trans (le_max_left _ _)
  have hmψ : ∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1) = (∫ x, φ x ∂P1) / M' := by
    have h := (measurePreserving_eval (fun _ : Fin 1 => P1) (0 : Fin 1)).map_eq
    have : ∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1) = ∫ x, (fun y => φ y / M') x ∂(Measure.map (Function.eval (0 : Fin 1)) (Measure.pi fun _ : Fin 1 => P1)) := by
      rw [integral_map (measurable_pi_apply 0).aemeasurable ((hφ.div_const M').aestronglyMeasurable)]
    rw [this, h, integral_div]
  let a : ℝ := ε / M'
  have ha : 0 < a := by positivity
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  rcases eq_or_ne δ ⊤ with rfl | hδt
  · exact Filter.Eventually.of_forall fun _ => le_top
  have hδ' : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' hδt
  obtain ⟨η, hη, hbs⟩ := blockAvg_small P1 H0 (a * δ.toReal) (by positivity)
  have hRe : ∀ᶠ N in atTop, R N (2 * 1) < η / 2 := hR.eventually (gt_mem_nhds (half_pos hη))
  have hNe : ∀ᶠ N : ℕ in atTop, 1 / (N : ℝ) < η / 2 := by
    have : Tendsto (fun N : ℕ => 1 / (N : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    exact this.eventually (gt_mem_nhds (half_pos hη))
  filter_upwards [hRe, hNe, htv, eventually_ge_atTop 2] with N h1 h2 h3 hN2
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hnk : N * 1 ≤ N := by omega
  let e : Fin N × Fin 1 → Fin N := fun p => p.1
  have he : Function.Injective e := fun p q h => Prod.ext h (Subsingleton.elim _ _)
  have hsmall : 1 / (N : ℝ) + tvDist (firstMarginal (le_trans (Nat.mul_le_mul_right 1 hN2) hnk : 2 * 1 ≤ N) (Q N))
      (Measure.pi fun _ : Fin (2 * 1) => P1) ≤ η := by
    have := h3 (2 * 1) (le_trans (Nat.mul_le_mul_right 1 hN2) hnk) (by omega)
    linarith
  have hb := hbs N N 1 (Q N) (μ N) (hQ N) (hμ N) (hkl N) one_pos hN2 hnk e he ψ hψm hψ1 hsmall
  -- the deviation event
  let X : (Fin N → α) → ℝ := fun ω => |blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1)|
  have hXm : Measurable X :=
    continuous_abs.measurable.comp ((measurable_blockAvg hψm e).sub_const _)
  have hXi : Integrable X (μ N) := by
    refine integrable_of_measurable_bound (C := 2) hXm (fun ω => ?_)
    have := abs_blockAvg_le (show 0 < N by omega) hψ1 e ω
    have hm1 : |∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1)| ≤ 1 := by
      have hψ' : ∀ᵐ ζ ∂(Measure.pi fun _ : Fin 1 => P1), ‖ψ ζ‖ ≤ (1 : ℝ) :=
        Filter.Eventually.of_forall (fun ζ => by simpa only [Real.norm_eq_abs] using hψ1 ζ)
      simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using
        (MeasureTheory.norm_integral_le_of_norm_le_const (μ := Measure.pi fun _ : Fin 1 => P1) hψ')
    have h2 : |blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1)| ≤ 2 :=
      (abs_sub _ _).trans (by linarith)
    simpa only [X, abs_abs] using h2
  have hset : {ω : Fin N → α | ε < |(N : ℝ)⁻¹ * ∑ i : Fin N, φ (ω i) - ∫ x, φ x ∂P1|} ⊆ {ω | a ≤ X ω} := by
    intro ω hω
    simp only [Set.mem_ofPred_eq] at hω ⊢
    have hbl : blockAvg ψ e ω - ∫ z, ψ z ∂(Measure.pi fun _ : Fin 1 => P1) =
        ((N : ℝ)⁻¹ * ∑ i : Fin N, φ (ω i) - ∫ x, φ x ∂P1) / M' := by
      rw [hmψ]
      simp only [blockAvg, ψ, e, Fin.isValue]
      rw [← Finset.sum_div, ← mul_div_assoc, ← sub_div]
    simp only [X]
    rw [hbl, abs_div, abs_of_pos hM'0]
    exact (div_le_div_iff_of_pos_right hM'0).2 hω.le
  have hmark := mul_meas_ge_le_integral_of_nonneg (μ := μ N) (f := X) (Filter.Eventually.of_forall fun ω => abs_nonneg _) hXi a
  have hX : ∫ ω, X ω ∂(μ N) ≤ a * δ.toReal := hb
  have hreal : (μ N).real {ω | a ≤ X ω} ≤ δ.toReal := by
    have : a * (μ N).real {ω | a ≤ X ω} ≤ a * δ.toReal := hmark.trans hX
    exact le_of_mul_le_mul_left this ha
  have := measure_mono (μ := μ N) hset
  refine this.trans ?_
  rw [← ENNReal.ofReal_toReal hδt]
  exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hδ'.le).2 hreal

/-! ## From the abstract limits to the particle laws -/

section particle

variable (I : Interaction) (T : ℝ≥0) (fIn : Phase → ℝ) [IsProbabilityMeasure (initialMeasure fIn)]
  (Ef : ℝ → Pos → Pos) (W : Measure C(ℝ≥0, Pos))

omit [IsProbabilityMeasure (initialMeasure fIn)] in
/-- The bounded entropy hypothesis gives a uniform real bound on the relative entropies. -/
theorem entropy_bound {μ : ∀ N : ℕ, Measure (Config N)} (h : HasBoundedEntropy fIn μ) :
    ∃ H0 : ℝ, ∀ N : ℕ, klDiv (μ N) (Measure.pi fun _ : Fin N => initialMeasure fIn) ≤ ENNReal.ofReal H0 := by
  refine ⟨(⨆ N : ℕ, klDiv (μ N) (Measure.pi fun _ : Fin N => initialMeasure fIn)).toReal, fun N => ?_⟩
  rw [ENNReal.ofReal_toReal h]
  exact le_iSup (fun N : ℕ => klDiv (μ N) (Measure.pi fun _ : Fin N => initialMeasure fIn)) N

/-- The law of the i.i.d. particle system is exchangeable. -/
theorem particle_iid_exch (hW : IsWienerMeasure W) (N : ℕ) :
    Exch (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W) :=
  particleLaw_symmetric I T _ (exch_pi (initialMeasure fIn) N) W hW

/-- The hypotheses of the abstract limits, for the particle laws: probability, exchangeability, entropy. -/
theorem particle_data (hW : IsWienerMeasure W) (μ : ∀ N : ℕ, Measure (Config N))
    (hprob : ∀ N, IsProbabilityMeasure (μ N)) (hsym : ∀ N, IsSymmetric (μ N)) (hent : HasBoundedEntropy fIn μ) :
    (∀ N, IsProbabilityMeasure (particleLaw I T (μ N) W)) ∧
    (∀ N, IsProbabilityMeasure (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W)) ∧
    (∀ N, Exch (particleLaw I T (μ N) W)) ∧
    ∃ H0 : ℝ, ∀ N, klDiv (particleLaw I T (μ N) W)
        (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W) ≤ ENNReal.ofReal H0 := by
  have hWp := hW.isProbabilityMeasure
  obtain ⟨H0, hH0⟩ := entropy_bound fIn hent
  refine ⟨fun N => ?_, fun N => particleLaw_isProbabilityMeasure I T _ W, fun N => ?_, H0, fun N => ?_⟩
  · have := hprob N; exact particleLaw_isProbabilityMeasure I T _ W
  · have := hprob N; exact particleLaw_symmetric I T _ (hsym N) W hW
  · have := hprob N
    exact (particle_klDiv_le I T (μ N) _ W hW).trans (hH0 N)

/-- **The entropy limit for the particle laws, total variation.** -/
theorem particle_limit_tv (hW : IsWienerMeasure W) (ρ : ℝ) (hρ : ρ ≤ 1) (R : ℕ → ℕ → ℝ)
    (htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn Ef W) ≤ R N k)
    (hR : ∀ k : ℕ → ℕ, (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ρ) →
      Tendsto (fun N => R N (2 * k N)) atTop (𝓝 0))
    (μ : ∀ N : ℕ, Measure (Config N)) (hprob : ∀ N, IsProbabilityMeasure (μ N)) (hsym : ∀ N, IsSymmetric (μ N))
    (hent : HasBoundedEntropy fIn μ) (k : ℕ → ℕ) (hk : ∀ N, k N ≤ N)
    (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ρ)) :
    Tendsto (fun N => tvDist (firstMarginal (hk N) (particleLaw I T (μ N) W))
      (Measure.pi fun _ : Fin (k N) => onePathLawCem I T fIn Ef W)) atTop (𝓝 0) := by
  have hWp := hW.isProbabilityMeasure
  obtain ⟨h1, h2, h3, H0, h4⟩ := particle_data I T fIn W hW μ hprob hsym hent
  have : IsProbabilityMeasure (onePathLawCem I T fIn Ef W) := onePathLawCem_isProb I T fIn Ef W
  have := h1; have := h2
  exact entropy_limit_tv (onePathLawCem I T fIn Ef W) ρ hρ
    (fun N => particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W)
    (particle_iid_exch I T fIn W hW) R htv hR H0 (fun N => particleLaw I T (μ N) W) h3 h4 k hk hko

/-- **The cemetery limit for the particle laws.** -/
theorem particle_limit_dagger (hW : IsWienerMeasure W) (qd : ℕ → ℝ) (hdag : Tendsto qd atTop (𝓝 0))
    (hqd : ∀ᶠ N in atTop, particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W
        {ω | ∀ i : Fin N, ω i = Sum.inr ()} ≤ ENNReal.ofReal (qd N))
    (μ : ∀ N : ℕ, Measure (Config N)) (hprob : ∀ N, IsProbabilityMeasure (μ N)) (hsym : ∀ N, IsSymmetric (μ N))
    (hent : HasBoundedEntropy fIn μ) :
    Tendsto (fun N => particleLaw I T (μ N) W {ω | ∀ i : Fin N, ω i = Sum.inr ()}) atTop (𝓝 0) := by
  have hWp := hW.isProbabilityMeasure
  obtain ⟨h1, h2, h3, H0, h4⟩ := particle_data I T fIn W hW μ hprob hsym hent
  have := h1; have := h2
  exact entropy_limit_dagger (fun N => particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W)
    (fun N => {ω | ∀ i : Fin N, ω i = Sum.inr ()}) (fun N => dagger_measurable N T) qd hdag hqd H0
    (fun N => particleLaw I T (μ N) W) h4

/-- **The empirical measure limit for the particle laws.** -/
theorem particle_limit_empirical (hW : IsWienerMeasure W) (R : ℕ → ℕ → ℝ)
    (htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn Ef W) ≤ R N k)
    (hR : Tendsto (fun N => R N (2 * 1)) atTop (𝓝 0))
    (μ : ∀ N : ℕ, Measure (Config N)) (hprob : ∀ N, IsProbabilityMeasure (μ N)) (hsym : ∀ N, IsSymmetric (μ N))
    (hent : HasBoundedEntropy fIn μ) (φ : C(Set.Icc (0 : ℝ) (T : ℝ), Phase) → ℝ) (hφ : Continuous φ)
    (hbd : ∃ M : ℝ, ∀ ω, |φ ω| ≤ M) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun N : ℕ => particleLaw I T (μ N) W
      {ω | ε < |empiricalPairing T N φ ω - ∫ ω', φ ω' ∂(onePathLaw I T fIn Ef W)|}) atTop (𝓝 0) := by
  have hWp := hW.isProbabilityMeasure
  obtain ⟨M, hM⟩ := hbd
  obtain ⟨h1, h2, h3, H0, h4⟩ := particle_data I T fIn W hW μ hprob hsym hent
  have : IsProbabilityMeasure (onePathLawCem I T fIn Ef W) := onePathLawCem_isProb I T fIn Ef W
  have := h1; have := h2
  have hφm : Measurable (Sum.elim φ (fun _ : Unit => (0 : ℝ)) : CemPath T → ℝ) :=
    hφ.measurable.sumElim measurable_const
  have hM' : ∀ x : CemPath T, |(Sum.elim φ (fun _ : Unit => (0 : ℝ))) x| ≤ max M 0 := by
    intro x
    rcases x with x | x
    · exact (hM x).trans (le_max_left _ _)
    · simp
  have hint : ∫ x, (Sum.elim φ (fun _ : Unit => (0 : ℝ))) x ∂(onePathLawCem I T fIn Ef W) =
      ∫ ω', φ ω' ∂(onePathLaw I T fIn Ef W) := by
    unfold onePathLawCem
    rw [integral_map measurable_inl.aemeasurable hφm.aestronglyMeasurable]
    rfl
  have := empirical_limit (onePathLawCem I T fIn Ef W)
    (fun N => particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W)
    (particle_iid_exch I T fIn W hW) R htv hR H0 (fun N => particleLaw I T (μ N) W) h3 h4
    (Sum.elim φ (fun _ : Unit => (0 : ℝ))) hφm (max M 0) hM' ε hε
  rw [hint] at this
  exact this

end particle

/-! ## The rates -/

/-- `√(2 k_N / N^ρ) → 0` when `k_N = o(N^ρ)`. -/
theorem tendsto_sqrt_two_mul_div (ρ : ℝ) (k : ℕ → ℕ)
    (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ ρ)) :
    Tendsto (fun N : ℕ => Real.sqrt (((2 * k N : ℕ) : ℝ) / (N : ℝ) ^ ρ)) atTop (𝓝 0) := by
  have h := (hko.tendsto_div_nhds_zero).const_mul 2
  have h' : Tendsto (fun N : ℕ => ((2 * k N : ℕ) : ℝ) / (N : ℝ) ^ ρ) atTop (𝓝 0) := by
    simp only [mul_zero] at h
    refine h.congr fun N => ?_
    push_cast
    ring
  have hs := Real.continuous_sqrt.tendsto 0
  rw [Real.sqrt_zero] at hs
  exact hs.comp h'

/-- `1 / log N → 0`. -/
theorem tendsto_one_div_log : Tendsto (fun N : ℕ => 1 / Real.log N) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)

/-- `N^{-a} → 0` for `a > 0`. -/
theorem tendsto_rpow_neg_nat {a : ℝ} (ha : 0 < a) : Tendsto (fun N : ℕ => (N : ℝ) ^ (-a)) atTop (𝓝 0) :=
  (tendsto_rpow_neg_atTop ha).comp tendsto_natCast_atTop_atTop

/-- The rate of the i.i.d. bound along `2 k_N` tends to `0` when `k_N = o(N^{8/25})`. -/
theorem iid_rate_tendsto (C : ℝ) (k : ℕ → ℕ)
    (hko : (fun N : ℕ => (k N : ℝ)) =o[atTop] (fun N : ℕ => (N : ℝ) ^ (8 / 25 : ℝ))) :
    Tendsto (fun N : ℕ => C * (1 / Real.log N + Real.sqrt ((2 * k N : ℕ) : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))))
      atTop (𝓝 0) := by
  have h2 := tendsto_sqrt_two_mul_div (8 / 25 : ℝ) k hko
  have h2' : Tendsto (fun N : ℕ => Real.sqrt ((2 * k N : ℕ) : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))) atTop (𝓝 0) := by
    refine h2.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact sqrt_div_rpow hN _ (Nat.cast_nonneg _)
  simpa using (tendsto_const_nhds (x := C)).mul (tendsto_one_div_log.add h2')

/-- The rate of the i.i.d. bound with `k = 2` tends to `0`. -/
theorem iid_rate_tendsto_two (C : ℝ) :
    Tendsto (fun N : ℕ => C * (1 / Real.log N + Real.sqrt ((2 * 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))))
      atTop (𝓝 0) := by
  have h2 : Tendsto (fun N : ℕ => Real.sqrt ((2 * 1 : ℕ) : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_nat (by norm_num : (0 : ℝ) < 4 / 25)).const_mul (Real.sqrt ((2 * 1 : ℕ) : ℝ))
  simpa using (tendsto_const_nhds (x := C)).mul (tendsto_one_div_log.add h2)

/-! ## The statements -/

section statements
variable (I : Interaction) (α Mα Λ : ℝ)

/-- The statement of `empirical_part`. -/
def EmpiricalStatement : Prop :=
    ∃ T0 : ℝ≥0, 0 < T0 ∧ ∀ T : ℝ≥0, 0 < T → T ≤ T0 → ∀ fIn : Phase → ℝ, IsInitialDensity I.geom α Mα Λ fIn →
      EmpiricalPart I T fIn

/-- **The entropy case** (paper L964-1000), from the i.i.d. bound: the same `T_0`. -/
theorem entropy_case_part_of (h : IidBoundStatement I α Mα Λ) : EntropyCaseStatement I α Mα Λ := by
  obtain ⟨T0, hT0, hh⟩ := h
  refine ⟨T0, hT0, fun T hT hTT fIn hfIn => ?_⟩
  obtain ⟨C, hC, hall⟩ := hh T hT hTT
  have hP := (hall fIn hfIn).1
  have := initialMeasure_isProb hfIn
  intro f E hsol W hW μ hprob hsym hent
  have htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W) ≤
      C * (1 / Real.log N + Real.sqrt (k : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))) :=
    eventually_atTop.2 ⟨3, fun N hN k hk hk1 => (hP f E hsol W hW N hN k hk hk1).2⟩
  refine ⟨?_, fun k hk hko => ?_⟩
  · refine particle_limit_dagger I T fIn W hW (fun N => C / Real.log N) ?_ ?_ μ hprob hsym hent
    · exact tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    · exact eventually_atTop.2 ⟨3, fun N hN => (hP f E hsol W hW N hN 1 (by omega) le_rfl).1⟩
  · exact particle_limit_tv I T fIn (canonicalField I f) W hW (8 / 25 : ℝ) (by norm_num)
      (fun N k => C * (1 / Real.log N + Real.sqrt (k : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ)))) htv
      (fun k hko => iid_rate_tendsto C k hko) μ hprob hsym hent k hk hko

/-- **The empirical measures** (paper L991-993), from the i.i.d. bound: the same `T_0`. -/
theorem empirical_part_of (h : IidBoundStatement I α Mα Λ) : EmpiricalStatement I α Mα Λ := by
  obtain ⟨T0, hT0, hh⟩ := h
  refine ⟨T0, hT0, fun T hT hTT fIn hfIn => ?_⟩
  obtain ⟨C, hC, hall⟩ := hh T hT hTT
  have hP := (hall fIn hfIn).1
  have := initialMeasure_isProb hfIn
  intro f E hsol W hW μ hprob hsym hent φ hφ hbd ε hε
  have htv : ∀ᶠ N in atTop, ∀ (k : ℕ) (hk : k ≤ N), 1 ≤ k →
      tvDist (firstMarginal hk (particleLaw I T (Measure.pi fun _ : Fin N => initialMeasure fIn) W))
        (Measure.pi fun _ : Fin k => onePathLawCem I T fIn (canonicalField I f) W) ≤
      C * (1 / Real.log N + Real.sqrt (k : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ))) :=
    eventually_atTop.2 ⟨3, fun N hN k hk hk1 => (hP f E hsol W hW N hN k hk hk1).2⟩
  exact particle_limit_empirical I T fIn (canonicalField I f) W hW
    (fun N k => C * (1 / Real.log N + Real.sqrt (k : ℝ) * (N : ℝ) ^ (-(4 / 25 : ℝ)))) htv
    (iid_rate_tendsto_two C) μ hprob hsym hent φ hφ hbd ε hε

end statements

end VPFPChaos.Endgame
