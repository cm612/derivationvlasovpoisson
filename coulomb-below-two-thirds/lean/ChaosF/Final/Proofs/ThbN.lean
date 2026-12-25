module

public import ChaosF.Final.Proofs.ThbM
public import ChaosF.Final.Proofs.ThbG

/-! # Thermal part, B4 (d): the lower tail `P(B_t^N < -p) <= exp(-a p)`.

Decomposition `V_eps° = G° + W_r°` (`thb_cen_split`), `q sum W_r° >= -1/r` (`thb_W_pairSum_lower`), so
`B < -p` forces `|q sum G°| >= p/2` when `1/r <= p/2`; `thb_G_tail` (Part A on the centred `G°`) and the
real-variable estimate `thb_X_le` (the exponential-tail base is `<= 1/2`) give the bound. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos Filter

lemma abs_int_le_const {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → ℝ} {S : ℝ}
    (h : ∀ x, |f x| ≤ S) : |∫ x, f x ∂μ| ≤ S := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (C := S) (f := f)
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact h x)
  simpa [Real.norm_eq_abs] using this

/-- Linearity of the double centring in the kernel (bounded measurable kernels). -/
lemma cen_sub_lin {μ : Measure Phase} [IsProbabilityMeasure μ] {U V : Phase → Phase → ℝ}
    (hU : Measurable (fun p : Phase × Phase => U p.1 p.2)) {S1 : ℝ} (hUb : ∀ a b, |U a b| ≤ S1)
    (hV : Measurable (fun p : Phase × Phase => V p.1 p.2)) {S2 : ℝ} (hVb : ∀ a b, |V a b| ≤ S2)
    (z z' : Phase) :
    centreKernel μ (fun a b => U a b - V a b) z z' = centreKernel μ U z z' - centreKernel μ V z z' := by
  have hUz := cen_integrable_row (μ := μ) hU hUb z
  have hVz := cen_integrable_row (μ := μ) hV hVb z
  have hUc : Integrable (fun a => U a z') μ :=
    Integrable.of_bound (hU.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable S1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hUb a z')
  have hVc : Integrable (fun a => V a z') μ :=
    Integrable.of_bound (hV.comp (measurable_id.prodMk measurable_const)).aestronglyMeasurable S2
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact hVb a z')
  have hUD : Integrable (fun a => ∫ b, U a b ∂μ) μ :=
    Integrable.of_bound (hU.stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable S1
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact abs_int_le_const (hUb a))
  have hVD : Integrable (fun a => ∫ b, V a b ∂μ) μ :=
    Integrable.of_bound (hV.stronglyMeasurable.integral_prod_right').measurable.aestronglyMeasurable S2
      (ae_of_all _ fun a => by rw [Real.norm_eq_abs]; exact abs_int_le_const (hVb a))
  have h1 : ∫ a, (U z a - V z a) ∂μ = ∫ a, U z a ∂μ - ∫ a, V z a ∂μ := integral_sub hUz hVz
  have h2 : ∫ a, (U a z' - V a z') ∂μ = ∫ a, U a z' ∂μ - ∫ a, V a z' ∂μ := integral_sub hUc hVc
  have h3 : ∫ a, ∫ b, (U a b - V a b) ∂μ ∂μ = ∫ a, ∫ b, U a b ∂μ ∂μ - ∫ a, ∫ b, V a b ∂μ ∂μ := by
    rw [← integral_sub hUD hVD]
    exact integral_congr_ae (ae_of_all _ fun a => integral_sub (cen_integrable_row (μ := μ) hU hUb a)
      (cen_integrable_row (μ := μ) hV hVb a))
  simp only [centreKernel]
  rw [h1, h2, h3]
  ring

lemma pairSum_add_charge {N : ℕ} (U V : Phase → Phase → ℝ) (Z : Config N) :
    charge N * pairSum Finset.univ (fun z z' => U z z' + V z z') Z =
      charge N * pairSum Finset.univ U Z + charge N * pairSum Finset.univ V Z := by
  rw [thb_pairSum_eq, thb_pairSum_eq, thb_pairSum_eq]
  simp only [Finset.sum_add_distrib]
  ring

/-- The centred core kernel splits as `G° + W°`. -/
lemma thb_cen_split {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (f : ℝ → Phase → ℝ) (t : ℝ) (hf : DensData T pad C c f) (ht : t ∈ paddedWindow T pad) (z z' : Phase) :
    thb_cen ζ ε f t z z' = centreKernel (markLaw f t) (thb_G ζ ε r) z z' +
      centreKernel (markLaw f t) (thb_W r) z z' := by
  haveI := thb_markLaw_prob hf ht
  have h := cen_sub_lin (μ := markLaw f t) (U := thb_pair ζ ε) (V := thb_W r)
    (thb_pair_continuous hζ hε).measurable (S1 := (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / ε)
    (fun a b => thb_pair_abs_le hζ hε a b) (thb_W2_meas r) (S2 := 1 / r)
    (fun a b => by
      rw [abs_of_nonneg (thb_W_nonneg r a b)]
      exact thb_W_le_inv hr a b) z z'
  have e : centreKernel (markLaw f t) (thb_G ζ ε r) z z' =
      centreKernel (markLaw f t) (fun a b => thb_pair ζ ε a b - thb_W r a b) z z' := rfl
  unfold thb_cen
  rw [e]
  linarith [h]

/-- Real-variable estimate: the exponential-tail base of `glz_tail` is at most `1/2`. -/
lemma thb_X_le {Cg a p q N M g0 L s : ℝ} (hCg : 0 < Cg) (ha : 0 < a) (hp : 0 < p) (hN : 1 ≤ N)
    (hM : 0 ≤ M) (hg0 : 0 ≤ g0) (hL : 0 ≤ L) (hs : 0 ≤ s) (hq : q = 2 * a * p)
    (hap : 1 ≤ a * p) (hap' : a * p ≤ Real.sqrt N)
    (h6 : 8 * a * Cg * s ≤ 1 / 8)
    (h4 : 32 * (Cg * a ^ 2) * g0 * (p * M / N) ≤ 1 / 16)
    (h5 : 32 * (Cg * a ^ 2) * L * (p / N) ≤ 1 / 16) :
    0 ≤ Cg * (Real.sqrt q * s + q * s + q ^ (3 / 2 : ℝ) / Real.sqrt N * s +
        q ^ 2 / N * (4 * (g0 * M + L))) / (p / 2) ∧
      Cg * (Real.sqrt q * s + q * s + q ^ (3 / 2 : ℝ) / Real.sqrt N * s +
        q ^ 2 / N * (4 * (g0 * M + L))) / (p / 2) ≤ 1 / 2 := by
  subst hq
  have hN0 : (0 : ℝ) < N := by linarith
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have hq0 : 0 < 2 * a * p := mul_pos (mul_pos two_pos ha) hp
  have hq1 : 1 ≤ 2 * a * p := by
    have e : 2 * a * p = 2 * (a * p) := by ring
    linarith
  have hsq : Real.sqrt (2 * a * p) ≤ 2 * a * p := by
    have h1 : 1 ≤ Real.sqrt (2 * a * p) := by
      rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
      exact Real.sqrt_le_sqrt hq1
    nlinarith [Real.sq_sqrt hq0.le, Real.sqrt_nonneg (2 * a * p)]
  have e32 : (2 * a * p) ^ (3 / 2 : ℝ) = (2 * a * p) * Real.sqrt (2 * a * p) := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one, Real.sqrt_eq_rpow]
  have hq32 : (2 * a * p) ^ (3 / 2 : ℝ) ≤ (2 * a * p) ^ 2 := by
    rw [e32, sq]
    exact mul_le_mul_of_nonneg_left hsq hq0.le
  have hY : Real.sqrt (2 * a * p) * s + 2 * a * p * s + (2 * a * p) ^ (3 / 2 : ℝ) / Real.sqrt N * s +
      (2 * a * p) ^ 2 / N * (4 * (g0 * M + L)) ≤
      2 * (2 * a * p) * s + (2 * a * p) ^ 2 / Real.sqrt N * s + (2 * a * p) ^ 2 / N * (4 * (g0 * M + L)) := by
    have h1 : Real.sqrt (2 * a * p) * s ≤ (2 * a * p) * s := mul_le_mul_of_nonneg_right hsq hs
    have h2 : (2 * a * p) ^ (3 / 2 : ℝ) / Real.sqrt N * s ≤ (2 * a * p) ^ 2 / Real.sqrt N * s :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hq32 hsN.le) hs
    linarith
  have hY0 : 0 ≤ Real.sqrt (2 * a * p) * s + 2 * a * p * s + (2 * a * p) ^ (3 / 2 : ℝ) / Real.sqrt N * s +
      (2 * a * p) ^ 2 / N * (4 * (g0 * M + L)) := by
    have hpow0 : 0 ≤ (2 * a * p) ^ (3 / 2 : ℝ) := Real.rpow_nonneg hq0.le _
    have hG : 0 ≤ g0 * M + L := add_nonneg (mul_nonneg hg0 hM) hL
    have hterm : 0 ≤ (2 * a * p) ^ 2 / N * (4 * (g0 * M + L)) :=
      mul_nonneg (div_nonneg (sq_nonneg _) hN0.le) (mul_nonneg (by norm_num) hG)
    have h1 : 0 ≤ Real.sqrt (2 * a * p) * s := mul_nonneg (Real.sqrt_nonneg _) hs
    have h2 : 0 ≤ 2 * a * p * s := mul_nonneg hq0.le hs
    have h3 : 0 ≤ (2 * a * p) ^ (3 / 2 : ℝ) / Real.sqrt N * s := mul_nonneg (div_nonneg hpow0 hsN.le) hs
    linarith
  have hne1 : p ≠ 0 := hp.ne'
  have hne2 : Real.sqrt N ≠ 0 := hsN.ne'
  have hne3 : N ≠ 0 := hN0.ne'
  have hkey : Cg * (2 * (2 * a * p) * s + (2 * a * p) ^ 2 / Real.sqrt N * s +
      (2 * a * p) ^ 2 / N * (4 * (g0 * M + L))) / (p / 2) =
      8 * a * Cg * s + 8 * a * Cg * s * (a * p / Real.sqrt N) +
        32 * (Cg * a ^ 2) * (g0 * (p * M / N) + L * (p / N)) := by
    field_simp
    ring
  have hT2 : 8 * a * Cg * s * (a * p / Real.sqrt N) ≤ 1 / 8 := by
    have h0 : 0 ≤ a * p / Real.sqrt N := div_nonneg (mul_nonneg ha.le hp.le) hsN.le
    have h1 : a * p / Real.sqrt N ≤ 1 := (div_le_one hsN).2 hap'
    have := mul_le_mul h6 h1 h0 (by norm_num)
    linarith
  have hT3 : 32 * (Cg * a ^ 2) * (g0 * (p * M / N) + L * (p / N)) ≤ 1 / 8 := by
    have e : 32 * (Cg * a ^ 2) * (g0 * (p * M / N) + L * (p / N)) =
        32 * (Cg * a ^ 2) * g0 * (p * M / N) + 32 * (Cg * a ^ 2) * L * (p / N) := by ring
    rw [e]
    linarith
  have hfin : Cg * (Real.sqrt (2 * a * p) * s + 2 * a * p * s + (2 * a * p) ^ (3 / 2 : ℝ) / Real.sqrt N * s +
      (2 * a * p) ^ 2 / N * (4 * (g0 * M + L))) / (p / 2) ≤
      Cg * (2 * (2 * a * p) * s + (2 * a * p) ^ 2 / Real.sqrt N * s +
        (2 * a * p) ^ 2 / N * (4 * (g0 * M + L))) / (p / 2) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hY hCg.le) (by linarith)
  constructor
  · exact div_nonneg (mul_nonneg hCg.le hY0) (by linarith)
  · linarith [hfin, hkey, h6, hT2, hT3]

/-- Smallness of the product `32 K g x` when `x <= 1/(512 K (g+1))`. -/
lemma thb_mul_small {K g x : ℝ} (hK : 0 < K) (hg : 0 ≤ g) (hx : 0 ≤ x)
    (hxle : x ≤ 1 / (512 * K * (g + 1))) : 32 * K * g * x ≤ 1 / 16 := by
  have hK0 : K ≠ 0 := hK.ne'
  have hg1 : g + 1 ≠ 0 := ne_of_gt (by linarith)
  have h1 : 32 * K * g * x ≤ 32 * K * g * (1 / (512 * K * (g + 1))) :=
    mul_le_mul_of_nonneg_left hxle (mul_nonneg (mul_nonneg (by norm_num) hK.le) hg)
  have h2 : 32 * K * g * (1 / (512 * K * (g + 1))) = g / (16 * (g + 1)) := by
    field_simp
    ring
  have h3 : g / (16 * (g + 1)) ≤ 1 / 16 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  linarith

lemma thb_pow_ge {e : ℝ} (he : 0 < e) (P : ℝ) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → P ≤ (N : ℝ) ^ e := by
  have h := (tendsto_rpow_atTop he).comp tendsto_natCast_atTop_atTop
  obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.1 (h.eventually (Filter.eventually_ge_atTop P))
  exact ⟨N0, fun N hN => hN0 N hN⟩

lemma thb_pow_le {c e : ℝ} (hc : 0 < c) (he : e < 0) : ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → (N : ℝ) ^ e ≤ c := by
  obtain ⟨N0, -, h⟩ := thb_exp_small (c := 1 / c) (e := e) (one_div_pos.2 hc) he
  refine ⟨N0, fun N hN => ?_⟩
  have h1 := h N hN
  calc (N : ℝ) ^ e = c * (1 / c * (N : ℝ) ^ e) := by
        rw [← mul_assoc, mul_one_div_cancel hc.ne', one_mul]
    _ ≤ c * 1 := mul_le_mul_of_nonneg_left h1 hc.le
    _ = c := mul_one c

lemma thb_rpow_exp_le {X a p : ℝ} (hX0 : 0 ≤ X) (hX1 : X ≤ 1 / 2) (hq : 0 ≤ 2 * a * p) :
    X ^ (2 * a * p) ≤ Real.exp (-(a * p)) := by
  calc X ^ (2 * a * p) ≤ (1 / 2 : ℝ) ^ (2 * a * p) := Real.rpow_le_rpow hX0 hX1 hq
    _ ≤ (Real.exp (-1 / 2)) ^ (2 * a * p) :=
        Real.rpow_le_rpow (by norm_num) (by linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]) hq
    _ = Real.exp (-1 / 2 * (2 * a * p)) := (Real.exp_mul _ _).symm
    _ = Real.exp (-(a * p)) := by congr 1; ring

/-- B4 (lower tail, `I:coretails`): `P(B_t^N < -p) <= exp(-a p)` for `N >= N0`, uniformly in `f`, `beta`, `t`. -/
theorem thb_lower_tail_bound {T pad C c : ℝ} {ζ : ℝ → ℝ} (hζ : Cutoff ζ) :
    ∀ a : ℝ, 0 < a → ∃ N0 : ℕ, ∀ f : ℝ → Phase → ℝ, DensData T pad C c f →
      ∀ N : ℕ, N0 ≤ N → ∀ β : ℝ, BetaRange β → ∀ t ∈ Icc (0 : ℝ) T,
      (productLaw f t N {Z : Config N | thb_B ζ (coreRadius β N) f t Z < -likelihoodScale N}).toReal
        ≤ Real.exp (-(a * likelihoodScale N)) := by
  intro a ha
  obtain ⟨Cg, hCg, K, hK0, hGt⟩ := thb_G_tail (T := T) (pad := pad) (C := C) (c := c) hζ
  obtain ⟨g0, hg0def⟩ : ∃ g0 : ℝ, g0 = ∫ s in Ioi (0 : ℝ), coreProfile ζ s := ⟨_, rfl⟩
  have hg0 : 0 ≤ g0 := by rw [hg0def]; exact thb_tail_nonneg hζ le_rfl
  have hθ0 : 0 < 1 / (64 * a * Cg) := one_div_pos.2 (mul_pos (mul_pos (by norm_num) ha) hCg)
  obtain ⟨τ, hτdef⟩ : ∃ τ : ℝ, τ = min 1 ((1 / (64 * a * Cg)) ^ 2 / (20 * (K + 1))) := ⟨_, rfl⟩
  have hK1 : 0 < 20 * (K + 1) := by linarith
  have hτ0 : 0 < τ := by
    rw [hτdef]
    exact lt_min one_pos (div_pos (pow_pos hθ0 2) hK1)
  have hτ1 : τ ≤ 1 := by rw [hτdef]; exact min_le_left _ _
  have hτθ : τ * (20 * (K + 1)) ≤ (1 / (64 * a * Cg)) ^ 2 := by
    have h := min_le_right 1 ((1 / (64 * a * Cg)) ^ 2 / (20 * (K + 1)))
    rw [← hτdef, le_div_iff₀ hK1] at h
    exact h
  obtain ⟨r, hrdef⟩ : ∃ r : ℝ, r = τ ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 < r := by rw [hrdef]; exact pow_pos hτ0 2
  have hsqrt_r : Real.sqrt r = τ := by rw [hrdef]; exact Real.sqrt_sq hτ0.le
  have hs_le : Real.sqrt (20 * (Real.sqrt r * K)) ≤ 1 / (64 * a * Cg) := by
    rw [hsqrt_r]
    calc Real.sqrt (20 * (τ * K)) ≤ Real.sqrt ((1 / (64 * a * Cg)) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith [hτθ, hτ0])
      _ = 1 / (64 * a * Cg) := Real.sqrt_sq hθ0.le
  have hη0 : (0 : ℝ) < 100315 * eta := by unfold eta; norm_num
  have hη1 : 100315 * eta < 1 / 2 := by unfold eta; norm_num
  have hbeta : ∀ β : ℝ, BetaRange β → 100315 * eta + β - 1 ≤ -(160685 / 1000000 : ℝ) := by
    intro β hβ
    unfold eta at *
    linarith [hβ.2]
  have hδ1 : 0 < 1 / (512 * (Cg * a ^ 2) * (g0 + 1)) :=
    one_div_pos.2 (mul_pos (mul_pos (by norm_num) (mul_pos hCg (pow_pos ha 2))) (by linarith))
  obtain ⟨N1, hN1⟩ := thb_pow_ge hη0 (max (1 / a) (2 / r))
  obtain ⟨N2, hN2⟩ := thb_pow_le (c := 1 / (512 * (Cg * a ^ 2) * (1 / r + 1)))
    (one_div_pos.2 (mul_pos (mul_pos (by norm_num) (mul_pos hCg (pow_pos ha 2)))
      (by have := one_div_pos.2 hr0; linarith))) (e := 100315 * eta - 1) (by linarith)
  obtain ⟨N3, hN3⟩ := thb_pow_le (c := 1 / (512 * (Cg * a ^ 2) * (g0 + 1))) hδ1
    (e := -(160685 / 1000000 : ℝ)) (by norm_num)
  obtain ⟨N4, hN4⟩ := thb_pow_le (c := 1 / a) (one_div_pos.2 ha) (e := 100315 * eta - 1 / 2) (by linarith)
  obtain ⟨N5, hN5⟩ := thb_pow_le (c := r) hr0 (e := -(7 / 10 : ℝ)) (by norm_num)
  refine ⟨max (max (max (max N1 N2) N3) N4) (max N5 1), fun f hf N hN β hβ t ht => ?_⟩
  have hmax := max_le_iff.1 hN
  obtain ⟨h₁, h₂⟩ := max_le_iff.1 hmax.1
  obtain ⟨h₃, h₄⟩ := max_le_iff.1 h₁
  obtain ⟨h₅, h₆⟩ := max_le_iff.1 h₃
  obtain ⟨h₇, h₈⟩ := max_le_iff.1 hmax.2
  have hNpos1 : (1 : ℝ) ≤ N := by exact_mod_cast h₈
  have hNpos : (0 : ℝ) < N := by linarith
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.2 hNpos
  have ht' : t ∈ paddedWindow T pad :=
    Set.mem_Ioo.2 ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  have hp1 : 1 / a ≤ likelihoodScale N := le_trans (le_max_left _ _) (hN1 N h₅)
  have hp2 : 2 / r ≤ likelihoodScale N := le_trans (le_max_right _ _) (hN1 N h₅)
  have hp0 : 0 < likelihoodScale N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos hNpos _
  have hap : 1 ≤ a * likelihoodScale N := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).1 hp1
  have hpr : 1 / r ≤ likelihoodScale N / 2 := by
    have e : 1 / r = (2 / r) / 2 := by ring
    rw [e]
    linarith [hp2]
  have hE1 : likelihoodScale N / N ≤ 1 / (512 * (Cg * a ^ 2) * (1 / r + 1)) := by
    have e : likelihoodScale N / N = (N : ℝ) ^ (100315 * eta - 1) := by
      unfold likelihoodScale
      rw [Real.rpow_sub_one hNne]
    rw [e]
    exact hN2 N h₆
  have hE2 : likelihoodScale N * (N : ℝ) ^ β / N ≤ 1 / (512 * (Cg * a ^ 2) * (g0 + 1)) := by
    have e : likelihoodScale N * (N : ℝ) ^ β / N = (N : ℝ) ^ (100315 * eta + β - 1) := by
      unfold likelihoodScale
      rw [Real.rpow_sub_one hNne, Real.rpow_add hNpos]
    rw [e]
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hNpos1 (hbeta β hβ)) (hN3 N h₄)
  have hE3 : a * likelihoodScale N ≤ Real.sqrt N := by
    have e : (N : ℝ) ^ (100315 * eta - 1 / 2) = likelihoodScale N / Real.sqrt N := by
      unfold likelihoodScale
      rw [Real.rpow_sub hNpos, Real.sqrt_eq_rpow]
    have h := hN4 N h₂
    rw [e, div_le_iff₀ hsN] at h
    calc a * likelihoodScale N ≤ a * (1 / a * Real.sqrt N) := mul_le_mul_of_nonneg_left h ha.le
      _ = Real.sqrt N := by rw [← mul_assoc, mul_one_div_cancel ha.ne', one_mul]
  have hε0 : 0 < coreRadius β N := by
    unfold coreRadius
    exact Real.rpow_pos_of_pos hNpos _
  have hεr : coreRadius β N ≤ r := by
    unfold coreRadius
    exact le_trans (Real.rpow_le_rpow_of_exponent_le hNpos1 (by linarith [hβ.1] : -β ≤ -(7 / 10 : ℝ)))
      (hN5 N h₇)
  have hεinv : (∫ s in Ioi (0 : ℝ), coreProfile ζ s) / coreRadius β N = g0 * (N : ℝ) ^ β := by
    rw [hg0def]
    unfold coreRadius
    rw [Real.rpow_neg hNpos.le, div_inv_eq_mul]
  have hq2 : 2 ≤ 2 * a * likelihoodScale N := by
    have e : 2 * a * likelihoodScale N = 2 * (a * likelihoodScale N) := by ring
    linarith
  have hu : 0 < likelihoodScale N / 2 := by linarith
  have hbound := hGt f hf t ht' (coreRadius β N) r hε0 hεr hr0 N h₈ (2 * a * likelihoodScale N) hq2
    (likelihoodScale N / 2) hu
  rw [hεinv] at hbound
  have hs0 : 0 ≤ Real.sqrt (20 * (Real.sqrt r * K)) := Real.sqrt_nonneg _
  have h6 : 8 * a * Cg * Real.sqrt (20 * (Real.sqrt r * K)) ≤ 1 / 8 := by
    have e8 : 8 * a * Cg * (1 / (64 * a * Cg)) = 1 / 8 := by
      field_simp
      ring
    have hnn : 0 ≤ 8 * a * Cg := mul_nonneg (mul_nonneg (by norm_num) ha.le) hCg.le
    calc 8 * a * Cg * Real.sqrt (20 * (Real.sqrt r * K)) ≤ 8 * a * Cg * (1 / (64 * a * Cg)) :=
          mul_le_mul_of_nonneg_left hs_le hnn
      _ = 1 / 8 := e8
  obtain ⟨hX0, hX1⟩ := thb_X_le (Cg := Cg) (a := a) (p := likelihoodScale N) (q := 2 * a * likelihoodScale N)
    (N := (N : ℝ)) (M := (N : ℝ) ^ β) (g0 := g0) (L := 1 / r) (s := Real.sqrt (20 * (Real.sqrt r * K)))
    hCg ha hp0 hNpos1 (Real.rpow_nonneg hNpos.le _) hg0 (one_div_pos.2 hr0).le hs0 rfl hap hE3 h6
    (thb_mul_small (mul_pos hCg (pow_pos ha 2)) hg0 (div_nonneg (mul_nonneg hp0.le
      (Real.rpow_nonneg hNpos.le _)) hNpos.le) hE2)
    (thb_mul_small (mul_pos hCg (pow_pos ha 2)) (one_div_pos.2 hr0).le
      (div_nonneg hp0.le hNpos.le) hE1)
  have hsub : {Z : Config N | thb_B ζ (coreRadius β N) f t Z < -likelihoodScale N} ⊆
      {Z : Config N | likelihoodScale N / 2 ≤ |charge N * pairSum Finset.univ
        (centreKernel (markLaw f t) (thb_G ζ (coreRadius β N) r)) Z|} := by
    intro Z hZ
    simp only [Set.mem_setOf_eq] at hZ ⊢
    have hdec : thb_cen ζ (coreRadius β N) f t = fun z z' =>
        centreKernel (markLaw f t) (thb_G ζ (coreRadius β N) r) z z' +
          centreKernel (markLaw f t) (thb_W r) z z' :=
      funext fun z => funext fun z' => thb_cen_split hζ hε0 hr0 f t hf ht' z z'
    have hB : thb_B ζ (coreRadius β N) f t Z =
        charge N * pairSum Finset.univ (centreKernel (markLaw f t) (thb_G ζ (coreRadius β N) r)) Z +
          charge N * pairSum Finset.univ (centreKernel (markLaw f t) (thb_W r)) Z := by
      unfold thb_B
      rw [hdec]
      exact pairSum_add_charge _ _ Z
    haveI := thb_markLaw_prob hf ht'
    have hW := thb_W_pairSum_lower hr0 (markLaw f t) h₈ Z
    rw [hB] at hZ
    have hneg : likelihoodScale N / 2 ≤
        -(charge N * pairSum Finset.univ (centreKernel (markLaw f t) (thb_G ζ (coreRadius β N) r)) Z) := by
      linarith
    exact le_trans hneg (neg_le_abs _)
  have hfin : productLaw f t N {Z : Config N | thb_B ζ (coreRadius β N) f t Z < -likelihoodScale N} ≤
      ENNReal.ofReal (Real.exp (-(a * likelihoodScale N))) :=
    (measure_mono hsub).trans (hbound.trans (ENNReal.ofReal_le_ofReal
      (thb_rpow_exp_le hX0 hX1 (mul_nonneg (mul_nonneg (by norm_num) ha.le) hp0.le))))
  exact ENNReal.toReal_le_of_le_ofReal (Real.exp_nonneg _) hfin

end ChaosF
