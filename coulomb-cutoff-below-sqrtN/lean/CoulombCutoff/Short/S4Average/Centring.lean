module

public import CoulombCutoff.Short.S4Average.Translation
public import CoulombCutoff.Short.S4Average.Primitives
public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.BoundsParts.StagesAux

/-!
# `g` is centred in its second variable

Realises the sentence "since `g` is centred in the second variable" of rev4 L704 (node A.S4.19;
R4.4.17b): for every `y`, `∫ g^l(y, z) dμ_t(z) = 0`, where `g^l = ∇_v P^l` (`AvgCtx.gP`).
It is the `v`-derivative of the centring `∫ P^l((x, v), z') dμ_t(z') = 0` (`centred_primitive`),
taken under the integral sign (`hasFDerivAt_integral_of_dominated_loc_of_lip`: `P^l` is Lipschitz
in `v` uniformly in `z'`).

The paper uses this without comment.  The work is the differentiability of
`v ↦ P^l((x, v), z')` at the given point for `μ_t`-a.e. `z'` (the gradient is `0` by convention
where it does not exist):
* the characteristics `φ_{r,c}` are differentiable in `z` for `r, c ∈ [-1, T+1]`
  (`AvgCtx.Admissible.differentiableAt_φ`: the variation equation for the time-clamped field,
  `∇E` bounded by `eq:bounds`);
* `K^τ` is Lipschitz, hence differentiable off a Lebesgue-null set (Rademacher), and so
  `w ↦ K^τ(p - w_x)` is differentiable `ν`-a.e. for every `ν ≪ dz` (`ae_differentiableAt_sub_fst`);
  this replaces the explicit kink sphere `|x| = ε` of the brief;
* hence `a ↦ Π₂ h^Q(a)` is differentiable everywhere (`projSecond_hQ_differentiableAt`) and
  `a ↦ U^Q(a, b)` is differentiable where `K^τ` is differentiable at `a_x - b_x`
  (`UQ_differentiableAt_fst`);
* for fixed `s`, `z'_s` has law `μ_{t+s}` (transport), which has a density, so the integrand at
  time `s` is differentiable in `v` for `μ_t`-a.e. `z'`; Fubini (`Measure.ae_ae_comm`) swaps to
  "for `μ_t`-a.e. `z'`, for a.e. `s`", and dominated differentiation in `s` gives the claim
  (`AvgCtx.primP_vel_ae_differentiableAt`).

Lean form: for `0 < l ≤ 1`, `t ∈ [0, T]`, `N ≥ 1` (`AvgCtx.integral_gP_snd_eq_zero`); the paper's
statement is `l = τ` (`gP_integral_snd_eq_zero` in `TwoPartnersAux.lean`).
Differs from the paper: none in the statement; the paper gives no proof.

Main declarations: `AvgCtx.Admissible.differentiableAt_φ`, `ae_differentiableAt_sub_fst`,
`projSecond_hQ_differentiableAt`, `UQ_differentiableAt_fst`, `AvgCtx.primP_integrand`,
`AvgCtx.primP_vel_ae_differentiableAt`, `AvgCtx.integral_gP_snd_eq_zero`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- The characteristics are differentiable in the initial point for times in `[-1, T+1]`
(variation equation for the self field clamped in time to `[-1, T+1]`, whose `∇ₓ` is bounded by
`eq:bounds`). -/
theorem AvgCtx.Admissible.differentiableAt_φ {c : AvgCtx} {T c' C Ψ : ℝ}
    (adm : c.Admissible T c' C Ψ) {r c₀ : ℝ} (hr : r ∈ Icc (-1 : ℝ) (T + 1))
    (hc₀ : c₀ ∈ Icc (-1 : ℝ) (T + 1)) (z : Phase) : DifferentiableAt ℝ (c.φ r c₀) z := by
  have hab : (-1 : ℝ) ≤ T + 1 := hr.1.trans hr.2
  obtain ⟨ψ, hψ, -⟩ := adm.sol.exists_clampedFlow hab
  rw [adm.char.eq_of_clampedFlow adm.sol hψ hr hc₀]
  have hC0 : 0 ≤ C := (norm_nonneg _).trans ((adm.bounds _ hr).fderiv_field_le 0)
  obtain ⟨K, hK⟩ : ∃ K : NNReal, (K : ℝ) = 1 + C := ⟨⟨1 + C, by linarith⟩, rfl⟩
  have hKb : ∀ τ x, ‖fderiv ℝ (vlasovField (clampedSelfField c.ω c.f (-1) (T + 1)) τ) x‖ ≤ K := by
    intro τ x
    refine (norm_fderiv_vlasovField_le (adm.sol.differentiable_clampedSelfField τ) x).trans ?_
    rw [hK]
    have : ‖fderiv ℝ (clampedSelfField c.ω c.f (-1) (T + 1) τ) x.1‖ ≤ C :=
      (adm.bounds _ (clamp_mem_Icc hab τ)).fderiv_field_le x.1
    linarith
  obtain ⟨D, -, -, hD⟩ := flow_hasFDerivAt_variation_of_continuous
    adm.sol.continuous_vlasovField_clamped adm.sol.differentiable_vlasovField_clamped
    adm.sol.continuous_fderiv_vlasovField_clamped hKb hψ c₀ z
  exact (hD r).differentiableAt

/-- A Lipschitz `Q : ℝ³ → ℝ³` is differentiable at `p - w_x` for `ν`-a.e. `w`, for every
`ν ≪ dz` (Rademacher; the reflection `u ↦ p - u` and the projection `w ↦ w_x` preserve null
sets). -/
theorem ae_differentiableAt_sub_fst {Q : Pos → Pos} {K : NNReal} (hQ : LipschitzWith K Q)
    {ν : Measure Phase} (hν : ν ≪ volume) (p : Pos) :
    ∀ᵐ w ∂ν, DifferentiableAt ℝ Q (p - w.1) := by
  have h1 : ∀ᵐ u ∂(volume : Measure Pos), DifferentiableAt ℝ Q u := hQ.ae_differentiableAt
  have h2 : ∀ᵐ u ∂(volume : Measure Pos), DifferentiableAt ℝ Q (p - u) :=
    (Measure.measurePreserving_sub_left volume p).quasiMeasurePreserving.ae h1
  have h3 : ∀ᵐ w ∂(volume : Measure Phase), DifferentiableAt ℝ Q (p - w.1) := by
    rw [Measure.volume_eq_prod]
    exact Measure.quasiMeasurePreserving_fst.ae h2
  exact hν.ae_le h3

/-- `a ↦ h^Q(a, w)` is differentiable at `a₀` when `ψ` is differentiable and `Q` is
differentiable at `a₀_x - w_x`. -/
theorem hQ_differentiableAt_fst {ψ : Phase → Pos} {Q : Pos → Pos} (hψd : Differentiable ℝ ψ)
    {a₀ w : Phase} (hw : DifferentiableAt ℝ Q (a₀.1 - w.1)) :
    DifferentiableAt ℝ (fun a => hQ ψ Q a w) a₀ := by
  unfold hQ
  exact ((hψd a₀).sub_const _).inner ℝ (hw.comp a₀ (differentiableAt_fst.sub_const _))

/-- **`Π₂ h^Q` is differentiable everywhere** for `ν ≪ dz` a probability measure, `ψ`
differentiable, bounded and Lipschitz, `Q` bounded and Lipschitz: dominated differentiation, the
integrand `a ↦ h^Q(a, w)` being Lipschitz uniformly in `w` and differentiable at `a₀` for
`ν`-a.e. `w` (`ae_differentiableAt_sub_fst`). -/
theorem projSecond_hQ_differentiableAt (ν : Measure Phase) [IsProbabilityMeasure ν]
    (hν : ν ≪ volume) {ψ : Phase → Pos} {Q : Pos → Pos} {Λ Lψ B : ℝ} {K : NNReal}
    (hLψ : 0 ≤ Lψ) (hψd : Differentiable ℝ ψ) (hψb : ∀ z, ‖ψ z‖ ≤ Λ)
    (hψL : ∀ a b, ‖ψ a - ψ b‖ ≤ Lψ * ‖a - b‖) (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : LipschitzWith K Q)
    (a₀ : Phase) : DifferentiableAt ℝ (projSecond ν (hQ ψ Q)) a₀ := by
  have hQc : Continuous Q := hQL.continuous
  have hψc : Continuous ψ := hψd.continuous
  have hQL' : ∀ x y, ‖Q x - Q y‖ ≤ K * ‖x - y‖ := fun x y => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact hQL.dist_le_mul x y
  have hh : Continuous (fun p : Phase × Phase => hQ ψ Q p.1 p.2) := by
    unfold hQ
    exact ((hψc.comp continuous_fst).sub (hψc.comp continuous_snd)).inner
      (hQc.comp ((continuous_fst.fst).sub (continuous_snd.fst)))
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hψb 0)
  have hB : 0 ≤ B := (norm_nonneg _).trans (hQb 0)
  set M := Lψ * B + 2 * Λ * K with hM
  have hM0 : 0 ≤ M := by positivity
  have hd := hQ_dist_le hLψ K.2 hψb hψL hQb hQL'
  obtain ⟨G, hG⟩ : ∃ G : Phase → Phase → ℝ, G = fun w a => hQ ψ Q a w := ⟨_, rfl⟩
  have hcont : Continuous (Function.uncurry G) := by
    rw [hG]; exact hh.comp (continuous_snd.prodMk continuous_fst)
  have hm0 := (measurable_fderiv_with_param ℝ hcont).comp
    (measurable_id.prodMk (measurable_const (a := a₀)))
  have hmeas : Measurable fun w : Phase => fderiv ℝ (fun a => hQ ψ Q a w) a₀ := by
    subst hG; exact hm0
  have hint : Integrable (fun w => hQ ψ Q a₀ w) ν :=
    Integrable.of_bound (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((Λ + Λ) * B) (Filter.Eventually.of_forall fun w => by
        rw [Real.norm_eq_abs]; exact abs_hQ_le ψ Q hψb hQb a₀ w)
  have hlip : ∀ w : Phase, LipschitzOnWith (Real.nnabs M) (fun a => hQ ψ Q a w) univ := by
    intro w
    refine (LipschitzWith.of_dist_le_mul fun a a' => ?_).lipschitzOnWith
    rw [Real.dist_eq, dist_eq_norm, Real.coe_nnabs, abs_of_nonneg hM0]
    have := hd a w a' w
    rw [sub_self, norm_zero, add_zero] at this
    exact this
  have hdiff : ∀ᵐ w ∂ν, HasFDerivAt (fun a => hQ ψ Q a w)
      (fderiv ℝ (fun a => hQ ψ Q a w) a₀) a₀ := by
    filter_upwards [ae_differentiableAt_sub_fst hQL hν a₀.1] with w hw
    exact (hQ_differentiableAt_fst hψd hw).hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := ν)
    (F := fun a w => hQ ψ Q a w) (x₀ := a₀) (s := univ) (bound := fun _ => M)
    (F' := fun w => fderiv ℝ (fun a => hQ ψ Q a w) a₀) Filter.univ_mem
    (Filter.Eventually.of_forall fun a =>
      (hh.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hint hmeas.aestronglyMeasurable (Filter.Eventually.of_forall hlip)
    (integrable_const _) hdiff
  exact key.2.differentiableAt

/-- `a ↦ U^Q(a, b)` is differentiable at `a₀` when `Q` is differentiable at `a₀_x - b_x`
(hypotheses of `projSecond_hQ_differentiableAt`). -/
theorem UQ_differentiableAt_fst (ν : Measure Phase) [IsProbabilityMeasure ν]
    (hν : ν ≪ volume) {ψ : Phase → Pos} {Q : Pos → Pos} {Λ Lψ B : ℝ} {K : NNReal}
    (hLψ : 0 ≤ Lψ) (hψd : Differentiable ℝ ψ) (hψb : ∀ z, ‖ψ z‖ ≤ Λ)
    (hψL : ∀ a b, ‖ψ a - ψ b‖ ≤ Lψ * ‖a - b‖) (hQb : ∀ x, ‖Q x‖ ≤ B) (hQL : LipschitzWith K Q)
    {a₀ b : Phase} (hb : DifferentiableAt ℝ Q (a₀.1 - b.1)) :
    DifferentiableAt ℝ (fun a => UQ ν ψ Q a b) a₀ := by
  unfold UQ
  exact (((hQ_differentiableAt_fst hψd hb).sub_const _).sub
    (projSecond_hQ_differentiableAt ν hν hLψ hψd hψb hψL hQb hQL a₀)).add_const _

/-- The integrand of `P^l` as a jointly continuous function of `(s, (z, z'))`, Lipschitz in
`(z, z')` uniformly for `s ∈ [0, l]` (through the clamped kernel `Wtil`; `UQ_dist_le` and the
Lipschitz bound of the characteristics), as in the proof of `AvgCtx.primP_ae_hasFDerivAt`. -/
theorem AvgCtx.primP_integrand {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ) {ω T c' C Ψ : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N)
    {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∃ F : ℝ → Phase × Phase → ℝ, Continuous (Function.uncurry F) ∧
      (∀ p : Phase × Phase, c.primP N l t p.1 p.2 = (N : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) l, F s p) ∧
      (∀ s ∈ Icc (0 : ℝ) l, ∀ p : Phase × Phase, F s p =
        (1 - s / l) * c.Ukernel (c.Ktau N) (t + s) (c.φ (t + s) t p.1) (c.φ (t + s) t p.2)) ∧
      ∃ L : NNReal, ∀ s ∈ Icc (0 : ℝ) l, LipschitzWith L (F s) := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨-, hKl⟩ := hLK c hc.1 ω hω hcω N hN
  have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemI : ∀ s ∈ Icc (0 : ℝ) l, t + s ∈ Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (adm.psi.bound t ht' 0)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 1 / shortCutoff N ^ 2 := ⟨_, rfl⟩
  obtain ⟨LQ, hLQ⟩ : ∃ LQ : ℝ, LQ = LK / shortCutoff N ^ 3 := ⟨_, rfl⟩
  have hLQ0 : 0 ≤ LQ := by
    rw [hLQ]
    exact div_nonneg hLK0 (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) 3)
  have hB0 : 0 ≤ B := by rw [hB]; positivity
  obtain ⟨K', hK'⟩ : ∃ K' : ℝ, K' = Real.exp ((max 1 (Real.toNNReal C) : NNReal) * (T + 2)) :=
    ⟨_, rfl⟩
  obtain ⟨Lc, hLc⟩ : ∃ Lc : ℝ, Lc = 4 * (Ψ * B + 2 * Ψ * LQ) * K' := ⟨_, rfl⟩
  have hLc0 : 0 ≤ Lc := by rw [hLc, hK']; positivity
  have hWc := AvgCtx.continuous_Wtil hω hcω adm ht' hKc hKb
  obtain ⟨W, hW⟩ : ∃ W : ℝ → Phase → Phase → ℝ, W = fun u a b => c.Wtil (c.Ktau N) T t u a b :=
    ⟨_, rfl⟩
  have hWc' : Continuous (fun p : ℝ × Phase × Phase => W p.1 p.2.1 p.2.2) := by rw [hW]; exact hWc
  have hWU : ∀ s ∈ Icc (0 : ℝ) l, ∀ a b, W s a b =
      c.Ukernel (c.Ktau N) (t + s) (c.φ (t + s) t a) (c.φ (t + s) t b) := by
    intro s hs a b
    rw [hW]
    exact (AvgCtx.Ukernel_path_eq_Wtil hω hcω adm ht' hKc (hmemI s hs) a b).symm
  obtain ⟨F, hF⟩ : ∃ F : ℝ → Phase × Phase → ℝ, F = fun s p => (1 - s / l) * W s p.1 p.2 :=
    ⟨_, rfl⟩
  have hFc : Continuous (Function.uncurry F) := by
    rw [hF]
    have : Continuous (fun q : ℝ × (Phase × Phase) => W q.1 q.2.1 q.2.2) := hWc'
    exact (by fun_prop : Continuous fun q : ℝ × (Phase × Phase) => 1 - q.1 / l).mul this
  have hFU : ∀ s ∈ Icc (0 : ℝ) l, ∀ p : Phase × Phase, F s p =
      (1 - s / l) * c.Ukernel (c.Ktau N) (t + s) (c.φ (t + s) t p.1) (c.φ (t + s) t p.2) := by
    intro s hs p
    rw [hF]
    simp only
    rw [hWU s hs]
  have hPeq : ∀ p : Phase × Phase,
      c.primP N l t p.1 p.2 = (N : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) l, F s p := by
    intro p
    unfold AvgCtx.primP AvgCtx.primPQ
    rw [intervalIntegral.integral_of_le hl.le]
    congr 1
    refine setIntegral_congr_fun measurableSet_Ioc (fun s hs => ?_)
    rw [hFU s ⟨hs.1.le, hs.2⟩ p]
    rfl
  have hWlip : ∀ s ∈ Icc (0 : ℝ) l, ∀ p p' : Phase × Phase,
      |W s p.1 p.2 - W s p'.1 p'.2| ≤ Lc * ‖p - p'‖ := by
    intro s hs p p'
    have hm := hmemI s hs
    rw [hWU s hs, hWU s hs]
    have hprob := vlasovMeasure_isProbability (adm.bounds _ hm)
    have hψL : ∀ a b : Phase, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Ψ * ‖a - b‖ := by
      intro a b
      have h1 := Convex.norm_image_sub_le_of_norm_fderiv_le (f := c.ψ (t + s)) (s := Set.univ)
        (C := Ψ) (x := b) (y := a)
        (fun x _ => ((adm.psi.contDiff _ hm).differentiable (by norm_num)) x)
        (fun x _ => adm.psi.bound_fderiv _ hm x) convex_univ trivial trivial
      exact h1
    have hU := UQ_dist_le (Λ := Ψ) (Lψ := Ψ) (B := B) (LQ := LQ) (vlasovMeasure c.f (t + s))
      hΨ0 hLQ0 (adm.psi.contDiff _ hm).continuous hKc
      (fun z => adm.psi.bound _ hm z) hψL (fun x => by rw [hB]; exact hKb x)
      (fun x y => by rw [hLQ]; exact hKl x y) (c.φ (t + s) t p.1) (c.φ (t + s) t p.2)
      (c.φ (t + s) t p'.1) (c.φ (t + s) t p'.2)
    have hd1 := adm.char_lipschitz hm ht' p.1 p'.1
    have hd2 := adm.char_lipschitz hm ht' p.2 p'.2
    have hn1 : ‖p.1 - p'.1‖ ≤ ‖p - p'‖ := norm_fst_le (p - p')
    have hn2 : ‖p.2 - p'.2‖ ≤ ‖p - p'‖ := norm_snd_le (p - p')
    have hK'0 : 0 ≤ K' := by rw [hK']; positivity
    have hM0 : 0 ≤ Ψ * B + 2 * Ψ * LQ := by positivity
    simp only [AvgCtx.Ukernel] at *
    rw [← hK'] at hd1 hd2
    refine hU.trans ?_
    have hs2 : ‖c.φ (t + s) t p.1 - c.φ (t + s) t p'.1‖ +
        ‖c.φ (t + s) t p.2 - c.φ (t + s) t p'.2‖ ≤ 2 * K' * ‖p - p'‖ := by
      have := mul_le_mul_of_nonneg_left hn1 hK'0
      have := mul_le_mul_of_nonneg_left hn2 hK'0
      linarith
    calc 2 * (Ψ * B + 2 * Ψ * LQ) * (‖c.φ (t + s) t p.1 - c.φ (t + s) t p'.1‖ +
          ‖c.φ (t + s) t p.2 - c.φ (t + s) t p'.2‖)
        ≤ 2 * (Ψ * B + 2 * Ψ * LQ) * (2 * K' * ‖p - p'‖) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = Lc * ‖p - p'‖ := by rw [hLc]; ring
  have hFlip : ∀ s ∈ Icc (0 : ℝ) l, LipschitzWith (Real.toNNReal Lc) (F s) := by
    intro s hs
    refine LipschitzWith.of_dist_le_mul (fun p p' => ?_)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hLc0, hF]
    simp only
    have hs0 : 0 ≤ s / l := div_nonneg hs.1 hl.le
    have hs1 : s / l ≤ 1 := (div_le_one hl).2 hs.2
    have hw : |1 - s / l| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    rw [← mul_sub, abs_mul]
    calc |1 - s / l| * |W s p.1 p.2 - W s p'.1 p'.2| ≤ 1 * (Lc * ‖p - p'‖) :=
          mul_le_mul hw (hWlip s hs p p') (abs_nonneg _) zero_le_one
      _ = Lc * ‖p - p'‖ := one_mul _
  exact ⟨F, hFc, hPeq, hFU, Real.toNNReal Lc, hFlip⟩

/-- **Differentiability of `P^l` in the first velocity, for `μ_t`-a.e. second point**: for every
`y`, `v ↦ P^l((y_x, v), z')` is differentiable at `y_v` for `μ_t`-a.e. `z'`.  For fixed `s`, the
integrand is differentiable in `v` whenever `K^τ` is differentiable at `x_s(y) - x'_s`
(`UQ_differentiableAt_fst`, `AvgCtx.Admissible.differentiableAt_φ`), which holds for `μ_t`-a.e.
`z'` (`z'_s` has law `μ_{t+s} ≪ dz`, `ae_differentiableAt_sub_fst`); Fubini swaps the order and
dominated differentiation in `s` concludes. -/
theorem AvgCtx.primP_vel_ae_differentiableAt {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {c : AvgCtx} (hc : c.Fits χ ω T c' C Ψ)
    {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T)
    (y : Phase) :
    ∀ᵐ z' ∂(vlasovMeasure c.f t), DifferentiableAt ℝ (fun v : Pos => c.primP N l t (y.1, v) z') y.2 := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  have hω' : c.ω = 1 ∨ c.ω = -1 := by rw [hcω]; simpa using hω
  have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmemI : ∀ s ∈ Icc (0 : ℝ) l, t + s ∈ Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have := vlasovMeasure_isProbability (adm.bounds t ht')
  have hΨ0 : 0 ≤ Ψ := (norm_nonneg _).trans (adm.psi.bound t ht' 0)
  obtain ⟨F, hFc, hPeq, hFU, L, hFlip⟩ := c.primP_integrand hχ hω hc hN hl hl1 ht
  obtain ⟨LK, hLK0, hLK⟩ := Ktau_bound_lipschitz hχ
  obtain ⟨hKb, hKl⟩ := hLK c hc.1 ω hω hcω N hN
  have hQL : LipschitzWith (Real.toNNReal (LK / shortCutoff N ^ 3)) (c.Ktau N) := by
    refine LipschitzWith.of_dist_le_mul fun x x' => ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _
      (div_nonneg hLK0 (pow_nonneg (shortCutoff_pos hN).le 3))]
    exact hKl x x'
  -- the set of good `(s, z')` is measurable
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Phase → Pos → ℝ, G = fun q v => F q.1 ((y.1, v), q.2) := ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    rw [hG]
    exact hFc.comp ((continuous_fst.fst).prodMk
      ((continuous_const.prodMk continuous_snd).prodMk (continuous_fst.snd)))
  have hgood : MeasurableSet
      {q : ℝ × Phase | DifferentiableAt ℝ (fun v => F q.1 ((y.1, v), q.2)) y.2} := by
    have := (measurableSet_of_differentiableAt_with_param ℝ hGc).preimage
      (measurable_id.prodMk (measurable_const (a := y.2)))
    subst hG; exact this
  -- for each `s`, the integrand is differentiable for `μ_t`-a.e. `z'`
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)), ∀ᵐ z' ∂(vlasovMeasure c.f t),
      DifferentiableAt ℝ (fun v => F s ((y.1, v), z')) y.2 := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hsI : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hm := hmemI s hsI
    have := vlasovMeasure_isProbability (adm.bounds _ hm)
    have hmap := AvgCtx.map_pathAt hω' adm ht' hm
    have hpc : Continuous (c.pathAt t s) :=
      (AvgCtx.continuous_pathAt_joint hω hcω adm t).comp (continuous_const.prodMk continuous_id)
    have hac : vlasovMeasure c.f (t + s) ≪ volume := withDensity_absolutelyContinuous _ _
    have hae := ae_differentiableAt_sub_fst hQL hac (c.φ (t + s) t (y.1, y.2)).1
    rw [← hmap] at hae
    have hae' := ae_of_ae_map hpc.aemeasurable hae
    have hψd : Differentiable ℝ (c.ψ (t + s)) :=
      (adm.psi.contDiff _ hm).differentiable (by norm_num)
    have hψL : ∀ a b : Phase, ‖c.ψ (t + s) a - c.ψ (t + s) b‖ ≤ Ψ * ‖a - b‖ := by
      intro a b
      exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := c.ψ (t + s)) (s := Set.univ)
        (C := Ψ) (x := b) (y := a) (fun x _ => hψd x)
        (fun x _ => adm.psi.bound_fderiv _ hm x) convex_univ trivial trivial
    filter_upwards [hae'] with z' hz'
    have e : (fun v => F s ((y.1, v), z')) = fun v => (1 - s / l) *
        c.Ukernel (c.Ktau N) (t + s) (c.φ (t + s) t (y.1, v)) (c.φ (t + s) t z') :=
      funext fun v => hFU s hsI _
    rw [e]
    refine DifferentiableAt.const_mul ?_ _
    have hinner : DifferentiableAt ℝ (fun v : Pos => c.φ (t + s) t (y.1, v)) y.2 :=
      (adm.differentiableAt_φ hm ht' (y.1, y.2)).comp y.2
        ((differentiableAt_const _).prodMk differentiableAt_id)
    have houter : DifferentiableAt ℝ
        (fun a => c.Ukernel (c.Ktau N) (t + s) a (c.φ (t + s) t z'))
        (c.φ (t + s) t (y.1, y.2)) :=
      UQ_differentiableAt_fst (vlasovMeasure c.f (t + s)) hac hΨ0 hψd (adm.psi.bound _ hm) hψL
        hKb hQL hz'
    exact houter.comp y.2 hinner
  -- Fubini: for `μ_t`-a.e. `z'`, for a.e. `s`
  have h2 := (Measure.ae_ae_comm hgood).1 h1
  filter_upwards [h2] with z' hz'
  -- dominated differentiation in `s`
  obtain ⟨H, hH⟩ : ∃ H : ℝ → Pos → ℝ, H = fun s v => F s ((y.1, v), z') := ⟨_, rfl⟩
  have hHc : Continuous (Function.uncurry H) := by
    rw [hH]
    exact hFc.comp (continuous_fst.prodMk
      ((continuous_const.prodMk continuous_snd).prodMk continuous_const))
  have hcont : ∀ v, Continuous (fun s => H s v) := fun v =>
    hHc.comp (continuous_id.prodMk continuous_const)
  have hmeas : Measurable fun s => fderiv ℝ (H s) y.2 :=
    (measurable_fderiv_with_param ℝ hHc).comp (measurable_id.prodMk measurable_const)
  have hlip : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      LipschitzOnWith (Real.nnabs (L : ℝ)) (fun v => H s v) univ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    rw [Real.nnabs_coe]
    refine (LipschitzWith.of_dist_le_mul fun v v' => ?_).lipschitzOnWith
    rw [hH]
    have := (hFlip s ⟨hs.1.le, hs.2⟩).dist_le_mul ((y.1, v), z') ((y.1, v'), z')
    rwa [dist_prod_same_right, dist_prod_same_left] at this
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      HasFDerivAt (fun v => H s v) (fderiv ℝ (H s) y.2) y.2 := by
    filter_upwards [hz'] with s hs
    rw [hH]; exact hs.hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Ioc (0 : ℝ) l)) (F := fun v s => H s v)
    (F' := fun s => fderiv ℝ (H s) y.2) (x₀ := y.2) (s := univ) (bound := fun _ => (L : ℝ))
    Filter.univ_mem
    (Filter.Eventually.of_forall fun v => (hcont v).aestronglyMeasurable)
    ((hcont y.2).integrableOn_Ioc) hmeas.aestronglyMeasurable hlip (integrable_const _) hdiff
  have e : (fun v : Pos => c.primP N l t (y.1, v) z') =
      fun v => (N : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) l, H s v := by
    funext v
    rw [hH]
    exact hPeq ((y.1, v), z')
  rw [e]
  exact (key.2.const_mul _).differentiableAt

/-- **`g^l` is centred in its second variable** (rev4 L704; A.S4.19): for `0 < l ≤ 1`,
`t ∈ [0, T]` and every `y`, `∫ g^l(y, z) dμ_t(z) = 0`.  Proof: `F(v) = ∫ P^l((y_x, v), z') dμ_t(z')`
vanishes identically (`centred_primitive`); `P^l` is Lipschitz in `v` uniformly in `z'` and
differentiable at `y_v` for `μ_t`-a.e. `z'` (`AvgCtx.primP_vel_ae_differentiableAt`), so
`0 = ∇F(y_v) = ∫ ∇_v P^l(y, z') dμ_t(z')` (`hasFDerivAt_integral_of_dominated_loc_of_lip`). -/
theorem AvgCtx.integral_gP_snd_eq_zero {χ : ℝ → ℝ} (hχ : IsCutoffProfile χ)
    {ω T c' C Ψ : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc' : 0 < c') {c : AvgCtx}
    (hc : c.Fits χ ω T c' C Ψ) {N : ℕ} (hN : 1 ≤ N) {l : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) T) (y : Phase) :
    ∫ z, c.gP N l t y z ∂(vlasovMeasure c.f t) = 0 := by
  have adm := hc.2.2
  have hcω : c.ω = ω := hc.2.1
  have ht' : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have := vlasovMeasure_isProbability (adm.bounds t ht')
  obtain ⟨F, hFc, hPeq, -, L, hFlip⟩ := c.primP_integrand hχ hω hc hN hl hl1 ht
  have hPc := (primPB_continuous hχ hω hc hN ht hl hl1).1
  -- `P^l` is Lipschitz in the first velocity, uniformly in the second point
  obtain ⟨LP, hLP⟩ : ∃ LP : ℝ, LP = (N : ℝ)⁻¹ * (L * l) := ⟨_, rfl⟩
  have hLP0 : 0 ≤ LP := by rw [hLP]; positivity
  have hPlip : ∀ z' v v', dist (c.primP N l t (y.1, v) z') (c.primP N l t (y.1, v') z') ≤
      LP * dist v v' := by
    intro z' v v'
    have hi : ∀ p : Phase × Phase, IntegrableOn (fun s => F s p) (Ioc (0 : ℝ) l) := fun p =>
      (hFc.comp (continuous_id.prodMk continuous_const)).integrableOn_Ioc
    rw [hPeq ((y.1, v), z'), hPeq ((y.1, v'), z'), Real.dist_eq, ← mul_sub, abs_mul,
      abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)), ← integral_sub (hi _) (hi _),
      ← intervalIntegral.integral_of_le hl.le, hLP, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (Nat.cast_nonneg _))
    have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := l)
      (f := fun s => F s ((y.1, v), z') - F s ((y.1, v'), z')) (C := L * dist v v')
      (fun s hs => by
        rw [Set.uIoc_of_le hl.le] at hs
        rw [← dist_eq_norm]
        have := (hFlip s ⟨hs.1.le, hs.2⟩).dist_le_mul ((y.1, v), z') ((y.1, v'), z')
        rwa [dist_prod_same_right, dist_prod_same_left] at this)
    rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hl.le] at this
    linarith
  -- the centring
  have hcen : ∀ v, ∫ z', c.primP N l t (y.1, v) z' ∂(vlasovMeasure c.f t) = 0 := fun v =>
    (centred_primitive χ hχ ω hω T hT c' hc' C Ψ N hN c hc l hl hl1 t ht).2.1 (y.1, v)
  -- integrability of `P^l(y, ·)`
  obtain ⟨hKc, hKb⟩ := Ktau_continuous_bdd hχ hω hc hN
  have hw1b : ∀ s ∈ Icc (0 : ℝ) l, |1 - s / l| ≤ 1 := by
    intro s hs
    have h0 : 0 ≤ s / l := div_nonneg hs.1 hl.le
    have h1 : s / l ≤ 1 := (div_le_one hl).2 hs.2
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hint : Integrable (fun z' => c.primP N l t (y.1, y.2) z') (vlasovMeasure c.f t) := by
    refine Integrable.of_bound
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      ((N : ℝ)⁻¹ * (8 * Ψ * (1 / shortCutoff N ^ 2) * l))
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [Real.norm_eq_abs, primP_eq, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    exact mul_le_mul_of_nonneg_left (weighted_abs_le adm ht hl.le hl1 hKb hw1b _ _)
      (inv_nonneg.2 (Nat.cast_nonneg _))
  -- measurability of the derivative
  obtain ⟨G, hG⟩ : ∃ G : Phase → Pos → ℝ, G = fun z' v => c.primP N l t (y.1, v) z' :=
    ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry G) := by
    have h4 := hPc.comp (show Continuous fun q : Phase × Pos => (((y.1, q.2) : Phase), q.1) from
      (continuous_const.prodMk continuous_snd).prodMk continuous_fst)
    simp only [Function.comp_def] at h4
    rw [hG]
    exact h4
  have hm0 := (measurable_fderiv_with_param ℝ hGc).comp
    (measurable_id.prodMk (measurable_const (a := y.2)))
  have hmeas : Measurable fun z' => fderiv ℝ (fun v => c.primP N l t (y.1, v) z') y.2 := by
    subst hG; exact hm0
  -- differentiation under the integral sign
  have hdiff : ∀ᵐ z' ∂(vlasovMeasure c.f t), HasFDerivAt (fun v => c.primP N l t (y.1, v) z')
      (fderiv ℝ (fun v => c.primP N l t (y.1, v) z') y.2) y.2 := by
    filter_upwards [c.primP_vel_ae_differentiableAt hχ hω hc hN hl hl1 ht y] with z' hz'
    exact hz'.hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := vlasovMeasure c.f t) (F := fun v z' => c.primP N l t (y.1, v) z')
    (F' := fun z' => fderiv ℝ (fun v => c.primP N l t (y.1, v) z') y.2) (x₀ := y.2) (s := univ)
    (bound := fun _ => LP) Filter.univ_mem
    (Filter.Eventually.of_forall fun v =>
      (hPc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    hint hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z' => by
      refine (LipschitzWith.of_dist_le_mul fun v v' => ?_).lipschitzOnWith
      rw [Real.coe_nnabs, abs_of_nonneg hLP0]
      exact hPlip z' v v')
    (integrable_const _) hdiff
  have h0 : HasFDerivAt (fun v => ∫ z', c.primP N l t (y.1, v) z' ∂(vlasovMeasure c.f t))
      (0 : Pos →L[ℝ] ℝ) y.2 := by
    have e : (fun v => ∫ z', c.primP N l t (y.1, v) z' ∂(vlasovMeasure c.f t)) =
        fun _ => (0 : ℝ) := funext hcen
    rw [e]; exact hasFDerivAt_const 0 y.2
  have hI0 := key.2.unique h0
  -- from `∫ ∇_v P = 0` to `∫ g = 0`
  have hgP : ∀ z', c.gP N l t y z' = (InnerProductSpace.toDual ℝ Pos).symm
      (fderiv ℝ (fun v => c.primP N l t (y.1, v) z') y.2) := fun z' => rfl
  have hgint : Integrable (fun z' => c.gP N l t y z') (vlasovMeasure c.f t) := by
    refine key.1.norm.mono' (measurable_gradV_second hPc y).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z' => ?_)
    rw [hgP, LinearIsometryEquiv.norm_map]
  refine ext_inner_right ℝ fun w => ?_
  rw [inner_zero_left, real_inner_comm, ← integral_inner hgint w]
  have e2 : ∀ z', inner ℝ w (c.gP N l t y z') =
      fderiv ℝ (fun v => c.primP N l t (y.1, v) z') y.2 w := by
    intro z'
    rw [real_inner_comm, hgP, InnerProductSpace.toDual_symm_apply]
  simp_rw [e2]
  rw [← ContinuousLinearMap.integral_apply key.1 w, hI0]
  rfl

end CoulombCutoff
