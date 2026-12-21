module

public import CoulombCutoff.Long.S4Pair.SecondMomentAux

/-!
# rev3 §4.6: the two leaves `smla_hg_centred`, `smla_vel_mean_sq` (B.4.13)

Auxiliary to `SecondMomentLeafAux`; realises no numbered statement.

* **Centring of `h^τ`, `g^τ` in the second variable** (rev3 L1405-1406, `smla2_hg_centred`):
  the generic step `smla2_grad_centred` differentiates `∫ P(a, z) dμ(z) = 0` in the full first
  variable `a ∈ ℝ⁶` under the integral sign (`hasFDerivAt_integral_of_dominated_loc_of_lip`,
  as `AvgCtx.integral_gP_snd_eq_zero` of the Short paper, which differentiates in `v` only) and
  reads off the two partial gradients (`hasFDerivAt_prodMk_left`, `_right`).  The inputs for
  `P = P^τ` are `pairtotal_PB_centred`, `pairtotal_PB_sup`, the continuity
  `PairEnv.measAux_continuous_primPB_clamp` and two inputs: the Lipschitz bound of
  `P^τ(·, z)` uniform in `z` (`smla2_primP_lip_fst`) and its differentiability at a given point
  for `μ_t`-a.e. `z` (`smla2_primP_ae_diff_fst`).
* **Mean square of the velocity coefficients** (rev3 L1384-1399, `smla2_vel_mean_sq`): with
  `c̄(z) = ∫ C(z, y) dμ(y)` (`smla2Mean`) and
  `H_1(y, y') = N² ∫ (C(z, y) - c̄(z))·(C(z, y') - c̄(z)) dμ(z)` (`smla2H1`):
  `N ∫|a|² ≤ 2N(|K'| sup|c̄|)² + (2/N) ∑_k H_1(z_k, z_k) + (4/N) ∑_{k<l} H_1(z_k, z_l)`
  (`smla2_expand`); `N |c̄| ≼ m` (`smla2_vel_mean_bound`, the field comparison);
  `H_1` has the `eq:glz` data `(√(L^σ/m), L^σ, √(L^σ/m), L^σ/m)` (`smla2_vel_H1`);
  `eq:glz` on the sub-family `K'` (`smla2_glz_sub`) at order `q = L^{a+2κ}` when `|K'|² > N`,
  the trivial bound `|K'|² sup|H_1|` when `|K'|² ≤ N`; `N m³ ≤ 1` (`smla2_vel_num`).

Open leaf: `smla2_vel_H1`.

Differs from the paper: the diagonal and the off-diagonal part of `∑_{k,l} H_1` are bounded
separately; for `|K'|² ≤ N` the off-diagonal sum is bounded by its number of terms times the
supremum instead of by `eq:glz` (whose conditions need `|K'|` large).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

/-! ### Centring of the first-variable gradients -/

/-- **Generic centring of `∇_x P`, `∇_v P` in the second variable**: for `P` jointly continuous,
bounded, centred in the second variable, Lipschitz in the first variable uniformly in the second,
and differentiable in the first variable at `y` for `μ`-a.e. second point,
`∫ ∇_x P(y, z) dμ(z) = ∫ ∇_v P(y, z) dμ(z) = 0` (dominated differentiation of
`a ↦ ∫ P(a, z) dμ(z) ≡ 0` at `y`, then the partial derivatives). -/
theorem smla2_grad_centred (μ : Measure Phase) [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPc : Continuous fun p : Phase × Phase => P p.1 p.2)
    (hcen : ∀ y, ∫ z, P y z ∂μ = 0) {LP : ℝ} (hLP0 : 0 ≤ LP)
    (hlip : ∀ z a a', dist (P a z) (P a' z) ≤ LP * dist a a') {B : ℝ}
    (hB : ∀ y z, |P y z| ≤ B)
    (hdiff : ∀ y, ∀ᵐ z ∂μ, DifferentiableAt ℝ (fun a => P a z) y) (y : Phase) :
    ∫ z, gradX P y z ∂μ = 0 ∧ ∫ z, gradV P y z ∂μ = 0 := by
  obtain ⟨F', hF'⟩ : ∃ F' : Phase → (Phase →L[ℝ] ℝ), F' = fun z => fderiv ℝ (fun a => P a z) y :=
    ⟨_, rfl⟩
  have hGc : Continuous (Function.uncurry fun (z : Phase) (a : Phase) => P a z) :=
    hPc.comp (continuous_snd.prodMk continuous_fst)
  have hmeas : Measurable F' := by
    rw [hF']
    exact (measurable_fderiv_with_param ℝ hGc).comp (measurable_id.prodMk measurable_const)
  have hrowc : ∀ a, Continuous fun z => P a z := fun a =>
    hPc.comp (continuous_const.prodMk continuous_id)
  have hint : Integrable (fun z => P y z) μ :=
    Integrable.of_bound (hrowc y).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact hB y z)
  have hd : ∀ᵐ z ∂μ, HasFDerivAt (fun a => P a z) (F' z) y := by
    filter_upwards [hdiff y] with z hz
    rw [hF']
    exact hz.hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ) (μ := μ)
    (F := fun a z => P a z) (F' := F') (x₀ := y) (s := univ) (bound := fun _ => LP)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hrowc a).aestronglyMeasurable)
    hint hmeas.aestronglyMeasurable
    (Filter.Eventually.of_forall fun z => by
      refine (LipschitzWith.of_dist_le_mul fun a a' => ?_).lipschitzOnWith
      rw [Real.coe_nnabs, abs_of_nonneg hLP0]
      exact hlip z a a')
    (integrable_const _) hd
  have h0 : HasFDerivAt (fun a => ∫ z, P a z ∂μ) (0 : Phase →L[ℝ] ℝ) y := by
    have e : (fun a => ∫ z, P a z ∂μ) = fun _ => (0 : ℝ) := funext hcen
    rw [e]; exact hasFDerivAt_const 0 y
  have hI0 : ∫ z, F' z ∂μ = 0 := key.2.unique h0
  -- the two partial derivatives
  have hpx : ∀ᵐ z ∂μ, ∀ w : Pos,
      fderiv ℝ (fun x : Pos => P (x, y.2) z) y.1 w = F' z (w, 0) := by
    filter_upwards [hd] with z hz
    intro w
    have hz' : HasFDerivAt (fun a => P a z) (F' z) (y.1, y.2) := hz
    have h1 := HasFDerivAt.comp y.1 hz' (hasFDerivAt_prodMk_left (𝕜 := ℝ) y.1 y.2)
    have h2 : (fun x : Pos => P (x, y.2) z) = (fun a => P a z) ∘ fun x : Pos => (x, y.2) := rfl
    rw [h2, h1.fderiv]; rfl
  have hpv : ∀ᵐ z ∂μ, ∀ w : Pos,
      fderiv ℝ (fun v : Pos => P (y.1, v) z) y.2 w = F' z (0, w) := by
    filter_upwards [hd] with z hz
    intro w
    have hz' : HasFDerivAt (fun a => P a z) (F' z) (y.1, y.2) := hz
    have h1 := HasFDerivAt.comp y.2 hz' (hasFDerivAt_prodMk_right (𝕜 := ℝ) y.1 y.2)
    have h2 : (fun v : Pos => P (y.1, v) z) = (fun a => P a z) ∘ fun v : Pos => (y.1, v) := rfl
    rw [h2, h1.fderiv]; rfl
  -- integrability of the partial gradients
  have hlx : ∀ z, LipschitzWith (Real.toNNReal LP) (fun x : Pos => P (x, y.2) z) := fun z =>
    LipschitzWith.of_dist_le_mul fun x x' => by
      rw [Real.coe_toNNReal _ hLP0]
      have := hlip z (x, y.2) (x', y.2)
      rwa [dist_prod_same_right] at this
  have hlv : ∀ z, LipschitzWith (Real.toNNReal LP) (fun v : Pos => P (y.1, v) z) := fun z =>
    LipschitzWith.of_dist_le_mul fun v v' => by
      rw [Real.coe_toNNReal _ hLP0]
      have := hlip z (y.1, v) (y.1, v')
      rwa [dist_prod_same_left] at this
  have hmx : Measurable fun z => gradX P y z := by
    have hc : Continuous (Function.uncurry fun (z : Phase) (x : Pos) => P (x, y.2) z) :=
      hPc.comp ((continuous_snd.prodMk continuous_const).prodMk continuous_fst)
    have h := measurable_fderiv_with_param ℝ hc
    have h2 : Measurable fun p : Phase × Pos => (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun x : Pos => P (x, y.2) p.1) p.2) :=
      (InnerProductSpace.toDual ℝ Pos).symm.continuous.measurable.comp h
    exact h2.comp (measurable_id.prodMk measurable_const)
  have hgx : Integrable (fun z => gradX P y z) μ := by
    refine Integrable.of_bound hmx.aestronglyMeasurable LP
      (Filter.Eventually.of_forall fun z => ?_)
    show ‖(InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun x : Pos => P (x, y.2) z) y.1)‖ ≤ LP
    rw [LinearIsometryEquiv.norm_map]
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y.1) (hlx z)
    rwa [Real.coe_toNNReal _ hLP0] at this
  have hgv : Integrable (fun z => gradV P y z) μ := by
    refine Integrable.of_bound (measurable_gradV_second hPc y).aestronglyMeasurable LP
      (Filter.Eventually.of_forall fun z => ?_)
    show ‖(InnerProductSpace.toDual ℝ Pos).symm (fderiv ℝ (fun v : Pos => P (y.1, v) z) y.2)‖ ≤ LP
    rw [LinearIsometryEquiv.norm_map]
    have := norm_fderiv_le_of_lipschitz ℝ (x₀ := y.2) (hlv z)
    rwa [Real.coe_toNNReal _ hLP0] at this
  constructor
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_zero_left, real_inner_comm, ← integral_inner hgx w]
    have e2 : ∀ z, inner ℝ w (gradX P y z) = fderiv ℝ (fun x : Pos => P (x, y.2) z) y.1 w := by
      intro z
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    simp_rw [e2]
    rw [integral_congr_ae (hpx.mono fun z hz => hz w),
      ← ContinuousLinearMap.integral_apply key.1 (w, 0), hI0]
    rfl
  · refine ext_inner_right ℝ fun w => ?_
    rw [inner_zero_left, real_inner_comm, ← integral_inner hgv w]
    have e2 : ∀ z, inner ℝ w (gradV P y z) = fderiv ℝ (fun v : Pos => P (y.1, v) z) y.2 w := by
      intro z
      rw [real_inner_comm]
      exact InnerProductSpace.toDual_symm_apply
    simp_rw [e2]
    rw [integral_congr_ae (hpv.mono fun z hz => hz w),
      ← ContinuousLinearMap.integral_apply key.1 (0, w), hI0]
    rfl

/-- **`P^τ` is Lipschitz in its first variable, uniformly in the second** (leaf).
Informal proof: by `PairEnv.measAux_Ukernel_rep` and `UQ_lip_first` (score bounded and Lipschitz
with constant `C_σ N^σ`, `referenceDensity_bounds`; `K^τ` bounded and Lipschitz,
`cap_cutoffKernel_norm_le` and `smul_lip_bound`), `|U_σ(a, b) - U_σ(a', b)| ≤ L_U dist(a, a')` for `σ ∈ [0, T + τ]`;
the characteristics `φ_{t+s,t}` are `C`-Lipschitz for `t, t + s ∈ [-1, T+1]` (`flow_bounds` of
`vp_bounds_long`: `‖∇φ‖ ≤ C`, mean value inequality); hence
`|P^τ(a, z) - P^τ(a', z)| ≤ N⁻¹ τ L_U C dist(a, a')`.  Risk L (as
`PairEnv.primP_locLip_of_lt_one`, with the global flow bound in place of the box bound). -/
theorem smla2_primP_lip_fst : PairDet fun N _ _ e t =>
    ∃ LP : ℝ, 0 ≤ LP ∧ ∀ z a a' : Phase,
      dist (e.primP N (tauLong e.β e.κ N) t a z) (e.primP N (tauLong e.β e.κ N) t a' z) ≤
        LP * dist a a' := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨N₀, hN₀⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, N₀, fun f φ N Kε hS hN t ht => ?_⟩
  let l := tauLong β κ N
  let g := referenceDensity ϕ Cg W fin φ N
  let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩
  change ∃ LP : ℝ, 0 ≤ LP ∧ ∀ z a a' : Phase,
    dist (e.primP N l t a z) (e.primP N l t a' z) ≤ LP * dist a a'
  have hl0 : 0 < l := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by have := hS.two_le; omega)) _
  have hl1 : l < 1 := (hN₀ N hN).trans_lt (by norm_num)
  obtain ⟨U, hUc, hU⟩ := e.measAux_Ukernel_rep hD hS rfl hl0.le hl1
  have hε : 0 < cutoffScale β N := by
    have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
    unfold cutoffScale
    positivity
  have hC₀ := hS.kernel.nonneg_C₀ hε
  let BQ : ℝ := (|C₀| + 1) / cutoffScale β N ^ 2
  have hBQ0 : 0 ≤ BQ := by dsimp [BQ]; positivity
  have hKb (x : Pos) : ‖Kε x‖ ≤ BQ := by
    refine (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x).trans ?_
    dsimp [BQ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hD.profile
  have h01 (x : Pos) : |χ (‖x‖ / l)| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hD.profile.mem_Icc_fixedCore (‖x‖ / l)
    rwa [abs_of_nonneg h0]
  have hQb (x : Pos) : ‖e.Ktau N x‖ ≤ BQ := by
    change ‖χ (‖x‖ / l) • Kε x‖ ≤ BQ
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (h01 x) (hKb x) (norm_nonneg _) zero_le_one
  let LQ := M / l * BQ + C₀ * (cutoffScale β N ^ 3)⁻¹
  have hLQ0 : 0 ≤ LQ := by dsimp [LQ]; positivity
  have hQL (x y : Pos) : ‖e.Ktau N x - e.Ktau N y‖ ≤ LQ * ‖x - y‖ :=
    smul_lip_bound h01 (radial_profile_lip hM0 hl0 hM) hKb (fun x y => hS.kernel.lipschitz x y) x y
  have hQc : Continuous (e.Ktau N) := by
    refine (LipschitzWith.of_dist_le_mul (K := LQ.toNNReal) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hLQ0, dist_eq_norm, dist_eq_norm]
    exact hQL x y
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hψd, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  let B1 : ℝ := Cσ 1 * (N : ℝ) ^ (1 : ℝ)
  have htime : ∀ s ∈ Icc (0 : ℝ) (T + l), s ∈ Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hscore : ∀ s ∈ Icc (0 : ℝ) (T + l), Differentiable ℝ (score g s) ∧
      (∀ z, ‖score g s z‖ ≤ B1) ∧ ∀ z z', ‖score g s z - score g s z'‖ ≤ B1 * dist z z' := by
    intro s hs
    obtain ⟨-, -, -, -, -, -, -, hsc, -⟩ := hbt s (htime s hs)
    have hs' : s ∈ Ioo (-1 : ℝ) (T + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : Differentiable ℝ (score g s) := fun z => by
      have hpair : DifferentiableAt ℝ (fun y : Phase => (s, y)) z := by fun_prop
      exact (hψd s hs' z).comp z hpair
    have hb : ∀ z, ‖score g s z‖ ≤ B1 := fun z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hsc 1 one_pos z)
    have hfd : ∀ z, ‖fderiv ℝ (score g s) z‖ ≤ B1 := fun z =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hsc 1 one_pos z)
    refine ⟨hd, hb, fun z z' => ?_⟩
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := score g s) (s := univ)
      (fun x _ => hd x) (fun x _ => hfd x) convex_univ (mem_univ z') (mem_univ z)
    rwa [dist_eq_norm]
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans ((hscore 0 ⟨le_rfl, by linarith [hD.T_pos]⟩).2.1 0)
  let LU := 2 * (B1 * BQ + 2 * B1 * LQ)
  have hLU : 0 ≤ LU := by dsimp [LU]; positivity
  have hUL : ∀ s ∈ Icc (0 : ℝ) (T + l), ∀ a a' b, |U s a b - U s a' b| ≤ LU * dist a a' := by
    intro s hs a a' b
    obtain ⟨hd, hb, hL⟩ := hscore s hs
    obtain ⟨-, hpos, hint, -⟩ := hbt s (htime s hs)
    have : IsProbabilityMeasure (vlasovMeasure g s) :=
      vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
    rw [← hU s hs a b, ← hU s hs a' b, dist_eq_norm]
    exact UQ_lip_first (vlasovMeasure g s) hd.continuous hb
      (fun z z' => by rw [← dist_eq_norm]; exact hL z z') hQc hQb hQL a a' b
  obtain ⟨C, α, hb⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  have htime' : ∀ s ∈ Icc (0 : ℝ) l, t + s ∈ Icc (0 : ℝ) (T + l) := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfb := (hb f hS.sol hS.init φ hS.char).flow_bounds
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hfb t htI t htI).2 0).1
  have hflow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a a' : Phase) :
      dist (φ (t + s) t a) (φ (t + s) t a') ≤ C * dist a a' := by
    obtain ⟨hcd, hb⟩ := hfb (t + s) (htime _ (htime' s hs)) t htI
    simp only [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ (t + s) t) (s := univ)
      (fun x _ => (hcd.differentiable (by norm_num)).differentiableAt)
      (fun x _ => (hb x).1) convex_univ (mem_univ a') (mem_univ a)
  let F : Phase → Phase → ℝ → ℝ := fun a z s =>
    (1 - s / l) * U (t + s) (φ (t + s) t a) (φ (t + s) t z)
  have hφc := IsVlasovCharacteristic.continuous_aux hS.sol hS.char
  have hex (a : Phase) : Continuous (fun s : ℝ => φ (t + s) t a) :=
    hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
  have hFc (a z : Phase) : Continuous (F a z) := by
    dsimp [F]
    exact (continuous_const.sub (continuous_id.div_const l)).mul
      (hUc.comp ((continuous_const.add continuous_id).prodMk ((hex a).prodMk (hex z))))
  have hrep (a z : Phase) : e.primP N l t a z = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, F a z s := by
    unfold PairEnv.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl0.le] at hs
    dsimp [F]
    rw [← hU (t + s) (htime' s hs)]
    rfl
  refine ⟨(N : ℝ)⁻¹ * (LU * C * l), by positivity, fun z a a' => ?_⟩
  have hdiff : ∀ s ∈ uIoc (0 : ℝ) l, ‖F a z s - F a' z s‖ ≤ LU * C * dist a a' := by
    intro s hs
    rw [uIoc_of_le hl0.le] at hs
    have hs' : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hw : 0 ≤ 1 - s / l := sub_nonneg.mpr ((div_le_one hl0).2 hs.2)
    have hw' : 1 - s / l ≤ 1 := sub_le_self _ (div_nonneg hs.1.le hl0.le)
    dsimp [F]
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ |U (t + s) (φ (t + s) t a) (φ (t + s) t z) -
          U (t + s) (φ (t + s) t a') (φ (t + s) t z)| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
      _ ≤ LU * dist (φ (t + s) t a) (φ (t + s) t a') := hUL _ (htime' s hs') _ _ _
      _ ≤ LU * (C * dist a a') := mul_le_mul_of_nonneg_left (hflow s hs' a a') hLU
      _ = _ := by ring
  have hib := intervalIntegral.norm_integral_le_of_norm_le_const
    (f := fun s => F a z s - F a' z s) (C := LU * C * dist a a') hdiff
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos hl0] at hib
  rw [hrep a z, hrep a' z, Real.dist_eq, ← mul_sub, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N)),
    ← intervalIntegral.integral_sub ((hFc a z).intervalIntegrable _ _)
      ((hFc a' z).intervalIntegrable _ _)]
  calc
    _ ≤ (N : ℝ)⁻¹ * ((LU * C * dist a a') * l) :=
      mul_le_mul_of_nonneg_left hib (inv_nonneg.mpr (Nat.cast_nonneg N))
    _ = _ := by ring


/-- **`P^τ(·, z)` is differentiable at a given point for `μ_t`-a.e. `z`** (leaf).
Informal proof: as `AvgCtx.primP_vel_ae_differentiableAt` (Short, `Centring.lean`), in the full
first variable: for `s ∈ [0, τ]` the integrand `a ↦ (1 - s/τ) U_{t+s}(φ_{t+s,t} a, φ_{t+s,t} z)`
is differentiable at `y` when `K^τ` is differentiable at `(φ_{t+s,t} y)_x - (φ_{t+s,t} z)_x`
(`UQ_differentiableAt_fst` with `ν = μ_{t+s} ≪ dz`, the score differentiable and Lipschitz,
`score_differentiable`; `φ_{t+s,t}` is `C²`, `flow_bounds` of `vp_bounds_long`), which holds for
`μ_t`-a.e. `z` (`φ_{t+s,t}` pushes `μ_t` to `μ_{t+s}`, `ae_differentiableAt_sub_fst`, Rademacher
for the Lipschitz `K^τ`); Fubini (`Measure.ae_ae_comm`, the good set is Borel by
`measurableSet_of_differentiableAt_with_param`) and dominated differentiation in `s` (the
integrand is Lipschitz in `a` uniformly in `s`, as in `smla2_primP_lip_fst`).  Risk M. -/
theorem smla2_primP_ae_diff_fst : PairDet fun N _ _ e t => ∀ y : Phase,
    ∀ᵐ z ∂(e.mu t), DifferentiableAt ℝ (fun a => e.primP N (tauLong e.β e.κ N) t a z) y := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨N₀, hN₀⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  refine ⟨0, N₀, fun f φ N Kε hS hN t ht => ?_⟩
  let l := tauLong β κ N
  let g := referenceDensity ϕ Cg W fin φ N
  let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩
  change ∀ y : Phase, ∀ᵐ z ∂(vlasovMeasure g t),
    DifferentiableAt ℝ (fun a => e.primP N l t a z) y
  have hl0 : 0 < l := Real.rpow_pos_of_pos (fixedCore_lScale_pos (by have := hS.two_le; omega)) _
  have hl1 : l < 1 := (hN₀ N hN).trans_lt (by norm_num)
  obtain ⟨U, hUc, hU⟩ := e.measAux_Ukernel_rep hD hS rfl hl0.le hl1
  have hε : 0 < cutoffScale β N := by
    have hN0 : (0 : ℝ) < N := by have := hS.two_le; positivity
    unfold cutoffScale
    positivity
  have hC₀ := hS.kernel.nonneg_C₀ hε
  let BQ : ℝ := (|C₀| + 1) / cutoffScale β N ^ 2
  have hBQ0 : 0 ≤ BQ := by dsimp [BQ]; positivity
  have hKb (x : Pos) : ‖Kε x‖ ≤ BQ := by
    refine (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x).trans ?_
    dsimp [BQ]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
  obtain ⟨M, hM0, hM⟩ := profile_lipschitz hD.profile
  have h01 (x : Pos) : |χ (‖x‖ / l)| ≤ 1 := by
    obtain ⟨h0, h1⟩ := hD.profile.mem_Icc_fixedCore (‖x‖ / l)
    rwa [abs_of_nonneg h0]
  have hQb (x : Pos) : ‖e.Ktau N x‖ ≤ BQ := by
    change ‖χ (‖x‖ / l) • Kε x‖ ≤ BQ
    rw [norm_smul, Real.norm_eq_abs]
    simpa only [one_mul] using mul_le_mul (h01 x) (hKb x) (norm_nonneg _) zero_le_one
  let LQ := M / l * BQ + C₀ * (cutoffScale β N ^ 3)⁻¹
  have hLQ0 : 0 ≤ LQ := by dsimp [LQ]; positivity
  have hQL (x y : Pos) : ‖e.Ktau N x - e.Ktau N y‖ ≤ LQ * ‖x - y‖ :=
    smul_lip_bound h01 (radial_profile_lip hM0 hl0 hM) hKb (fun x y => hS.kernel.lipschitz x y) x y
  have hQc : Continuous (e.Ktau N) := by
    refine (LipschitzWith.of_dist_le_mul (K := LQ.toNNReal) fun x y => ?_).continuous
    rw [Real.coe_toNNReal _ hLQ0, dist_eq_norm, dist_eq_norm]
    exact hQL x y
  obtain ⟨Cr, Cσ, Csα, hRD⟩ := referenceDensity_bounds hD.ω_mem hD.T_pos hD.datum hD.mollifier
    hD.moll_const
  obtain ⟨-, hψd, hbt⟩ := hRD f hS.sol hS.init φ hS.char N hS.two_le
  let B1 : ℝ := Cσ 1 * (N : ℝ) ^ (1 : ℝ)
  have htime : ∀ s ∈ Icc (0 : ℝ) (T + l), s ∈ Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hscore : ∀ s ∈ Icc (0 : ℝ) (T + l), Differentiable ℝ (score g s) ∧
      (∀ z, ‖score g s z‖ ≤ B1) ∧ ∀ z z', ‖score g s z - score g s z'‖ ≤ B1 * dist z z' := by
    intro s hs
    obtain ⟨-, -, -, -, -, -, -, hsc, -⟩ := hbt s (htime s hs)
    have hs' : s ∈ Ioo (-1 : ℝ) (T + 1) :=
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hd : Differentiable ℝ (score g s) := fun z => by
      have hpair : DifferentiableAt ℝ (fun y : Phase => (s, y)) z := by fun_prop
      exact (hψd s hs' z).comp z hpair
    have hb : ∀ z, ‖score g s z‖ ≤ B1 := fun z =>
      (le_add_of_nonneg_right (norm_nonneg _)).trans (hsc 1 one_pos z)
    have hfd : ∀ z, ‖fderiv ℝ (score g s) z‖ ≤ B1 := fun z =>
      (le_add_of_nonneg_left (norm_nonneg _)).trans (hsc 1 one_pos z)
    refine ⟨hd, hb, fun z z' => ?_⟩
    have hh := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := score g s) (s := univ)
      (fun x _ => hd x) (fun x _ => hfd x) convex_univ (mem_univ z') (mem_univ z)
    rwa [dist_eq_norm]
  have hB1 : 0 ≤ B1 := (norm_nonneg _).trans ((hscore 0 ⟨le_rfl, by linarith [hD.T_pos]⟩).2.1 0)
  let LU := 2 * (B1 * BQ + 2 * B1 * LQ)
  have hLU : 0 ≤ LU := by dsimp [LU]; positivity
  have hUL : ∀ s ∈ Icc (0 : ℝ) (T + l), ∀ a a' b, |U s a b - U s a' b| ≤ LU * dist a a' := by
    intro s hs a a' b
    obtain ⟨hd, hb, hL⟩ := hscore s hs
    obtain ⟨-, hpos, hint, -⟩ := hbt s (htime s hs)
    have : IsProbabilityMeasure (vlasovMeasure g s) :=
      vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
    rw [← hU s hs a b, ← hU s hs a' b, dist_eq_norm]
    exact UQ_lip_first (vlasovMeasure g s) hd.continuous hb
      (fun z z' => by rw [← dist_eq_norm]; exact hL z z') hQc hQb hQL a a' b
  obtain ⟨C, α, hb⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  have htime' : ∀ s ∈ Icc (0 : ℝ) l, t + s ∈ Icc (0 : ℝ) (T + l) := fun s hs =>
    ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
  have htI : t ∈ Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hfb := (hb f hS.sol hS.init φ hS.char).flow_bounds
  have hC : 0 ≤ C := (norm_nonneg _).trans ((hfb t htI t htI).2 0).1
  have hflow (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a a' : Phase) :
      dist (φ (t + s) t a) (φ (t + s) t a') ≤ C * dist a a' := by
    obtain ⟨hcd, hb⟩ := hfb (t + s) (htime _ (htime' s hs)) t htI
    simp only [dist_eq_norm]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ (t + s) t) (s := univ)
      (fun x _ => (hcd.differentiable (by norm_num)).differentiableAt)
      (fun x _ => (hb x).1) convex_univ (mem_univ a') (mem_univ a)
  let F : Phase → Phase → ℝ → ℝ := fun a z s =>
    (1 - s / l) * U (t + s) (φ (t + s) t a) (φ (t + s) t z)
  have hφc := IsVlasovCharacteristic.continuous_aux hS.sol hS.char
  have hex (a : Phase) : Continuous (fun s : ℝ => φ (t + s) t a) :=
    hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
  have hFc (a z : Phase) : Continuous (F a z) := by
    dsimp [F]
    exact (continuous_const.sub (continuous_id.div_const l)).mul
      (hUc.comp ((continuous_const.add continuous_id).prodMk ((hex a).prodMk (hex z))))
  have hrep (a z : Phase) : e.primP N l t a z = (N : ℝ)⁻¹ * ∫ s in (0 : ℝ)..l, F a z s := by
    unfold PairEnv.primP AvgCtx.primPQ
    congr 1
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [uIcc_of_le hl0.le] at hs
    dsimp [F]
    rw [← hU (t + s) (htime' s hs)]
    rfl
  have hKL : LipschitzWith LQ.toNNReal (e.Ktau N) := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.coe_toNNReal _ hLQ0, dist_eq_norm, dist_eq_norm]
    exact hQL x y
  have hFD (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a a' z : Phase) :
      dist (F a z s) (F a' z s) ≤ LU * C * dist a a' := by
    have hw : 0 ≤ 1 - s / l := sub_nonneg.mpr ((div_le_one hl0).2 hs.2)
    have hw' : 1 - s / l ≤ 1 := sub_le_self _ (div_nonneg hs.1 hl0.le)
    rw [Real.dist_eq]
    dsimp [F]
    rw [← mul_sub, abs_mul, abs_of_nonneg hw]
    calc
      _ ≤ |U (t + s) (φ (t + s) t a) (φ (t + s) t z) -
          U (t + s) (φ (t + s) t a') (φ (t + s) t z)| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hw' (abs_nonneg _)
      _ ≤ LU * dist (φ (t + s) t a) (φ (t + s) t a') := hUL _ (htime' s hs) _ _ _
      _ ≤ LU * (C * dist a a') := mul_le_mul_of_nonneg_left (hflow s hs a a') hLU
      _ = _ := by ring
  have hFjoint : Continuous (fun q : ℝ × Phase × Phase => F q.2.1 q.2.2 q.1) := by
    change Continuous (fun q : ℝ × Phase × Phase => (1 - q.1 / l) *
      U (t + q.1) (φ (t + q.1) t q.2.1) (φ (t + q.1) t q.2.2))
    refine (by fun_prop : Continuous (fun q : ℝ × Phase × Phase => 1 - q.1 / l)).mul
      (hUc.comp (f := fun q : ℝ × Phase × Phase =>
        (t + q.1, φ (t + q.1) t q.2.1, φ (t + q.1) t q.2.2)) ?_)
    exact (continuous_const.add continuous_fst).prodMk
      ((hφc.comp (by fun_prop : Continuous (fun q : ℝ × Phase × Phase => (t + q.1, t, q.2.1)))).prodMk
        (hφc.comp (by fun_prop : Continuous (fun q : ℝ × Phase × Phase => (t + q.1, t, q.2.2)))))
  have hF_eq (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) (a z : Phase) :
      F a z s = (1 - s / l) * e.ctx.Ukernel (e.Ktau N) (t + s) (φ (t + s) t a) (φ (t + s) t z) := by
    dsimp [F]
    rw [hU _ (htime' s hs)]
  obtain ⟨L, K, -, -, Cs, henv⟩ := capEnv_facts hD
  have hShift := (henv f φ N Kε hS).1
  have hprob_t : IsProbabilityMeasure (vlasovMeasure g t) := by
    obtain ⟨-, hpos, hint, -⟩ := hbt t htI
    exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
  have hmap (s : ℝ) (hs : s ∈ Icc (0 : ℝ) l) :
      (vlasovMeasure g t).map (φ (t + s) t) = vlasovMeasure g (t + s) :=
    AvgCtx.map_pathAt_ref hShift g (initialReference ϕ Cg W fin N) (fun _ _ => rfl)
      htI (htime _ (htime' s hs))
  intro y
  let G : (ℝ × Phase) → Phase → ℝ := fun q a => F a q.2 q.1
  have hGc : Continuous (Function.uncurry G) :=
    hFjoint.comp ((continuous_fst.fst).prodMk (continuous_snd.prodMk continuous_fst.snd))
  have hgood : MeasurableSet
      {q : ℝ × Phase | DifferentiableAt ℝ (fun a => F a q.2 q.1) y} :=
    (measurableSet_of_differentiableAt_with_param ℝ hGc).preimage
      (measurable_id.prodMk (measurable_const (a := y)))
  have h1 : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)), ∀ᵐ z ∂(vlasovMeasure g t),
      DifferentiableAt ℝ (fun a => F a z s) y := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    have hsI : s ∈ Icc (0 : ℝ) l := ⟨hs.1.le, hs.2⟩
    have hts := htime' s hsI
    have hm := htime _ hts
    obtain ⟨-, hpos, hint, -⟩ := hbt (t + s) hm
    have : IsProbabilityMeasure (vlasovMeasure g (t + s)) :=
      vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint
    have hpc : Continuous (φ (t + s) t) := hφc.comp
      (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    have hac : vlasovMeasure g (t + s) ≪ volume := withDensity_absolutelyContinuous _ _
    have hae := ae_differentiableAt_sub_fst hKL hac (φ (t + s) t y).1
    rw [← hmap s hsI] at hae
    have hae' := ae_of_ae_map hpc.aemeasurable hae
    obtain ⟨hψd, hψb, hψL⟩ := hscore (t + s) hts
    filter_upwards [hae'] with z hz
    rw [show (fun a => F a z s) = fun a => (1 - s / l) *
      e.ctx.Ukernel (e.Ktau N) (t + s) (φ (t + s) t a) (φ (t + s) t z) from
        funext fun a => hF_eq s hsI a z]
    refine DifferentiableAt.const_mul ?_ _
    have hinner : DifferentiableAt ℝ (φ (t + s) t) y :=
      ((hfb (t + s) hm t htI).1.differentiable (by norm_num)).differentiableAt
    have houter : DifferentiableAt ℝ
        (fun a => e.ctx.Ukernel (e.Ktau N) (t + s) a (φ (t + s) t z)) (φ (t + s) t y) :=
      UQ_differentiableAt_fst (vlasovMeasure g (t + s)) hac hB1 hψd hψb
        (fun a b => by rw [← dist_eq_norm]; exact hψL a b) hQb hKL hz
    exact houter.comp y hinner
  have h2 := (Measure.ae_ae_comm hgood).1 h1
  filter_upwards [h2] with z hz
  let H : ℝ → Phase → ℝ := fun s a => F a z s
  have hHc : Continuous (Function.uncurry H) :=
    hFjoint.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
  have hcont (a : Phase) : Continuous (fun s => H s a) :=
    hHc.comp (continuous_id.prodMk continuous_const)
  have hmeas : Measurable (fun s => fderiv ℝ (H s) y) :=
    (measurable_fderiv_with_param ℝ hHc).comp (measurable_id.prodMk measurable_const)
  have hlip : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      LipschitzOnWith (Real.nnabs (LU * C)) (H s) univ := by
    rw [ae_restrict_iff' measurableSet_Ioc]
    refine Filter.Eventually.of_forall fun s hs => ?_
    refine (LipschitzWith.of_dist_le_mul fun a a' => ?_).lipschitzOnWith
    rw [Real.coe_nnabs, abs_of_nonneg (mul_nonneg hLU hC)]
    exact hFD s ⟨hs.1.le, hs.2⟩ a a' z
  have hdiff : ∀ᵐ s ∂(volume.restrict (Ioc (0 : ℝ) l)),
      HasFDerivAt (H s) (fderiv ℝ (H s) y) y := by
    filter_upwards [hz] with s hs
    exact hs.hasFDerivAt
  have key := hasFDerivAt_integral_of_dominated_loc_of_lip (𝕜 := ℝ)
    (μ := volume.restrict (Ioc (0 : ℝ) l)) (F := fun a s => H s a)
    (F' := fun s => fderiv ℝ (H s) y) (x₀ := y) (s := univ) (bound := fun _ => LU * C)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun a => (hcont a).aestronglyMeasurable)
    ((hcont y).integrableOn_Ioc) hmeas.aestronglyMeasurable hlip (integrable_const _) hdiff
  rw [show (fun a => e.primP N l t a z) = fun a => (N : ℝ)⁻¹ * ∫ s in Ioc (0 : ℝ) l, H s a from
    funext fun a => by rw [hrep a z, intervalIntegral.integral_of_le hl0.le]]
  exact (key.2.const_mul _).differentiableAt

/-- **Centring of `h^τ`, `g^τ` in the second variable** (rev3 L1405-1406): `smla2_grad_centred`
for `P = P^τ` with `pairtotal_PB_centred`, `pairtotal_PB_sup`, the continuity
`PairEnv.measAux_continuous_primPB_clamp` (`τ < 1`) and the leaves `smla2_primP_lip_fst`,
`smla2_primP_ae_diff_fst`. -/
theorem smla2_hg_centred : PairDet fun N _ _ e t => ∀ y : Phase,
    ∫ z, e.hP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0 ∧
    ∫ z, e.gP N (tauLong e.β e.κ N) t y z ∂(e.mu t) = 0 := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₁, h₁⟩ := pairtotal_PB_centred ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨C₂, N₂, h₂⟩ := pairtotal_PB_sup ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₃, h₃⟩ := smla2_primP_lip_fst ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨_, N₄, h₄⟩ := smla2_primP_ae_diff_fst ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨N₅, hN₅⟩ := capAux_tau_small hD.β_mem.1 hD.κ_mem.1 (δ := 1 / 2) (by norm_num)
  obtain ⟨_, _, -, -, _, henv⟩ := capEnv_facts hD
  refine ⟨0, max (max (max N₁ N₂) (max N₃ N₄)) N₅, fun f φ N Kε hS hN t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN₁, hN₂⟩, hN₃, hN₄⟩, hN₅'⟩ := hN
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  obtain ⟨-, -, -, -, -, hprob, -⟩ := henv f φ N Kε hS
  have : IsProbabilityMeasure (e.mu t) := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hτ0 : 0 ≤ tauLong β κ N := (capAux_tauLong_pos β κ hN1).le
  have hτ1 : tauLong β κ N < 1 := by linarith [hN₅ N hN₅']
  obtain ⟨hPc, -⟩ := e.measAux_continuous_primPB_clamp hD hS he hτ0 hτ1
  have hcl : clampT T t = t := clampT_of_mem ht
  have hPc' : Continuous fun p : Phase × Phase => e.primP N (tauLong β κ N) t p.1 p.2 := by
    have h := hPc.comp (show Continuous fun p : Phase × Phase => ((t, p) : ℝ × Phase × Phase) from
      continuous_const.prodMk continuous_id)
    simp only [Function.comp_def, hcl] at h
    exact h
  obtain ⟨hC₂, hsup⟩ := h₂ f φ N Kε hS hN₂ t ht
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hB : ∀ y z, |e.primP N (tauLong β κ N) t y z| ≤ C₂ * lScale N ^ σ / cutoffScale β N := by
    intro y z
    have h := hsup y z
    have h0 : 0 ≤ tauLong β κ N * |e.primB N (tauLong β κ N) t y z| := by positivity
    have h1 : |e.primP N (tauLong β κ N) t y z| ≤ (N : ℝ) * |e.primP N (tauLong β κ N) t y z| :=
      le_mul_of_one_le_left (abs_nonneg _) hNr
    nlinarith
  obtain ⟨LP, hLP0, hlip⟩ := h₃ f φ N Kε hS hN₃ t ht
  exact fun y => smla2_grad_centred (e.mu t) hPc' (h₁ f φ N Kε hS hN₁ t ht).1 hLP0 hlip hB
    (h₄ f φ N Kε hS hN₄ t ht) y

/-! ### The velocity coefficients -/

/-- The mean `c̄(z) = ∫ C(z, y) dμ(y)` of a vector kernel in its second variable. -/
noncomputable def smla2Mean (μ : Measure Phase) (C : Phase → Phase → Pos) (z : Phase) : Pos :=
  ∫ y, C z y ∂μ

/-- `H_1(y, y') = N² ∫ (C(z, y) - c̄(z))·(C(z, y') - c̄(z)) dμ(z)` (rev3 L1390, `D_1 = N(C - c̄)`). -/
noncomputable def smla2H1 (μ : Measure Phase) (C : Phase → Phase → Pos) (N : ℕ) (y y' : Phase) :
    ℝ :=
  (N : ℝ) ^ 2 * ∫ z, inner ℝ (C z y - smla2Mean μ C z) (C z y' - smla2Mean μ C z) ∂μ

/-- A symmetric double sum is its diagonal plus twice its strict upper triangle. -/
private theorem smla2_sum_symm {ι : Type*} [LinearOrder ι] (K : Finset ι)
    (J : ι → ι → ℝ) (hJ : ∀ i j, J i j = J j i) :
    (∑ i ∈ K, ∑ j ∈ K, J i j) =
      (∑ i ∈ K, J i i) + 2 * ∑ i ∈ K, ∑ j ∈ K.filter (fun j => i < j), J i j := by
  classical
  have hsplit (i : ι) (hi : i ∈ K) :
      (∑ j ∈ K, J i j) = J i i +
        (∑ j ∈ K, if i < j then J i j else 0) +
        (∑ j ∈ K, if j < i then J i j else 0) := by
    calc
      _ = ∑ j ∈ K, ((if i = j then J i j else 0) +
          (if i < j then J i j else 0) + (if j < i then J i j else 0)) := by
        apply Finset.sum_congr rfl
        intro j _
        rcases lt_trichotomy i j with hij | rfl | hji
        · simp [hij, hij.ne, not_lt_of_ge hij.le]
        · simp
        · simp [hji, hji.ne', not_lt_of_ge hji.le]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq, hi]
  have htranspose :
      (∑ i ∈ K, ∑ j ∈ K, if j < i then J i j else 0) =
        ∑ i ∈ K, ∑ j ∈ K, if i < j then J i j else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => by rw [hJ j i]
  rw [Finset.sum_congr rfl hsplit]
  simp only [Finset.sum_add_distrib, htranspose, Finset.sum_filter, two_mul, add_assoc]

/-- **Expansion of `N ∫ |a|²`** (leaf; rev3 L1394-1396): for `a(z) = ∑_{k∈K'} C(z, w_k)`,
`N ∫ |a|² dμ ≤ 2N (|K'| B)² + (2/N) ∑_{k∈K'} H_1(w_k, w_k) + (4/N) ∑_{k<l ∈ K'} H_1(w_k, w_l)`
where `|c̄| ≤ B`.  Informal proof: `a(z) = |K'| c̄(z) + ∑_k D(z, w_k)`, `D = C - c̄`, so
`|a|² ≤ 2|K'|²|c̄|² + 2|∑_k D(z, w_k)|²`; `∫ |∑_k D(z, w_k)|² dμ = ∑_{k,l} ∫ D(z, w_k)·D(z, w_l) dμ
= N⁻² ∑_{k,l} H_1(w_k, w_l)` (the rows `D(·, w_k)` are in `L²(μ)`: `C(·, y) ∈ L²`, `c̄` bounded),
and `∑_{k,l} = ∑_k (diagonal) + 2 ∑_{k<l}` by the symmetry of `H_1`; `lintegral` of the
square of a norm of an `L²` function is the `ofReal` of its integral. The column-integrability
hypothesis is retained for the original interface; joint measurability and the bound on the mean
suffice for this estimate. -/
theorem smla2_expand (μ : Measure Phase) [IsProbabilityMeasure μ] (C : Phase → Phase → Pos)
    (hCm : Measurable (Function.uncurry C)) (hrow : ∀ y, MemLp (fun z => C z y) 2 μ)
    (hcol : ∀ z, Integrable (C z) μ) {B : ℝ} (hB : ∀ z, ‖smla2Mean μ C z‖ ≤ B) {N : ℕ}
    (hN : 1 ≤ N) (w : Fin N → Phase) (K' : Finset (Fin N)) :
    (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K', C z (w k)‖ₑ ^ 2 ∂μ ≤
      ENNReal.ofReal (2 * N * ((K'.card : ℝ) * B) ^ 2 +
        2 / N * ∑ k ∈ K', smla2H1 μ C N (w k) (w k) +
        4 / N * ∑ k ∈ K', ∑ l ∈ K'.filter (fun l => k < l), smla2H1 μ C N (w k) (w l)) := by
  classical
  let M := smla2Mean μ C
  let D : Fin N → Phase → Pos := fun k z => C z (w k) - M z
  let a : Phase → Pos := fun z => ∑ k ∈ K', C z (w k)
  let d : Phase → Pos := fun z => ∑ k ∈ K', D k z
  let b : ℝ := (K'.card : ℝ) * B
  have hM : AEStronglyMeasurable M μ :=
    (hCm.stronglyMeasurable.integral_prod_right' (ν := μ)).aestronglyMeasurable
  have hML2 : MemLp M 2 μ := MemLp.of_bound hM B (Filter.Eventually.of_forall hB)
  have hDL2 (k : Fin N) : MemLp (D k) 2 μ := (hrow (w k)).sub hML2
  have haL2 : MemLp a 2 μ := memLp_finsetSum K' fun k _ => hrow (w k)
  have hdL2 : MemLp d 2 μ := memLp_finsetSum K' fun k _ => hDL2 k
  have ha2 : Integrable (fun z => ‖a z‖ ^ 2) μ := haL2.integrable_norm_pow two_ne_zero
  have hd2 : Integrable (fun z => ‖d z‖ ^ 2) μ := hdL2.integrable_norm_pow two_ne_zero
  have hpoint (z : Phase) : ‖a z‖ ^ 2 ≤ 2 * b ^ 2 + 2 * ‖d z‖ ^ 2 := by
    have hz : a z = (K'.card : ℝ) • M z + d z := by
      dsimp [a, d, D]
      rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
      abel
    have hb : 0 ≤ B := (norm_nonneg (M z)).trans (hB z)
    have hmean : ‖(K'.card : ℝ) • M z‖ ≤ b := by
      rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hB z) (Nat.cast_nonneg _)
    have hma : ‖a z‖ ≤ b + ‖d z‖ :=
      hz ▸ (norm_add_le _ _).trans (add_le_add hmean le_rfl)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hma 2
    nlinarith [sq_nonneg (b - ‖d z‖)]
  have hbound : ∫ z, ‖a z‖ ^ 2 ∂μ ≤ 2 * b ^ 2 + 2 * ∫ z, ‖d z‖ ^ 2 ∂μ := by
    calc
      _ ≤ ∫ z, (2 * b ^ 2 + 2 * ‖d z‖ ^ 2) ∂μ :=
        integral_mono ha2 ((integrable_const _).add (hd2.const_mul 2)) hpoint
      _ = _ := by
        rw [integral_add (integrable_const _) (hd2.const_mul 2)]
        simp [integral_const_mul]
  let J : Fin N → Fin N → ℝ := fun k l => ∫ z, inner ℝ (D k z) (D l z) ∂μ
  have hJL1 (k l : Fin N) : Integrable (fun z => inner ℝ (D k z) (D l z)) μ := by
    refine (L2.integrable_inner (𝕜 := ℝ) ((hDL2 k).toLp (D k)) ((hDL2 l).toLp (D l))).congr ?_
    filter_upwards [(hDL2 k).coeFn_toLp, (hDL2 l).coeFn_toLp] with z hz hz'
    rw [hz, hz']
  have hJ (k l : Fin N) : J k l = J l k := by
    dsimp [J]
    simp_rw [real_inner_comm (D k _) (D l _)]
  have hJsum : (∫ z, ‖d z‖ ^ 2 ∂μ) = ∑ k ∈ K', ∑ l ∈ K', J k l := by
    have hz (z : Phase) : ‖d z‖ ^ 2 =
        ∑ k ∈ K', ∑ l ∈ K', inner ℝ (D k z) (D l z) := by
      dsimp [d]
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      simp_rw [inner_sum]
    simp_rw [hz]
    rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hJL1 k l)]
    exact Finset.sum_congr rfl fun k _ => integral_finsetSum _ fun l _ => hJL1 k l
  have hH (k l : Fin N) : smla2H1 μ C N (w k) (w l) = (N : ℝ) ^ 2 * J k l := rfl
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hconvert : (∫⁻ z, ‖a z‖ₑ ^ 2 ∂μ) = ENNReal.ofReal (∫ z, ‖a z‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal ha2 (Filter.Eventually.of_forall fun z => by positivity)]
    refine lintegral_congr fun z => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  calc
    _ = ENNReal.ofReal ((N : ℝ) * ∫ z, ‖a z‖ ^ 2 ∂μ) := by
      rw [hconvert, ENNReal.ofReal_mul hn.le, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal ((N : ℝ) * (2 * b ^ 2 + 2 * ∫ z, ‖d z‖ ^ 2 ∂μ)) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hbound hn.le)
    _ = _ := by
      congr 1
      rw [hJsum, smla2_sum_symm K' J hJ]
      simp_rw [hH, ← Finset.mul_sum]
      field_simp
      ring

/-- **`eq:glz` on a sub-family of the labels**: the tail bound of `glz_tail_exp` for the
U-statistic over the labels of `K'` (with `|K'|` in place of `N`).  Informal proof: `Cg` from
`glz_tail_exp`; enumerate `K'` increasingly by `e : Fin |K'| ≃o K'` (`Finset.orderIsoOfFin`);
`Z ↦ (Z (e i))_i` pushes `μ^{⊗N}` forward to `μ^{⊗|K'|}` (marginal of a product measure,
`measurePreserving_piEquivPiSubtypeProd`); the sum over `k < l` in `K'` is the sum over `i < j`
in `Fin |K'|` (`e` is monotone), so the event is the preimage of the event of `glz_tail_exp`
for `N := |K'|`. -/
theorem smla2_glz_sub : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
    (H : Phase → Phase → ℝ) {a b c d : ℝ}, GLZBounds μ H a b c d →
    ∀ N : ℕ, ∀ K' : Finset (Fin N), 1 ≤ K'.card → ∀ q : ℝ, 2 ≤ q → ∀ u : ℝ, 0 < u →
    16 * Real.exp 1 ^ 2 * Cg ^ 2 * q * a ^ 2 ≤ u ^ 2 →
    4 * Real.exp 1 * Cg * q * b ≤ u →
    16 * Real.exp 1 ^ 2 * Cg ^ 2 * q ^ 3 * c ^ 2 ≤ K'.card * u ^ 2 →
    4 * Real.exp 1 * Cg * q ^ 2 * d ≤ K'.card * u →
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ |((K'.card : ℕ) : ℝ)⁻¹ * ∑ k ∈ K', ∑ l ∈ K'.filter (fun l => k < l),
          H (Z k) (Z l)|} ≤
      ENNReal.ofReal (Real.exp (-q)) := by
  classical
  obtain ⟨Cg, hCg, htail⟩ := glz_tail_exp
  refine ⟨Cg, hCg, ?_⟩
  intro μ _ H a b c d hH N K' hK q hq u hu h1 h2 h3 h4
  let _ : Fintype {j // j ∈ K'} := Subtype.fintype _
  let e : Fin K'.card ≃o K' := K'.orderIsoOfFin rfl
  let restrictK (Z : Fin N → Phase) (i : Fin K'.card) : Phase := Z (e i)
  have hmp0 := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ K')
  have hmp1 : MeasurePreserving (Prod.fst : ((K' → Phase) × ({j // j ∉ K'} → Phase)) → K' → Phase)
      ((Measure.pi (fun _ : K' => μ)).prod (Measure.pi (fun _ : {j // j ∉ K'} => μ)))
      (Measure.pi (fun _ : K' => μ)) := measurePreserving_fst
  have hmp2 := measurePreserving_piCongrLeft (fun _ : Fin K'.card => μ) e.toEquiv.symm
  have hmp : MeasurePreserving restrictK (Measure.pi (fun _ : Fin N => μ))
      (Measure.pi (fun _ : Fin K'.card => μ)) := by
    convert hmp2.comp (hmp1.comp hmp0) using 1
    funext Z i
    change Z (e i) =
      MeasurableEquiv.piCongrLeft (fun _ : Fin K'.card => Phase) e.toEquiv.symm
        (fun j : K' => Z j) i
    simpa using
      (MeasurableEquiv.piCongrLeft_apply_apply e.toEquiv.symm (β := fun _ : Fin K'.card => Phase)
        (fun j : K' => Z j) (e i)).symm
  have hsum (F : Fin N → ℝ) :
      (∑ i : Fin K'.card, F (e i)) = ∑ j ∈ K', F j := by
    calc
      _ = ∑ j : K', F j := Equiv.sum_comp e.toEquiv (fun j : K' => F j)
      _ = _ := (Finset.sum_subtype K' (fun _ => Iff.rfl) F).symm
  have hpairs (Z : Fin N → Phase) :
      (∑ i, ∑ j ∈ Finset.Ioi i, H (restrictK Z i) (restrictK Z j)) =
        ∑ i ∈ K', ∑ j ∈ K'.filter (fun j => i < j), H (Z i) (Z j) := by
    have hIoi (i : Fin K'.card) : Finset.Ioi i = Finset.univ.filter (fun j => i < j) := by
      ext j
      simp only [Finset.mem_Ioi, Finset.mem_filter, Finset.mem_univ, true_and]
    simp_rw [hIoi, Finset.sum_filter]
    dsimp [restrictK]
    have hlt (i j : Fin K'.card) : i < j ↔ (e i : Fin N) < (e j : Fin N) :=
      e.lt_iff_lt.symm
    simp_rw [hlt]
    have hinner (i : Fin K'.card) :
        (∑ j, if (e i : Fin N) < e j then H (Z (e i)) (Z (e j)) else 0) =
          ∑ j ∈ K', if (e i : Fin N) < j then H (Z (e i)) (Z j) else 0 := by
      exact hsum (fun j => if (e i : Fin N) < j then H (Z (e i)) (Z j) else 0)
    simp_rw [hinner]
    exact hsum (fun i => ∑ j ∈ K', if i < j then H (Z i) (Z j) else 0)
  let S : Set (Fin K'.card → Phase) := {Z | u ≤ |(K'.card : ℝ)⁻¹ *
    ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j)|}
  have hSm : MeasurableSet S := by
    refine measurableSet_le measurable_const (Measurable.abs (measurable_const.mul ?_))
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hm : Measurable (fun Z : Fin K'.card → Phase => (Z i, Z j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hH.1.comp hm
  have hpre :
      {Z : Fin N → Phase | u ≤ |(K'.card : ℝ)⁻¹ *
        ∑ i ∈ K', ∑ j ∈ K'.filter (fun j => i < j), H (Z i) (Z j)|} = restrictK ⁻¹' S := by
    ext Z
    simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, hpairs]
  rw [hpre, hmp.measure_preimage hSm.nullMeasurableSet]
  exact htail μ H hH K'.card hK q hq u hu h1 h2 h3 h4

set_option maxHeartbeats 1000000 in
/-- **Regularity of `C`** (leaf): `(z, y) ↦ C(z, y)` is measurable, `C(·, y) ∈ L²(μ_t)` and
`C(z, ·) ∈ L¹(μ_t)`.  Informal proof: `K_ε`, `K^m` are continuous and bounded by `C₀/ε²`,
`E_t` is continuous and bounded (`vp_bounds_long`), `A` is measurable
(`clr_measurable_aPair_pair`) and bounded by `|A| ≤ C B/m ≤ C/(ε m)`
(`PairEnv.Aik_le_of_domination`, `B ≤ C/ε`); a bounded measurable function is in every `L^p` of a
probability measure.  Risk L. -/
theorem smla2_vel_kernel : PairDet fun N _ _ e t =>
    Measurable (Function.uncurry (e.cPairLong N t)) ∧
    (∀ y, MemLp (fun z => e.cPairLong N t z y) 2 (e.mu t)) ∧
    (∀ z, Integrable (e.cPairLong N t z) (e.mu t)) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  obtain ⟨CE, α, hb⟩ := vp_bounds_long ω hD.ω_mem T hD.T_pos W n fin hD.datum
  obtain ⟨_, _, -, -, _, henv⟩ := capEnv_facts hD
  refine ⟨0, 0, fun f φ N Kε hS _ t ht => ?_⟩
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, -, -, -, -, hprob, -⟩ := henv f φ N Kε hS
  have : IsProbabilityMeasure (e.mu t) := hprob t ht'
  have hn : 1 ≤ N := by have := hS.two_le; omega
  have hn' : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let m := mLong β κ N
  let ε := cutoffScale β N
  have hm : 0 < m := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hn' _) _
  have hε : 0 < ε := Real.rpow_pos_of_pos hn' _
  have hK : Continuous Kε := by
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (C₀ * (ε ^ 3)⁻¹)) fun x y => ?_).continuous
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal']
    exact (hS.kernel.lipschitz x y).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  have hφ := hS.char.continuous hω hS.sol
  have hc : Continuous χ := hD.profile.contDiff.continuous
  have hmid : Continuous (e.Kmid N) := by
    unfold PairEnv.Kmid PairEnv.Kcut kernelCut
    exact (hc.comp (continuous_norm.div_const m)).smul hK
  have ha : Measurable fun q : Phase × Phase => e.Aik N t q.1 q.2 :=
    clr_measurable_aPair_pair e.ctx hφ t hm.le hc hK N
  have hE : Continuous (selfField ω f t) :=
    (hb f hS.sol hS.init φ hS.char).field_contDiff _ ht' |>.continuous
  have hC : Measurable (Function.uncurry (e.cPairLong N t)) := by
    change Measurable (fun q : Phase × Phase =>
      ((N : ℝ)⁻¹ • (Kε (q.1.1 - q.2.1) - e.Kmid N (q.1.1 - q.2.1))) -
        ((N : ℝ) - 1)⁻¹ • selfField ω f t q.1.1 + e.Aik N t q.1 q.2)
    have hsub : Continuous (fun q : Phase × Phase => q.1.1 - q.2.1) := by fun_prop
    exact ((((hK.comp hsub).sub (hmid.comp hsub)).measurable.const_smul ((N : ℝ)⁻¹)).sub
      ((hE.comp (by fun_prop : Continuous (fun q : Phase × Phase => q.1.1))).measurable.const_smul (((N : ℝ) - 1)⁻¹))).add ha
  let K := (|C₀| + 1) / ε ^ 2
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  have hku (x : Pos) : ‖Kε x‖ ≤ K := by
    exact (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact le_max_right _ _))
  have hmidb (x : Pos) : ‖e.Kmid N x‖ ≤ K := by
    change ‖χ (‖x‖ / m) • Kε x‖ ≤ K
    have hu := hD.profile.mem_Icc_fixedCore (‖x‖ / m)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)).trans (by simpa using hku x)
  have hab (z y : Phase) : ‖e.Aik N t z y‖ ≤ |((N : ℝ) * m)⁻¹| * (K * m) := by
    change ‖((N : ℝ) * m)⁻¹ • ∫ r in (0 : ℝ)..m,
      e.ctx.shiftK Kε m (e.ctx.relPos t (-r) z y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := K)
      (f := fun r => e.ctx.shiftK Kε m (e.ctx.relPos t (-r) z y))
      (fun r _ => hmidb (e.ctx.relPos t (-r) z y))
    simpa [abs_of_pos hm] using hi
  let B := |(N : ℝ)⁻¹| * (K + K) + |((N : ℝ) - 1)⁻¹| * |CE| + |((N : ℝ) * m)⁻¹| * (K * m)
  have hB (z y : Phase) : ‖e.cPairLong N t z y‖ ≤ B := by
    let x := z.1 - y.1
    have hdiff : ‖Kε x - e.Kmid N x‖ ≤ K + K :=
      (norm_sub_le _ _).trans (add_le_add (hku _) (hmidb _))
    have hEf : ‖selfField ω f t z.1‖ ≤ |CE| :=
      ((hb f hS.sol hS.init φ hS.char).field_le t ht' z.1).trans (le_abs_self _)
    change ‖(N : ℝ)⁻¹ • (Kε x - e.Kmid N x) -
      ((N : ℝ) - 1)⁻¹ • selfField ω f t z.1 + e.Aik N t z y‖ ≤ B
    refine (norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans ?_) (hab _ _))
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
    exact add_le_add (mul_le_mul_of_nonneg_left hdiff (abs_nonneg _))
      (mul_le_mul_of_nonneg_left hEf (abs_nonneg _))
  exact ⟨hC,
    fun y => MemLp.of_bound (hC.comp measurable_prodMk_right).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => hB z y),
    fun z => Integrable.of_bound (hC.comp measurable_prodMk_left).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun y => hB z y)⟩

/-- **The subtracted mean is `O(m)`** (leaf; rev3 L1387-1388: "by spatial integration and field
comparison"): `N |∫ C(z, y) dμ_t(y)| ≼ m`.  Informal proof: `N C(z, y) = (K_ε - K^m)(x - y_x)
- N/(N-1) E_t(x) + N A(z, y)`; by Fubini (`trows_mean_eq_field`)
`∫ (K_ε - K^m)(x - y_x) dμ_t(y) = ∫ ρ_{g_t}(y) K_ε(x - y) dy - ∫ ρ_{g_t}(y) K^m(x - y) dy`; the
field comparison `field_bias_bound` gives `|E_t(x) - (1 - 1/N) ∫ ρ_{g_t} K_ε(x - ·)| ≼ 1/N + ε²`,
so with `N/(N-1) E_t - E_t = O(1/N)` the `K_ε` and `E_t` terms cancel up to `O(1/N + ε²) ≤ O(m)`;
`|∫ ρ_{g_t}(y) K^m(x - y) dy| ≤ ‖ρ_{g_t}‖_∞ ∫_{B_{2m}} |K^m| ≼ m` (`K^m` supported in `B_{2m}`,
`|K^m(x)| ≤ (|C₀| + 1)|x|^{-2}`); `N ∫ A(z, y) dμ_t(y) = O(m)` (transport identity
`dPair_transport` and `eq:bj` for `A`, `|N A| ≤ C N B/m`, `∫ N B dμ ≼ m`).  Risk H. -/
theorem smla2_vel_mean_bound : PairDet fun N σ C e t => ∀ z : Phase,
    (N : ℝ) * ‖smla2Mean (e.mu t) (e.cPairLong N t) z‖ ≤ C * lScale N ^ σ * mLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  have hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  let Cb := 8 * max 1 |C₀|
  have hCb : 0 < Cb := by dsimp [Cb]; positivity
  obtain ⟨CA, NA, hbj⟩ := bjR_row_one 4 (by norm_num) ω T β c κ W n fin ϕ Cg
    hLD χ hD.profile Cb hCb σ hσ
  obtain ⟨R, hR0, hR⟩ := yrows_spatial_le ω T β c C₀ κ χ W n fin ϕ Cg hD
  obtain ⟨Bias, hBias⟩ := field_bias_bound hLD C₀
  obtain ⟨Cs, Cd, Cρ, Lρ, hdesc⟩ := refDensity_setup hLD
  obtain ⟨_, NK, hkernel⟩ := smla2_vel_kernel ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  let CM := R * (1 + max C₀ 0) * (8 * Real.pi)
  refine ⟨4 * |Bias| + CM + |CA|, max NA NK, ?_⟩
  intro f φ N Kε hS hN t ht z
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  obtain ⟨hG, -⟩ := hdesc f φ hLS N hS.two_le t ht
  let g := referenceDensity ϕ Cg W fin φ N
  let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩
  let μ := e.mu t
  let ε := cutoffScale β N
  let m := mLong β κ N
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hS.two_le
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hNp : 0 < (N : ℝ) := by linarith
  have hN1' : (1 : ℝ) < N := by linarith
  have hN1le : (1 : ℝ) ≤ N := hN1'.le
  obtain ⟨hε, hεm, hm, hm1⟩ := bjR_scales hD.β_mem hD.κ_mem hN1
  have hL : 1 ≤ lScale N ^ σ := Real.one_le_rpow (lScale_one_le hN1) hσ.le
  let Ccut := (|C₀| + 1) / ε ^ 2
  have hkcut (y : Pos) : ‖Kε y‖ ≤ Ccut := by
    refine (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel y).trans ?_
    dsimp [Ccut]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ hε.le (le_max_right _ _) 2)
  have hkmeas : Measurable Kε := hS.kernel.continuous.measurable
  have hmidc : Continuous (e.Kmid N) := by
    change Continuous (fun x : Pos => χ (‖x‖ / m) • Kε x)
    exact (hD.profile.contDiff.continuous.comp (continuous_norm.div_const m)).smul hS.kernel.continuous
  have hmid (y : Pos) : ‖e.Kmid N y‖ ≤ Ccut := by
    change ‖χ (‖y‖ / m) • Kε y‖ ≤ Ccut
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hD.profile.zero_le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hD.profile.le_one _)).trans (hkcut y)
  have hprob : IsProbabilityMeasure μ := hG.isProbabilityMeasure
  let x := z.1
  let K : Phase → Pos := fun y => Kε (x - y.1)
  let Kmid : Phase → Pos := fun y => e.Kmid N (x - y.1)
  let A : Phase → Pos := e.Aik N t z
  let E := selfField ω f t x
  let IK := ∫ y, K y ∂μ
  let IM := ∫ y, Kmid y ∂μ
  let IA := ∫ y, A y ∂μ
  have hKi : Integrable K μ :=
    Integrable.of_bound (hkmeas.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      Ccut (Filter.Eventually.of_forall fun y => hkcut (x - y.1))
  have hMi : Integrable Kmid μ :=
    Integrable.of_bound (hmidc.measurable.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      Ccut (Filter.Eventually.of_forall fun y => hmid (x - y.1))
  have hAi : Integrable A μ := by
    have h := (hkernel f φ N Kε hS ((le_max_right _ _).trans hN) t ht).2.2 z
    have hU := (hKi.sub hMi).smul ((N : ℝ)⁻¹)
    have hV : Integrable (fun _ : Phase => ((N : ℝ) - 1)⁻¹ • E) μ := integrable_const _
    refine (h.sub (hU.sub hV)).congr (Filter.Eventually.of_forall fun y => ?_)
    change ((N : ℝ)⁻¹ • (K y - Kmid y) - ((N : ℝ) - 1)⁻¹ • E + A y) -
      ((N : ℝ)⁻¹ • (K y - Kmid y) - ((N : ℝ) - 1)⁻¹ • E) = A y
    abel
  have hApoint (y : Phase) :
      m * ‖A y‖ ≤ e.Bik Cb N t z y + e.Jik Cb N t z y := by
    have hrel := hS.relPos_continuous e rfl t z y
    have hω : |ω| ≤ 1 := by
      have hh : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
      rcases hh with hh | hh <;> simp [hh]
    have h := dPair_aPair_le (c := e.sctx) hD.profile hS.kernel hω hε hm N t z y
      (hrel.comp continuous_neg)
    have hB : m * ‖A y‖ ≤ e.Bik Cb N t z y :=
      (le_add_of_nonneg_left (norm_nonneg _)).trans h
    exact hB.trans (le_add_of_nonneg_right (AvgCtx.jPair_nonneg _ hCb.le hε.le _ hm.le _ _ _))
  have hAEnn :
      ENNReal.ofReal ((N : ℝ) * (m * ∫ y, ‖A y‖ ∂μ)) ≤
        ENNReal.ofReal (|CA| * lScale N ^ σ * m ^ 2) := by
    rw [ENNReal.ofReal_mul hNp.le, ENNReal.ofReal_natCast, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hAi.norm.const_mul m)
        (Filter.Eventually.of_forall fun y => mul_nonneg hm.le (norm_nonneg _))]
    calc
      _ ≤ (N : ℝ≥0∞) * ∫⁻ y, ‖e.Bik Cb N t z y + e.Jik Cb N t z y‖ₑ ∂μ := by
        gcongr with y
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal ((hApoint y).trans (Real.le_norm_self _))
      _ ≤ ENNReal.ofReal (CA * lScale N ^ σ * m ^ 2) :=
        hbj f φ hLS N ((le_max_left _ _).trans hN) t ht z
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (sq_nonneg _))
  have hAbound : (N : ℝ) * ‖IA‖ ≤ |CA| * lScale N ^ σ * m := by
    have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hAEnn
    have h' : (N : ℝ) * (m * ‖IA‖) ≤ |CA| * lScale N ^ σ * m ^ 2 := by
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ hm.le) hNp.le).trans h
      exact norm_integral_le_integral_norm A
    apply (mul_le_mul_iff_right₀ hm).1
    convert h' using 1 <;> ring
  have hMbound : ‖IM‖ ≤ CM * m := by
    have hP : 0 ≤ 1 + max C₀ 0 := by positivity
    refine (norm_integral_le_integral_norm Kmid).trans ?_
    have h := trows_integral_le hG.continuous_g.measurable hR0 (hR f φ N Kε hS t ht)
      (measurable_const.mul (trowsNear_measurable (2 * m)))
      (fun y => mul_nonneg hP (trowsNear_nonneg _ _))
      ((trowsNear_integrable (by positivity : 0 < 2 * m)).const_mul (1 + max C₀ 0))
      hmidc.norm.measurable (fun y => norm_nonneg _)
      (trows_cut_norm_le hD.ω_mem hS.kernel hε hD.profile hm) x
    change (∫ y, ‖Kmid y‖ ∂μ) ≤ R * ∫ y, (1 + max C₀ 0) * trowsNear (2 * m) y at h
    rw [integral_const_mul, trowsNear_integral (by positivity : 0 < 2 * m)] at h
    exact h.trans (le_of_eq (by dsimp [CM]; ring))
  let k := 1 - (N : ℝ)⁻¹
  have hk2 : 1 / 2 ≤ k := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 2) hN2
    dsimp [k]; linarith
  have hk : 0 < k := by linarith
  have hkinv : k⁻¹ ≤ 2 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hk2
    norm_num at h
    exact h
  have hkc : k⁻¹ = (N : ℝ) * ((N : ℝ) - 1)⁻¹ := by
    have hn0 : (N : ℝ) ≠ 0 := hNp.ne'
    have hn1 : ((N : ℝ) - 1) ≠ 0 := sub_ne_zero.mpr hN1'.ne'
    apply mul_left_cancel₀ hk.ne'
    rw [mul_inv_cancel₀ hk.ne']
    dsimp [k]
    field_simp
  have hNk : (N : ℝ)⁻¹ + ε ^ 2 ≤ 2 * m := by
    have hni : (N : ℝ)⁻¹ ≤ ε := by
      dsimp [ε, cutoffScale]
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le hN1le (by linarith [hD.β_mem.2])
    have hε1 : ε ≤ 1 := hεm.trans hm1
    nlinarith
  have hBiasK : ‖E - k • IK‖ ≤ |Bias| * (2 * m) := by
    change ‖selfField ω f t x - (1 - (N : ℝ)⁻¹) •
      (∫ y : Phase, Kε (x - y.1) ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t))‖ ≤
      |Bias| * (2 * m)
    rw [trows_mean_eq_field hG hkmeas hkcut]
    calc
      _ ≤ Bias * ((N : ℝ)⁻¹ + ε ^ 2) := hBias f φ hLS N hS.two_le Kε hS.kernel t ht x
      _ ≤ |Bias| * (2 * m) :=
        (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity)).trans
          (mul_le_mul_of_nonneg_left hNk (abs_nonneg _))
  have hFbound : ‖IK - ((N : ℝ) * ((N : ℝ) - 1)⁻¹) • E‖ ≤ 4 * |Bias| * m := by
    rw [← hkc]
    have h : IK - k⁻¹ • E = -(k⁻¹ • (E - k • IK)) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
      abel
    rw [h, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
    calc
      _ ≤ 2 * (|Bias| * (2 * m)) := mul_le_mul hkinv hBiasK (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hMean :
      smla2Mean μ (e.cPairLong N t) z = (N : ℝ)⁻¹ • (IK - IM) - ((N : ℝ) - 1)⁻¹ • E + IA := by
    have hU : Integrable (fun y => (N : ℝ)⁻¹ • (K y - Kmid y)) μ :=
      (hKi.sub hMi).smul ((N : ℝ)⁻¹)
    have hV : Integrable (fun _ : Phase => ((N : ℝ) - 1)⁻¹ • E) μ := integrable_const _
    change (∫ y, (N : ℝ)⁻¹ • (K y - Kmid y) - ((N : ℝ) - 1)⁻¹ • E + A y ∂μ) = _
    calc
      _ = (∫ y, (N : ℝ)⁻¹ • (K y - Kmid y) - ((N : ℝ) - 1)⁻¹ • E ∂μ) + IA :=
        integral_add (hU.sub hV) hAi
      _ = ((∫ y, (N : ℝ)⁻¹ • (K y - Kmid y) ∂μ) -
          (∫ _ : Phase, ((N : ℝ) - 1)⁻¹ • E ∂μ)) + IA :=
        congrArg (· + IA) (integral_sub hU hV)
      _ = _ := by
        have hKM : (∫ y, K y - Kmid y ∂μ) = IK - IM := integral_sub hKi hMi
        rw [integral_smul, hKM]
        simp
  have hfull :
      (N : ℝ) • smla2Mean μ (e.cPairLong N t) z =
        IK - ((N : ℝ) * ((N : ℝ) - 1)⁻¹) • E - IM + (N : ℝ) • IA := by
    rw [hMean, smul_add, smul_sub, smul_smul, mul_inv_cancel₀ hNp.ne', one_smul, smul_smul]
    abel
  change (N : ℝ) * ‖smla2Mean μ (e.cPairLong N t) z‖ ≤ (4 * |Bias| + CM + |CA|) * lScale N ^ σ * m
  rw [← Real.norm_of_nonneg hNp.le, ← norm_smul, hfull]
  calc
    _ ≤ (‖IK - ((N : ℝ) * ((N : ℝ) - 1)⁻¹) • E‖ + ‖IM‖) + ‖(N : ℝ) • IA‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ (4 * |Bias| * m + CM * m) + |CA| * lScale N ^ σ * m := by
      rw [norm_smul, Real.norm_of_nonneg hNp.le]
      exact add_le_add (add_le_add hFbound hMbound) hAbound
    _ ≤ _ := by
      have hC : 0 ≤ 4 * |Bias| + CM := by dsimp [CM]; positivity
      have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL hC) hm.le
      linarith

/-- Vector Gram kernel for a jointly measurable kernel with values in velocity space. -/
private noncomputable def smla2Gram (μ : Measure Phase) (D : Phase → Phase → Pos) (y y' : Phase) : ℝ :=
  ∫ z, inner ℝ (D z y) (D z y') ∂μ

set_option maxHeartbeats 550000 in
/-- GLZ estimates for a vector Gram kernel. The underlying kernel need not be symmetric:
two-sided `L¹` bounds control the Gram operator by Schur, and the column `L²` bound controls
the diagonal, pointwise and row `L²` estimates. -/
private theorem smla2_gram_glz (μ : Measure Phase) [IsProbabilityMeasure μ]
    (D : Phase → Phase → Pos) (hD : Measurable (Function.uncurry D))
    {M R Q : ℝ} (hM : ∀ z y, ‖D z y‖ ≤ M) (hR : 0 ≤ R) (hQ : 0 ≤ Q)
    (hcenter : ∀ z, ∫ y, D z y ∂μ = 0)
    (hrow : ∀ z, ∫ y, ‖D z y‖ ∂μ ≤ R)
    (hcol : ∀ y, ∫ z, ‖D z y‖ ∂μ ≤ R)
    (hcol2 : ∀ y, ∫ z, ‖D z y‖ ^ 2 ∂μ ≤ Q) :
    GLZBounds μ (smla2Gram μ D) (Real.sqrt (R ^ 2 * Q)) (R ^ 2)
      (Real.sqrt (R ^ 2 * Q)) Q ∧ ∀ y y', |smla2Gram μ D y y'| ≤ Q := by
  let G := smla2Gram μ D
  let W : Phase → Phase → ℝ := fun z y => ‖D z y‖
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0 0)
  have hDr (z : Phase) : Measurable (D z) := hD.comp (measurable_const.prodMk measurable_id)
  have hDc (y : Phase) : Measurable (fun z => D z y) :=
    hD.comp (measurable_id.prodMk measurable_const)
  have hWm : Measurable (Function.uncurry W) := hD.norm
  have hW0 (z y : Phase) : 0 ≤ W z y := norm_nonneg _
  have hWc (y : Phase) : Measurable (fun z => W z y) := (hDc y).norm
  have hGm : Measurable (Function.uncurry G) := by
    have h1 : Measurable (fun p : (Phase × Phase) × Phase => D p.2 p.1.1) :=
      hD.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
    have h2 : Measurable (fun p : (Phase × Phase) × Phase => D p.2 p.1.2) :=
      hD.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
    exact ((h1.inner (𝕜 := ℝ) h2).stronglyMeasurable.integral_prod_right').measurable
  have hGs (y y' : Phase) : G y y' = G y' y := by
    dsimp [G, smla2Gram]
    simp_rw [real_inner_comm (D _ y) (D _ y')]
  have hGr (y : Phase) : Measurable (G y) := hGm.comp (measurable_const.prodMk measurable_id)
  have hGc (y : Phase) : ∫ y', G y y' ∂μ = 0 := by
    have hi : Integrable (fun p : Phase × Phase => inner ℝ (D p.2 y) (D p.2 p.1)) (μ.prod μ) := by
      refine Integrable.of_bound (((hDc y).comp measurable_snd).inner (𝕜 := ℝ)
        (hD.comp (measurable_snd.prodMk measurable_fst))).aestronglyMeasurable (M * M)
        (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul (hM _ _) (hM _ _) (norm_nonneg _) hM0)
    change (∫ y', ∫ z, inner ℝ (D z y) (D z y') ∂μ ∂μ) = 0
    rw [integral_integral_swap hi]
    have h (z : Phase) : (∫ y', inner ℝ (D z y) (D z y') ∂μ) = 0 := by
      have hDi : Integrable (D z) μ :=
        Integrable.of_bound (hDr z).aestronglyMeasurable M (Filter.Eventually.of_forall (hM z))
      rw [integral_inner hDi, hcenter, inner_zero_right]
    simp_rw [h, integral_zero]
  have hPair (y y' : Phase) : |G y y'| ≤ ∫ z, W z y' * W z y ∂μ := by
    have hInt : Integrable (fun z => W z y' * W z y) μ := by
      refine Integrable.of_bound ((hWc y').mul (hWc y)).aestronglyMeasurable (M * M)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 _ _) (hW0 _ _))]
      exact mul_le_mul (hM _ _) (hM _ _) (hW0 _ _) hM0
    calc
      _ ≤ ∫ z, ‖inner ℝ (D z y) (D z y')‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ z, W z y' * W z y ∂μ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => norm_nonneg (inner ℝ (D z y) (D z y'))) hInt
          (Filter.Eventually.of_forall fun z => by
            change ‖inner ℝ (D z y) (D z y')‖ ≤ W z y' * W z y
            rw [Real.norm_eq_abs, mul_comm]
            exact abs_real_inner_le_norm _ _)
  have hs (y y' : Phase) : |G y y'| ≤ Q := by
    have hsquare (u : Phase) :
        Integrable (fun z => W z u ^ 2) μ := by
      refine Integrable.of_bound ((hWc u).pow_const 2).aestronglyMeasurable (M ^ 2)
        (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (hW0 _ _) (hM _ _) _
    calc
      _ ≤ ∫ z, W z y' * W z y ∂μ := hPair y y'
      _ ≤ ∫ z, (1 / 2 : ℝ) * (W z y' ^ 2 + W z y ^ 2) ∂μ :=
        integral_mono_of_nonneg
          (Filter.Eventually.of_forall fun z => mul_nonneg (hW0 _ _) (hW0 _ _))
          (((hsquare y').add (hsquare y)).const_mul _) (Filter.Eventually.of_forall fun z => by
            nlinarith [sq_nonneg (W z y' - W z y)])
      _ ≤ Q := by
        rw [integral_const_mul, integral_add (hsquare y') (hsquare y)]
        linarith [hcol2 y, hcol2 y']
  have hMix {p : Phase → ℝ} (hp : Measurable p) {B : ℝ} (hB : 0 ≤ B)
      (hp0 : ∀ z, 0 ≤ p z) (hpB : ∀ z, p z ≤ B) :
      Integrable (fun y' => ∫ z, W z y' * p z ∂μ) μ ∧
        ∫ y', ∫ z, W z y' * p z ∂μ ∂μ ≤ R * ∫ z, p z ∂μ := by
    have hi : Integrable (fun q : Phase × Phase => W q.2 q.1 * p q.2) (μ.prod μ) := by
      refine Integrable.of_bound ((hWm.comp (measurable_snd.prodMk measurable_fst)).mul
          (hp.comp measurable_snd)).aestronglyMeasurable (M * B)
        (Filter.Eventually.of_forall fun q => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hW0 _ _) (hp0 _))]
      exact mul_le_mul (hM _ _) (hpB _) (hp0 _) hM0
    refine ⟨hi.integral_prod_left, ?_⟩
    rw [integral_integral_swap hi]
    simp_rw [integral_mul_const]
    rw [← integral_const_mul]
    have hpI : Integrable p μ := Integrable.of_bound hp.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_of_nonneg (hp0 z)]
        exact hpB z)
    refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
      mul_nonneg (integral_nonneg (hW0 z)) (hp0 z)) (hpI.const_mul R)
      (Filter.Eventually.of_forall fun z => mul_le_mul_of_nonneg_right (hrow z) (hp0 z))
  have hG1 (y : Phase) : ∫ y', |G y y'| ∂μ ≤ R ^ 2 := by
    obtain ⟨hi, h⟩ := hMix (hWc y) hM0 (fun z => hW0 z y) (fun z => hM z y)
    exact (integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) hi
      (Filter.Eventually.of_forall (hPair y))).trans
      (h.trans (by rw [sq]; exact mul_le_mul_of_nonneg_left (hcol y) hR))
  have hop : opNormL2 μ G ≤ ENNReal.ofReal (R ^ 2) := by
    have hGri (y : Phase) : Integrable (G y) μ :=
      Integrable.of_bound (hGr y).aestronglyMeasurable Q
        (Filter.Eventually.of_forall fun y' => by rw [Real.norm_eq_abs]; exact hs y y')
    have hcolG (y : Phase) : ∫ y', |G y' y| ∂μ ≤ R ^ 2 := by
      simp_rw [hGs _ y]
      exact hG1 y
    have hcoli (y : Phase) : Integrable (fun y' => G y' y) μ := by
      simpa only [hGs _ y] using hGri y
    unfold opNormL2
    refine iSup₂_le fun v hv => iSup_le fun hnorm => ?_
    have h := eLpNorm_integral_operator_le_of_schur hGm hGri hcoli hG1 hcolG hv
    rw [← sq, Real.sqrt_sq (sq_nonneg R)] at h
    exact h.trans (mul_le_of_le_one_right' hnorm)
  have hG2 (y : Phase) : ∫ y', G y y' ^ 2 ∂μ ≤ R ^ 2 * Q := by
    have hi : Integrable (fun y' => |G y y'|) μ :=
      Integrable.of_bound (continuous_abs.measurable.comp (hGr y)).aestronglyMeasurable Q
        (Filter.Eventually.of_forall fun y' => by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact hs y y')
    calc
      _ ≤ ∫ y', Q * |G y y'| ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y' => sq_nonneg (G y y'))
          (hi.const_mul Q) (Filter.Eventually.of_forall fun y' => by
            calc
              G y y' ^ 2 = |G y y'| ^ 2 := (sq_abs (G y y')).symm
              _ ≤ Q * |G y y'| := by
                rw [sq]
                exact mul_le_mul_of_nonneg_right (hs y y') (abs_nonneg _))
      _ ≤ _ := by
        rw [integral_const_mul, mul_comm (R ^ 2) Q]
        exact mul_le_mul_of_nonneg_left (hG1 y) hQ
  exact ⟨pairtotal_glz_of_bounds μ G hGm hGs hGc hQ (sq_nonneg _) hG2 hs hop, hs⟩

/-- Centering an antisymmetric bounded kernel transfers row bounds to both orientations. -/
private theorem smla2_center_bounds (μ : Measure Phase) [IsProbabilityMeasure μ]
    (F : Phase → Phase → Pos) (hF : Measurable (Function.uncurry F))
    {M A B : ℝ} (hM : ∀ z y, ‖F z y‖ ≤ M) (_hA : 0 ≤ A)
    (hs : ∀ z y, F z y = -F y z)
    (hrow : ∀ z, ∫ y, ‖F z y‖ ∂μ ≤ A)
    (hrow2 : ∀ z, ∫ y, ‖F z y‖ ^ 2 ∂μ ≤ B) :
    let D : Phase → Phase → Pos := fun z y => F z y - ∫ w, F z w ∂μ
    Measurable (Function.uncurry D) ∧ (∀ z y, ‖D z y‖ ≤ M + A) ∧
    (∀ z, ∫ y, D z y ∂μ = 0) ∧ (∀ z, ∫ y, ‖D z y‖ ∂μ ≤ 2 * A) ∧
    (∀ y, ∫ z, ‖D z y‖ ∂μ ≤ 2 * A) ∧
    (∀ y, ∫ z, ‖D z y‖ ^ 2 ∂μ ≤ 2 * (B + A ^ 2)) := by
  let I : Phase → Pos := fun z => ∫ y, F z y ∂μ
  let D : Phase → Phase → Pos := fun z y => F z y - I z
  have hI : Measurable I := hF.stronglyMeasurable.integral_prod_right'.measurable
  have hDm : Measurable (Function.uncurry D) := hF.sub (hI.comp measurable_fst)
  have hFi (z : Phase) : Integrable (F z) μ :=
    Integrable.of_bound (hF.comp measurable_prodMk_left).aestronglyMeasurable M
      (Filter.Eventually.of_forall (hM z))
  have hIbd (z : Phase) : ‖I z‖ ≤ A :=
    (norm_integral_le_integral_norm _).trans (hrow z)
  have hDbd (z y : Phase) : ‖D z y‖ ≤ M + A :=
    (norm_sub_le _ _).trans (add_le_add (hM z y) (hIbd z))
  have hR (z y : Phase) : ‖D z y‖ ≤ ‖F z y‖ + A :=
    (norm_sub_le _ _).trans (add_le_add le_rfl (hIbd z))
  have hCol (y : Phase) : Integrable (fun z => F z y) μ :=
    Integrable.of_bound (hF.comp measurable_prodMk_right).aestronglyMeasurable M
      (Filter.Eventually.of_forall fun z => hM z y)
  have hsym (y z : Phase) : ‖F z y‖ = ‖F y z‖ := by rw [hs z y, norm_neg]
  refine ⟨hDm, hDbd, ?_, ?_, ?_, ?_⟩
  · intro z
    change ∫ y, F z y - I z ∂μ = 0
    rw [integral_sub (hFi z) (integrable_const _)]
    simp [I]
  · intro z
    calc
      _ ≤ ∫ y, ‖F z y‖ + A ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg (D z y))
          ((hFi z).norm.add (integrable_const A)) (Filter.Eventually.of_forall (hR z))
      _ ≤ _ := by
        rw [integral_add (hFi z).norm (integrable_const A)]
        simp only [integral_const, probReal_univ, one_smul]
        linarith [hrow z]
  · intro y
    calc
      _ ≤ ∫ z, ‖F z y‖ + A ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => norm_nonneg (D z y))
          ((hCol y).norm.add (integrable_const A)) (Filter.Eventually.of_forall fun z => hR z y)
      _ ≤ _ := by
        rw [integral_add (hCol y).norm (integrable_const A)]
        simp only [hsym y, integral_const, probReal_univ, one_smul]
        linarith [hrow y]
  · intro y
    have hsq : Integrable (fun z => ‖F z y‖ ^ 2) μ := by
      refine Integrable.of_bound ((hF.comp measurable_prodMk_right).norm.pow_const 2).aestronglyMeasurable
        (M ^ 2) (Filter.Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hM z y) 2
    calc
      _ ≤ ∫ z, 2 * (‖F z y‖ ^ 2 + A ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun z => sq_nonneg ‖D z y‖)
          ((hsq.add (integrable_const (A ^ 2))).const_mul 2)
          (Filter.Eventually.of_forall fun z => (pow_le_pow_left₀ (norm_nonneg _) (hR z y) 2).trans
            (by nlinarith [sq_nonneg (‖F z y‖ - A)]))
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hsq (integrable_const (A ^ 2))]
        simp only [hsym y, integral_const, probReal_univ, one_smul]
        linarith [hrow2 y]

/-- Pre-centering velocity coefficient, with the term independent of the second point dropped. -/
private noncomputable def smla2Raw (e : PairEnv) (N : ℕ) (t : ℝ) (z y : Phase) : Pos :=
  (e.Kε (z.1 - y.1) - e.Kmid N (z.1 - y.1)) + (N : ℝ) • e.Aik N t z y

set_option maxHeartbeats 550000 in
private theorem smla2_raw_rows : PairDet fun N δ P e t =>
    0 ≤ P ∧ IsProbabilityMeasure (e.mu t) ∧ Measurable (Function.uncurry (smla2Raw e N t)) ∧
    (∃ M : ℝ, ∀ z y, ‖smla2Raw e N t z y‖ ≤ M) ∧
    (∀ z y, smla2Raw e N t z y = -smla2Raw e N t y z) ∧
    ∀ z, (∫ y, ‖smla2Raw e N t z y‖ ∂(e.mu t)) ≤ P * lScale N ^ δ ∧
      (∫ y, ‖smla2Raw e N t z y‖ ^ 2 ∂(e.mu t)) ≤ P * lScale N ^ δ / mLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD δ hδ
  let hLD : LongData ω T β c κ W n fin ϕ Cg :=
    ⟨hD.ω_mem, hD.T_pos, hD.β_mem, hD.c_pos, hD.κ_mem, hD.datum, hD.mollifier, hD.moll_const⟩
  let Cb := 8 * max 1 |C₀|
  have hCb : 0 < Cb := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 8)
    (le_mul_of_one_le_right (by norm_num) (le_max_left _ _))
  obtain ⟨CA, NA, hbj1⟩ := bjR_row_one 4 (by norm_num) ω T β c κ W n fin ϕ Cg
    hLD χ hD.profile Cb hCb δ hδ
  obtain ⟨CB, NB, hbj2⟩ := bjR_row_two_B 4 ω T β c κ W n fin ϕ Cg
    hLD χ hD.profile Cb hCb δ hδ
  obtain ⟨_, K, -, -, _, henv⟩ := capEnv_facts hD
  obtain ⟨P₀, hP₀, hKrow⟩ := pairtotal_kernel_rows (by linarith [hD.datum.n_gt] : 3 < n) (K := K)
  refine ⟨2 * (P₀ + |CA| + |CB|), max NA NB, ?_⟩
  intro f φ N Kε hS hN t ht
  have hLS : LongSolution ω T β c fin f φ := ⟨hS.sol, hS.init, hS.disp, hS.char⟩
  let g := referenceDensity ϕ Cg W fin φ N
  let e : PairEnv := ⟨ω, β, κ, χ, f, g, φ, Kε⟩
  let μ := e.mu t
  let ε := cutoffScale β N
  let m := mLong β κ N
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨hε, hεm, hm, hm1⟩ := bjR_scales hD.β_mem hD.κ_mem hN1
  have hL : 1 ≤ lScale N ^ δ := Real.one_le_rpow (lScale_one_le hN1) hδ.le
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨-, henvbd, -, henvc, henvp, henvprob, -⟩ := henv f φ N Kε hS
  have : IsProbabilityMeasure μ := henvprob t ht'
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  have hφ := hS.char.continuous hω hS.sol
  let Q : Pos → Pos := fun x => Kε x - e.Kmid N x
  let A : Phase → Phase → Pos := e.Aik N t
  have hmidc : Continuous (e.Kmid N) := by
    change Continuous (fun x : Pos => χ (‖x‖ / m) • Kε x)
    exact (hD.profile.contDiff.continuous.comp (continuous_norm.div_const m)).smul hS.kernel.continuous
  have hQm : Measurable Q := (hS.kernel.continuous.sub hmidc).measurable
  have hQ0 (x : Pos) (hx : ‖x‖ ≤ m) : Q x = 0 := by
    change Kε x - χ (‖x‖ / m) • Kε x = 0
    rw [hD.profile.eq_one _ ((div_le_one hm).2 hx), one_smul, sub_self]
  have hQ1 (x : Pos) (hx : m < ‖x‖) : ‖Q x‖ ≤ 1 * (‖x‖ ^ 2)⁻¹ := by
    rw [one_mul]
    have h := (yrows_kdiff_le hD.ω_mem hS.kernel hD.profile hm hεm x).1
    rwa [Real.rpow_neg (norm_nonneg x), Real.rpow_two] at h
  have hQb (x : Pos) : ‖Q x‖ ≤ (m ^ 2)⁻¹ :=
    (yrows_kdiff_le hD.ω_mem hS.kernel hD.profile hm hεm x).2
  have hAm : Measurable (Function.uncurry A) :=
    clr_measurable_aPair_pair e.ctx hφ t hm.le hD.profile.contDiff.continuous hS.kernel.continuous N
  have hF : Measurable (Function.uncurry (smla2Raw e N t)) :=
    (hQm.comp (measurable_fst.fst.sub measurable_snd.fst)).add (hAm.const_smul (N : ℝ))
  have hmidodd (x : Pos) : e.Kmid N (-x) = -e.Kmid N x := by
    change χ (‖-x‖ / m) • Kε (-x) = -(χ (‖x‖ / m) • Kε x)
    rw [norm_neg, hS.kernel.odd, smul_neg]
  have hQodd (x : Pos) : Q (-x) = -Q x := by
    change Kε (-x) - e.Kmid N (-x) = -(Kε x - e.Kmid N x)
    rw [hS.kernel.odd, hmidodd]
    abel
  have hAodd (z y : Phase) : A z y = -A y z := by
    have hr (s : ℝ) : e.sctx.relPos t (-s) z y = -e.sctx.relPos t (-s) y z := by
      unfold AvgCtx.relPos
      abel
    change ((N : ℝ) * m)⁻¹ • (∫ s in (0 : ℝ)..m,
      e.sctx.shiftK Kε m (e.sctx.relPos t (-s) z y)) = -(((N : ℝ) * m)⁻¹ • (∫ s in (0 : ℝ)..m,
      e.sctx.shiftK Kε m (e.sctx.relPos t (-s) y z)))
    simp_rw [hr, show ∀ x : Pos, e.sctx.shiftK Kε m (-x) = -e.sctx.shiftK Kε m x from hmidodd]
    rw [intervalIntegral.integral_neg, smul_neg]
  have hFodd (z y : Phase) : smla2Raw e N t z y = -smla2Raw e N t y z := by
    change Q (z.1 - y.1) + (N : ℝ) • A z y = -(Q (y.1 - z.1) + (N : ℝ) • A y z)
    rw [hAodd z y, show z.1 - y.1 = -(y.1 - z.1) by abel, hQodd, smul_neg, neg_add]
  let Kcut := (|C₀| + 1) / ε ^ 2
  have hku (x : Pos) : ‖Kε x‖ ≤ Kcut :=
    (cap_cutoffKernel_norm_le hD.ω_mem hε hS.kernel x).trans
      (div_le_div_of_nonneg_left (by positivity) (by positivity) (by gcongr; exact le_max_right _ _))
  have hmidb (x : Pos) : ‖e.Kmid N x‖ ≤ Kcut := by
    change ‖χ (‖x‖ / m) • Kε x‖ ≤ Kcut
    rw [norm_smul, Real.norm_of_nonneg (hD.profile.zero_le _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hD.profile.le_one _)).trans (hku x)
  let Amax := |((N : ℝ) * m)⁻¹| * (Kcut * m)
  have hAb (z y : Phase) : ‖A z y‖ ≤ Amax := by
    change ‖((N : ℝ) * m)⁻¹ • ∫ r in (0 : ℝ)..m,
      e.sctx.shiftK Kε m (e.sctx.relPos t (-r) z y)‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    have hi := intervalIntegral.norm_integral_le_of_norm_le_const
      (a := (0 : ℝ)) (b := m) (C := Kcut)
      (f := fun r => e.sctx.shiftK Kε m (e.sctx.relPos t (-r) z y))
      (fun r _ => hmidb (e.sctx.relPos t (-r) z y))
    simp only [sub_zero] at hi
    rw [abs_of_pos (show 0 < m from hm)] at hi
    exact hi
  refine ⟨by positivity, ‹IsProbabilityMeasure μ›, hF,
    ⟨(m ^ 2)⁻¹ + (N : ℝ) * Amax, fun z y => ?_⟩, hFodd, ?_⟩
  · exact (norm_add_le _ _).trans (add_le_add (hQb _) (by
      rw [norm_smul, Real.norm_of_nonneg hNp.le]
      exact mul_le_mul_of_nonneg_left (hAb z y) hNp.le))
  intro z
  have hQrow := hKrow g t ((henvc t ht').continuous) (fun u => (henvp t ht' u).le)
    (henvbd t ht') ‹IsProbabilityMeasure μ› Q m 1 hm hm1 (by norm_num) hQm hQ0 hQ1 z.1
  have hAi : Integrable (A z) μ :=
    Integrable.of_bound (hAm.comp measurable_prodMk_left).aestronglyMeasurable Amax
      (Filter.Eventually.of_forall (hAb z))
  have hQi : Integrable (fun y => Q (z.1 - y.1)) μ :=
    Integrable.of_bound (hQm.comp (measurable_const.sub measurable_fst)).aestronglyMeasurable
      ((m ^ 2)⁻¹) (Filter.Eventually.of_forall fun y => hQb _)
  have hApoint (y : Phase) : m * ‖A z y‖ ≤ e.Bik Cb N t z y := by
    have hrel := hS.relPos_continuous e rfl t z y
    have hw : |ω| ≤ 1 := by rcases hω with hw | hw <;> simp [hw]
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans
      (dPair_aPair_le (c := e.sctx) hD.profile hS.kernel hw hε hm N t z y
        (hrel.comp continuous_neg))
  have hAEnn : ENNReal.ofReal ((N : ℝ) * (m * ∫ y, ‖A z y‖ ∂μ)) ≤
      ENNReal.ofReal (|CA| * lScale N ^ δ * m ^ 2) := by
    rw [ENNReal.ofReal_mul hNp.le, ENNReal.ofReal_natCast, ← integral_const_mul,
      ofReal_integral_eq_lintegral_ofReal (hAi.norm.const_mul m)
        (Filter.Eventually.of_forall fun y => mul_nonneg hm.le (norm_nonneg _))]
    calc
      _ ≤ (N : ℝ≥0∞) * ∫⁻ y, ‖e.Bik Cb N t z y + e.Jik Cb N t z y‖ₑ ∂μ := by
        gcongr with y
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (((hApoint y).trans
          (le_add_of_nonneg_right (AvgCtx.jPair_nonneg _ hCb.le hε.le _ hm.le _ _ _))).trans
            (Real.le_norm_self _))
      _ ≤ ENNReal.ofReal (CA * lScale N ^ δ * m ^ 2) :=
        hbj1 f φ hLS N ((le_max_left _ _).trans hN) t ht z
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (sq_nonneg _))
  have hA1 : (N : ℝ) * (∫ y, ‖A z y‖ ∂μ) ≤ |CA| * lScale N ^ δ * m := by
    apply (mul_le_mul_iff_right₀ (show 0 < m from hm)).1
    have h := (ENNReal.ofReal_le_ofReal_iff
      (show 0 ≤ |CA| * lScale N ^ δ * m ^ 2 by
        exact mul_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans hL)) (sq_nonneg _))).1 hAEnn
    convert h using 1 <;> ring
  have hhBj : ENNReal.ofReal (N : ℝ) ^ 2 * eLpNorm (fun y => e.Bik Cb N t z y) 2 μ ^ 2 ≤
      ENNReal.ofReal (|CB| * lScale N ^ δ * m) := by
    rw [ENNReal.ofReal_natCast]
    exact (hbj2 f φ hLS N ((le_max_right _ _).trans hN) t ht z).trans
      (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_abs_self CB) (zero_le_one.trans hL)) hm.le))
  have hBm : Measurable (fun y => e.Bik Cb N t z y) := by
    change Measurable (fun y => e.sctx.bPair Cb ε N m t z y)
    simp_rw [e.sctx.bPair_symm Cb ε N m t z]
    exact e.sctx.measurable_bPair hφ Cb ε N (m := m) hm.le t z
  have hAsq : Integrable (fun y => (m * ‖A z y‖) ^ 2) μ := by
    refine Integrable.of_bound ((measurable_const.mul (hAm.comp measurable_prodMk_left).norm).pow_const 2).aestronglyMeasurable
      ((m * Amax) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (mul_nonneg hm.le (norm_nonneg _))
      (mul_le_mul_of_nonneg_left (hAb z y) hm.le) 2
  have hA2 : (N : ℝ) ^ 2 * (∫ y, ‖A z y‖ ^ 2 ∂μ) ≤ |CB| * lScale N ^ δ / m := by
    have hscale : 0 ≤ |CB| * lScale N ^ δ * m :=
      mul_nonneg (mul_nonneg (abs_nonneg _) (zero_le_one.trans hL)) hm.le
    have huF (y : Phase) : |m * ‖A z y‖| ≤ |e.Bik Cb N t z y| := by
      rw [abs_of_nonneg (mul_nonneg hm.le (norm_nonneg _))]
      exact (hApoint y).trans (le_abs_self _)
    have h := pairtotal_mul_integral_sq_le (μ := μ) hAsq hBm.aestronglyMeasurable
      huF hNp.le hscale hhBj
    have hh : (∫ y, (m * ‖A z y‖) ^ 2 ∂μ) = m ^ 2 * ∫ y, ‖A z y‖ ^ 2 ∂μ := by
      simp_rw [mul_pow]
      exact integral_const_mul _ _
    rw [hh] at h
    apply (le_div_iff₀ (show 0 < m from hm)).2
    apply (mul_le_mul_iff_right₀ (show 0 < m from hm)).1
    convert h using 1 <;> ring
  let L := lScale N ^ δ
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hAin : Integrable (fun y => (N : ℝ) * ‖A z y‖) μ := hAi.norm.const_mul _
  have hQsq : Integrable (fun y => ‖Q (z.1 - y.1)‖ ^ 2) μ := by
    refine Integrable.of_bound ((hQm.comp (measurable_const.sub measurable_fst)).norm.pow_const 2).aestronglyMeasurable
      (((m ^ 2)⁻¹) ^ 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hQb _) 2
  have hAA : Integrable (fun y => ‖A z y‖ ^ 2) μ := by
    refine Integrable.of_bound ((hAm.comp measurable_prodMk_left).norm.pow_const 2).aestronglyMeasurable
      (Amax ^ 2) (Filter.Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hAb z y) 2
  have hpt (y : Phase) : ‖smla2Raw e N t z y‖ ≤ ‖Q (z.1 - y.1)‖ + (N : ℝ) * ‖A z y‖ := by
    change ‖Q (z.1 - y.1) + (N : ℝ) • A z y‖ ≤ _
    exact (norm_add_le _ _).trans (by rw [norm_smul, Real.norm_of_nonneg hNp.le])
  constructor
  · calc
      _ ≤ ∫ y, ‖Q (z.1 - y.1)‖ + (N : ℝ) * ‖A z y‖ ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => norm_nonneg (smla2Raw e N t z y))
          (hQi.norm.add hAin) (Filter.Eventually.of_forall hpt)
      _ ≤ _ := by
        rw [integral_add hQi.norm hAin, integral_const_mul]
        have hK : ∫ y, ‖Q (z.1 - y.1)‖ ∂μ ≤ P₀ * L :=
          (show (∫ y, ‖Q (z.1 - y.1)‖ ∂μ) ≤ P₀ from by
            change (∫ y, ‖Q (z.1 - y.1)‖ ∂vlasovMeasure g t) ≤ P₀
            simpa only [one_mul] using hQrow.1).trans (le_mul_of_one_le_right hP₀ hL)
        have hA : (N : ℝ) * (∫ y, ‖A z y‖ ∂μ) ≤ |CA| * L :=
          hA1.trans (mul_le_of_le_one_right (by positivity) hm1)
        nlinarith [mul_nonneg hP₀ hL0, mul_nonneg (abs_nonneg CA) hL0,
          mul_nonneg (abs_nonneg CB) hL0]
  · have hbPt (y : Phase) : ‖smla2Raw e N t z y‖ ^ 2 ≤
        2 * (‖Q (z.1 - y.1)‖ ^ 2 + (N : ℝ) ^ 2 * ‖A z y‖ ^ 2) := by
      have hh := pow_le_pow_left₀ (norm_nonneg _) (hpt y) 2
      nlinarith [sq_nonneg (‖Q (z.1 - y.1)‖ - (N : ℝ) * ‖A z y‖)]
    calc
      _ ≤ ∫ y, 2 * (‖Q (z.1 - y.1)‖ ^ 2 + (N : ℝ) ^ 2 * ‖A z y‖ ^ 2) ∂μ :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => sq_nonneg ‖smla2Raw e N t z y‖)
          ((hQsq.add (hAA.const_mul ((N : ℝ) ^ 2))).const_mul 2)
          (Filter.Eventually.of_forall hbPt)
      _ ≤ _ := by
        rw [integral_const_mul, integral_add hQsq (hAA.const_mul ((N : ℝ) ^ 2)), integral_const_mul]
        have hK : ∫ y, ‖Q (z.1 - y.1)‖ ^ 2 ∂μ ≤ P₀ * L / m :=
          (show (∫ y, ‖Q (z.1 - y.1)‖ ^ 2 ∂μ) ≤ P₀ / m from by
            change (∫ y, ‖Q (z.1 - y.1)‖ ^ 2 ∂vlasovMeasure g t) ≤ P₀ / m
            simpa only [one_pow, one_mul] using hQrow.2).trans
            (div_le_div_of_nonneg_right (le_mul_of_one_le_right hP₀ hL) hm.le)
        calc
          _ ≤ 2 * (P₀ * L / m + |CB| * L / m) := by gcongr
          _ ≤ _ := by
            change 2 * (P₀ * L / m + |CB| * L / m) ≤ 2 * (P₀ + |CA| + |CB|) * L / m
            apply (le_div_iff₀ (show 0 < m from hm)).2
            have hh : 2 * (P₀ * L / m + |CB| * L / m) * m = 2 * (P₀ * L + |CB| * L) := by
              field_simp [show m ≠ 0 from hm.ne']
            rw [hh]
            nlinarith [mul_nonneg (abs_nonneg CA) hL0]

set_option maxHeartbeats 550000 in
/-- **The `eq:glz` data of `H_1`** (leaf; rev3 L1388-1393): `H_1` is measurable, symmetric,
centred, with `‖H_1‖_{L²(μ⊗μ)}, ‖H_1‖_{row,2} ≼ (1/m)^{1/2}`, `‖H_1‖_{op} ≼ 1` and
`sup |H_1| ≼ 1/m`.  Informal proof: `D_1(z, y) = N (C(z, y) - c̄(z))`; the `E_t` term of
`N C` does not depend on `y` and cancels, so `D_1(z, y) = (K_ε - K^m)(x - y_x) + N A(z, y)` minus
its `y`-mean, which is bounded by `≼ 1` (`ρ_{g_t}` bounded and integrable, `eq:bj` for `A`).
Row `L¹` norms of `D_1` in both orientations are `≼ 1` (same bounds), so `‖D_1‖_{op} ≼ 1`
(Schur, `smla_schur`); `∫ |D_1(z, y)|² dμ_t(z) ≼ 1/m` (`|K_ε - K^m|²(x) ≼ |x|^{-4} 1_{|x| ≥ m}`
integrated against `ρ_{g_t} ≤ C`, and `N² ∫ |A(·, y)|² ≼ 1/m` by `eq:bj`).  Then
`H_1 = D_1^* D_1` is symmetric, centred (`∫ D_1(z, y') dμ(y') = 0`, Fubini), measurable (parametric
integral), `|H_1(y, y')| ≤ sup_y ∫ |D_1(·, y)|² ≼ 1/m` (Cauchy-Schwarz),
`‖H_1(y, ·)‖_{L²} ≤ ‖D_1‖_{op} ‖D_1(·, y)‖_{L²} ≼ (1/m)^{1/2}`, `‖H_1‖_{op} ≤ ‖D_1‖_{op}² ≼ 1`,
`‖H_1‖_{L²(μ⊗μ)} ≤ ‖H_1‖_{row,2}`.  Risk H. -/
theorem smla2_vel_H1 : PairDet fun N σ C e t => 0 ≤ C ∧
    GLZBounds (e.mu t) (smla2H1 (e.mu t) (e.cPairLong N t) N)
      (Real.sqrt (C * lScale N ^ σ / mLong e.β e.κ N)) (C * lScale N ^ σ)
      (Real.sqrt (C * lScale N ^ σ / mLong e.β e.κ N)) (C * lScale N ^ σ / mLong e.β e.κ N) ∧
    ∀ y y' : Phase, |smla2H1 (e.mu t) (e.cPairLong N t) N y y'| ≤
      C * lScale N ^ σ / mLong e.β e.κ N := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  let δ := σ / 4
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨P, N₁, hr⟩ := smla2_raw_rows ω T β c C₀ κ χ W n fin ϕ Cg hD δ hδ
  obtain ⟨_, N₂, hc⟩ := smla2_vel_kernel ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ
  let U := 2 * (|P| + P ^ 2)
  let C := U + 4 * P ^ 2 + 4 * P ^ 2 * U
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨C, max N₁ N₂, ?_⟩
  intro f φ N Kε hS hN t ht
  let e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩
  let μ := e.mu t
  let F : Phase → Phase → Pos := smla2Raw e N t
  let D : Phase → Phase → Pos := fun z y => F z y - ∫ w, F z w ∂μ
  let m := mLong β κ N
  let L := lScale N ^ δ
  obtain ⟨hP, hprob, hFm, ⟨M, hM⟩, hFs, hFr⟩ :=
    hr f φ N Kε hS ((le_max_left _ _).trans hN) t ht
  have : IsProbabilityMeasure μ := hprob
  have hN1 : 1 ≤ N := by have := hS.two_le; omega
  have hNp : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  obtain ⟨-, -, hm, hm1⟩ := bjR_scales hD.β_mem hD.κ_mem hN1
  have hL : 1 ≤ L := Real.one_le_rpow (lScale_one_le hN1) hδ.le
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  have hLσ : lScale N ^ σ = L ^ 4 := by
    dsimp [L, δ]
    rw [← Real.rpow_mul_natCast (zero_le_one.trans (lScale_one_le hN1) : 0 ≤ lScale N)]
    congr 1
    push_cast
    ring
  obtain ⟨hDm, hDb, hDc, hDr, hDcol, hDsq⟩ :=
    smla2_center_bounds μ F hFm hM (show 0 ≤ P * L by positivity) hFs
      (fun z => (hFr z).1) (fun z => (hFr z).2)
  have hR : 0 ≤ 2 * (P * L) := by positivity
  have hQ : 0 ≤ 2 * (P * L / m + (P * L) ^ 2) := by positivity
  obtain ⟨hG, hGpt⟩ := smla2_gram_glz μ D hDm hDb hR hQ hDc hDr hDcol hDsq
  have hDdef (z y : Phase) :
      D z y = (N : ℝ) • (e.cPairLong N t z y - smla2Mean μ (e.cPairLong N t) z) := by
    let V : Pos := (((N : ℝ) - 1)⁻¹) • (selfField ω f t z.1)
    have hFdef (w : Phase) : F z w = (N : ℝ) • (e.cPairLong N t z w + V) := by
      change ((Kε (z.1 - w.1) - e.Kmid N (z.1 - w.1)) + (N : ℝ) • e.Aik N t z w) =
        (N : ℝ) • (((N : ℝ)⁻¹ • (Kε (z.1 - w.1) - e.Kmid N (z.1 - w.1))) - V +
          e.Aik N t z w + V)
      rw [show ∀ a b : Pos, a - V + b + V = a + b by intro a b; abel,
        smul_add, smul_inv_smul₀ hNp.ne']
    have hci : Integrable (e.cPairLong N t z) μ :=
      (hc f φ N Kε hS ((le_max_right _ _).trans hN) t ht).2.2 z
    change F z y - (∫ w, F z w ∂μ) = _
    simp_rw [hFdef]
    rw [integral_smul, integral_add hci (integrable_const V)]
    simp only [integral_const, probReal_univ, one_smul, smla2Mean, ← smul_sub]
    congr 1
    abel
  have hEq : smla2H1 μ (e.cPairLong N t) N = smla2Gram μ D := by
    funext y y'
    unfold smla2H1 smla2Gram
    simp_rw [hDdef, real_inner_smul_left, real_inner_smul_right]
    simp_rw [← mul_assoc, ← sq, integral_const_mul]
  have hL2 : L ^ 2 ≤ L ^ 4 := by
    have hL2' : 1 ≤ L ^ 2 := one_le_pow₀ hL
    calc
      _ ≤ L ^ 2 * L ^ 2 := le_mul_of_one_le_right (by positivity) hL2'
      _ = _ := by ring
  have hLm : L ≤ L ^ 2 := by rw [sq]; exact le_mul_of_one_le_right hL0 hL
  have hQL : 2 * (P * L / m + (P * L) ^ 2) ≤ U * L ^ 2 / m := by
    have hPL : P * L ≤ |P| * L ^ 2 :=
      (mul_le_mul_of_nonneg_right (le_abs_self P) hL0).trans
        (mul_le_mul_of_nonneg_left hLm (abs_nonneg _))
    have hPm : (P * L) ^ 2 * m ≤ P ^ 2 * L ^ 2 := by
      rw [← mul_pow]
      exact mul_le_of_le_one_right (sq_nonneg _) hm1
    have hh := add_le_add hPL hPm
    apply (le_div_iff₀ (show 0 < m from hm)).2
    rw [mul_add, add_mul, mul_assoc, div_mul_cancel₀ _ (show m ≠ 0 from hm.ne')]
    dsimp [U]
    nlinarith
  have hCQ : U ≤ C := by dsimp [C]; nlinarith [sq_nonneg P, mul_nonneg (sq_nonneg P) hU]
  have hCR : 4 * P ^ 2 ≤ C := by dsimp [C]; nlinarith [mul_nonneg (sq_nonneg P) hU]
  have hCG : 4 * P ^ 2 * U ≤ C := by dsimp [C]; nlinarith [sq_nonneg P]
  have hQ' : 2 * (P * L / m + (P * L) ^ 2) ≤ C * lScale N ^ σ / m := by
    rw [hLσ]
    exact hQL.trans (div_le_div_of_nonneg_right
      (mul_le_mul hCQ hL2 (sq_nonneg _) hC) hm.le)
  have hR' : (2 * (P * L)) ^ 2 ≤ C * lScale N ^ σ := by
    rw [hLσ, show (2 * (P * L)) ^ 2 = 4 * P ^ 2 * L ^ 2 by ring]
    exact mul_le_mul hCR hL2 (sq_nonneg _) hC
  have hRQ' : (2 * (P * L)) ^ 2 * (2 * (P * L / m + (P * L) ^ 2)) ≤
      C * lScale N ^ σ / m := by
    rw [hLσ]
    calc
      _ ≤ (2 * (P * L)) ^ 2 * (U * L ^ 2 / m) := mul_le_mul_of_nonneg_left hQL (sq_nonneg _)
      _ = (4 * P ^ 2 * U) * L ^ 4 / m := by ring
      _ ≤ _ := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right hCG (by positivity)) hm.le
  refine ⟨hC, ?_, ?_⟩
  · change GLZBounds μ (smla2H1 μ (e.cPairLong N t) N) (Real.sqrt (C * lScale N ^ σ / m))
      (C * lScale N ^ σ) (Real.sqrt (C * lScale N ^ σ / m)) (C * lScale N ^ σ / m)
    rw [hEq]
    obtain ⟨hgm, hgs, hgc, -, -, -, -, hga, hgb, hgr, hgd⟩ := hG
    have hsq := ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt hRQ')
    have hn1 : 0 ≤ C * lScale N ^ σ :=
      mul_nonneg hC (Real.rpow_nonneg (zero_le_one.trans (lScale_one_le hN1)) _)
    exact ⟨hgm, hgs, hgc, Real.sqrt_nonneg _, hn1, Real.sqrt_nonneg _, div_nonneg hn1 hm.le,
      hga.trans hsq, hgb.trans (ENNReal.ofReal_le_ofReal hR'), hgr.trans hsq,
      hgd.trans (ENNReal.ofReal_le_ofReal hQ')⟩
  · intro y y'
    change |smla2H1 μ (e.cPairLong N t) N y y'| ≤ _
    rw [hEq]
    exact (hGpt y y').trans hQ'


/-! ### Numerics -/

/-- `e_0 ≥ 14` for `β ∈ [1/2, 14/25]` (`N m³ ≤ 1`; equality at `y = 7/3`). -/
theorem smla2_eZero_ge (β : ℝ) : 14 ≤ eZero β := by
  have h1 : 21 - 3 * aStar β / 2 ≤ eZero β := le_max_left _ _
  have h2 : (21 + 3 * yExp β) / 2 ≤ eZero β := le_max_right _ _
  have has : aStar β = (42 + 4 * yExp β) / 11 := rfl
  rcases le_total (yExp β) (7 / 3) with h | h
  · rw [has] at h1; linarith
  · linarith

/-- **Numerics of the velocity mean square** (`q = L^{a+2κ}`): for `N` large, `2 ≤ q`,
`2 p L^{κ/8} ≤ q`, `q m ≤ 1`, `(q³ m)² ≤ N`, `q⁴ ≤ N`, `N m³ ≤ 1`. -/
theorem smla2_vel_num {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (hκ : 0 < κ)
    (hκ1 : κ ≤ 1 / 100) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 1 ≤ N ∧
      2 ≤ lScale N ^ (aExp β κ + 2 * κ) ∧
      2 * (pLong β κ N * lScale N ^ (κ / 8)) ≤ lScale N ^ (aExp β κ + 2 * κ) ∧
      lScale N ^ (aExp β κ + 2 * κ) * mLong β κ N ≤ 1 ∧
      ((lScale N ^ (aExp β κ + 2 * κ)) ^ 3 * mLong β κ N) ^ 2 ≤ N ∧
      (lScale N ^ (aExp β κ + 2 * κ)) ^ 4 ≤ N ∧
      (N : ℝ) * mLong β κ N ^ 3 ≤ 1 := by
  obtain ⟨ha1, ha2⟩ := aZero_bounds hβ
  have he := smla2_eZero_ge β
  have hapos : 0 < aExp β κ + 2 * κ := by unfold aExp; linarith
  obtain ⟨N₁, hN₁⟩ := eventually_le_lScale_rpow 2 hapos
  obtain ⟨N₂, hN₂⟩ := eventually_mul_lScale_rpow_le 2
    (show aExp β κ + κ / 8 < aExp β κ + 2 * κ by linarith)
  refine ⟨max (max N₁ N₂) 1, fun N hN => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1', hN2'⟩, hN1⟩ := hN
  have hL1 : 1 ≤ lScale N := lScale_one_le hN1
  have hL0 : 0 < lScale N := by linarith
  set L := lScale N with hLdef
  set q := L ^ (aExp β κ + 2 * κ) with hq
  have hm : mLong β κ N = L ^ (-eExp β κ) := rfl
  have hNL : (N : ℝ) = L ^ (42 : ℝ) := (pairtotal_scales β κ hN1).2.2.1
  have hpow : ∀ (x : ℝ) (k : ℕ), (L ^ x) ^ k = L ^ (x * k) := fun x k => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have he' : eExp β κ = eZero β + 12 * κ := rfl
  have ha' : aExp β κ = aZero β + 10 * κ := rfl
  refine ⟨hN1, hN₁ N hN1', ?_, ?_, ?_, ?_, ?_⟩
  · have h := hN₂ N hN2'
    rw [pLong, ← Real.rpow_add hL0]
    exact h
  · rw [hq, hm, ← Real.rpow_add hL0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by rw [ha', he']; linarith)
  · rw [hNL, hq, hm, hpow, ← Real.rpow_add hL0, hpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; rw [ha', he']; nlinarith)
  · rw [hNL, hq, hpow]
    exact Real.rpow_le_rpow_of_exponent_le hL1 (by push_cast; rw [ha']; linarith)
  · rw [hNL, hm, hpow, ← Real.rpow_add hL0]
    exact Real.rpow_le_one_of_one_le_of_nonpos hL1 (by push_cast; rw [he']; linarith)

/-- The four conditions of `eq:glz` (`smla2_glz_sub`) for `H_1` at the level
`u = 4 e C_g (C_b + 1) Λ/m`, from `q m ≤ 1`, `q³ m ≤ n`, `q² ≤ n`. -/
theorem smla2_glz_conds {E Cg Cb Λ m q n : ℝ} (hE : 0 < E) (hCg : 0 < Cg) (hCb : 0 ≤ Cb)
    (hΛ : 1 ≤ Λ) (hm : 0 < m) (hq : 0 ≤ q) (h1 : q * m ≤ 1) (h3 : q ^ 3 * m ≤ n)
    (h2 : q ^ 2 ≤ n) :
    16 * E ^ 2 * Cg ^ 2 * q * Real.sqrt (Cb * Λ / m) ^ 2 ≤
        (4 * E * Cg * (Cb + 1) * Λ / m) ^ 2 ∧
      4 * E * Cg * q * (Cb * Λ) ≤ 4 * E * Cg * (Cb + 1) * Λ / m ∧
      16 * E ^ 2 * Cg ^ 2 * q ^ 3 * Real.sqrt (Cb * Λ / m) ^ 2 ≤
        n * (4 * E * Cg * (Cb + 1) * Λ / m) ^ 2 ∧
      4 * E * Cg * q ^ 2 * (Cb * Λ / m) ≤ n * (4 * E * Cg * (Cb + 1) * Λ / m) := by
  have hΛ0 : 0 < Λ := by linarith
  have hs : Real.sqrt (Cb * Λ / m) ^ 2 = Cb * Λ / m := Real.sq_sqrt (by positivity)
  rw [hs]
  set A := 4 * E * Cg with hA
  have hA0 : 0 < A := by positivity
  have hCb1 : Cb ≤ (Cb + 1) ^ 2 := by nlinarith
  have hΛ2 : Λ ≤ Λ ^ 2 := by nlinarith
  have hCbΛ : Cb * Λ ≤ (Cb + 1) ^ 2 * Λ ^ 2 :=
    mul_le_mul hCb1 hΛ2 hΛ0.le (sq_nonneg _)
  have hCbΛ' : Cb * Λ ≤ (Cb + 1) * Λ := mul_le_mul_of_nonneg_right (by linarith) hΛ0.le
  have hq3 : 0 ≤ q ^ 3 := by positivity
  have hn : 0 ≤ n := le_trans (by positivity) h2
  have e16 : 16 * E ^ 2 * Cg ^ 2 = A ^ 2 := by rw [hA]; ring
  have hm2 : 0 < m ^ 2 := by positivity
  have hr : (A * (Cb + 1) * Λ / m) ^ 2 = (A * (Cb + 1) * Λ) ^ 2 / m ^ 2 := div_pow _ _ _
  rw [e16]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hl : A ^ 2 * q * (Cb * Λ / m) = A ^ 2 * (q * m) * (Cb * Λ) / m ^ 2 := by
      field_simp
    rw [hl, hr, div_le_div_iff_of_pos_right hm2]
    calc A ^ 2 * (q * m) * (Cb * Λ) ≤ A ^ 2 * 1 * (Cb * Λ) := by gcongr
      _ ≤ A ^ 2 * 1 * ((Cb + 1) ^ 2 * Λ ^ 2) := by gcongr
      _ = (A * (Cb + 1) * Λ) ^ 2 := by ring
  · have hl : A * q * (Cb * Λ) = A * (q * m) * (Cb * Λ) / m := by field_simp
    have hr' : A * (Cb + 1) * Λ / m = A * ((Cb + 1) * Λ) / m := by ring
    rw [hl, hr', div_le_div_iff_of_pos_right hm]
    calc A * (q * m) * (Cb * Λ) ≤ A * 1 * (Cb * Λ) := by gcongr
      _ ≤ A * ((Cb + 1) * Λ) := by rw [mul_one]; gcongr
  · have hl : A ^ 2 * q ^ 3 * (Cb * Λ / m) = A ^ 2 * (q ^ 3 * m) * (Cb * Λ) / m ^ 2 := by
      field_simp
    have hr' : n * (A * (Cb + 1) * Λ / m) ^ 2 = n * (A * (Cb + 1) * Λ) ^ 2 / m ^ 2 := by
      rw [hr, mul_div_assoc]
    rw [hl, hr', div_le_div_iff_of_pos_right hm2]
    calc A ^ 2 * (q ^ 3 * m) * (Cb * Λ) ≤ A ^ 2 * n * (Cb * Λ) := by gcongr
      _ ≤ A ^ 2 * n * ((Cb + 1) ^ 2 * Λ ^ 2) := by gcongr
      _ = n * (A * (Cb + 1) * Λ) ^ 2 := by ring
  · have hl : A * q ^ 2 * (Cb * Λ / m) = A * q ^ 2 * (Cb * Λ) / m := by ring
    have hr' : n * (A * (Cb + 1) * Λ / m) = n * (A * (Cb + 1) * Λ) / m := by ring
    rw [hl, hr', div_le_div_iff_of_pos_right hm]
    calc A * q ^ 2 * (Cb * Λ) ≤ A * n * (Cb * Λ) := by gcongr
      _ ≤ A * n * ((Cb + 1) * Λ) := by gcongr
      _ = n * (A * (Cb + 1) * Λ) := by ring

/-! ### Assembly -/

/-- **Mean square of the velocity coefficient field for a fixed `K'`** (rev3 L1384-1399; the
statement of `smla_vel_mean_sq`).  Proof: `smla2_expand` with `|c̄| ≤ C_a L^{σ/2} m/N`
(`smla2_vel_mean_bound`) and `N m³ ≤ 1` bounds the mean part by `2 C_a² L^σ/m` and the diagonal
by `2 sup|H_1| ≤ 2 C_b L^σ/m` (`smla2_vel_H1`); the off-diagonal sum `S = ∑_{k<l∈K'} H_1` satisfies
`|S| ≤ |K'|² sup|H_1| ≤ N C_b L^{σ/2}/m` if `|K'|² ≤ N`, and otherwise `|S| < |K'| u ≤ N u`,
`u = 4 e C_g (C_b + 1) L^{σ/2}/m`, outside the event of `smla2_glz_sub` at order
`q = L^{a+2κ}` (conditions `smla2_glz_conds` from `smla2_vel_num`), of probability
`≤ e^{-q} ≤ e^{-2 p L^{κ/8}}`. -/
theorem smla2_vel_mean_sq :
    ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
    ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
    ∀ σ : ℝ, 0 < σ → ∀ C₁ C₂ : ℝ, 0 < C₁ → ∃ C : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ K' : Finset (Fin N),
      Measure.pi (fun _ : Fin N => vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t)
        {Z | OccupationCondition β C₁ C₂ Z ∧
          ¬ (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K',
              PairEnv.cPairLong ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ N t z
                (Z k)‖ₑ ^ 2 ∂(vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t) ≤
            ENNReal.ofReal (C * lScale N ^ σ / mLong β κ N)} ≤
        ENNReal.ofReal (Real.exp (-(2 * (pLong β κ N * lScale N ^ (κ / 8))))) := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD σ hσ C₁ C₂ _
  have hσ2 : 0 < σ / 2 := by positivity
  obtain ⟨_, Nk, hk⟩ := smla2_vel_kernel ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) hσ2
  obtain ⟨Ca, Na, ha⟩ := smla2_vel_mean_bound ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) hσ2
  obtain ⟨Cb, Nb, hb⟩ := smla2_vel_H1 ω T β c C₀ κ χ W n fin ϕ Cg hD (σ / 2) hσ2
  obtain ⟨Cgl, hCgl, hglz⟩ := smla2_glz_sub
  obtain ⟨Nn, hNn⟩ := smla2_vel_num hD.β_mem hD.κ_mem.1 (by linarith [hD.κ_mem.2])
  obtain ⟨_, _, -, -, _, henv⟩ := capEnv_facts hD
  refine ⟨2 * Ca ^ 2 + 6 * Cb + 4 * (4 * Real.exp 1 * Cgl * (Cb + 1)),
    max (max Nk Na) (max Nb Nn), fun f φ N Kε hS hN t ht K' => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hNk, hNa⟩, hNb, hNn'⟩ := hN
  obtain ⟨-, -, -, -, -, hprob, -⟩ := henv f φ N Kε hS
  obtain ⟨hN1, hq2, hqp, hqm, hq3, hq4, hNm⟩ := hNn N hNn'
  obtain ⟨hCm, hrow, hcol⟩ := hk f φ N Kε hS hNk t ht
  have hmean := ha f φ N Kε hS hNa t ht
  obtain ⟨hCb0, hGLZ, hH1sup⟩ := hb f φ N Kε hS hNb t ht
  have hμ : PairEnv.mu ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ t =
      vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t := rfl
  rw [hμ] at hrow hcol hmean hGLZ hH1sup
  set μ := vlasovMeasure (referenceDensity ϕ Cg W fin φ N) t with hμdef
  have : IsProbabilityMeasure μ := hprob t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  set e : PairEnv := ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε⟩ with he
  set E := Real.exp 1 with hE
  have hE0 : 0 < E := Real.exp_pos 1
  set L := lScale N with hL
  set m := mLong β κ N with hmdef
  set q := L ^ (aExp β κ + 2 * κ) with hq
  set Λ := L ^ (σ / 2) with hΛ
  have hL1 : 1 ≤ L := lScale_one_le hN1
  have hL0 : 0 < L := by linarith
  have hm0 : 0 < m := mLong_pos' β κ hN1
  have hΛ1 : 1 ≤ Λ := Real.one_le_rpow hL1 hσ2.le
  have hΛΛ : Λ * Λ = L ^ σ := by rw [hΛ, ← Real.rpow_add hL0]; ring_nf
  have hΛσ : Λ ≤ L ^ σ := by rw [← hΛΛ]; nlinarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
  set k := K'.card with hkdef
  have hkN : (k : ℝ) ≤ N := by
    have := Finset.card_le_univ K'
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  set H := smla2H1 μ (e.cPairLong N t) N with hH
  set X := 4 * E * Cgl * (Cb + 1) with hX
  have hX0 : 0 ≤ X := by positivity
  set S : Config N → ℝ := fun Z =>
    ∑ k ∈ K', ∑ l ∈ K'.filter (fun l => k < l), H (Z k) (Z l) with hSdef
  -- the deterministic bound
  have hdet : ∀ Z : Config N, |S Z| ≤ N * ((Cb + X) * Λ / m) →
      (N : ℝ≥0∞) * ∫⁻ z, ‖∑ k ∈ K', e.cPairLong N t z (Z k)‖ₑ ^ 2 ∂μ ≤
        ENNReal.ofReal ((2 * Ca ^ 2 + 6 * Cb + 4 * X) * L ^ σ / m) := by
    intro Z hZ
    refine (smla2_expand μ (e.cPairLong N t) hCm hrow hcol (B := Ca * Λ * m / N)
      (fun z => ?_) hN1 Z K').trans (ENNReal.ofReal_le_ofReal ?_)
    · rw [le_div_iff₀ hNr, mul_comm]; exact hmean z
    · have hfrac : ((k : ℝ) / N) ^ 2 ≤ 1 :=
        pow_le_one₀ (by positivity) (div_le_one_of_le₀ hkN hNr.le)
      have hNm2 : (N : ℝ) * m ^ 2 ≤ 1 / m := by
        rw [le_div_iff₀ hm0]; nlinarith
      have h1 : 2 * N * ((k : ℝ) * (Ca * Λ * m / N)) ^ 2 ≤ 2 * Ca ^ 2 * L ^ σ / m := by
        have e1 : 2 * N * ((k : ℝ) * (Ca * Λ * m / N)) ^ 2 =
            2 * Ca ^ 2 * (Λ * Λ) * (N * m ^ 2) * ((k : ℝ) / N) ^ 2 := by
          field_simp
        rw [e1, hΛΛ]
        have h0 : 0 ≤ 2 * Ca ^ 2 * L ^ σ := by positivity
        calc 2 * Ca ^ 2 * L ^ σ * (N * m ^ 2) * ((k : ℝ) / N) ^ 2
            ≤ 2 * Ca ^ 2 * L ^ σ * (1 / m) * 1 := by gcongr
          _ = 2 * Ca ^ 2 * L ^ σ / m := by ring
      have h2 : 2 / N * ∑ k ∈ K', H (Z k) (Z k) ≤ 2 * Cb * L ^ σ / m := by
        have hs : ∑ k ∈ K', H (Z k) (Z k) ≤ k * (Cb * Λ / m) := by
          calc ∑ k ∈ K', H (Z k) (Z k) ≤ ∑ _k ∈ K', Cb * Λ / m :=
                Finset.sum_le_sum fun j _ => (le_abs_self _).trans (hH1sup _ _)
            _ = k * (Cb * Λ / m) := by rw [Finset.sum_const, nsmul_eq_mul]
        have h0 : 0 ≤ Cb * Λ / m := by positivity
        calc 2 / N * ∑ k ∈ K', H (Z k) (Z k) ≤ 2 / N * (k * (Cb * Λ / m)) :=
              mul_le_mul_of_nonneg_left hs (by positivity)
          _ = 2 * ((k : ℝ) / N) * (Cb * Λ / m) := by ring
          _ ≤ 2 * 1 * (Cb * L ^ σ / m) := by
              gcongr
              · exact div_le_one_of_le₀ hkN hNr.le
          _ = 2 * Cb * L ^ σ / m := by ring
      have h3 : 4 / N * S Z ≤ 4 * ((Cb + X) * L ^ σ / m) := by
        calc 4 / N * S Z ≤ 4 / N * |S Z| := mul_le_mul_of_nonneg_left (le_abs_self _)
              (by positivity)
          _ ≤ 4 / N * (N * ((Cb + X) * Λ / m)) := mul_le_mul_of_nonneg_left hZ (by positivity)
          _ = 4 * ((Cb + X) * Λ / m) := by field_simp
          _ ≤ 4 * ((Cb + X) * L ^ σ / m) := by gcongr
      have e2 : (2 * Ca ^ 2 + 6 * Cb + 4 * X) * L ^ σ / m =
          2 * Ca ^ 2 * L ^ σ / m + 2 * Cb * L ^ σ / m + 4 * ((Cb + X) * L ^ σ / m) := by ring
      rw [e2]
      have h3' : 4 / N * ∑ k ∈ K', ∑ l ∈ K'.filter (fun l => k < l), H (Z k) (Z l) ≤
          4 * ((Cb + X) * L ^ σ / m) := h3
      linarith
  by_cases hsmall : (k : ℝ) ^ 2 ≤ N
  · -- few labels: the bound holds everywhere
    refine (measure_mono (t := (∅ : Set (Config N))) ?_).trans ?_
    · intro Z hZ
      refine (hZ.2 (hdet Z ?_)).elim
      calc |S Z| ≤ ∑ k ∈ K', ∑ l ∈ K'.filter (fun l => k < l), |H (Z k) (Z l)| :=
            (Finset.abs_sum_le_sum_abs _ _).trans
              (Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ _j ∈ K', (k : ℝ) * (Cb * Λ / m) := by
            refine Finset.sum_le_sum fun j _ => ?_
            calc ∑ l ∈ K'.filter (fun l => j < l), |H (Z j) (Z l)|
                ≤ ∑ _l ∈ K'.filter (fun l => j < l), Cb * Λ / m :=
                  Finset.sum_le_sum fun l _ => hH1sup _ _
              _ = ((K'.filter (fun l => j < l)).card : ℝ) * (Cb * Λ / m) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
              _ ≤ k * (Cb * Λ / m) := by
                  gcongr
                  exact_mod_cast Finset.card_filter_le K' _
        _ = (k : ℝ) ^ 2 * (Cb * Λ / m) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ N * ((Cb + X) * Λ / m) := by
            have : Cb * Λ / m ≤ (Cb + X) * Λ / m := by gcongr; linarith
            exact mul_le_mul hsmall this (by positivity) hNr.le
    · rw [measure_empty]; exact zero_le
  · -- many labels: `eq:glz` on `K'`
    push Not at hsmall
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    have hk1 : 1 ≤ k := by
      rcases Nat.eq_zero_or_pos k with h | h
      · rw [h] at hsmall; push_cast at hsmall; linarith
      · exact h
    have hkr : (0 : ℝ) < k := by exact_mod_cast hk1
    have hq0 : 0 ≤ q := Real.rpow_nonneg hL0.le _
    have hq3' : q ^ 3 * m ≤ k := by
      refine (pow_le_pow_iff_left₀ (by positivity) hk0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
      linarith
    have hq2' : q ^ 2 ≤ k := by
      refine (pow_le_pow_iff_left₀ (by positivity) hk0 (by norm_num : (2 : ℕ) ≠ 0)).1 ?_
      have e4 : (q ^ 2) ^ 2 = q ^ 4 := by ring
      rw [e4]; linarith
    obtain ⟨c1, c2, c3, c4⟩ := smla2_glz_conds hE0 hCgl hCb0 hΛ1 hm0 hq0 hqm hq3' hq2'
    set u := 4 * E * Cgl * (Cb + 1) * Λ / m with hu
    have hu0 : 0 < u := by positivity
    have hglz' := hglz μ H hGLZ N K' hk1 q hq2 u hu0 c1 c2 c3 c4
    refine (measure_mono ?_).trans (hglz'.trans (ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.2 (by linarith))))
    intro Z hZ
    simp only [Set.mem_ofPred_eq]
    by_contra hlt
    push Not at hlt
    refine hZ.2 (hdet Z ?_)
    have habs : |S Z| = k * |(k : ℝ)⁻¹ * S Z| := by
      rw [abs_mul, abs_inv, abs_of_pos hkr, ← mul_assoc, mul_inv_cancel₀ hkr.ne', one_mul]
    have huX : u = X * Λ / m := by rw [hu, hX]
    calc |S Z| = k * |(k : ℝ)⁻¹ * S Z| := habs
      _ ≤ k * u := mul_le_mul_of_nonneg_left hlt.le hk0
      _ ≤ N * u := mul_le_mul_of_nonneg_right hkN hu0.le
      _ ≤ N * ((Cb + X) * Λ / m) := by
          rw [huX]
          gcongr
          linarith

end CoulombCutoff

