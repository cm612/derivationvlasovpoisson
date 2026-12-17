module

public import CoulombCutoff.Long.S2Law.VPLongVelocity
public import CoulombCutoff.Infra.VP.BoundsParts.Chain

/-!
# Bounds on `[-1, T+1]` for rev3 data, III: the regularity bootstrap (B.2.9)

Part of the proof of `vp_bounds_long` (rev3 R3.2.1, L514-540; node B.2.9). Realises the sketch
"We recall briefly why `E_t` and the flow have bounded first and second spatial or phase
derivatives" (L526-540) and the zeroth-order bounds before it (L516-523), for one classical
solution whose field is bounded by a given `C_E` on `[-(T+1), T+1]` (the bounds hold there;
`vpLong_regularity_chain` restricts them to `[-1, T+1]`); the constants depend only on
`ω, T`, the datum `(W, n, f_in)` and `C_E`.

Route (as Stage A's `vp_regularity_chain`, `Infra/VP/BoundsParts/Chain.lean`, with the log
bounds of short data replaced by `f_in + |∇f_in| ≲ W` and the weight `⟨v⟩^{-n}`):
`f_t = f_in ∘ φ_{0,t} ≤ C W_t ≲ ⟨v⟩^{-n}` and `ρ_t ≤ C` (`vpLong_zeroth_order`) `⇒` `E`
log-Lipschitz `⇒` `φ` Hölder `⇒` `ρ` Hölder (`vpLong_density_holder`) `⇒` `∇E` bounded and Hölder
`⇒` `∇φ` bounded and Hölder `⇒` `∇f_t = ∇f_in(φ) ∇φ` bounded by `C W_t` and weighted Hölder
(`vpLong_grad_f`) `⇒` `ρ ∈ C¹` with bounded, integrable, Hölder gradient (`vpLong_density_C1`)
`⇒` `∇²E` bounded and Hölder `⇒` `φ ∈ C²`.

Differs from the paper: the field bound `C_E` is an input (it is uniform over solutions by
uniqueness, `Long/S2Law/VPLongUnique.lean`); one exponent `γ = α₀²` serves all Hölder bounds
(`α₀` the Hölder exponent of the flow); the Hölder exponent of `∇f_in` from `eq:data` is taken
equal to `γ`.

Main declarations: `vpLong_zeroth_order`, `vpLong_density_holder`, `vpLong_grad_f`,
`vpLong_density_C1`, `vpLong_regularity_chain_symm`, `vpLong_regularity_chain`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- **Zeroth order** (rev3 L516-523; density bounds and `f_t ≤ C W_t`): with `|E| ≤ C_E` on
`[-(T+1), T+1]`, for `t ∈ [-(T+1), T+1]`: `f_t = f_in ∘ φ_{0,t}`, `f_t ≤ C_f W_t`,
`W_t(x, v) ≤ K₀ ⟨v⟩^{-n}` (the two arguments of `W` in `W_t(x,v) = W(φ_{0,t}(x,v))` and
`W(x - tv, v)` differ by a bounded amount, Harnack), `f_t(x, ·)` integrable, `0 ≤ ρ_t ≤ C_ρ`,
`ρ_t` integrable of unit mass, and `W_t` integrable of unit mass (Liouville). -/
theorem vpLong_zeroth_order {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) (CE : ℝ) :
    ∃ Cf K₀ Cρ : ℝ, 0 ≤ Cf ∧ 0 ≤ K₀ ∧ 0 ≤ Cρ ∧
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsClassicalVPSolution ω f → f 0 = fin → IsVlasovCharacteristic ω f φ →
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE) →
      ∀ t ∈ Icc (-(T + 1)) (T + 1),
        (∀ z, f t z = fin (φ 0 t z)) ∧ (∀ z, f t z ≤ Cf * W (φ 0 t z)) ∧
        (∀ x v, W (φ 0 t (x, v)) ≤ K₀ * angleBr v ^ (-n)) ∧
        (∀ x, Integrable fun v => f t (x, v)) ∧
        (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cρ) ∧
        Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 ∧
        Integrable (fun z => W (φ 0 t z)) ∧ ∫ z, W (φ 0 t z) = 1 := by
  obtain ⟨Cf, hCf0, hCf⟩ := hD.vpLong_fin_le
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  obtain ⟨Cd, hCd⟩ := hD.W_decay
  set CE' := max CE 0 with hCE'
  have hCE'0 : 0 ≤ CE' := le_max_right _ _
  set D := CE' * (2 * T + 2) * (T + 1) with hDdef
  set K₀ := Real.exp (|Cw| * D) * |Cd| with hK₀
  have hK₀0 : 0 ≤ K₀ := by positivity
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _
  have hIvi := vpLong_integrable_angleBr_rpow_neg hD.n_gt
  refine ⟨Cf, K₀, Cf * K₀ * Iv, hCf0, hK₀0, by positivity, ?_⟩
  intro f φ hf hf0 hφ hE t ht
  have hE' : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f τ x‖ ≤ CE' :=
    fun τ hτ x => (hE τ hτ x).trans (le_max_left _ _)
  have h0 : (0 : ℝ) ∈ Icc (-(T + 1)) (T + 1) := ⟨by linarith, by linarith⟩
  have hft : ∀ z, f t z = fin (φ 0 t z) := fun z => by
    rw [← hf0, vpSolution_comp_characteristic hω hf hφ 0 t z]
  -- the weight along the characteristic
  have hWb : ∀ x v, W (φ 0 t (x, v)) ≤ K₀ * angleBr v ^ (-n) := by
    intro x v
    have hdist := vpLong_char_free_dist_le hφ hE' hCE'0 (by linarith) h0 ht (x, v)
    have htT : |t| ≤ T + 1 := by
      rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hDb : ‖φ 0 t (x, v) - (x - t • v, v)‖ ≤ D := by
      refine hdist.trans ?_
      have : T + 1 - -(T + 1) = 2 * T + 2 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left htT (by positivity)
    have hH1 := vpLong_harnack hD.W_contDiff hD.W_pos hCw (x - t • v, v) (φ 0 t (x, v))
    have hKe : Real.exp (|Cw| * ‖φ 0 t (x, v) - (x - t • v, v)‖) ≤ Real.exp (|Cw| * D) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hDb (abs_nonneg _))
    have hdec : W (x - t • v, v) ≤ |Cd| * angleBr v ^ (-n) :=
      (hCd (x - t • v, v)).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
        (Real.rpow_nonneg (Real.sqrt_nonneg _) _))
    calc W (φ 0 t (x, v)) ≤ Real.exp (|Cw| * D) * W (x - t • v, v) :=
          hH1.trans (mul_le_mul_of_nonneg_right hKe (hD.W_pos _).le)
      _ ≤ Real.exp (|Cw| * D) * (|Cd| * angleBr v ^ (-n)) :=
          mul_le_mul_of_nonneg_left hdec (Real.exp_pos _).le
      _ = K₀ * angleBr v ^ (-n) := by rw [hK₀]; ring
  have hfle : ∀ z, f t z ≤ Cf * W (φ 0 t z) := fun z => by rw [hft z]; exact hCf _
  have hfv : ∀ x v, f t (x, v) ≤ Cf * K₀ * angleBr v ^ (-n) := fun x v => by
    refine (hfle (x, v)).trans ?_
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hWb x v) hCf0
  have hFc : Continuous (f t) := by
    show Continuous fun z => f t z
    exact hf.contDiff.continuous.comp (continuous_const.prodMk continuous_id)
  have hint : ∀ x, Integrable fun v => f t (x, v) := by
    intro x
    refine Integrable.mono' (hIvi.const_mul (Cf * K₀))
      (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hf.nonneg t _)]
    exact hfv x v
  have hρ : ∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cf * K₀ * Iv := by
    intro x
    refine ⟨integral_nonneg fun v => hf.nonneg t _, ?_⟩
    calc spatialDensity f t x = ∫ v, f t (x, v) := rfl
      _ ≤ ∫ v, Cf * K₀ * angleBr v ^ (-n) :=
          integral_mono (hint x) (hIvi.const_mul _) (hfv x)
      _ = Cf * K₀ * Iv := integral_const_mul _ _
  have hmp := hφ.measurePreserving_of_classical hω hf 0 t
  have hemb := hφ.measurableEmbedding hω hf 0 t
  have hft' : f t = fin ∘ φ 0 t := funext hft
  have hint1 : ∫ z, f t z = 1 := by
    rw [hft']
    exact (hmp.integral_comp hemb fin).trans hD.integral_eq_one
  have hρi : Integrable (spatialDensity f t) :=
    Integrable.integral_prod_left (μ := volume) (ν := volume) (f := fun z : Pos × Pos => f t z)
      (hf.integrable t)
  have hρ1 : ∫ x, spatialDensity f t x = 1 := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume)
      (hf.integrable t)
    rw [← hint1]
    exact this.symm
  have hWi : Integrable (fun z => W (φ 0 t z)) :=
    (hmp.integrable_comp_emb hemb).2 hD.W_integrable
  have hW1 : ∫ z, W (φ 0 t z) = 1 := (hmp.integral_comp hemb W).trans hD.W_integral
  exact ⟨hft, hfle, hWb, hint, hρ, hρi, hρ1, hWi, hW1⟩

/-- **Hölder density** (rev3 L530-532): if `F = f_in ∘ ψ` with `ψ` `α`-Hölder at unit scale,
`W ∘ ψ ≤ K₀ ⟨v⟩^{-n}` and `|∫ F(x, ·)| ≤ R`, then `ρ = ∫ F(·, v) dv` is globally `α`-Hölder.
Pointwise `|F(x,v) - F(y,v)| ≤ C_g e^{|C_w| C_φ} C_φ ‖x - y‖^α K₀ ⟨v⟩^{-n}` (weighted mean value
on the segment from `ψ(x, v)` to `ψ(y, v)`), then `vpLong_velocityIntegral_holder`. -/
theorem vpLong_density_holder {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}
    (hD : IsLongDatum W n fin) {Cg Cw : ℝ} (hCg0 : 0 ≤ Cg)
    (hCg : ∀ z, ‖fderiv ℝ fin z‖ ≤ Cg * W z) (hCw : ∀ z, ‖fderiv ℝ W z‖ ≤ Cw * W z)
    {F : Phase → ℝ} {ψ : Phase → Phase} {K₀ R Cφ α : ℝ} (hα : 0 < α) (hK₀ : 0 ≤ K₀)
    (hCφ : 0 ≤ Cφ) (hF : ∀ z, F z = fin (ψ z)) (hint : ∀ x, Integrable fun v => F (x, v))
    (hW : ∀ x v, W (ψ (x, v)) ≤ K₀ * angleBr v ^ (-n)) (hR : ∀ x, |∫ v, F (x, v)| ≤ R)
    (hHol : ∀ z z', ‖z - z'‖ ≤ 1 → ‖ψ z - ψ z'‖ ≤ Cφ * ‖z - z'‖ ^ α) :
    ∀ x y, |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤
      (Cg * Real.exp (|Cw| * Cφ) * Cφ * (∫ v, K₀ * angleBr v ^ (-n)) + 2 * R) *
        ‖x - y‖ ^ α := by
  have hfd : Differentiable ℝ fin := hD.vpLong_contDiff_fin.differentiable one_ne_zero
  have hg0 : ∀ v : Pos, 0 ≤ K₀ * angleBr v ^ (-n) := fun v =>
    mul_nonneg hK₀ (Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  refine vpLong_velocityIntegral_holder hα (by positivity) hint
    ((vpLong_integrable_angleBr_rpow_neg hD.n_gt).const_mul K₀) hg0 hR ?_
  intro x y v hxy
  set a := ψ (x, v)
  set b := ψ (y, v)
  have hab : ‖b - a‖ ≤ Cφ * ‖x - y‖ ^ α := by
    have := hHol (y, v) (x, v) (by rw [norm_phase_sub_same_vel, norm_sub_rev]; exact hxy)
    rwa [norm_phase_sub_same_vel, norm_sub_rev y x] at this
  have hr1 : ‖x - y‖ ^ α ≤ 1 := Real.rpow_le_one (norm_nonneg _) hxy hα.le
  have hab1 : ‖b - a‖ ≤ Cφ := hab.trans (by nlinarith)
  have hmv := vpLong_norm_sub_le_weight hD.W_contDiff hD.W_pos hCw hfd hCg a b
  rw [hF, hF, abs_sub_comm, ← Real.norm_eq_abs]
  refine hmv.trans ?_
  have he : Real.exp (|Cw| * ‖b - a‖) ≤ Real.exp (|Cw| * Cφ) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hab1 (abs_nonneg _))
  have hWa := hW x v
  have hWa0 : 0 ≤ W a := (hD.W_pos a).le
  calc Cg * Real.exp (|Cw| * ‖b - a‖) * W a * ‖b - a‖
      ≤ Cg * Real.exp (|Cw| * Cφ) * (K₀ * angleBr v ^ (-n)) * (Cφ * ‖x - y‖ ^ α) := by
        gcongr
        exact mul_nonneg (by positivity) (hg0 v)
    _ = _ := by ring

/-- **Gradient bounds for `f_t`** (rev3 L518 and L535-537, "applying the chain rule to `f_t`"):
for `F = f_in ∘ ψ` with `‖∇ψ‖ ≤ D₁` and `∇ψ` `γ`-Hölder at unit scale (constant `C_D`):
`∇F = ∇f_in(ψ) ∘ ∇ψ`, `‖∇F‖ ≤ C_g D₁ W ∘ ψ`, and
`‖∇F(z) - ∇F(z')‖ ≤ (H_g D₁^γ D₁ + C_g C_D) W(ψ z) ‖z - z'‖^γ` for `‖z - z'‖ ≤ 1`, from the
weighted Hölder bound on `∇f_in` at scale `D₁` (`IsLongDatum.vpLong_fderiv_fin_holder`). -/
theorem vpLong_grad_f {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin)
    {Cg Hg D₁ CD γ : ℝ} (hγ0 : 0 < γ) (hCg0 : 0 ≤ Cg) (hHg0 : 0 ≤ Hg)
    (hCg : ∀ z, ‖fderiv ℝ fin z‖ ≤ Cg * W z)
    (hHg : ∀ z z', ‖z' - z‖ ≤ D₁ →
      ‖fderiv ℝ fin z' - fderiv ℝ fin z‖ ≤ Hg * W z * ‖z' - z‖ ^ γ)
    {F : Phase → ℝ} {ψ : Phase → Phase} (hF : ∀ z, F z = fin (ψ z)) (hψ : Differentiable ℝ ψ)
    (hD₁ : ∀ z, ‖fderiv ℝ ψ z‖ ≤ D₁)
    (hCD : ∀ z z', ‖z - z'‖ ≤ 1 → ‖fderiv ℝ ψ z - fderiv ℝ ψ z'‖ ≤ CD * ‖z - z'‖ ^ γ) :
    (∀ z, fderiv ℝ F z = (fderiv ℝ fin (ψ z)).comp (fderiv ℝ ψ z)) ∧
    (∀ z, ‖fderiv ℝ F z‖ ≤ Cg * D₁ * W (ψ z)) ∧
    ∀ z z', ‖z - z'‖ ≤ 1 → ‖fderiv ℝ F z - fderiv ℝ F z'‖ ≤
      (Hg * D₁ ^ γ * D₁ + Cg * CD) * W (ψ z) * ‖z - z'‖ ^ γ := by
  have hfd : Differentiable ℝ fin := hD.vpLong_contDiff_fin.differentiable one_ne_zero
  have hFe : F = fin ∘ ψ := funext hF
  have hder : ∀ z, fderiv ℝ F z = (fderiv ℝ fin (ψ z)).comp (fderiv ℝ ψ z) := fun z => by
    rw [hFe]; exact fderiv_comp z (hfd _) (hψ z)
  have hD₁0 : 0 ≤ D₁ := (norm_nonneg _).trans (hD₁ 0)
  refine ⟨hder, fun z => ?_, fun z z' hzz => ?_⟩
  · rw [hder]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ Cg * W (ψ z) * D₁ :=
          mul_le_mul (hCg _) (hD₁ z) (norm_nonneg _) (mul_nonneg hCg0 (hD.W_pos _).le)
      _ = _ := by ring
  · rw [hder, hder]
    set A := fderiv ℝ fin (ψ z)
    set A' := fderiv ℝ fin (ψ z')
    set X := fderiv ℝ ψ z
    set X' := fderiv ℝ ψ z'
    have e : A.comp X - A'.comp X' = A.comp (X - X') + (A - A').comp X' := by
      rw [ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
    have hψL : ‖ψ z' - ψ z‖ ≤ D₁ * ‖z' - z‖ :=
      Convex.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hψ x) (fun x _ => hD₁ x)
        convex_univ (mem_univ z) (mem_univ z')
    have hzz' : ‖z' - z‖ ≤ 1 := by rwa [norm_sub_rev]
    have hψ1 : ‖ψ z' - ψ z‖ ≤ D₁ := hψL.trans (by nlinarith [norm_nonneg (z' - z)])
    have hAA : ‖A' - A‖ ≤ Hg * W (ψ z) * ‖ψ z' - ψ z‖ ^ γ := hHg (ψ z) (ψ z') hψ1
    have hpow : ‖ψ z' - ψ z‖ ^ γ ≤ D₁ ^ γ * ‖z - z'‖ ^ γ := by
      rw [← Real.mul_rpow hD₁0 (norm_nonneg _), norm_sub_rev z z']
      exact Real.rpow_le_rpow (norm_nonneg _) hψL hγ0.le
    rw [e]
    have hW0 := (hD.W_pos (ψ z)).le
    have t1 : ‖A.comp (X - X')‖ ≤ Cg * W (ψ z) * (CD * ‖z - z'‖ ^ γ) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul (hCg _) (hCD z z' hzz) (norm_nonneg _) (mul_nonneg hCg0 hW0))
    have t2 : ‖(A - A').comp X'‖ ≤ Hg * W (ψ z) * (D₁ ^ γ * ‖z - z'‖ ^ γ) * D₁ := by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul ?_ (hD₁ z') (norm_nonneg _) (by positivity))
      rw [norm_sub_rev]
      exact hAA.trans (mul_le_mul_of_nonneg_left hpow (mul_nonneg hHg0 hW0))
    calc _ ≤ _ := norm_add_le _ _
      _ ≤ Cg * W (ψ z) * (CD * ‖z - z'‖ ^ γ) +
          Hg * W (ψ z) * (D₁ ^ γ * ‖z - z'‖ ^ γ) * D₁ := add_le_add t1 t2
      _ = _ := by ring

/-- **`C¹` density** (rev3 L532-538): if `F ∈ C¹` with `‖∇F‖ ≤ B G`, `G ≤ K₀ ⟨v⟩^{-n}`
integrable, and `‖∇F(x,v) - ∇F(y,v)‖ ≤ H K₀ ⟨v⟩^{-n} ‖x - y‖^γ` for `‖x - y‖ ≤ 1`, then
`ρ = ∫ F(·, v) dv ∈ C¹` with `‖∇ρ‖ ≤ R₁ := (B + H) K₀ ∫⟨v⟩^{-n}`, `∇ρ` integrable with
`∫ ‖∇ρ‖ ≤ B ∫ G`, and `∇ρ` globally `γ`-Hölder with constant `3 R₁`. -/
theorem vpLong_density_C1 {F G : Phase → ℝ} {n K₀ B H γ : ℝ} (hn : 3 < n) (hγ : 0 < γ)
    (hK₀ : 0 ≤ K₀) (hB : 0 ≤ B) (hH : 0 ≤ H) (hF : ContDiff ℝ 1 F)
    (hint : ∀ x, Integrable fun v => F (x, v)) (hG : Integrable G)
    (hGx : ∀ x, Integrable fun v => G (x, v)) (hGb : ∀ z, ‖fderiv ℝ F z‖ ≤ B * G z)
    (hGK : ∀ x v, G (x, v) ≤ K₀ * angleBr v ^ (-n))
    (hloc : ∀ x y v, ‖x - y‖ ≤ 1 → ‖fderiv ℝ F (x, v) - fderiv ℝ F (y, v)‖ ≤
      H * K₀ * angleBr v ^ (-n) * ‖x - y‖ ^ γ) :
    ContDiff ℝ 1 (fun x => ∫ v, F (x, v)) ∧
      (∀ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤
        (B + H) * K₀ * ∫ v : Pos, angleBr v ^ (-n)) ∧
      Integrable (fun x => fderiv ℝ (fun x => ∫ v, F (x, v)) x) ∧
      (∫ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ B * ∫ z, G z) ∧
      ∀ x y, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x - fderiv ℝ (fun x => ∫ v, F (x, v)) y‖ ≤
        3 * ((B + H) * K₀ * ∫ v : Pos, angleBr v ^ (-n)) * ‖x - y‖ ^ γ := by
  have hIvi := vpLong_integrable_angleBr_rpow_neg hn
  have hang : ∀ v : Pos, 0 ≤ angleBr v ^ (-n) := fun v =>
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set g : Pos → ℝ := fun v => (B + H) * K₀ * angleBr v ^ (-n) with hg
  have hgi : Integrable g := hIvi.const_mul _
  have hg0 : ∀ v, 0 ≤ g v := fun v => mul_nonneg (by positivity) (hang v)
  have hgI : ∫ v, g v = (B + H) * K₀ * ∫ v : Pos, angleBr v ^ (-n) := integral_const_mul _ _
  have hgb : ∀ x v, ‖fderiv ℝ F (x, v)‖ ≤ g v := fun x v => by
    refine (hGb (x, v)).trans ?_
    calc B * G (x, v) ≤ B * (K₀ * angleBr v ^ (-n)) := mul_le_mul_of_nonneg_left (hGK x v) hB
      _ ≤ (B + H) * K₀ * angleBr v ^ (-n) := by
          nlinarith [mul_nonneg (mul_nonneg hH hK₀) (hang v)]
  obtain ⟨h1, h2, h3, h4, h5⟩ := vpLong_velocityIntegral_C1 hF hint hgi hgb (hG.const_mul B)
    (fun x => (hGx x).const_mul B) hGb
  have h6 := vpLong_velocityIntegral_fderiv_holder hγ zero_le_one hF hgi hg0 hgb h2
    (fun x y v hxy => (hloc x y v hxy).trans (by
      have hp : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
      have : H * K₀ * angleBr v ^ (-n) ≤ g v := by
        simp only [hg]; nlinarith [mul_nonneg (mul_nonneg hB hK₀) (hang v)]
      nlinarith [mul_le_mul_of_nonneg_right this hp]))
  refine ⟨h1, fun x => (h3 x).trans hgI.le, h4, h5.trans (integral_const_mul _ _).le,
    fun x y => (h6 x y).trans (le_of_eq ?_)⟩
  rw [hgI]; norm_num

/-- **The regularity bootstrap for rev3 data** (rev3 R3.2.1, L514-540; B.2.9), for a field bound
`C_E` given in advance: there are `C` and `α ∈ (0, 1)`, depending on `ω, T, (W, n, f_in), C_E`
only, such that every classical solution `f` with `f 0 = f_in`, every family `φ` of its
characteristics with `|E| ≤ C_E` on `[-(T+1), T+1]` satisfy the twelve bounds of
`VPBoundsLong` (`Long/S2Law/Bounds.lean`) on `[-(T+1), T+1]`, listed here in the order of its
fields. -/
theorem vpLong_regularity_chain_symm {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) (CE : ℝ) :
    ∃ C α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsClassicalVPSolution ω f → f 0 = fin → IsVlasovCharacteristic ω f φ →
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE) →
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ C) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ContDiff ℝ 2 (selfField ω f t)) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ C) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖iteratedFDeriv ℝ 2 (selfField ω f t) x‖ ≤ C) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, spatialDensity f t x ≤ C) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1),
        HolderWith (Real.toNNReal C) (Real.toNNReal α) (spatialDensity f t)) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ContDiff ℝ 1 (spatialDensity f t) ∧
        ∀ x, ‖fderiv ℝ (spatialDensity f t) x‖ ≤ C) ∧
      (∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1),
        ContDiff ℝ 2 (φ s t) ∧
          ∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C) ∧
      (∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1),
        HolderWith (Real.toNNReal C) (Real.toNNReal α) (fderiv ℝ (φ s t))) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z, f t z ≤ C * W (φ 0 t z)) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * W (φ 0 t z)) ∧
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x x' v : Pos, ‖x - x'‖ ≤ 1 →
        ‖fderiv ℝ (f t) (x, v) - fderiv ℝ (f t) (x', v)‖ ≤
          C * ‖x - x'‖ ^ α * angleBr v ^ (-n)) := by
  obtain ⟨Cf, K₀, Cρ, hCf0, hK₀, hCρ, hZ⟩ := vpLong_zeroth_order hω hT hD CE
  set CE' := max CE 0 with hCE'
  have hCE'0 : 0 ≤ CE' := le_max_right _ _
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  obtain ⟨α₀, Cφ, hα₀, hα₀1, hCφ, hHolφ⟩ :=
    characteristic_holder_of_logLipschitz CE' (C₁ * |ω| * (Cρ + 1)) (2 * T + 2)
  obtain ⟨C₆, hC₆0, hC₆⟩ := kernelConv_C1_holder hα₀ hα₀1
  have hγ : 0 < α₀ * α₀ := mul_pos hα₀ hα₀
  have hγ1 : α₀ * α₀ < 1 := by nlinarith
  have hγα : α₀ * α₀ ≤ α₀ := by nlinarith
  obtain ⟨C₇, hC₇0, hC₇⟩ := kernelConv_C2_holder hγ hγ1
  obtain ⟨Cg, hCg0, hCg⟩ := hD.vpLong_fderiv_fin_le
  obtain ⟨Cw, hCw⟩ := hD.W_grad
  have hIvi := vpLong_integrable_angleBr_rpow_neg hD.n_gt
  have hang : ∀ v : Pos, 0 ≤ angleBr v ^ (-n) := fun v =>
    Real.rpow_nonneg (Real.sqrt_nonneg _) _
  set Iv := ∫ v : Pos, angleBr v ^ (-n) with hIv
  have hIv0 : 0 ≤ Iv := integral_nonneg hang
  set Hρ := Cg * Real.exp (|Cw| * Cφ) * Cφ * (∫ v, K₀ * angleBr v ^ (-n)) + 2 * Cρ with hHρ
  have hHρ0 : 0 ≤ Hρ := by
    have : 0 ≤ ∫ v, K₀ * angleBr v ^ (-n) := integral_nonneg fun v => mul_nonneg hK₀ (hang v)
    positivity
  set K₁ := C₆ * |ω| * (Cρ + Hρ + 1) with hK₁
  have hK₁0 : 0 ≤ K₁ := by positivity
  set D₁ := Real.exp ((1 + K₁) * (2 * T + 2)) with hD₁
  have hD₁0 : 0 ≤ D₁ := (Real.exp_pos _).le
  set CD := K₁ * Cφ ^ α₀ * (2 * T + 2) * Real.exp (2 * (1 + K₁) * (2 * T + 2)) with hCD
  have hCD0 : 0 ≤ CD := by
    have := Real.rpow_nonneg hCφ α₀
    have : 0 ≤ 2 * T + 2 := by linarith
    positivity
  obtain ⟨Hg, hHg0, hHg⟩ := hD.vpLong_fderiv_fin_holder hγ hγ1 D₁
  set H₁f := Hg * D₁ ^ (α₀ * α₀) * D₁ + Cg * CD with hH₁f
  have hH₁f0 : 0 ≤ H₁f := by
    have := Real.rpow_nonneg hD₁0 (α₀ * α₀)
    positivity
  set R₁ := (Cg * D₁ + H₁f) * K₀ * Iv with hR₁
  set K₂ := C₇ * |ω| * (R₁ + 3 * R₁ + Cg * D₁) with hK₂
  set D₂ := K₂ * (2 * T + 2) * Real.exp (3 * (1 + K₁) * (2 * T + 2)) with hD₂
  obtain ⟨C, hC1, hC2, hC3, hC4, hC5, hC6, hC7, hC8, hC9, hC10, hC11, hC12⟩ :
      ∃ C : ℝ, CE' ≤ C ∧ K₁ ≤ C ∧ K₂ ≤ C ∧ Cρ ≤ C ∧ Hρ + 2 * Cρ ≤ C ∧ R₁ ≤ C ∧ D₁ ≤ C ∧
        D₂ ≤ C ∧ CD + 2 * D₁ ≤ C ∧ Cf ≤ C ∧ Cg * D₁ ≤ C ∧ H₁f * K₀ ≤ C :=
    ⟨max (max (max (max CE' K₁) (max K₂ Cρ)) (max (max (Hρ + 2 * Cρ) R₁) (max D₁ D₂)))
      (max (max (CD + 2 * D₁) Cf) (max (Cg * D₁) (H₁f * K₀))), by simp [le_max_iff]⟩
  refine ⟨C, α₀ * α₀, ⟨hγ, hγ1⟩, ?_⟩
  intro f φ hf hf0 hφ hE
  have h0I : (0 : ℝ) ∈ Icc (-(T + 1)) (T + 1) := ⟨by linarith, by linarith⟩
  have hst : ∀ a ∈ Icc (-(T + 1)) (T + 1), ∀ b ∈ Icc (-(T + 1)) (T + 1), |a - b| ≤ 2 * T + 2 :=
    fun a ha b hb => by rw [abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have hinv : ∀ s t z, φ t s (φ s t z) = z := fun s t z => by
    rw [IsVlasovCharacteristic.comp hω hf hφ t s t z, hφ.self]
  have hE' : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f τ x‖ ≤ CE' :=
    fun τ hτ x => (hE τ hτ x).trans (le_max_left _ _)
  have hZ' := fun τ (hτ : τ ∈ Icc (-(T + 1)) (T + 1)) => hZ f φ hf hf0 hφ hE τ hτ
  have hint1 : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∫ z, |spatialDensity f τ z| = 1 := fun τ hτ => by
    obtain ⟨-, -, -, -, hρ, -, hρ1, -, -⟩ := hZ' τ hτ
    rw [← hρ1]
    exact integral_congr_ae (Filter.Eventually.of_forall fun z => abs_of_nonneg (hρ z).1)
  have habs : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x, |spatialDensity f τ x| ≤ Cρ := fun τ hτ x => by
    obtain ⟨-, -, -, -, hρ, -, -, -, -⟩ := hZ' τ hτ
    rw [abs_of_nonneg (hρ x).1]; exact (hρ x).2
  have hFc : ∀ τ, ContDiff ℝ 1 (f τ) := fun τ => by
    show ContDiff ℝ 1 (fun z => f τ z)
    exact hf.contDiff.comp (contDiff_const.prodMk contDiff_id)
  -- the field is log-Lipschitz
  have hLL : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x y, ‖selfField ω f τ x - selfField ω f τ y‖ ≤
      C₁ * |ω| * (Cρ + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by
    intro τ hτ x y
    obtain ⟨-, -, -, -, -, hρi, -, -, -⟩ := hZ' τ hτ
    have := hC₁ ω (spatialDensity f τ) Cρ hρi (habs τ hτ) x y
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  -- the characteristics are Hölder
  have hHol : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z z' : Phase,
      ‖z - z'‖ ≤ 1 → ‖φ s t z - φ s t z'‖ ≤ Cφ * ‖z - z'‖ ^ α₀ :=
    hHolφ ω f φ hφ hinv (-(T + 1)) (T + 1) (by linarith) hE' hLL
  -- the density is Hölder
  have hρH : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ∀ x y,
      |spatialDensity f τ x - spatialDensity f τ y| ≤ Hρ * ‖x - y‖ ^ α₀ := by
    intro τ hτ x y
    obtain ⟨hft, -, hWb, hint, hρ, -, -, -, -⟩ := hZ' τ hτ
    exact vpLong_density_holder hD hCg0 hCg hCw hα₀ hK₀ hCφ hft hint hWb
      (fun x => (abs_of_nonneg (hρ x).1).trans_le (hρ x).2) (hHol 0 h0I τ hτ) x y
  -- the field gradient is bounded and Hölder
  have hE1 : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ContDiff ℝ 1 (selfField ω f τ) ∧
      (∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K₁) ∧
      ∀ x y, ‖fderiv ℝ (selfField ω f τ) x - fderiv ℝ (selfField ω f τ) y‖ ≤
        K₁ * ‖x - y‖ ^ α₀ := by
    intro τ hτ
    obtain ⟨-, -, -, -, -, hρi, -, -, -⟩ := hZ' τ hτ
    have := hC₆ ω (spatialDensity f τ) Cρ Hρ hρi (habs τ hτ) (hρH τ hτ)
    rw [hint1 τ hτ] at this
    rw [selfField_eq_kernelConv]; exact this
  have hexp : ∀ a ∈ Icc (-(T + 1)) (T + 1), ∀ b ∈ Icc (-(T + 1)) (T + 1),
      Real.exp ((1 + K₁) * |a - b|) ≤ D₁ := fun a ha b hb => by
    rw [hD₁]; exact Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (hst a ha b hb) (by linarith))
  -- `C¹` characteristics, Hölder derivative
  have hφC1 := characteristic_C1_of_bound hω hf hφ (a := -(T + 1)) (b := T + 1) (K := K₁)
    (fun τ hτ x => (hE1 τ hτ).2.1 x)
  have hDH := characteristic_fderiv_holder hω hf hφ (a := -(T + 1)) (b := T + 1) (K := K₁) (Λ := K₁)
    (β := α₀) (α := α₀) (Cφ := Cφ) hα₀.le hα₀.le hCφ (fun τ hτ x => (hE1 τ hτ).2.1 x)
    (fun τ hτ x y => (hE1 τ hτ).2.2 x y) hHol
  have hDH' : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z z' : Phase,
      ‖z - z'‖ ≤ 1 → ‖fderiv ℝ (φ s t) z - fderiv ℝ (φ s t) z'‖ ≤
        CD * ‖z - z'‖ ^ (α₀ * α₀) := by
    intro s hs t ht z z' hzz
    refine (hDH s hs t ht z z' hzz).trans
      (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    have ha : |s - t| ≤ 2 * T + 2 := hst s hs t ht
    have hb : Real.exp (2 * (1 + K₁) * |s - t|) ≤ Real.exp (2 * (1 + K₁) * (2 * T + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha (by linarith))
    have hc0 : 0 ≤ K₁ * Cφ ^ α₀ := mul_nonneg hK₁0 (Real.rpow_nonneg hCφ _)
    calc K₁ * Cφ ^ α₀ * |s - t| * Real.exp (2 * (1 + K₁) * |s - t|)
        ≤ K₁ * Cφ ^ α₀ * (2 * T + 2) * Real.exp (2 * (1 + K₁) * (2 * T + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hc0) hb (Real.exp_pos _).le
            (mul_nonneg hc0 (by linarith))
      _ = CD := hCD.symm
  have hDb : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z,
      ‖fderiv ℝ (φ s t) z‖ ≤ D₁ := fun s hs t ht z =>
    ((hφC1 s hs t ht).2.2 z).trans (hexp s hs t ht)
  -- the gradient of `f_t`
  have hgf := fun τ (hτ : τ ∈ Icc (-(T + 1)) (T + 1)) =>
    vpLong_grad_f hD hγ hCg0 hHg0 hCg hHg (hZ' τ hτ).1 (hφC1 0 h0I τ hτ).1 (hDb 0 h0I τ hτ)
      (hDH' 0 h0I τ hτ)
  -- the density is `C¹` with bounded, integrable, Hölder gradient
  have hρC1 := fun τ (hτ : τ ∈ Icc (-(T + 1)) (T + 1)) => by
    obtain ⟨-, -, hWb, hint, -, -, -, hWi, -⟩ := hZ' τ hτ
    obtain ⟨-, hgb, hgh⟩ := hgf τ hτ
    have hφc : Continuous (φ 0 τ) := (hφC1 0 h0I τ hτ).1.continuous
    have hGx : ∀ x, Integrable fun v => W (φ 0 τ (x, v)) := fun x =>
      (hIvi.const_mul K₀).mono'
        ((hD.W_contDiff.continuous.comp (hφc.comp (Continuous.prodMk_right x))).aestronglyMeasurable)
        (Filter.Eventually.of_forall fun v => by
          rw [Real.norm_eq_abs, abs_of_pos (hD.W_pos _)]; exact hWb x v)
    exact vpLong_density_C1 (F := f τ) (G := fun z => W (φ 0 τ z)) hD.n_gt hγ hK₀
      (mul_nonneg hCg0 hD₁0) hH₁f0 (hFc τ) hint hWi hGx hgb hWb (fun x y v hxy => by
        have h := hgh (x, v) (y, v) (by rw [norm_phase_sub_same_vel]; exact hxy)
        rw [norm_phase_sub_same_vel] at h
        refine h.trans ?_
        have hp : 0 ≤ ‖x - y‖ ^ (α₀ * α₀) := Real.rpow_nonneg (norm_nonneg _) _
        calc H₁f * W (φ 0 τ (x, v)) * ‖x - y‖ ^ (α₀ * α₀)
            ≤ H₁f * (K₀ * angleBr v ^ (-n)) * ‖x - y‖ ^ (α₀ * α₀) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hWb x v) hH₁f0) hp
          _ = _ := by ring)
  -- the field is `C²` with bounded, Hölder Hessian
  have hE2 : ∀ τ ∈ Icc (-(T + 1)) (T + 1), ContDiff ℝ 2 (selfField ω f τ) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x‖ ≤ K₂) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x -
        fderiv ℝ (fderiv ℝ (selfField ω f τ)) y‖ ≤ K₂ * ‖x - y‖ ^ (α₀ * α₀) := by
    intro τ hτ
    obtain ⟨-, -, -, -, -, hρi, -, -, hW1⟩ := hZ' τ hτ
    obtain ⟨hc1, hb1, hib, hI1, hH1⟩ := hρC1 τ hτ
    obtain ⟨h1, h2, h3⟩ := hC₇ ω (spatialDensity f τ) Cρ R₁ (3 * R₁) hc1 hρi hib (habs τ hτ)
      hb1 hH1
    have hI1' : ∫ z, ‖fderiv ℝ (spatialDensity f τ) z‖ ≤ Cg * D₁ :=
      hI1.trans_eq (by rw [hW1, mul_one])
    have hle : C₇ * |ω| * (R₁ + 3 * R₁ + ∫ z, ‖fderiv ℝ (spatialDensity f τ) z‖) ≤ K₂ := by
      rw [hK₂]
      exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hC₇0 (abs_nonneg ω))
    rw [selfField_eq_kernelConv]
    exact ⟨h1, fun x => (h2 x).trans hle, fun x y => (h3 x y).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩
  have hK₂0 : 0 ≤ K₂ := le_trans (ContinuousLinearMap.opNorm_nonneg _) ((hE2 0 h0I).2.1 0)
  -- `∇²E` is jointly continuous; `C²` characteristics
  have hcont : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (selfField ω f p.1)) p.2)
      (Icc (-(T + 1)) (T + 1) ×ˢ univ) :=
    continuousOn_fderiv_of_holder (G := fun τ x => fderiv ℝ (selfField ω f τ) x) hγ
      hf.field_fderiv_continuous.continuousOn
      (fun τ hτ => ((contDiff_succ_iff_fderiv (n := 1)).mp (hE2 τ hτ).1).2.2.differentiable
        one_ne_zero)
      (fun τ hτ x y => (hE2 τ hτ).2.2 x y)
  have hφC2 := characteristic_C2_of_bound hω hf hφ (a := -(T + 1)) (b := T + 1) (K := K₁) (K₂ := K₂)
    (fun τ hτ => (hE2 τ hτ).1) (fun τ hτ x => (hE1 τ hτ).2.1 x)
    (fun τ hτ x => (hE2 τ hτ).2.1 x) hcont
  have hD2b : ∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ z,
      ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ D₂ := by
    intro s hs t ht z
    refine ((hφC2 s hs t ht).2 z).2.trans ?_
    have ha := hst s hs t ht
    have hb : Real.exp (3 * (1 + K₁) * |s - t|) ≤ Real.exp (3 * (1 + K₁) * (2 * T + 2)) :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ha (by linarith))
    calc K₂ * |s - t| * Real.exp (3 * (1 + K₁) * |s - t|)
        ≤ K₂ * (2 * T + 2) * Real.exp (3 * (1 + K₁) * (2 * T + 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left ha hK₂0) hb (Real.exp_pos _).le
            (mul_nonneg hK₂0 (by linarith))
      _ = D₂ := hD₂.symm
  refine ⟨fun t ht x => (hE' t ht x).trans hC1, fun t ht => (hE2 t ht).1,
    fun t ht x => ((hE1 t ht).2.1 x).trans hC2, fun t ht x => ?_,
    fun t ht x => (((hZ' t ht).2.2.2.2.1 x).2).trans hC4, fun t ht => ?_,
    fun t ht => ⟨(hρC1 t ht).1, fun x => ((hρC1 t ht).2.1 x).trans hC6⟩,
    fun s hs t ht => ⟨(hφC2 s hs t ht).1,
      fun z => ⟨(hDb s hs t ht z).trans hC7, (hD2b s hs t ht z).trans hC8⟩⟩,
    fun s hs t ht => ?_,
    fun t ht z => ((hZ' t ht).2.1 z).trans (mul_le_mul_of_nonneg_right hC10 (hD.W_pos _).le),
    fun t ht z => ((hgf t ht).2.1 z).trans (mul_le_mul_of_nonneg_right hC11 (hD.W_pos _).le),
    fun t ht x x' v hxx => ?_⟩
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one]
    exact ((hE2 t ht).2.1 x).trans hC3
  · have hloc : ∀ x y : Pos, ‖x - y‖ ≤ 1 →
        ‖spatialDensity f t x - spatialDensity f t y‖ ≤ Hρ * ‖x - y‖ ^ (α₀ * α₀) := by
      intro x y hxy
      rw [Real.norm_eq_abs]
      exact (hρH t ht x y).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge' (norm_nonneg _) hxy hγ.le hγα) hHρ0)
    exact (vpLong_holderWith_of_local hγ.le hHρ0 hloc
      (fun x => by rw [Real.norm_eq_abs]; exact habs t ht x)).mono
      (Real.toNNReal_le_toNNReal hC5)
  · exact (vpLong_holderWith_of_local hγ.le hCD0 (hDH' s hs t ht) (hDb s hs t ht)).mono
      (Real.toNNReal_le_toNNReal hC9)
  · have h := (hgf t ht).2.2 (x, v) (x', v) (by rw [norm_phase_sub_same_vel]; exact hxx)
    rw [norm_phase_sub_same_vel] at h
    refine h.trans ?_
    have hp : 0 ≤ ‖x - x'‖ ^ (α₀ * α₀) := Real.rpow_nonneg (norm_nonneg _) _
    calc H₁f * W (φ 0 t (x, v)) * ‖x - x'‖ ^ (α₀ * α₀)
        ≤ H₁f * (K₀ * angleBr v ^ (-n)) * ‖x - x'‖ ^ (α₀ * α₀) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left ((hZ' t ht).2.2.1 x v) hH₁f0) hp
      _ = (H₁f * K₀) * ‖x - x'‖ ^ (α₀ * α₀) * angleBr v ^ (-n) := by ring
      _ ≤ C * ‖x - x'‖ ^ (α₀ * α₀) * angleBr v ^ (-n) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC12 hp) (hang v)

/-- **The regularity bootstrap restricted to `[-1, T+1]`** (rev3 R3.2.1, L514-540; B.2.9): the
form used by `vp_bounds_long`. The field bound `C_E` is assumed on `[-(T+1), T+1]`, the twelve
bounds of `VPBoundsLong` are concluded on `[-1, T+1]`. Proof: restrict
`vpLong_regularity_chain_symm`, since `[-1, T+1] ⊆ [-(T+1), T+1]` for `T > 0`. -/
theorem vpLong_regularity_chain {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hD : IsLongDatum W n fin) (CE : ℝ) :
    ∃ C α : ℝ, α ∈ Ioo (0 : ℝ) 1 ∧ ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsClassicalVPSolution ω f → f 0 = fin → IsVlasovCharacteristic ω f φ →
      (∀ t ∈ Icc (-(T + 1)) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ CE) →
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ x, ‖selfField ω f t x‖ ≤ C) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (selfField ω f t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ C) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ x, ‖iteratedFDeriv ℝ 2 (selfField ω f t) x‖ ≤ C) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ x, spatialDensity f t x ≤ C) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1),
        HolderWith (Real.toNNReal C) (Real.toNNReal α) (spatialDensity f t)) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ContDiff ℝ 1 (spatialDensity f t) ∧
        ∀ x, ‖fderiv ℝ (spatialDensity f t) x‖ ≤ C) ∧
      (∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ t ∈ Icc (-1 : ℝ) (T + 1),
        ContDiff ℝ 2 (φ s t) ∧
          ∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ C ∧ ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ C) ∧
      (∀ s ∈ Icc (-1 : ℝ) (T + 1), ∀ t ∈ Icc (-1 : ℝ) (T + 1),
        HolderWith (Real.toNNReal C) (Real.toNNReal α) (fderiv ℝ (φ s t))) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ z, f t z ≤ C * W (φ 0 t z)) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ z, ‖fderiv ℝ (f t) z‖ ≤ C * W (φ 0 t z)) ∧
      (∀ t ∈ Icc (-1 : ℝ) (T + 1), ∀ x x' v : Pos, ‖x - x'‖ ≤ 1 →
        ‖fderiv ℝ (f t) (x, v) - fderiv ℝ (f t) (x', v)‖ ≤
          C * ‖x - x'‖ ^ α * angleBr v ^ (-n)) := by
  obtain ⟨C, α, hα, h⟩ := vpLong_regularity_chain_symm hω hT hD CE
  refine ⟨C, α, hα, fun f φ hf hf0 hφ hE => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := h f φ hf hf0 hφ hE
  have r : ∀ t ∈ Icc (-1 : ℝ) (T + 1), t ∈ Icc (-(T + 1)) (T + 1) := fun t ht =>
    ⟨by linarith [ht.1], ht.2⟩
  exact ⟨fun t ht => h1 t (r t ht), fun t ht => h2 t (r t ht), fun t ht => h3 t (r t ht),
    fun t ht => h4 t (r t ht), fun t ht => h5 t (r t ht), fun t ht => h6 t (r t ht),
    fun t ht => h7 t (r t ht), fun s hs t ht => h8 s (r s hs) t (r t ht),
    fun s hs t ht => h9 s (r s hs) t (r t ht), fun t ht => h10 t (r t ht),
    fun t ht => h11 t (r t ht), fun t ht => h12 t (r t ht)⟩

end CoulombCutoff
