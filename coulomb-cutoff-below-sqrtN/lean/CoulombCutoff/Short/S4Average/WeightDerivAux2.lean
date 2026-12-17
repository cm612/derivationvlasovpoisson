module

public import CoulombCutoff.Short.S4Average.WeightDerivAux
public import CoulombCutoff.Short.S4Average.Weights
public import CoulombCutoff.Short.S4Average.VisitH
public import CoulombCutoff.Short.S3Product.ForceRows
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Derivative of the weights: the derivative of `∑_{k≠i} H_{ik}` along the particle flow

Auxiliary to `WeightDeriv.lean` (rev4 L636-645, node A.S4.14).  Explicit derivative of
`s ↦ H(t+s, Y₁(s), Y₂(s))` for `C¹` curves `Y₁, Y₂` (the particles `Φ_s Z_i`, `Φ_s Z_k`):

* `kernD r R R'` is the derivative of `R ↦ r² (r² + |R|²)^{-3/2}` in direction `R'`, with
  `|kernD r R R'| ≤ (3/(2r)) r² (r² + |R|²)^{-3/2} |R'|`;
* `AvgCtx.pathDeriv` is `d/ds φ_{t+s+σ, t+s}(Y_s)` (`IsVlasovCharacteristic.hasDerivAt_path`);
* `AvgCtx.hasDerivAt_Iint_curve`: differentiation under the `σ`-integral (dominated
  convergence, `intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le`);
* `AvgCtx.hasDerivAt_rowH_flow`: the derivative of the row sum along the particle flow,
  `∑_{k≠i} AvgCtx.HvisitDeriv`, given local `C¹` data of the characteristics on a time window
  containing `[t - ε₀ - τ log²N, t + ε₀ + τ log²N]`.

Differs from the paper: the paper differentiates without comment; here the hypotheses of
differentiation under the integral are checked (the window may leave `[-1, T+1]`, so the `C¹` data
come from `charC1Data_local` or, on `[-1, T+1]`, from `charC1Data_of_fderiv_bound`).

Main declarations: `kernD`, `AvgCtx.pathDeriv`, `AvgCtx.IintDeriv`, `AvgCtx.HvisitDeriv`,
`AvgCtx.hasDerivAt_Iint_curve`, `AvgCtx.hasDerivAt_rowH_flow`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Filter Topology MeasureTheory

/-- Derivative of `R ↦ r² (r² + |R|²)^{-3/2}` in direction `R'`:
`-3 (r² (r² + |R|²)^{-3/2}) ⟨R, R'⟩ / (r² + |R|²)`. -/
noncomputable def kernD (r : ℝ) (R R' : Pos) : ℝ :=
  -3 * (r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) * (inner ℝ R R' / (r ^ 2 + ‖R‖ ^ 2))

/-- Chain rule for the kernel `r² (r² + |R|²)^{-3/2}` along a curve. -/
theorem hasDerivAt_kernel_comp {r : ℝ} (hr : 0 < r) {R : ℝ → Pos} {R' : Pos} {s₀ : ℝ}
    (hR : HasDerivAt R R' s₀) :
    HasDerivAt (fun s => r ^ 2 / (r ^ 2 + ‖R s‖ ^ 2) ^ (3 / 2 : ℝ)) (kernD r (R s₀) R') s₀ := by
  have hq0 : 0 < r ^ 2 + ‖R s₀‖ ^ 2 := by positivity
  have hq : HasDerivAt (fun s => r ^ 2 + ‖R s‖ ^ 2) (2 * inner ℝ (R s₀) R') s₀ :=
    (hR.norm_sq).const_add _
  have hp := hq.rpow_const (p := 3 / 2) (Or.inl hq0.ne')
  have hd := (hasDerivAt_const s₀ (r ^ 2)).div hp (by positivity)
  convert hd using 1
  unfold kernD
  obtain ⟨q, hqd⟩ : ∃ q, q = r ^ 2 + ‖R s₀‖ ^ 2 := ⟨_, rfl⟩
  rw [← hqd] at hq0 ⊢
  obtain ⟨A, hA⟩ : ∃ A, A = q ^ (1 / 2 : ℝ) := ⟨_, rfl⟩
  have hA0 : 0 < A := by rw [hA]; exact Real.rpow_pos_of_pos hq0 _
  have hAA : A * A = q := by
    rw [hA, ← Real.rpow_add hq0]; norm_num
  have h32 : q ^ (3 / 2 : ℝ) = q * A := by
    rw [hA, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hq0, Real.rpow_one]
  have h12 : q ^ ((3 / 2 : ℝ) - 1) = A := by rw [hA]; norm_num
  rw [h32, h12]
  field_simp
  rw [← hAA]
  ring

/-- `|kernD r R R'| ≤ (3/(2r)) r² (r² + |R|²)^{-3/2} |R'|` (`2 r |R| ≤ r² + |R|²`). -/
theorem abs_kernD_le {r : ℝ} (hr : 0 < r) (R R' : Pos) :
    |kernD r R R'| ≤ 3 / (2 * r) * (r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) * ‖R'‖ := by
  have hq0 : 0 < r ^ 2 + ‖R‖ ^ 2 := by positivity
  have hk0 : 0 ≤ r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ) := by positivity
  have hin : |inner ℝ R R'| ≤ ‖R‖ * ‖R'‖ := abs_real_inner_le_norm R R'
  have h2 : ‖R‖ / (r ^ 2 + ‖R‖ ^ 2) ≤ 1 / (2 * r) := by
    rw [div_le_div_iff₀ hq0 (by positivity)]
    nlinarith [sq_nonneg (r - ‖R‖)]
  rw [kernD, abs_mul, abs_mul, abs_of_nonneg hk0, abs_div, abs_of_pos hq0]
  have h3 : |inner ℝ R R'| / (r ^ 2 + ‖R‖ ^ 2) ≤ 1 / (2 * r) * ‖R'‖ := by
    calc |inner ℝ R R'| / (r ^ 2 + ‖R‖ ^ 2) ≤ ‖R‖ * ‖R'‖ / (r ^ 2 + ‖R‖ ^ 2) :=
          div_le_div_of_nonneg_right hin hq0.le
      _ = ‖R‖ / (r ^ 2 + ‖R‖ ^ 2) * ‖R'‖ := by ring
      _ ≤ 1 / (2 * r) * ‖R'‖ := mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
  calc |(-3 : ℝ)| * (r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) *
        (|inner ℝ R R'| / (r ^ 2 + ‖R‖ ^ 2))
      ≤ 3 * (r ^ 2 / (r ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ)) * (1 / (2 * r) * ‖R'‖) := by
        rw [show |(-3 : ℝ)| = 3 by norm_num]
        exact mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-- `kernD` is additive in the direction. -/
theorem kernD_add (r : ℝ) (R R₁ R₂ : Pos) : kernD r R (R₁ + R₂) = kernD r R R₁ + kernD r R R₂ := by
  simp only [kernD, inner_add_right]; ring

/-- `kernD` is jointly continuous (`r > 0`). -/
theorem continuous_kernD {r : ℝ} (hr : 0 < r) :
    Continuous fun p : Pos × Pos => kernD r p.1 p.2 := by
  unfold kernD
  have hq : Continuous fun p : Pos × Pos => r ^ 2 + ‖p.1‖ ^ 2 := by fun_prop
  have hq0 : ∀ p : Pos × Pos, r ^ 2 + ‖p.1‖ ^ 2 ≠ 0 := fun p => by positivity
  have h1 : Continuous fun p : Pos × Pos => (r ^ 2 + ‖p.1‖ ^ 2) ^ (3 / 2 : ℝ) :=
    hq.rpow_const fun _ => Or.inr (by norm_num)
  have h2 : Continuous fun p : Pos × Pos => r ^ 2 / (r ^ 2 + ‖p.1‖ ^ 2) ^ (3 / 2 : ℝ) :=
    continuous_const.div h1 fun p => by positivity
  have h3 : Continuous fun p : Pos × Pos => inner ℝ p.1 p.2 / (r ^ 2 + ‖p.1‖ ^ 2) :=
    (continuous_fst.inner continuous_snd).div hq hq0
  exact (continuous_const.mul h2).mul h3

/-- Bound of a continuous function on a compact rectangle. -/
theorem exists_bound_rect {E : Type*} [NormedAddCommGroup E] {g : ℝ × ℝ → E} (hg : Continuous g)
    (A B : ℝ) : ∃ M : ℝ, ∀ s ∈ Icc (-A) A, ∀ σ ∈ Icc (-B) B, ‖g (s, σ)‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hg.continuousOn (s := Icc (-A) A ×ˢ Icc (-B) B)
  exact ⟨M, fun s hs σ hσ => hM (s, σ) ⟨hs, hσ⟩⟩

/-- The characteristic field `(v, E(t, x))` of a classical solution is jointly continuous. -/
theorem IsClassicalVPSolution.continuous_vlasovField {ω : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) :
    Continuous fun p : ℝ × Phase => vlasovField (selfField ω f) p.1 p.2 :=
  (continuous_snd.comp continuous_snd).prodMk
    (hf.field_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))

/-- The particle field is continuous (for a continuous kernel). -/
theorem continuous_particleField {N : ℕ} {Kε : Pos → Pos} (hK : Continuous Kε) :
    Continuous (particleField (N := N) Kε) := by
  unfold particleField particleForce
  refine continuous_pi fun i => ?_
  have hs : Continuous fun Z : Config N => ∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1) :=
    continuous_finsetSum _ fun j _ => hK.comp
      ((continuous_fst.comp (continuous_apply i)).sub (continuous_fst.comp (continuous_apply j)))
  have hs' : Continuous fun Z : Config N =>
      (N : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, Kε ((Z i).1 - (Z j).1) := by
    fun_prop
  exact (continuous_snd.comp (continuous_apply i)).prodMk hs'

/-- The integrand of `I` is continuous in `σ`. -/
theorem AvgCtx.continuous_Iint_integrand {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (y₁ y₂ : Phase) :
    Continuous fun σ => Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2 /
      (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ) := by
  have hr0 := r0Scale_pos hN
  have hφc := hφ.continuous_aux hf
  have hp : ∀ y : Phase, Continuous fun σ : ℝ => c.pathAt t σ y := fun y =>
    hφc.comp ((continuous_const.add continuous_id).prodMk (continuous_const.prodMk continuous_const))
  have h1 : Continuous fun σ : ℝ => ‖c.relPos t σ y₁ y₂‖ :=
    ((continuous_fst.comp (hp y₁)).sub (continuous_fst.comp (hp y₂))).norm
  have h2 : Continuous fun σ : ℝ => (r0Scale N ^ 2 + ‖c.relPos t σ y₁ y₂‖ ^ 2) ^ (3 / 2 : ℝ) :=
    (continuous_const.add (h1.pow 2)).rpow_const fun _ => Or.inr (by norm_num)
  have h3 : Continuous fun σ : ℝ => Real.exp (-|σ| / tauScale N) * r0Scale N ^ 2 :=
    (Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)).mul continuous_const
  exact h3.div h2 fun σ => by positivity

/-- `d/ds φ_{t+s+σ, t+s}(Y_s)` at a time `s`, with `b = t + s`, `r = t + s + σ`, `y = Y_s`,
`y' = Ẏ_s`: `V(r, φ_{r,b}(y)) + ∇φ_{r,b}(y) (y' - V(b, y))`
(`IsVlasovCharacteristic.hasDerivAt_path`). -/
noncomputable def AvgCtx.pathDeriv (c : AvgCtx) (b r : ℝ) (y y' : Phase) : Phase :=
  vlasovField (selfField c.ω c.f) r (c.φ r b y) +
    fderiv ℝ (c.φ r b) y (y' - vlasovField (selfField c.ω c.f) b y)

/-- The derivative of `I(t, ·, ·)` along curves through `y₁, y₂` with velocities `y₁', y₂'`:
`∫ e^{-|σ|/τ} kernD(R_σ, (pathDeriv₁ - pathDeriv₂)_x) dσ`. -/
noncomputable def AvgCtx.IintDeriv (c : AvgCtx) (N : ℕ) (t : ℝ) (y₁ y₂ y₁' y₂' : Phase) : ℝ :=
  ∫ σ in (-(tauScale N * Real.log N ^ 2))..(tauScale N * Real.log N ^ 2),
    Real.exp (-|σ| / tauScale N) * kernD (r0Scale N) (c.relPos t σ y₁ y₂)
      ((c.pathDeriv t (t + σ) y₁ y₁').1 - (c.pathDeriv t (t + σ) y₂ y₂').1)

/-- The derivative of `H = I/(1+I) + (1 + |x₁ - x₂|²/m²)^{-2}` along curves through `y₁, y₂`
with velocities `y₁', y₂'`. -/
noncomputable def AvgCtx.HvisitDeriv (c : AvgCtx) (N : ℕ) (t : ℝ) (y₁ y₂ y₁' y₂' : Phase) : ℝ :=
  c.IintDeriv N t y₁ y₂ y₁' y₂' / (1 + c.Iint N t y₁ y₂) ^ 2 +
    2 * inner ℝ (y₁.1 - y₂.1) (y₁'.1 - y₂'.1) / mScale N ^ 2 * (-2) *
      (1 + ‖y₁.1 - y₂.1‖ ^ 2 / mScale N ^ 2) ^ ((-2 : ℝ) - 1)

/-- **Differentiation of `I` along curves** (dominated convergence under the `σ`-integral).
For `C¹` curves `Y₁, Y₂` staying in the ball of radius `ρ` for `|s| ≤ ε₀`, and `C¹` data of the
characteristics on a window `[a, b] ⊇ [t - ε₀ - τ log²N, t + ε₀ + τ log²N]`,
`s ↦ I(t + s, Y₁ s, Y₂ s)` has derivative `IintDeriv` at `0`. -/
theorem AvgCtx.hasDerivAt_Iint_curve {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b ρ B ε₀ t : ℝ}
    (hC1 : CharC1Data c.φ a b ρ B) (hε₀ : 0 < ε₀)
    (ha : a ≤ t - ε₀ - tauScale N * Real.log N ^ 2)
    (hb : t + ε₀ + tauScale N * Real.log N ^ 2 ≤ b)
    {Y₁ Y₂ Y₁' Y₂' : ℝ → Phase} (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂' s) s) (hY₁' : Continuous Y₁') (hY₂' : Continuous Y₂')
    (hρ₁ : ∀ s, |s| ≤ ε₀ → ‖Y₁ s‖ < ρ) (hρ₂ : ∀ s, |s| ≤ ε₀ → ‖Y₂ s‖ < ρ) :
    HasDerivAt (fun s => c.Iint N (t + s) (Y₁ s) (Y₂ s))
      (c.IintDeriv N t (Y₁ 0) (Y₂ 0) (Y₁' 0) (Y₂' 0)) 0 := by
  obtain ⟨W, hW⟩ : ∃ W, W = tauScale N * Real.log N ^ 2 := ⟨_, rfl⟩
  have hτ := tauScale_pos hN
  have hr0 := r0Scale_pos hN
  have hW0 : 0 ≤ W := by rw [hW]; positivity
  rw [← hW] at ha hb
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ → ℝ, F = fun s σ => Real.exp (-|σ| / tauScale N) *
      r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos (t + s) σ (Y₁ s) (Y₂ s)‖ ^ 2) ^ (3 / 2 : ℝ) :=
    ⟨_, rfl⟩
  obtain ⟨F', hF'⟩ : ∃ F' : ℝ → ℝ → ℝ, F' = fun s σ => Real.exp (-|σ| / tauScale N) *
      kernD (r0Scale N) (c.relPos (t + s) σ (Y₁ s) (Y₂ s))
        ((c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
          (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1) := ⟨_, rfl⟩
  have hI : (fun s => c.Iint N (t + s) (Y₁ s) (Y₂ s)) = fun s => ∫ σ in (-W)..W, F s σ := by
    funext s; rw [hF, hW]; rfl
  have hID : c.IintDeriv N t (Y₁ 0) (Y₂ 0) (Y₁' 0) (Y₂' 0) = ∫ σ in (-W)..W, F' 0 σ := by
    rw [hF', hW]; simp only [add_zero]; rfl
  rw [hI, hID]
  have hφc := hφ.continuous_aux hf
  have hVc := hf.continuous_vlasovField
  have hY₁c : Continuous Y₁ := continuous_iff_continuousAt.2 fun s => (hY₁ s).continuousAt
  have hY₂c : Continuous Y₂ := continuous_iff_continuousAt.2 fun s => (hY₂ s).continuousAt
  -- membership of the times in the window
  have hmem : ∀ s σ : ℝ, |s| ≤ ε₀ → σ ∈ Icc (-W) W → t + s + σ ∈ Icc a b ∧ t + s ∈ Icc a b := by
    intro s σ hs hσ
    obtain ⟨hs1, hs2⟩ := abs_le.1 hs
    exact ⟨⟨by linarith [hσ.1], by linarith [hσ.2]⟩, ⟨by linarith, by linarith⟩⟩
  have huIoc : ∀ σ ∈ uIoc (-W) W, σ ∈ Icc (-W) W := fun σ hσ => by
    rw [uIoc_of_le (by linarith)] at hσ; exact ⟨hσ.1.le, hσ.2⟩
  -- bounds
  have hbd : ∀ (Y Y' : ℝ → Phase), Continuous Y → Continuous Y' →
      (∀ s, |s| ≤ ε₀ → ‖Y s‖ < ρ) → ∃ P : ℝ, ∀ s, |s| ≤ ε₀ → ∀ σ ∈ Icc (-W) W,
        ‖c.pathDeriv (t + s) (t + s + σ) (Y s) (Y' s)‖ ≤ P := by
    intro Y Y' hYc hY'c hYρ
    obtain ⟨M₁, hM₁⟩ := exists_bound_rect (g := fun p : ℝ × ℝ =>
      vlasovField (selfField c.ω c.f) (t + p.1 + p.2) (c.φ (t + p.1 + p.2) (t + p.1) (Y p.1)))
      (hVc.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1 + p.2).prodMk
        (hφc.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1 + p.2).prodMk
          ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1).prodMk
            (hYc.comp continuous_fst)))))) ε₀ W
    obtain ⟨M₂, hM₂⟩ := exists_bound_rect (g := fun p : ℝ × ℝ =>
      Y' p.1 - vlasovField (selfField c.ω c.f) (t + p.1) (Y p.1))
      ((hY'c.comp continuous_fst).sub (hVc.comp
        ((by fun_prop : Continuous fun p : ℝ × ℝ => t + p.1).prodMk (hYc.comp continuous_fst))))
      ε₀ W
    refine ⟨M₁ + max B 0 * M₂, fun s hs σ hσ => ?_⟩
    have hs' : s ∈ Icc (-ε₀) ε₀ := abs_le.1 hs
    obtain ⟨hr, hb'⟩ := hmem s σ hs hσ
    have hn := hC1.norm_le _ hr _ hb' (Y s) (hYρ s hs)
    unfold AvgCtx.pathDeriv
    refine (norm_add_le _ _).trans (add_le_add (hM₁ s hs' σ hσ) ?_)
    refine ((ContinuousLinearMap.le_opNorm _ _)).trans (mul_le_mul (hn.trans (le_max_left _ _))
      (hM₂ s hs' σ hσ) (norm_nonneg _) (le_max_right _ _))
  obtain ⟨P₁, hP₁⟩ := hbd Y₁ Y₁' hY₁c hY₁' hρ₁
  obtain ⟨P₂, hP₂⟩ := hbd Y₂ Y₂' hY₂c hY₂' hρ₂
  -- the kernel is at most `κ₀ = r₀² / (r₀²)^{3/2}`
  have hκ : ∀ R : Pos, r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖R‖ ^ 2) ^ (3 / 2 : ℝ) ≤
      r0Scale N ^ 2 / (r0Scale N ^ 2) ^ (3 / 2 : ℝ) := fun R =>
    div_le_div_of_nonneg_left (by positivity) (by positivity)
      (Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖R‖]) (by norm_num))
  have hexp : ∀ σ : ℝ, Real.exp (-|σ| / tauScale N) ≤ 1 := fun σ => by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [abs_nonneg σ]) hτ.le
  have hball : ∀ s ∈ Metric.ball (0 : ℝ) ε₀, |s| ≤ ε₀ := fun s hs => by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hs; exact hs.le
  -- derivative in `s` of the integrand
  have hdiff : ∀ σ ∈ Icc (-W) W, ∀ s, |s| ≤ ε₀ → HasDerivAt (fun s => F s σ) (F' s σ) s := by
    intro σ hσ s hs
    obtain ⟨hr, hb'⟩ := hmem s σ hs hσ
    have hp : ∀ (Y Y' : ℝ → Phase), (∀ s, HasDerivAt Y (Y' s) s) → ‖Y s‖ < ρ →
        HasDerivAt (fun s => (c.φ (t + s + σ) (t + s) (Y s)).1)
          (c.pathDeriv (t + s) (t + s + σ) (Y s) (Y' s)).1 s := by
      intro Y Y' hY hYρ
      have := hφ.hasDerivAt_path hf (hY s) (hC1.hasFDerivAt _ hr _ hb' (Y s) hYρ)
      exact HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos)
        s hasFDerivAt_fst this
    have hR : HasDerivAt (fun s => c.relPos (t + s) σ (Y₁ s) (Y₂ s))
        ((c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
          (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1) s :=
      (hp Y₁ Y₁' hY₁ (hρ₁ s hs)).sub (hp Y₂ Y₂' hY₂ (hρ₂ s hs))
    have hk := (hasDerivAt_kernel_comp hr0 hR).const_mul (Real.exp (-|σ| / tauScale N))
    have e : (fun s => F s σ) = fun s => Real.exp (-|σ| / tauScale N) *
        (r0Scale N ^ 2 / (r0Scale N ^ 2 + ‖c.relPos (t + s) σ (Y₁ s) (Y₂ s)‖ ^ 2) ^
          (3 / 2 : ℝ)) := by
      funext s; simp only [hF]; rw [mul_div_assoc]
    rw [e, hF']
    exact hk
  have key := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (F := F) (F' := F') (x₀ := (0 : ℝ)) (a := -W) (b := W)
    (bound := fun _ => 3 / (2 * r0Scale N) * (r0Scale N ^ 2 / (r0Scale N ^ 2) ^ (3 / 2 : ℝ)) *
      (P₁ + P₂))
    (Metric.ball_mem_nhds (0 : ℝ) hε₀)
    (Filter.Eventually.of_forall fun s => by
      rw [hF]; exact (c.continuous_Iint_integrand hf hφ hN (t + s) (Y₁ s) (Y₂ s)).aestronglyMeasurable)
    (by rw [hF]; exact (c.continuous_Iint_integrand hf hφ hN (t + 0) (Y₁ 0) (Y₂ 0)).intervalIntegrable _ _)
    ?meas
    (Filter.Eventually.of_forall fun σ hσ s hs => ?bound)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun σ hσ s hs =>
      hdiff σ (huIoc σ hσ) s (hball s hs))
  · exact key.2
  case meas =>
    have hcont : ContinuousOn (F' 0) (Icc (-W) W) := by
      have hpd : ∀ (y y' : Phase), ‖y‖ < ρ → ContinuousOn
          (fun σ => c.pathDeriv (t + 0) (t + 0 + σ) y y') (Icc (-W) W) := by
        intro y y' hy
        have hmaps : MapsTo (fun σ : ℝ => t + 0 + σ) (Icc (-W) W) (Icc a b) := fun σ hσ =>
          (hmem 0 σ (by rw [abs_zero]; exact hε₀.le) hσ).1
        have h0 : t + 0 ∈ Icc a b := (hmem 0 0 (by rw [abs_zero]; exact hε₀.le)
          ⟨by linarith, hW0⟩).2
        have h1 : ContinuousOn (fun σ => fderiv ℝ (c.φ (t + 0 + σ) (t + 0)) y) (Icc (-W) W) :=
          (hC1.continuousOn _ h0 y hy).comp (continuousOn_const.add continuousOn_id) hmaps
        have hl : Continuous fun σ : ℝ => t + 0 + σ := by fun_prop
        have h3 : Continuous fun σ : ℝ => c.φ (t + 0 + σ) (t + 0) y :=
          hφc.comp (hl.prodMk (continuous_const : Continuous fun _ : ℝ => ((t + 0 : ℝ), y)))
        have h2 : Continuous fun σ : ℝ =>
            vlasovField (selfField c.ω c.f) (t + 0 + σ) (c.φ (t + 0 + σ) (t + 0) y) :=
          hVc.comp (hl.prodMk h3)
        exact h2.continuousOn.add (h1.clm_apply continuousOn_const)
      have hR : Continuous fun σ : ℝ => c.relPos (t + 0) σ (Y₁ 0) (Y₂ 0) := by
        have hp : ∀ y : Phase, Continuous fun σ : ℝ => c.pathAt (t + 0) σ y := fun y =>
          hφc.comp ((continuous_const.add continuous_id).prodMk
            (continuous_const.prodMk continuous_const))
        exact (continuous_fst.comp (hp (Y₁ 0))).sub (continuous_fst.comp (hp (Y₂ 0)))
      have hd : ContinuousOn (fun σ => (c.pathDeriv (t + 0) (t + 0 + σ) (Y₁ 0) (Y₁' 0)).1 -
          (c.pathDeriv (t + 0) (t + 0 + σ) (Y₂ 0) (Y₂' 0)).1) (Icc (-W) W) :=
        (continuous_fst.comp_continuousOn (hpd _ _ (hρ₁ 0 (by rw [abs_zero]; exact hε₀.le)))).sub
          (continuous_fst.comp_continuousOn (hpd _ _ (hρ₂ 0 (by rw [abs_zero]; exact hε₀.le))))
      have hk := (continuous_kernD hr0).comp_continuousOn (hR.continuousOn.prodMk hd)
      rw [hF']
      exact (Real.continuous_exp.comp ((continuous_id.abs.neg).div_const _)).continuousOn.mul hk
    exact (hcont.mono (fun σ hσ => huIoc σ hσ)).aestronglyMeasurable measurableSet_uIoc
  case bound =>
    have hs' := hball s hs
    have hσ' := huIoc σ hσ
    rw [hF', Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have hk := abs_kernD_le hr0 (c.relPos (t + s) σ (Y₁ s) (Y₂ s))
      ((c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
        (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1)
    have hn : ‖(c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
        (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1‖ ≤ P₁ + P₂ :=
      (norm_sub_le _ _).trans (add_le_add ((norm_fst_le _).trans (hP₁ s hs' σ hσ'))
        ((norm_fst_le _).trans (hP₂ s hs' σ hσ')))
    have hc0 : 0 ≤ 3 / (2 * r0Scale N) := by positivity
    calc Real.exp (-|σ| / tauScale N) * |kernD (r0Scale N) (c.relPos (t + s) σ (Y₁ s) (Y₂ s))
          ((c.pathDeriv (t + s) (t + s + σ) (Y₁ s) (Y₁' s)).1 -
            (c.pathDeriv (t + s) (t + s + σ) (Y₂ s) (Y₂' s)).1)|
        ≤ 1 * (3 / (2 * r0Scale N) * (r0Scale N ^ 2 / (r0Scale N ^ 2) ^ (3 / 2 : ℝ)) *
            (P₁ + P₂)) := by
          refine mul_le_mul (hexp σ) (hk.trans ?_) (abs_nonneg _) zero_le_one
          exact mul_le_mul (mul_le_mul_of_nonneg_left (hκ _) hc0) hn (norm_nonneg _)
            (by positivity)
      _ = _ := one_mul _

/-- **Differentiation of `H` along curves** (`hasDerivAt_Iint_curve`, the quotient rule for
`I/(1+I)` and the chain rule for `(1 + |x₁ - x₂|²/m²)^{-2}`). -/
theorem AvgCtx.hasDerivAt_Hvisit_curve {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b ρ B ε₀ t : ℝ}
    (hC1 : CharC1Data c.φ a b ρ B) (hε₀ : 0 < ε₀)
    (ha : a ≤ t - ε₀ - tauScale N * Real.log N ^ 2)
    (hb : t + ε₀ + tauScale N * Real.log N ^ 2 ≤ b)
    {Y₁ Y₂ Y₁' Y₂' : ℝ → Phase} (hY₁ : ∀ s, HasDerivAt Y₁ (Y₁' s) s)
    (hY₂ : ∀ s, HasDerivAt Y₂ (Y₂' s) s) (hY₁' : Continuous Y₁') (hY₂' : Continuous Y₂')
    (hρ₁ : ∀ s, |s| ≤ ε₀ → ‖Y₁ s‖ < ρ) (hρ₂ : ∀ s, |s| ≤ ε₀ → ‖Y₂ s‖ < ρ) :
    HasDerivAt (fun s => c.Hvisit N (t + s) (Y₁ s) (Y₂ s))
      (c.HvisitDeriv N t (Y₁ 0) (Y₂ 0) (Y₁' 0) (Y₂' 0)) 0 := by
  have hI := c.hasDerivAt_Iint_curve hf hφ hN hC1 hε₀ ha hb hY₁ hY₂ hY₁' hY₂' hρ₁ hρ₂
  have hI0 : 0 ≤ c.Iint N (t + 0) (Y₁ 0) (Y₂ 0) := c.Iint_nonneg _ _ _ _
  have h1 : HasDerivAt
      (fun s => c.Iint N (t + s) (Y₁ s) (Y₂ s) / (1 + c.Iint N (t + s) (Y₁ s) (Y₂ s)))
      (c.IintDeriv N t (Y₁ 0) (Y₂ 0) (Y₁' 0) (Y₂' 0) / (1 + c.Iint N t (Y₁ 0) (Y₂ 0)) ^ 2) 0 := by
    have h := hI.div (hI.const_add 1) (by positivity)
    convert h using 1
    rw [add_zero]; ring
  have hd : HasDerivAt (fun s => (Y₁ s).1 - (Y₂ s).1) ((Y₁' 0).1 - (Y₂' 0).1) 0 :=
    (HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos) 0
      hasFDerivAt_fst (hY₁ 0)).sub
      (HasFDerivAt.comp_hasDerivAt (l := Prod.fst) (l' := ContinuousLinearMap.fst ℝ Pos Pos) 0
        hasFDerivAt_fst (hY₂ 0))
  have hu : HasDerivAt (fun s => 1 + ‖(Y₁ s).1 - (Y₂ s).1‖ ^ 2 / mScale N ^ 2)
      (2 * inner ℝ ((Y₁ 0).1 - (Y₂ 0).1) ((Y₁' 0).1 - (Y₂' 0).1) / mScale N ^ 2) 0 :=
    ((hd.norm_sq).div_const _).const_add 1
  have h2 := hu.rpow_const (p := -2) (Or.inl (by positivity))
  unfold AvgCtx.Hvisit AvgCtx.HvisitDeriv
  exact h1.add h2

/-- **Derivative of the row sum along the particle flow**: given `C¹` data of the
characteristics on a window `[a, b] ⊇ [t - ε₀ - τ log²N, t + ε₀ + τ log²N]` and a ball containing
the particles for `|s| ≤ ε₀`, `s ↦ ∑_{k≠i} H_{ik}(t+s, Φ_s Z)` has derivative
`∑_{k≠i} HvisitDeriv(Z_i, Z_k, Ż_i, Ż_k)` at `0`. -/
theorem AvgCtx.hasDerivAt_rowH_flow {c : AvgCtx} (hf : IsClassicalVPSolution c.ω c.f)
    (hφ : IsVlasovCharacteristic c.ω c.f c.φ) {N : ℕ} (hN : 1 ≤ N) {a b ρ B ε₀ t : ℝ}
    (hC1 : CharC1Data c.φ a b ρ B) (hε₀ : 0 < ε₀)
    (ha : a ≤ t - ε₀ - tauScale N * Real.log N ^ 2)
    (hb : t + ε₀ + tauScale N * Real.log N ^ 2 ≤ b)
    {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow (maxCutoffKernel c.ω (shortCutoff N)) Φ)
    (Z : Config N) (i : Fin N) (hρ : ∀ s, |s| ≤ ε₀ → ∀ j, ‖(Φ s Z) j‖ < ρ) :
    HasDerivAt (fun s => c.rowH N (t + s) (Φ s Z) i)
      (∑ k ∈ Finset.univ.erase i, c.HvisitDeriv N t (Z i) (Z k)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z i)
        (particleField (maxCutoffKernel c.ω (shortCutoff N)) Z k)) 0 := by
  have hY : ∀ j s, HasDerivAt (fun s => (Φ s Z) j)
      (particleField (maxCutoffKernel c.ω (shortCutoff N)) (Φ s Z) j) s :=
    fun j s => hasDerivAt_pi.1 (hΦ.deriv Z s) j
  have hΦc : Continuous fun s => Φ s Z :=
    continuous_iff_continuousAt.2 fun s => (hΦ.deriv Z s).continuousAt
  have hY' : ∀ j, Continuous fun s => particleField (maxCutoffKernel c.ω (shortCutoff N)) (Φ s Z) j :=
    fun j => (continuous_apply j).comp ((continuous_particleField
      (continuous_maxCutoffKernel _ (shortCutoff_pos hN))).comp hΦc)
  unfold AvgCtx.rowH
  have h := HasDerivAt.fun_sum (u := Finset.univ.erase i) (fun k _ =>
    c.hasDerivAt_Hvisit_curve hf hφ hN hC1 hε₀ ha hb (hY i) (hY k) (hY' i) (hY' k)
      (fun s hs => hρ s hs i) (fun s hs => hρ s hs k))
  simpa only [hΦ.zero] using h

end CoulombCutoff
