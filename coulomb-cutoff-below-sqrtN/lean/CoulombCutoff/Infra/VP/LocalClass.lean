module

public import CoulombCutoff.Infra.VP.Apriori.Frame
public import CoulombCutoff.Infra.VP.BoundsParts.Stages
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import CoulombCutoff.Infra.VP.LocalFlow
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Local existence (A.I5.2): the data class and the iteration class

Part of the decomposition of A.I5.2 (route in `harness/notes/A.I5.md`). Auxiliary, not a numbered
paper item (the paper cites Grass, Thm 4.2.1, rev4 L277--279).

* `IsLocalDatum A c f_in`: positive `C¹` probability density with the pointwise tail
  `f_in ≤ A e^{-c|v|}` and *some* bound on `∇ log f_in`. The local existence time depends only on
  `ω, A, c` (not on the bound of `∇ log f_in`): this is what makes the continuation argument of
  A.I5.3 work with the zeroth-order a priori bound (A.I5.1) alone. A short datum is a local datum
  (`IsShortDatum.isLocalDatum`); so is `f_t` for a solution (`Continuation.lean`).
* `IsLEClass δ A c H₀ α f`: time-clamped (to `[-δ, δ]`) densities with unit mass, the tail
  `f ≤ A e^{-c(|v|-1)_+}` and log-Hölder bound `H₀`, `α`. Consequences: `ρ ∈ L¹ ∩ L^∞` Hölder,
  `E` bounded, log-Lipschitz, `C¹` with bounded Hölder `∇E` (A.I3.2, A.I3.3, A.I3.5 via
  `kernelConv_C1_holder`), jointly continuous with `∇E`; a global measure-preserving flow.

Main declarations: `IsLocalDatum`, `IsShortDatum.isLocalDatum`, `clampLE`, `IsLEClass`,
`IsLEClass.density_bounds`, `IsLEClass.continuous_selfField`, `IsLEClass.selfField_bounds`,
`IsLEClass.continuous_fderiv_selfField`, `IsLEClass.exists_flow`, `IsLocalDatum.isLEClass_const`.
Auxiliary: `IsLEClass.tail_const_pos`, `IsLEClass.le_exp_norm`, `IsLEClass.integrable_slice`,
Scheffé's lemma `tendsto_integral_abs_sub_of_tendsto`, `continuous_of_logLipschitz`. Joint
continuity of `E` is proved as uniform convergence `E_t → E_{t₀}` (Scheffé applied to `ρ_t → ρ_{t₀}`
in `L¹(ℝ³)`, pointwise convergence of `ρ` by dominated convergence in `v`) plus continuity of
`E_{t₀}` (log-Lipschitz), rather than by Scheffé on `f_t` in phase space.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- Data for local existence: positive `C¹` probability density with pointwise velocity tail
`f_in(x, v) ≤ A e^{-c|v|}` and bounded `∇ log f_in` (bound not quantified). -/
structure IsLocalDatum (A c : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < fin z
  /-- `C¹` regularity. -/
  contDiff : ContDiff ℝ 1 fin
  /-- Integrability. -/
  integrable : Integrable fin
  /-- Unit mass. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- Pointwise exponential velocity tail. -/
  le_exp : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))
  /-- `∇ log f_in` is bounded (qualitatively). -/
  grad_log_bdd : ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁

/-- A short datum is a local datum, with `A = A(c, M, B)` (`IsShortDatum.exists_le_exp`). -/
theorem IsShortDatum.isLocalDatum (c M B : ℝ) :
    ∃ A : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → IsLocalDatum A c fin := by
  obtain ⟨A, -, hA⟩ := IsShortDatum.exists_le_exp c M B
  exact ⟨A, fun fin h => ⟨h.c_pos, h.pos, h.contDiff.of_le (by norm_num), h.integrable,
    h.integral_eq_one, hA fin h, ⟨B, h.grad_log_le⟩⟩⟩

/-- Clamp of the time to `[-δ, δ]`. -/
def clampLE (δ t : ℝ) : ℝ := max (-δ) (min δ t)

/-- `clampLE δ 0 = 0` for `δ ≥ 0`. -/
theorem clampLE_zero {δ : ℝ} (hδ : 0 ≤ δ) : clampLE δ 0 = 0 := by
  simp [clampLE, hδ]

/-- The iteration class of the local existence proof: densities clamped in time to `[-δ, δ]`,
jointly continuous, positive, with tail `A e^{-c(|v|-1)_+}`, unit mass, and `log f_t` locally
`α`-Hölder with constant `H₀` (uniformly in `t`). -/
structure IsLEClass (δ A c H₀ α : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Clamped in time. -/
  clamp : ∀ t, f t = f (clampLE δ t)
  /-- Joint continuity. -/
  continuous : Continuous (fun p : ℝ × Phase => f p.1 p.2)
  /-- Positivity. -/
  pos : ∀ t z, 0 < f t z
  /-- Tail: displacement at most `1` from a datum with tail `A e^{-c|v|}`. -/
  le_exp : ∀ t z, f t z ≤ A * Real.exp (-(c * max 0 (‖z.2‖ - 1)))
  /-- Integrability. -/
  integrable : ∀ t, Integrable (f t)
  /-- Unit mass. -/
  integral_eq_one : ∀ t, ∫ z, f t z = 1
  /-- `log f_t` is locally `α`-Hölder with constant `H₀`. -/
  log_holder : ∀ t (z z' : Phase), ‖z - z'‖ ≤ 1 →
    |Real.log (f t z) - Real.log (f t z')| ≤ H₀ * ‖z - z'‖ ^ α

/-- The tail constant of a class member is positive (`0 < f ≤ A e^{…}`). -/
theorem IsLEClass.tail_const_pos {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsLEClass δ A c H₀ α f) : 0 < A := by
  have h1 := hf.pos 0 0
  have h2 := hf.le_exp 0 0
  have h3 := Real.exp_pos (-(c * max 0 (‖(0 : Phase).2‖ - 1)))
  by_contra h
  push Not at h
  nlinarith

/-- The tail of a class member in integrable form: `f_t(x, v) ≤ A e^c e^{-c|v|}`. -/
theorem IsLEClass.le_exp_norm {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f)
    (hc : 0 < c) (t : ℝ) (z : Phase) :
    f t z ≤ A * Real.exp c * Real.exp (-(c * ‖z.2‖)) := by
  refine (hf.le_exp t z).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hf.tail_const_pos.le
  have := le_max_right 0 (‖z.2‖ - 1)
  nlinarith

/-- Velocity slices of a class member are integrable. -/
theorem IsLEClass.integrable_slice {δ A c H₀ α : ℝ} {f : ℝ → Phase → ℝ}
    (hf : IsLEClass δ A c H₀ α f) (hc : 0 < c) (t : ℝ) (x : Pos) :
    Integrable (fun v : Pos => f t (x, v)) := by
  refine Integrable.mono' ((integrable_exp_neg_const_mul_norm hc).const_mul (A * Real.exp c)) ?_
    (Filter.Eventually.of_forall fun v => ?_)
  · have : Continuous fun v : Pos => f t (x, v) :=
      hf.continuous.comp (continuous_const.prodMk (continuous_const.prodMk continuous_id))
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (hf.pos t _)]
    exact hf.le_exp_norm hc t (x, v)

/-- Density bounds in the class (P1-P2, L-M, ~80 lines): `0 ≤ ρ_t ≤ Cκ A`, `ρ_t` integrable with
unit mass, `ρ_t` is `α`-Hölder with constant `(2 + H₀ e^{H₀}) Cκ A`. Hint: `Cκ` from
`integral_le_of_le_exp_tail` (`P = 1`); mass by `integral_prod`; Hölder by
`velocityIntegral_holder` (integrability in `v` from `le_exp` and
`integrable_exp_neg_const_mul_norm`). -/
theorem IsLEClass.density_bounds {c : ℝ} (hc : 0 < c) :
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧ ∀ (δ A H₀ α : ℝ) (f : ℝ → Phase → ℝ), IsLEClass δ A c H₀ α f → 0 < α →
      ∀ t, (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cκ * A) ∧
        Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 ∧
        ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤
          (2 + H₀ * Real.exp H₀) * (Cκ * A) * ‖x - y‖ ^ α := by
  obtain ⟨Cκ, hCκ, hint⟩ := integral_le_of_le_exp_tail hc
  refine ⟨Cκ, hCκ, fun δ A H₀ α f hf hα t => ?_⟩
  have hA := hf.tail_const_pos
  have hup : ∀ x, spatialDensity f t x ≤ Cκ * A := fun x => by
    have := hint A 1 (fun v => f t (x, v)) hA.le le_rfl (fun v => (hf.pos t _).le)
      (fun v => hf.le_exp t (x, v))
    simpa [spatialDensity] using this
  have hi : Integrable (f t) (volume.prod volume) := hf.integrable t
  refine ⟨fun x => ⟨integral_nonneg fun v => (hf.pos t _).le, hup x⟩, hi.integral_prod_left, ?_,
    ?_⟩
  · rw [← hf.integral_eq_one t]
    exact (integral_prod _ hi).symm
  · exact velocityIntegral_holder hα (hf.pos t) (hf.integrable_slice hc t) hup (hf.log_holder t)

/-- Scheffé's lemma: nonnegative integrable `gᵢ` with the mass of `g₀`, converging pointwise to
`g₀`, converge in `L¹`. Via `|gᵢ - g₀| = 2 (g₀ - gᵢ)⁺ + (gᵢ - g₀)` and dominated convergence
for `(g₀ - gᵢ)⁺ ≤ |g₀|`. -/
theorem tendsto_integral_abs_sub_of_tendsto {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    {l : Filter ι} [l.IsCountablyGenerated] {g : ι → α → ℝ} {g₀ : α → ℝ}
    (hg : ∀ i, Integrable (g i) μ) (hg₀ : Integrable g₀ μ) (hnn : ∀ i x, 0 ≤ g i x)
    (hmass : ∀ i, ∫ x, g i x ∂μ = ∫ x, g₀ x ∂μ)
    (hlim : ∀ x, Filter.Tendsto (fun i => g i x) l (nhds (g₀ x))) :
    Filter.Tendsto (fun i => ∫ x, |g i x - g₀ x| ∂μ) l (nhds 0) := by
  have hpt : ∀ i x, |g i x - g₀ x| = 2 * max (g₀ x - g i x) 0 + (g i x - g₀ x) := by
    intro i x
    rcases le_total (g₀ x) (g i x) with h | h
    · rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]; ring
    · rw [abs_of_nonpos (by linarith), max_eq_left (by linarith)]; ring
  have hint : ∀ i, Integrable (fun x => max (g₀ x - g i x) 0) μ := fun i =>
    (hg₀.sub (hg i)).pos_part
  have heq : ∀ i, ∫ x, |g i x - g₀ x| ∂μ = 2 * ∫ x, max (g₀ x - g i x) 0 ∂μ := by
    intro i
    simp_rw [hpt]
    rw [integral_add (f := fun x => 2 * max (g₀ x - g i x) 0) (g := fun x => g i x - g₀ x)
      ((hint i).const_mul 2) ((hg i).sub hg₀), integral_const_mul,
      integral_sub (hg i) hg₀, hmass i, sub_self, add_zero]
  simp_rw [heq]
  have h0 : Filter.Tendsto (fun i => ∫ x, max (g₀ x - g i x) 0 ∂μ) l
      (nhds (∫ _x, (0 : ℝ) ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => |g₀ x|)
      (Filter.Eventually.of_forall fun i => (hint i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun i => ae_of_all _ fun x => ?_) hg₀.abs
      (ae_of_all _ fun x => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
      refine max_le ?_ (abs_nonneg _)
      linarith [hnn i x, le_abs_self (g₀ x)]
    · have := ((tendsto_const_nhds (x := g₀ x)).sub (hlim x)).max
        (tendsto_const_nhds (x := (0 : ℝ)))
      simpa using this
  simpa using h0.const_mul 2

/-- A log-Lipschitz map `‖g x - g y‖ ≤ L r (1 + |log r|)`, `r = ‖x - y‖`, is continuous
(`r |log r| = |r log r| → 0`, `Real.continuous_mul_log`). -/
theorem continuous_of_logLipschitz {g : Pos → Pos} {L : ℝ}
    (h : ∀ x y, ‖g x - g y‖ ≤ L * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) : Continuous g := by
  have hc : Continuous fun r : ℝ => L * (r + |r * Real.log r|) := by
    have := Real.continuous_mul_log
    fun_prop
  rw [continuous_iff_continuousAt]
  intro x₀
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Filter.Tendsto (fun x => L * (‖x - x₀‖ + ‖x - x₀‖ * |Real.log ‖x - x₀‖|))
      (nhds x₀) (nhds 0) := by
    have := (hc.comp ((continuous_id.sub (continuous_const (y := x₀))).norm)).tendsto x₀
    simpa [Function.comp_def] using this
  refine squeeze_zero (fun _ => norm_nonneg _) (fun x => ?_) hlim
  refine (h x x₀).trans (le_of_eq ?_)
  ring

/-- The self field of a class member is jointly continuous (P3, M, ~120 lines). Hint:
`‖E_t x - E_s y‖ ≤ ‖E_t x - E_t y‖ + ‖K ∗ (ρ_t - ρ_s)‖_∞`; the first term by the log-Lipschitz
bound (`selfField_bounds`); the second by `norm_kernelConv_le` with any `r > 0`:
`≤ 4π r · 2 Cκ A + r⁻² ‖ρ_t - ρ_s‖₁` and `‖ρ_t - ρ_s‖₁ ≤ ‖f_t - f_s‖_{L¹}` → 0 as `s → t` by
Scheffé: `∫ |f_t - f_s| = 2 ∫ (f_t - f_s)⁺` (equal masses), `(f_t - f_s)⁺ ≤ f_t`, pointwise
convergence from `continuous`, dominated convergence (`tendsto_integral_filter_of_dominated_convergence`). -/
theorem IsLEClass.continuous_selfField {ω δ A c H₀ α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => selfField ω f p.1 p.2) := by
  obtain ⟨Cκ, hCκ, hD⟩ := IsLEClass.density_bounds hc
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  set ρ : ℝ → Pos → ℝ := spatialDensity f with hρ
  set M := Cκ * A with hM
  have hDt := fun t => hD δ A H₀ α f hf hα t
  have hM0 : 0 ≤ M := mul_nonneg hCκ hf.tail_const_pos.le
  have hρabs : ∀ t x, |ρ t x| ≤ M := fun t x => by
    rw [abs_of_nonneg ((hDt t).1 x).1]; exact ((hDt t).1 x).2
  have hρint : ∀ t, Integrable (ρ t) := fun t => (hDt t).2.1
  have hρ1 : ∀ t, ∫ x, |ρ t x| = 1 := fun t => by
    rw [← (hDt t).2.2.1]
    exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg ((hDt t).1 x).1)
  have hEc : ∀ t, Continuous (selfField ω f t) := fun t => by
    rw [selfField_eq_kernelConv]
    refine continuous_of_logLipschitz (L := C₁ * |ω| * (M + 1)) fun x y => ?_
    have := hC₁ ω (ρ t) M (hρint t) (hρabs t) x y
    rwa [hρ1 t] at this
  have hptw : ∀ t₀ x, Tendsto (fun t => ρ t x) (𝓝 t₀) (𝓝 (ρ t₀ x)) := by
    intro t₀ x
    refine tendsto_integral_filter_of_dominated_convergence
      (fun v => A * Real.exp c * Real.exp (-(c * ‖v‖))) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun t => (hf.continuous.comp (continuous_const.prodMk
        (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · exact Eventually.of_forall fun t => ae_of_all _ fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (hf.pos _ _)]; exact hf.le_exp_norm hc t (x, v)
    · exact (integrable_exp_neg_const_mul_norm hc).const_mul _
    · exact ae_of_all _ fun v => (hf.continuous.tendsto (t₀, (x, v))).comp
        (tendsto_id.prodMk_nhds tendsto_const_nhds)
  have hL1 : ∀ t₀, Tendsto (fun t => ∫ x, |ρ t x - ρ t₀ x|) (𝓝 t₀) (𝓝 0) := fun t₀ =>
    tendsto_integral_abs_sub_of_tendsto hρint (hρint t₀) (fun t x => ((hDt t).1 x).1)
      (fun t => by rw [(hDt t).2.2.1, (hDt t₀).2.2.1]) (hptw t₀)
  have hdiff : ∀ t s x, selfField ω f t x - selfField ω f s x =
      kernelConv ω (fun y => ρ t y - ρ s y) x := by
    intro t s x
    rw [selfField_eq_kernelConv, selfField_eq_kernelConv]
    unfold kernelConv
    rw [← integral_sub (integrable_kernelConv_integrand ω (hρint t) (hρabs t) x)
      (integrable_kernelConv_integrand ω (hρint s) (hρabs s) x)]
    congr 1; funext y; rw [sub_smul]
  have hsub : ∀ t s x, |ρ t x - ρ s x| ≤ M := fun t s x => by
    rw [abs_sub_le_iff]
    constructor <;> linarith [((hDt t).1 x).1, ((hDt t).1 x).2, ((hDt s).1 x).1, ((hDt s).1 x).2]
  have hunif : ∀ t₀, ∀ ε > 0, ∀ᶠ t in 𝓝 t₀, ∀ x,
      ‖selfField ω f t x - selfField ω f t₀ x‖ < ε := by
    intro t₀ ε hε
    set K := |ω| * (4 * Real.pi * M) with hK
    have hK0 : 0 ≤ K := by positivity
    set r := ε / (4 * (K + 1)) with hr_def
    have hr : 0 < r := by positivity
    set η := ε * r ^ 2 / (4 * (|ω| + 1)) with hη_def
    have hη : 0 < η := by positivity
    filter_upwards [(hL1 t₀).eventually (gt_mem_nhds hη)] with t ht x
    rw [hdiff]
    have hb := norm_kernelConv_le ω (ρ := fun y => ρ t y - ρ t₀ y) ((hρint t).sub (hρint t₀))
      (hsub t t₀) hr x
    set I := ∫ y, |ρ t y - ρ t₀ y| with hI
    have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
    have h1 : K * r ≤ ε / 4 := by
      rw [hr_def, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h2 : |ω| * ((r ^ 2)⁻¹ * I) ≤ ε / 4 := by
      have hr2 : 0 < r ^ 2 := by positivity
      have : (r ^ 2)⁻¹ * I ≤ (r ^ 2)⁻¹ * η := mul_le_mul_of_nonneg_left ht.le (by positivity)
      have e : (r ^ 2)⁻¹ * η = ε / (4 * (|ω| + 1)) := by
        rw [hη_def]; field_simp
      rw [e] at this
      have h3 : |ω| * (ε / (4 * (|ω| + 1))) ≤ ε / 4 := by
        rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg ω]
      exact (mul_le_mul_of_nonneg_left this (abs_nonneg _)).trans h3
    calc _ ≤ |ω| * (4 * Real.pi * r * M + (r ^ 2)⁻¹ * I) := hb
      _ = K * r + |ω| * ((r ^ 2)⁻¹ * I) := by rw [hK]; ring
      _ < ε := by linarith
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  have hU : TendstoUniformly (fun p : ℝ × Pos => selfField ω f p.1) (selfField ω f t₀)
      (𝓝 (t₀, x₀)) := by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [(continuous_fst.tendsto (t₀, x₀)).eventually (hunif t₀ ε hε)] with p hp x
    rw [dist_eq_norm, norm_sub_rev]; exact hp x
  exact hU.tendsto_comp (hEc t₀).continuousAt (continuous_snd.tendsto _)

/-- Field bounds in the class (P4, L, ~60 lines). `R`, `L₀` depend only on `ω, A, c`; `K₁` also on
`α, H₀`. Hint: `selfField_eq_kernelConv`; `norm_kernelConv_le_one` (A.I3.2),
`kernelConv_logLipschitz` (A.I3.3), `kernelConv_C1_holder` (A.I3.5), all with
`density_bounds` (`R = |ω| (4π Cκ A + 1)`, `L₀ = C₁ |ω| (Cκ A + 1)`,
`K₁ = C₆ |ω| (Cκ A + (2 + H₀ e^{H₀}) Cκ A + 1)`). -/
theorem IsLEClass.selfField_bounds {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ R L₀ : ℝ, 0 < R ∧ 0 ≤ L₀ ∧ ∀ α H₀ : ℝ, 0 < α → α < 1 → ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ (δ : ℝ) (f : ℝ → Phase → ℝ), IsLEClass δ A c H₀ α f → ∀ t,
        (∀ x, ‖selfField ω f t x‖ ≤ R) ∧
        (∀ x y, ‖selfField ω f t x - selfField ω f t y‖ ≤
          L₀ * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) ∧
        ContDiff ℝ 1 (selfField ω f t) ∧ (∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ K₁) ∧
        ∀ x y, ‖fderiv ℝ (selfField ω f t) x - fderiv ℝ (selfField ω f t) y‖ ≤
          K₁ * ‖x - y‖ ^ α := by
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  obtain ⟨Cκ, hCκ, hD⟩ := IsLEClass.density_bounds hc
  obtain ⟨C₁, hC₁⟩ := kernelConv_logLipschitz
  set M := Cκ * |A| with hM
  have hM0 : 0 ≤ M := by positivity
  refine ⟨|ω| * (4 * Real.pi * M + 1), |C₁| * |ω| * (M + 1), by rw [hω1]; positivity,
    by positivity, fun α H₀ hα0 hα1 => ?_⟩
  obtain ⟨C, hC0, hC⟩ := kernelConv_C1_holder hα0 hα1
  set Hρ := |2 + H₀ * Real.exp H₀| * M with hHρ
  refine ⟨C * |ω| * (M + Hρ + 1), by positivity, fun δ f hf t => ?_⟩
  obtain ⟨hρb, hρi, hρ1, hρH⟩ := hD δ A H₀ α f hf hα0 t
  have hMA : Cκ * A = M := by rw [hM, abs_of_pos hf.tail_const_pos]
  rw [hMA] at hρb hρH
  have hρabs : ∀ x, |spatialDensity f t x| ≤ M := fun x => by
    rw [abs_of_nonneg (hρb x).1]; exact (hρb x).2
  have hI : ∫ x, |spatialDensity f t x| = 1 := by
    rw [← hρ1]
    exact integral_congr_ae (ae_of_all _ fun x => abs_of_nonneg (hρb x).1)
  have hHρ' : ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤ Hρ * ‖x - y‖ ^ α :=
    fun x y => (hρH x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_abs_self _) hM0) (Real.rpow_nonneg (norm_nonneg _) _))
  obtain ⟨h1, h2, h3⟩ := hC ω (spatialDensity f t) M Hρ hρi hρabs hHρ'
  rw [hI] at h2 h3
  rw [selfField_eq_kernelConv]
  refine ⟨fun x => ?_, fun x y => ?_, h1, h2, h3⟩
  · have := norm_kernelConv_le_one ω hρi hρabs x
    rwa [hI] at this
  · have := hC₁ ω _ M hρi hρabs x y
    rw [hI] at this
    refine this.trans ?_
    have h0 : 0 ≤ |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by positivity
    calc C₁ * |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)
        = C₁ * (|ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) := by ring
      _ ≤ |C₁| * (|ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) :=
          mul_le_mul_of_nonneg_right (le_abs_self _) h0
      _ = |C₁| * |ω| * (M + 1) * ‖x - y‖ * (1 + |Real.log ‖x - y‖|) := by ring

/-- `∇ₓE` of a class member is jointly continuous (P5, L, ~40 lines). Hint:
`continuousOn_fderiv_of_holder` (FieldTools) on `Icc (-δ) δ ×ˢ univ` with `continuous_selfField`
and the uniform Hölder bound of `selfField_bounds`; outside `[-δ, δ]` the field is that at
`clampLE δ t` (`clamp`), and `clampLE δ` is continuous. -/
theorem IsLEClass.continuous_fderiv_selfField {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {δ A c H₀ α : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, -, hK⟩ := hB α H₀ hα0 hα1
  have hcont := hf.continuous_selfField (ω := ω) hc hα0
  have hon := continuousOn_fderiv_of_holder (G := selfField ω f) (a := -δ) (b := δ) (H := K₁) hα0
    hcont.continuousOn (fun τ _ => ((hK δ f hf τ).2.2.1).differentiable one_ne_zero)
    (fun τ _ => (hK δ f hf τ).2.2.2.2)
  have hclamp : ∀ t, selfField ω f t = selfField ω f (clampLE δ t) := fun t => by
    funext x; unfold selfField spatialDensity; rw [← hf.clamp t]
  have hmap : Continuous fun p : ℝ × Pos => (clampLE δ p.1, p.2) := by
    unfold clampLE; fun_prop
  have hmem : ∀ p : ℝ × Pos, (clampLE δ p.1, p.2) ∈ Icc (-δ) δ ×ˢ (univ : Set Pos) := fun p =>
    ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩, mem_univ _⟩
  refine (hon.comp_continuous hmap hmem).congr fun p => ?_
  simp only [Function.comp]
  rw [← hclamp]

/-- The characteristics of a class member (P6, L, ~40 lines): a global flow, with group law,
joint continuity and Liouville. Hint: `E_t` is `K₁`-Lipschitz (`selfField_bounds`,
`Convex.lipschitzOnWith_of_nnNorm_fderiv_le` on `univ`) and jointly continuous
(`continuous_selfField`); `lipschitzWith_vlasovField`, `exists_flow_of_lipschitz_timedep`,
`isVlasovCharacteristic_iff`, `timedepFlow_comp`, `IsTimeDepFlow.continuous_joint`,
`vlasovFlow_measurePreserving`. -/
theorem IsLEClass.exists_flow {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ ∧
      (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
  obtain ⟨R, L₀, -, -, hB⟩ := IsLEClass.selfField_bounds hω (A := A) hc
  obtain ⟨K₁, hK₁0, hK⟩ := hB α H₀ hα0 hα1
  have hcont := hf.continuous_selfField (ω := ω) hc hα0
  set K : NNReal := ⟨K₁, hK₁0⟩ with hKdef
  have hLip : ∀ t, LipschitzWith K (selfField ω f t) := fun t =>
    lipschitzWith_of_nnNorm_fderiv_le ((hK δ f hf t).2.2.1.differentiable one_ne_zero)
      fun x => by
        rw [← NNReal.coe_le_coe, coe_nnNorm]
        exact (hK δ f hf t).2.2.2.1 x
  have hFc : Continuous (Function.uncurry (vlasovField (selfField ω f))) := by
    unfold Function.uncurry vlasovField
    exact continuous_snd.snd.prodMk (hcont.comp (continuous_fst.prodMk continuous_snd.fst))
  have hFL := lipschitzWith_vlasovField hLip
  obtain ⟨φ, hφ⟩ := exists_flow_of_lipschitz_timedep hFc hFL
  exact ⟨φ, (isVlasovCharacteristic_iff ω f φ).2 hφ,
    fun s t r z => (timedepFlow_comp hFc hFL hφ s t r z).symm, hφ.continuous_joint hFL,
    fun s t => vlasovFlow_measurePreserving hcont hLip hφ s t⟩

/-- The first iterate `f₀ t = f_in` is in the class (L, ~40 lines). Hint: `le_exp` since
`max 0 (|v| - 1) ≤ |v|`; log-Hölder: `log f_in` is `B₁`-Lipschitz
(`Convex.norm_image_sub_le_of_norm_fderiv_le` on `univ`), and `‖z - z'‖ ≤ ‖z - z'‖ ^ α` for
`‖z - z'‖ ≤ 1`, `α ≤ 1` (`Real.self_le_rpow_of_le_one`), `1 ≤ Cφ`. -/
theorem IsLocalDatum.isLEClass_const {A c δ α Cφ B₁ : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hCφ : 1 ≤ Cφ) :
    IsLEClass δ A c (B₁ * Cφ) α (fun _ => fin) := by
  have hA : 0 < A := by
    have h1 := hfin.pos 0
    have h2 := hfin.le_exp 0
    have h3 := Real.exp_pos (-(c * ‖(0 : Phase).2‖))
    by_contra h
    push Not at h
    nlinarith
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB 0)
  have hdiff : ∀ z, DifferentiableAt ℝ (fun z => Real.log (fin z)) z := fun z =>
    ((hfin.contDiff.differentiable one_ne_zero) z).log (hfin.pos z).ne'
  refine ⟨fun t => rfl, hfin.contDiff.continuous.comp continuous_snd, fun _ z => hfin.pos z,
    fun _ z => ?_, fun _ => hfin.integrable, fun _ => hfin.integral_eq_one, fun _ z z' hzz => ?_⟩
  · refine (hfin.le_exp z).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA.le)
    have : max 0 (‖z.2‖ - 1) ≤ ‖z.2‖ := max_le (norm_nonneg _) (by linarith)
    nlinarith [hfin.c_pos]
  · have h1 := (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hdiff z) (fun z _ => hB z) (mem_univ z') (mem_univ z)
    rw [← Real.norm_eq_abs]
    have h2 : ‖z - z'‖ ≤ ‖z - z'‖ ^ α := Real.self_le_rpow_of_le_one (norm_nonneg _) hzz hα1
    have h3 : 0 ≤ ‖z - z'‖ ^ α := Real.rpow_nonneg (norm_nonneg _) _
    calc ‖Real.log (fin z) - Real.log (fin z')‖ ≤ B₁ * ‖z - z'‖ := h1
      _ ≤ B₁ * ‖z - z'‖ ^ α := mul_le_mul_of_nonneg_left h2 hB0
      _ ≤ B₁ * Cφ * ‖z - z'‖ ^ α :=
          mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB0 hCφ) h3

end CoulombCutoff
