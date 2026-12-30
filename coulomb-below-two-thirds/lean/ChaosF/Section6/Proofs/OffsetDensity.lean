module

public import ChaosF.Section6.PredDefs
public import ChaosF.Section6.Proofs.LogLip

/-! # Part F, Section 6: the conditional densities of the offsets (`offset_density`, L5381-5404)

Route.  For a standing set-up `F.Setup s P Bs T pad Cf cf N`, the density `g = F.E.f s` is positive, continuous, integrable
with integral one, and `log g` is `C₁ R`-Lipschitz in the position at scale `R = scRf N ≤ 1` (`log_lip_x`).  With
`a = C₁ R` the shifted density `g(x - Rξ, v)` lies between `e^{-a} g` and `e^{a} g` for `|ξ| ≤ 1`, so the coarse density
`hatDens` (an average of shifted densities over `ψ`) is `g (1 + O(R))`, and the offset density `ψ(ξ) g(x-Rξ,v)/hatDens`
is `ψ(ξ) (1 + O(R))`.  Normalisation is the change of variables `x ↦ x - Rξ` (translation invariance of Lebesgue measure)
and Tonelli.  Helper names carry the prefix `od_`.
-/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Topology
open scoped ENNReal
open ChaosF ChaosF.S6

/-! ## Elementary exponential estimates -/

/-- A two-sided bound on the ratio of two positive numbers from a bound on the difference of their logarithms. -/
theorem od_ratio {p q a : ℝ} (hp : 0 < p) (hq : 0 < q) (h : |Real.log p - Real.log q| ≤ a) :
    q * Real.exp (-a) ≤ p ∧ p ≤ q * Real.exp a := by
  rw [abs_le] at h
  have e1 : ∀ b : ℝ, q * Real.exp b = Real.exp (Real.log q + b) := fun b => by
    rw [Real.exp_add, Real.exp_log hq]
  constructor
  · rw [e1]
    calc Real.exp (Real.log q + -a) ≤ Real.exp (Real.log p) := Real.exp_le_exp.mpr (by linarith [h.1])
      _ = p := Real.exp_log hp
  · rw [e1]
    calc p = Real.exp (Real.log p) := (Real.exp_log hp).symm
      _ ≤ Real.exp (Real.log q + a) := Real.exp_le_exp.mpr (by linarith [h.2])

/-- `e^x - 1 ≤ x e^M` and `1 - e^{-x} ≤ x` for `0 ≤ x ≤ M`. -/
theorem od_exp_pm {x M : ℝ} (hx : 0 ≤ x) (hxM : x ≤ M) :
    Real.exp x - 1 ≤ x * Real.exp M ∧ 1 - Real.exp (-x) ≤ x := by
  have h1 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
  have h2 := Real.add_one_le_exp (-x)
  refine ⟨?_, by linarith⟩
  have h3 : Real.exp x ≤ Real.exp M := Real.exp_le_exp.mpr hxM
  have h4 : Real.exp x - 1 ≤ x * Real.exp x := by
    have := mul_le_mul_of_nonneg_left h2 (Real.exp_pos x).le
    nlinarith
  exact h4.trans (mul_le_mul_of_nonneg_left h3 hx)

/-- The algebra of the offset ratio: if `g u ≤ p ≤ g E` and `g u ≤ H ≤ g E` with `u E = 1`, then
`u² ψ ≤ ψ p / H ≤ E² ψ`. -/
theorem od_ratio_alg (p H g ψ0 u E : ℝ) (hu : 0 < u) (hE : 0 < E) (huE : u * E = 1) (hψ0 : 0 ≤ ψ0)
    (hH : 0 < H) (hg : 0 < g) (hp1 : g * u ≤ p) (hp2 : p ≤ g * E) (hH1 : g * u ≤ H) (hH2 : H ≤ g * E) :
    u * u * ψ0 ≤ ψ0 * p / H ∧ ψ0 * p / H ≤ E * E * ψ0 := by
  constructor
  · rw [le_div_iff₀ hH]
    have hw : 0 ≤ u * u * ψ0 := mul_nonneg (mul_nonneg hu.le hu.le) hψ0
    have e : u * u * ψ0 * (g * E) = ψ0 * g * u := by
      have : u * u * ψ0 * (g * E) = ψ0 * g * u * (u * E) := by ring
      rw [this, huE, mul_one]
    have h5 := mul_le_mul_of_nonneg_left hH2 hw
    have h6 := mul_le_mul_of_nonneg_left hp1 hψ0
    nlinarith
  · rw [div_le_iff₀ hH]
    have hw : 0 ≤ E * E * ψ0 := mul_nonneg (mul_nonneg hE.le hE.le) hψ0
    have e : E * E * ψ0 * (g * u) = ψ0 * g * E := by
      have : E * E * ψ0 * (g * u) = ψ0 * g * E * (u * E) := by ring
      rw [this, huE, mul_one]
    have h5 := mul_le_mul_of_nonneg_left hH1 hw
    have h6 := mul_le_mul_of_nonneg_left hp2 hψ0
    nlinarith

/-! ## The coarse density -/

/-- The pointwise bound of a shifted density in terms of the bound on the logarithm, multiplied by the weight `ψ`. -/
theorem od_shift_bound {ψ : Pos → ℝ} {g : Phase → ℝ} {R C₁ : ℝ} (hg : ∀ z, 0 < g z)
    (hlog : ∀ (z : Phase) (ξ : Pos), ‖ξ‖ ≤ 1 → |Real.log (g (z.1 - R • ξ, z.2)) - Real.log (g z)| ≤ C₁ * R)
    (hψ : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 < ‖ξ‖ → ψ ξ = 0) (z : Phase) (ξ : Pos) :
    ψ ξ * (g z * Real.exp (-(C₁ * R))) ≤ ψ ξ * g (z.1 - R • ξ, z.2) ∧
      ψ ξ * g (z.1 - R • ξ, z.2) ≤ ψ ξ * (g z * Real.exp (C₁ * R)) := by
  by_cases hξ : ‖ξ‖ ≤ 1
  · obtain ⟨h1, h2⟩ := od_ratio (hg _) (hg z) (hlog z ξ hξ)
    exact ⟨mul_le_mul_of_nonneg_left h1 (hψ ξ), mul_le_mul_of_nonneg_left h2 (hψ ξ)⟩
  · have h0 : ψ ξ = 0 := hψs ξ (not_le.mp hξ)
    simp [h0]

/-- The shifted density, as a function of the offset, is continuous. -/
theorem od_shift_cont {g : Phase → ℝ} (hgc : Continuous g) (R : ℝ) (z : Phase) :
    Continuous (fun ξ : Pos => g (z.1 - R • ξ, z.2)) := by
  have hc : Continuous (fun ξ : Pos => ((z.1 - R • ξ, z.2) : Phase)) := by fun_prop
  exact hgc.comp hc

/-- The weighted shifted density is integrable in the offset. -/
theorem od_weight_integrable {ψ : Pos → ℝ} {g : Phase → ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hgc : Continuous g) (R : ℝ) (z : Phase) :
    Integrable (fun ξ : Pos => ψ ξ * g (z.1 - R • ξ, z.2)) := by
  have hcs : HasCompactSupport (fun ξ : Pos => ψ ξ * g (z.1 - R • ξ, z.2)) := hψcs.mul_right
  exact (hψc.mul (od_shift_cont hgc R z)).integrable_of_hasCompactSupport hcs

/-- The compactly supported weight is integrable. -/
theorem od_weight_int {ψ : Pos → ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ) : Integrable ψ :=
  hψc.integrable_of_hasCompactSupport hψcs

/-- **The coarse density is comparable to the density** (lower and upper bounds). -/
theorem od_H_bounds {ψ : Pos → ℝ} {g : Phase → ℝ} {R C₁ : ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψnn : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 < ‖ξ‖ → ψ ξ = 0) (hψint : ∫ ξ, ψ ξ = 1)
    (hgc : Continuous g) (hg : ∀ z, 0 < g z)
    (hlog : ∀ (z : Phase) (ξ : Pos), ‖ξ‖ ≤ 1 → |Real.log (g (z.1 - R • ξ, z.2)) - Real.log (g z)| ≤ C₁ * R)
    (z : Phase) :
    g z * Real.exp (-(C₁ * R)) ≤ ∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2) ∧
      ∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2) ≤ g z * Real.exp (C₁ * R) := by
  have hψi : Integrable ψ := od_weight_int hψc hψcs
  have hmid := od_weight_integrable hψc hψcs hgc R z
  have hlo : Integrable (fun ξ : Pos => ψ ξ * (g z * Real.exp (-(C₁ * R)))) := hψi.mul_const _
  have hhi : Integrable (fun ξ : Pos => ψ ξ * (g z * Real.exp (C₁ * R))) := hψi.mul_const _
  have hl : ∫ ξ, ψ ξ * (g z * Real.exp (-(C₁ * R))) = g z * Real.exp (-(C₁ * R)) := by
    rw [integral_mul_const, hψint, one_mul]
  have hu : ∫ ξ, ψ ξ * (g z * Real.exp (C₁ * R)) = g z * Real.exp (C₁ * R) := by
    rw [integral_mul_const, hψint, one_mul]
  constructor
  · rw [← hl]
    exact integral_mono hlo hmid (fun ξ => (od_shift_bound hg hlog hψnn hψs z ξ).1)
  · rw [← hu]
    exact integral_mono hmid hhi (fun ξ => (od_shift_bound hg hlog hψnn hψs z ξ).2)

/-- **The coarse density is `g (1 + O(R))`**: `|hatDens - g| ≤ K R g` with `K = 2 C₁ e^{2 C₁}`, for `0 ≤ R ≤ 1`. -/
theorem od_H_dev {ψ : Pos → ℝ} {g : Phase → ℝ} {R C₁ : ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψnn : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 < ‖ξ‖ → ψ ξ = 0) (hψint : ∫ ξ, ψ ξ = 1)
    (hgc : Continuous g) (hg : ∀ z, 0 < g z)
    (hlog : ∀ (z : Phase) (ξ : Pos), ‖ξ‖ ≤ 1 → |Real.log (g (z.1 - R • ξ, z.2)) - Real.log (g z)| ≤ C₁ * R)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hC₁ : 0 < C₁) (z : Phase) :
    |(∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2)) - g z| ≤ 2 * C₁ * Real.exp (2 * C₁) * R * g z := by
  obtain ⟨hlo, hhi⟩ := od_H_bounds hψc hψcs hψnn hψs hψint hgc hg hlog z
  have hgz := hg z
  have ha0 : 0 ≤ C₁ * R := mul_nonneg hC₁.le hR0
  have haM : C₁ * R ≤ 2 * C₁ := by nlinarith [mul_le_mul_of_nonneg_left hR1 hC₁.le]
  obtain ⟨hA, hB⟩ := od_exp_pm ha0 haM
  have hE : 0 ≤ C₁ * Real.exp (2 * C₁) * R := mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) hR0
  have hAK : C₁ * R * Real.exp (2 * C₁) ≤ 2 * C₁ * Real.exp (2 * C₁) * R := by nlinarith
  have hBK : C₁ * R ≤ 2 * C₁ * Real.exp (2 * C₁) * R := by
    have h1 : 1 ≤ Real.exp (2 * C₁) := Real.one_le_exp (by linarith)
    nlinarith [mul_nonneg ha0 (sub_nonneg.mpr h1)]
  have u1 := mul_le_mul_of_nonneg_left hA hgz.le
  have u2 := mul_le_mul_of_nonneg_left hAK hgz.le
  have u3 := mul_le_mul_of_nonneg_left hB hgz.le
  have u4 := mul_le_mul_of_nonneg_left hBK hgz.le
  rw [abs_le]
  constructor <;> nlinarith [u1, u2, u3, u4, hlo, hhi]

/-- **The offset density is `ψ (1 + O(R))`**: `|ψ(ξ) g(x - Rξ, v) / hatDens - ψ(ξ)| ≤ K R ψ(ξ)`. -/
theorem od_off_dev {ψ : Pos → ℝ} {g : Phase → ℝ} {R C₁ : ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψnn : ∀ ξ, 0 ≤ ψ ξ) (hψs : ∀ ξ, 1 < ‖ξ‖ → ψ ξ = 0) (hψint : ∫ ξ, ψ ξ = 1)
    (hgc : Continuous g) (hg : ∀ z, 0 < g z)
    (hlog : ∀ (z : Phase) (ξ : Pos), ‖ξ‖ ≤ 1 → |Real.log (g (z.1 - R • ξ, z.2)) - Real.log (g z)| ≤ C₁ * R)
    (hR0 : 0 ≤ R) (hR1 : R ≤ 1) (hC₁ : 0 < C₁) (z : Phase) (ξ : Pos) :
    |ψ ξ * g (z.1 - R • ξ, z.2) / (∫ ξ', ψ ξ' * g (z.1 - R • ξ', z.2)) - ψ ξ| ≤
      2 * C₁ * Real.exp (2 * C₁) * R * ψ ξ := by
  have hKR : 0 ≤ 2 * C₁ * Real.exp (2 * C₁) * R := by
    have := Real.exp_pos (2 * C₁)
    have := mul_nonneg hC₁.le hR0
    positivity
  by_cases hξ : ‖ξ‖ ≤ 1
  · obtain ⟨hlo, hhi⟩ := od_H_bounds hψc hψcs hψnn hψs hψint hgc hg hlog z
    have ha0 : 0 ≤ C₁ * R := mul_nonneg hC₁.le hR0
    obtain ⟨hp1, hp2⟩ := od_ratio (hg _) (hg z) (hlog z ξ hξ)
    have hu : 0 < Real.exp (-(C₁ * R)) := Real.exp_pos _
    have hE : 0 < Real.exp (C₁ * R) := Real.exp_pos _
    have huE : Real.exp (-(C₁ * R)) * Real.exp (C₁ * R) = 1 := by rw [← Real.exp_add]; simp
    have hH0 : 0 < ∫ ξ', ψ ξ' * g (z.1 - R • ξ', z.2) := lt_of_lt_of_le
      (mul_pos (hg z) (Real.exp_pos _)) hlo
    obtain ⟨hr1, hr2⟩ := od_ratio_alg _ _ (g z) (ψ ξ) _ _ hu hE huE (hψnn ξ) hH0 (hg z)
      hp1 hp2 hlo hhi
    -- exponential identities for the doubled exponent
    have hEE : Real.exp (2 * (C₁ * R)) = Real.exp (C₁ * R) * Real.exp (C₁ * R) := by
      rw [two_mul, Real.exp_add]
    have huu : Real.exp (-(2 * (C₁ * R))) = Real.exp (-(C₁ * R)) * Real.exp (-(C₁ * R)) := by
      rw [show -(2 * (C₁ * R)) = -(C₁ * R) + -(C₁ * R) by ring, Real.exp_add]
    have hx0 : 0 ≤ 2 * (C₁ * R) := by linarith
    have hxM : 2 * (C₁ * R) ≤ 2 * C₁ := by nlinarith [mul_le_mul_of_nonneg_left hR1 hC₁.le]
    obtain ⟨hA, hB⟩ := od_exp_pm hx0 hxM
    have hBK : 2 * (C₁ * R) ≤ 2 * C₁ * Real.exp (2 * C₁) * R := by
      have h1 : 1 ≤ Real.exp (2 * C₁) := Real.one_le_exp (by linarith)
      nlinarith [mul_nonneg (mul_nonneg hC₁.le hR0) (sub_nonneg.mpr h1)]
    have hAK : 2 * (C₁ * R) * Real.exp (2 * C₁) ≤ 2 * C₁ * Real.exp (2 * C₁) * R := by
      have : 0 ≤ C₁ * Real.exp (2 * C₁) * R := mul_nonneg (mul_nonneg hC₁.le (Real.exp_pos _).le) hR0
      nlinarith
    have v1 := mul_le_mul_of_nonneg_left hA (hψnn ξ)
    have v2 := mul_le_mul_of_nonneg_left hAK (hψnn ξ)
    have v3 := mul_le_mul_of_nonneg_left hB (hψnn ξ)
    have v4 := mul_le_mul_of_nonneg_left hBK (hψnn ξ)
    rw [← huu] at hr1
    rw [← hEE] at hr2
    rw [abs_le]
    constructor
    · nlinarith [hr1, v3, v4]
    · nlinarith [hr2, v1, v2]
  · have h0 : ψ ξ = 0 := hψs ξ (not_le.mp hξ)
    simp [h0]

/-- The scale `R = scRf N` lies in `[0, 1]` for `N ≥ 1`. -/
theorem od_scRf_bounds {N : ℕ} (hN : 1 ≤ N) : 0 ≤ scRf N ∧ scRf N ≤ 1 := by
  have hN' : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  constructor
  · unfold scRf powScale
    exact Real.rpow_nonneg (by linarith) _
  · unfold scRf powScale
    apply Real.rpow_le_one_of_one_le_of_nonpos hN'
    unfold eta
    norm_num

/-- A continuous slice of the density. -/
theorem od_slice_cont {f : ℝ → Phase → ℝ} {T pad C c : ℝ} (hf : BaseData T pad C c f) {s : ℝ}
    (hs : s ∈ paddedWindow T pad) : Continuous (f s) := by
  have h1 : ContinuousOn (fun p : ℝ × Phase => f p.1 p.2) (paddedWindow T pad ×ˢ (univ : Set Phase)) :=
    hf.smooth.continuousOn
  have hc : Continuous (fun z : Phase => ((s, z) : ℝ × Phase)) := by fun_prop
  have h2 : ContinuousOn (fun z : Phase => f s z) univ :=
    h1.comp hc.continuousOn (fun z _ => ⟨hs, mem_univ z⟩)
  exact continuousOn_univ.mp h2

/-- The log-Lipschitz bound, read at a shifted point of the offset ball. -/
theorem od_log_shift {f : ℝ → Phase → ℝ} {C₁ R : ℝ} {s : ℝ}
    (hlip : ∀ x x' v : Pos, |Real.log (f s (x, v)) - Real.log (f s (x', v))| ≤ C₁ * ‖x - x'‖)
    (hR0 : 0 ≤ R) (hC₁ : 0 < C₁) (z : Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 1) :
    |Real.log (f s (z.1 - R • ξ, z.2)) - Real.log (f s z)| ≤ C₁ * R := by
  have hn : ‖z.1 - R • ξ - z.1‖ ≤ R := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hR0]
    nlinarith [norm_nonneg ξ]
  exact le_trans (hlip (z.1 - R • ξ) z.1 z.2) (mul_le_mul_of_nonneg_left hn hC₁.le)

/-- The coarse density integrates to one over the phase space (Tonelli and the translation invariance). -/
theorem od_hat_norm {ψ : Pos → ℝ} {g : Phase → ℝ} {R : ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψnn : ∀ ξ, 0 ≤ ψ ξ) (hψint : ∫ ξ, ψ ξ = 1) (hgc : Continuous g) (hg : ∀ z, 0 < g z)
    (hgi : Integrable g) (hg1 : ∫ z : Phase, g z = 1) :
    ∫⁻ z : Phase, ENNReal.ofReal (∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2)) = 1 := by
  have hstep1 : ∀ z : Phase, ENNReal.ofReal (∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2)) =
      ∫⁻ ξ, ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2)) := fun z =>
    ofReal_integral_eq_lintegral_ofReal (od_weight_integrable hψc hψcs hgc R z)
      (ae_of_all _ (fun ξ => mul_nonneg (hψnn ξ) (hg _).le))
  rw [lintegral_congr hstep1]
  have hc : Continuous (fun p : Phase × Pos => ENNReal.ofReal (ψ p.2 * g (p.1.1 - R • p.2, p.1.2))) := by
    have h1 : Continuous (fun p : Phase × Pos => ψ p.2) := hψc.comp continuous_snd
    have h2 : Continuous (fun p : Phase × Pos => g (p.1.1 - R • p.2, p.1.2)) := hgc.comp (by fun_prop)
    exact ENNReal.continuous_ofReal.comp (h1.mul h2)
  have hmeas : AEMeasurable (Function.uncurry fun (z : Phase) (ξ : Pos) =>
      ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2))) ((volume : Measure Phase).prod (volume : Measure Pos)) :=
    hc.aemeasurable
  rw [lintegral_lintegral_swap hmeas]
  have hτ : ∀ ξ : Pos, MeasurePreserving (fun z : Phase => (z.1 - R • ξ, z.2)) volume volume := by
    intro ξ
    rw [Measure.volume_eq_prod]
    exact (measurePreserving_sub_right volume (R • ξ)).prod (MeasurePreserving.id volume)
  have hinner : ∀ ξ : Pos, ∫⁻ z : Phase, ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2)) = ENNReal.ofReal (ψ ξ) := by
    intro ξ
    have hmeasg : Measurable (fun z : Phase => ENNReal.ofReal (g z)) :=
      (ENNReal.continuous_ofReal.comp hgc).measurable
    calc ∫⁻ z : Phase, ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2))
        = ∫⁻ z : Phase, ENNReal.ofReal (ψ ξ) * ENNReal.ofReal (g ((fun z : Phase => (z.1 - R • ξ, z.2)) z)) := by
          congr 1
          ext z
          rw [ENNReal.ofReal_mul (hψnn ξ)]
      _ = ENNReal.ofReal (ψ ξ) * ∫⁻ z : Phase, ENNReal.ofReal (g ((fun z : Phase => (z.1 - R • ξ, z.2)) z)) :=
          lintegral_const_mul _ ((hmeasg.comp (hτ ξ).measurable))
      _ = ENNReal.ofReal (ψ ξ) * ∫⁻ z : Phase, ENNReal.ofReal (g z) := by
          rw [(hτ ξ).lintegral_comp hmeasg]
      _ = ENNReal.ofReal (ψ ξ) := by
          rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ (fun z => (hg z).le)), hg1,
            ENNReal.ofReal_one, mul_one]
  rw [lintegral_congr hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (od_weight_int hψc hψcs) (ae_of_all _ hψnn), hψint,
    ENNReal.ofReal_one]

/-- The offset density integrates to one, for each coarse mark. -/
theorem od_off_norm {ψ : Pos → ℝ} {g : Phase → ℝ} {R : ℝ} (hψc : Continuous ψ) (hψcs : HasCompactSupport ψ)
    (hψnn : ∀ ξ, 0 ≤ ψ ξ) (hgc : Continuous g) (hg : ∀ z, 0 ≤ g z) (z : Phase)
    (hH : 0 < ∫ ξ, ψ ξ * g (z.1 - R • ξ, z.2)) :
    ∫⁻ ξ, ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2) / (∫ ξ', ψ ξ' * g (z.1 - R • ξ', z.2))) = 1 := by
  set H := ∫ ξ', ψ ξ' * g (z.1 - R • ξ', z.2) with hHdef
  have hpt : ∀ ξ : Pos, ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2) / H) =
      ENNReal.ofReal H⁻¹ * ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2)) := by
    intro ξ
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.mpr hH.le)]
  rw [lintegral_congr hpt]
  have hmeasw : Measurable (fun ξ : Pos => ENNReal.ofReal (ψ ξ * g (z.1 - R • ξ, z.2))) :=
    (ENNReal.continuous_ofReal.comp (hψc.mul (od_shift_cont hgc R z))).measurable
  rw [lintegral_const_mul _ hmeasw]
  rw [← ofReal_integral_eq_lintegral_ofReal (od_weight_integrable hψc hψcs hgc R z)
    (ae_of_all _ (fun ξ => mul_nonneg (hψnn ξ) (hg _)))]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hH.le), inv_mul_cancel₀ hH.ne', ENNReal.ofReal_one]

/-- **The offset density and the coarse density of the offsets** (L5381-5404), the statement of `offset_density`. -/
theorem offset_density_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      IsProbabilityMeasure (F.hatLaw N s) ∧ (∀ z, IsProbabilityMeasure (F.offLaw N s z)) ∧ (∀ z, F.offLaw N s z {ξ | 1 < ‖ξ‖} = 0) ∧
      ∀ z, 0 < F.hatDens N s z ∧ F.hatDens N s z ≤ C * Real.exp (-cf * ‖z.2‖) ∧ |F.hatDens N s z - F.E.f s z| ≤ C * scRf N * F.E.f s z ∧
        ∀ ξ, |F.offDens N s z ξ - P.ψ ξ| ≤ C * scRf N * P.ψ ξ := by
  obtain ⟨C₁, hC₁, hlip⟩ := logLipX_const T Cf
  have hK0 : 0 ≤ 2 * C₁ * Real.exp (2 * C₁) := mul_nonneg (by linarith) (Real.exp_pos _).le
  refine ⟨|Cf| + 2 * C₁ * Real.exp (2 * C₁) + 1, by linarith [abs_nonneg Cf], 1, ?_⟩
  intro F N s hN hS
  rw [← hS.prof]
  have hθT : F.θ ≤ T := by
    have h := hS.ok.stop
    rw [hS.time] at h
    exact h
  have hd : BaseData T pad Cf cf F.E.f := by
    rw [← hS.time]
    exact hS.env.data
  have hpad : 0 < pad := hd.pad_pos
  have hsI : s ∈ Icc (0 : ℝ) T := ⟨le_trans hS.ok.start hS.mem.1, le_trans hS.mem.2 hθT⟩
  have hsW : s ∈ paddedWindow T pad := by
    simp only [paddedWindow, Set.mem_Ioo]
    constructor <;> linarith [hsI.1, hsI.2]
  have hlip_s := hlip F.E.f (by rw [← hS.time]; exact hS.env.logx) s hsI
  have hgpos : ∀ z : Phase, 0 < F.E.f s z := fun z => hd.positive s hsW z
  have hgc : Continuous (F.E.f s) := od_slice_cont hd hsW
  have hgi : Integrable (F.E.f s) := (hd.probability s hsW).1
  have hg1 : ∫ z : Phase, F.E.f s z = 1 := (hd.probability s hsW).2
  have hψB : IsBump 1 F.P.ψ := by
    rw [hS.prof]
    exact hP.ψ
  have hψc : Continuous F.P.ψ := hψB.smooth.continuous
  have hψcs : HasCompactSupport F.P.ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 1)
    intro x hx
    apply hψB.support x
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hx
    exact hx
  have hψnn : ∀ ξ, 0 ≤ F.P.ψ ξ := hψB.nonneg
  have hψs : ∀ ξ : Pos, 1 < ‖ξ‖ → F.P.ψ ξ = 0 := fun ξ h => hψB.support ξ h
  have hψint : ∫ ξ, F.P.ψ ξ = 1 := hψB.one
  obtain ⟨hR0, hR1⟩ := od_scRf_bounds hN
  have hlog : ∀ (z : Phase) (ξ : Pos), ‖ξ‖ ≤ 1 →
      |Real.log (F.E.f s (z.1 - scRf N • ξ, z.2)) - Real.log (F.E.f s z)| ≤ C₁ * scRf N :=
    fun z ξ hξ => od_log_shift hlip_s hR0 hC₁ z ξ hξ
  have hlow : ∀ z : Phase, F.E.f s z * Real.exp (-(C₁ * scRf N)) ≤
      ∫ ξ, F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) :=
    fun z => (od_H_bounds hψc hψcs hψnn hψs hψint hgc hgpos hlog z).1
  have hHpos : ∀ z : Phase, 0 < ∫ ξ, F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) :=
    fun z => lt_of_lt_of_le (mul_pos (hgpos z) (Real.exp_pos _)) (hlow z)
  have hdens : ∀ z' : Phase, F.E.f s z' ≤ Cf * Real.exp (-cf * ‖z'.2‖) := by
    intro z'
    have h := hd.density_derivatives s hsW z' 0 (by norm_num)
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (hgpos z').le] at h
    have hcf : -cf * (‖z'.1‖ + ‖z'.2‖) ≤ -cf * ‖z'.2‖ := by
      nlinarith [norm_nonneg z'.1, hd.c_pos]
    exact h.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcf) hd.C_pos.le)
  have hcb1 : 2 * C₁ * Real.exp (2 * C₁) ≤ |Cf| + 2 * C₁ * Real.exp (2 * C₁) + 1 := by
    linarith [abs_nonneg Cf]
  have hcb2 : Cf ≤ |Cf| + 2 * C₁ * Real.exp (2 * C₁) + 1 := by
    linarith [le_abs_self Cf]
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    unfold Pred.hatLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact od_hat_norm hψc hψcs hψnn hψint hgc hgpos hgi hg1
  · intro z
    constructor
    unfold Pred.offLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact od_off_norm hψc hψcs hψnn hgc (fun z => (hgpos z).le) z (hHpos z)
  · intro z
    unfold Pred.offLaw
    have hM : MeasurableSet {ξ : Pos | 1 < ‖ξ‖} :=
      measurableSet_lt measurable_const continuous_norm.measurable
    rw [withDensity_apply _ hM]
    have hz : ∫⁻ ξ in {ξ : Pos | 1 < ‖ξ‖}, ENNReal.ofReal (F.offDens N s z ξ) =
        ∫⁻ ξ in {ξ : Pos | 1 < ‖ξ‖}, (0 : ENNReal) := by
      apply setLIntegral_congr_fun hM
      intro ξ hξ
      simp [Pred.offDens, hψs ξ hξ]
    rw [hz, lintegral_zero]
  · intro z
    refine ⟨hHpos z, ?_, ?_, ?_⟩
    · have hHle : ∫ ξ, F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) ≤ Cf * Real.exp (-cf * ‖z.2‖) := by
        have h1 : ∫ ξ, F.P.ψ ξ * F.E.f s (z.1 - scRf N • ξ, z.2) ≤
            ∫ ξ, F.P.ψ ξ * (Cf * Real.exp (-cf * ‖z.2‖)) :=
          integral_mono (od_weight_integrable hψc hψcs hgc _ z)
            ((od_weight_int hψc hψcs).mul_const _)
            (fun ξ => mul_le_mul_of_nonneg_left (hdens _) (hψnn ξ))
        have h2 : ∫ ξ, F.P.ψ ξ * (Cf * Real.exp (-cf * ‖z.2‖)) = Cf * Real.exp (-cf * ‖z.2‖) := by
          rw [integral_mul_const, hψint, one_mul]
        exact h1.trans h2.le
      exact hHle.trans (mul_le_mul_of_nonneg_right hcb2 (Real.exp_pos _).le)
    · have h := od_H_dev hψc hψcs hψnn hψs hψint hgc hgpos hlog hR0 hR1 hC₁ z
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb1 hR0) (hgpos z).le)
    · intro ξ
      have h := od_off_dev hψc hψcs hψnn hψs hψint hgc hgpos hlog hR0 hR1 hC₁ z ξ
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcb1 hR0) (hψnn ξ))

end ChaosF.Proofs
