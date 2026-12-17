module

public import CoulombCutoff.Long.S2Law.RefDensityMollifier
public import CoulombCutoff.Long.S2Law.RefDensityFlow
public import CoulombCutoff.Long.S2Law.RefDensityScore
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.BoundsParts.Stages
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-!
# The bounds on the reference density `g` (rev3 `eq:g`, R3.2.2, `eq:score`; node B.2.8)

Decomposition of `referenceDensity_bounds` (`Long/S2Law/ReferenceDensity.lean`) into named
sub-lemmas, stated for the explicit formula `g_t(z) = G(φ_{0,t}(z))` with
`G = (φ_h ∗ f_in + C h W)/(1 + C h)` (this file is imported by `ReferenceDensity.lean`, so it
cannot use the definitions there):
* initial time (`initialRef_basic`, `initialRef_sα`): `G ∈ C²`, `G > 0`, `∫ G = 1`,
  `G ≥ f_in/(1 + Ch)`, `G ≍ f_in + h W`, `|G - f_in| ≲ h W`, `G ≲ W`, and the `s, α` bound
  `|∇G| + h^{1-α}|∇²G| ≲_{s,α} G^{1-2s} W^{2s}` (from the mollifier bounds of
  `RefDensityMollifier.lean`);
* transport (`sα_comp_le`, chain rule with the flow bounds of `RefDensityFlow.lean`);
* `eq:score` (`score_clause`: `s = 1/4`; `score_Nσ_clause`: `s, 1 - α` small, `W_t/g_t ≲ N`);
* regularity in `(t, z)` (`score_differentiableAt_comp`);
* the assembly `refDensity_bounds_core`.

Differs from the paper: the paper's "`g_t ≍ f_t + h W_t`, ..." is transported pointwise from
`t = 0` using `f_t = f_in ∘ φ_{0,t}` (`vpSolution_comp_characteristic`); `N^{o(1)}` is obtained
with `s = min(σ/8, 1/8)` and `α = max(1 - σ/2, 1/2)`.

Main declarations: `initialRef_basic`, `initialRef_sα`, `sα_comp_le`, `score_clause`,
`score_Nσ_clause`, `score_differentiableAt_comp`, `refDensity_bounds_core`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### Chain rule bounds -/

/-- Pointwise second-order chain rule bound (pointwise version of
`norm_iteratedFDeriv_two_comp_le`): `|∇(G∘ψ)| ≤ B D₁`, `|∇²(G∘ψ)| ≤ 2 B (D₁² + D₂)` where `B`
bounds `|∇G|, |∇²G|` at `ψ z`. -/
theorem norm_iteratedFDeriv_two_comp_le_at {G : Phase → ℝ} {ψ : Phase → Phase}
    (hg : ContDiff ℝ 2 G) (hψ : ContDiff ℝ 2 ψ) (z : Phase) {B D₁ D₂ : ℝ}
    (hg1 : ‖fderiv ℝ G (ψ z)‖ ≤ B) (hg2 : ‖iteratedFDeriv ℝ 2 G (ψ z)‖ ≤ B)
    (hψ1 : ‖fderiv ℝ ψ z‖ ≤ D₁) (hψ2 : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ D₂) :
    ‖fderiv ℝ (G ∘ ψ) z‖ ≤ B * D₁ ∧ ‖iteratedFDeriv ℝ 2 (G ∘ ψ) z‖ ≤ 2 * B * (D₁ ^ 2 + D₂) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans hg1
  have hD₁ : 0 ≤ D₁ := (norm_nonneg _).trans hψ1
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans hψ2
  constructor
  · rw [fderiv_comp z (hg.differentiable (by norm_num) _) (hψ.differentiable (by norm_num) _)]
    calc ‖(fderiv ℝ G (ψ z)).comp (fderiv ℝ ψ z)‖ ≤ ‖fderiv ℝ G (ψ z)‖ * ‖fderiv ℝ ψ z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * D₁ := mul_le_mul hg1 hψ1 (norm_nonneg _) hB
  · set D := max D₁ (Real.sqrt D₂) with hD
    set g' : Phase → ℝ := fun y => G y - G (ψ z) with hg'_def
    have hg' : ContDiff ℝ 2 g' := hg.sub contDiff_const
    have hC : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g' (ψ z)‖ ≤ B := by
      intro i hi
      interval_cases i
      · simp [g', norm_iteratedFDeriv_zero, hB]
      · rw [iteratedFDeriv_sub_const_apply le_rfl, norm_iteratedFDeriv_one]
        exact hg1
      · rw [iteratedFDeriv_sub_const_apply (by norm_num)]
        exact hg2
    have hDi : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i ψ z‖ ≤ D ^ i := by
      intro i h1 h2
      interval_cases i
      · rw [norm_iteratedFDeriv_one, pow_one]
        exact hψ1.trans (le_max_left _ _)
      · refine hψ2.trans ?_
        have h0 : 0 ≤ Real.sqrt D₂ := Real.sqrt_nonneg _
        calc D₂ = Real.sqrt D₂ ^ 2 := (Real.sq_sqrt hD₂).symm
          _ ≤ D ^ 2 := pow_le_pow_left₀ h0 (le_max_right _ _) 2
    have key := norm_iteratedFDeriv_comp_le hg' hψ le_rfl z hC hDi
    have e : iteratedFDeriv ℝ 2 (g' ∘ ψ) z = iteratedFDeriv ℝ 2 (G ∘ ψ) z := by
      have : g' ∘ ψ = fun y => (G ∘ ψ) y - G (ψ z) := rfl
      rw [this, iteratedFDeriv_sub_const_apply (by norm_num)]
    rw [e] at key
    refine key.trans ?_
    have hD2 : D ^ 2 ≤ D₁ ^ 2 + D₂ := by
      rcases le_total D₁ (Real.sqrt D₂) with h | h
      · rw [hD, max_eq_right h, Real.sq_sqrt hD₂]; nlinarith
      · rw [hD, max_eq_left h]; nlinarith
    norm_num
    nlinarith

/-- **Transport of the `s, α` bound** (rev3 L561, "and transport"; B.2.8; risk L): if
`|∇G| + h^{1-α}|∇²G| ≤ K` at `ψ z` and `‖∇ψ‖, ‖∇²ψ‖ ≤ C_φ` at `z`, then
`|∇(G∘ψ)| + h^{1-α}|∇²(G∘ψ)| ≤ (C_φ + 2(C_φ² + C_φ)) K` at `z` (for `0 < h ≤ 1`, `α < 1`). -/
theorem sα_comp_le {G : Phase → ℝ} {ψ : Phase → Phase} (hG : ContDiff ℝ 2 G)
    (hψ : ContDiff ℝ 2 ψ) {z : Phase} {Cφ h α K : ℝ} (hD1 : ‖fderiv ℝ ψ z‖ ≤ Cφ)
    (hD2 : ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ Cφ) (hh0 : 0 < h) (hh1 : h ≤ 1) (hα : α < 1)
    (hK : ‖fderiv ℝ G (ψ z)‖ + h ^ (1 - α) * ‖iteratedFDeriv ℝ 2 G (ψ z)‖ ≤ K) :
    ‖fderiv ℝ (G ∘ ψ) z‖ + h ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (G ∘ ψ) z‖ ≤
      (Cφ + 2 * (Cφ ^ 2 + Cφ)) * K := by
  have hCφ : 0 ≤ Cφ := (norm_nonneg _).trans hD1
  set a := ‖fderiv ℝ G (ψ z)‖
  set b := ‖iteratedFDeriv ℝ 2 G (ψ z)‖
  set p := h ^ (1 - α) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hh0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one hh0.le hh1 (by linarith)
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  have haK : a ≤ K := by nlinarith
  have hbK : p * b ≤ K := by nlinarith
  have hK0 : 0 ≤ K := ha.trans haK
  obtain ⟨-, h2⟩ := norm_iteratedFDeriv_two_comp_le_at hG hψ z (le_max_left a b)
    (le_max_right a b) hD1 hD2
  have h1' : ‖fderiv ℝ (G ∘ ψ) z‖ ≤ a * Cφ := by
    rw [fderiv_comp z (hG.differentiable (by norm_num) _) (hψ.differentiable (by norm_num) _)]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul le_rfl hD1 (norm_nonneg _) ha)
  have hmax : p * max a b ≤ K := by
    rcases le_total a b with hab | hab
    · rw [max_eq_right hab]; exact hbK
    · rw [max_eq_left hab]; nlinarith
  have hCC : 0 ≤ Cφ ^ 2 + Cφ := by positivity
  calc ‖fderiv ℝ (G ∘ ψ) z‖ + p * ‖iteratedFDeriv ℝ 2 (G ∘ ψ) z‖
      ≤ a * Cφ + p * (2 * max a b * (Cφ ^ 2 + Cφ)) :=
        add_le_add h1' (mul_le_mul_of_nonneg_left h2 hp0.le)
    _ = Cφ * a + 2 * (Cφ ^ 2 + Cφ) * (p * max a b) := by ring
    _ ≤ Cφ * K + 2 * (Cφ ^ 2 + Cφ) * K := by gcongr
    _ = (Cφ + 2 * (Cφ ^ 2 + Cφ)) * K := by ring

/-! ### `eq:score` from the `s, α` bound -/

/-- **First part of `eq:score`** (rev3 L551-553, "take first `s ≤ 1/4`"; B.2.8; risk L): from
`g ≤ C₀ w` and `|∇g| ≤ C_q g^{1/2} w^{1/2}`, `g + |∇g| + g|ψ|² ≤ (C₀ + C_q(C₀ + 1) + C_q²) w`. -/
theorem score_clause {g : ℝ → Phase → ℝ} {t : ℝ} {z : Phase} {w C₀ Cq : ℝ}
    (hd : DifferentiableAt ℝ (g t) z) (hp : 0 < g t z) (hw : 0 ≤ w) (hCq : 0 ≤ Cq)
    (hgw : g t z ≤ C₀ * w)
    (hgrad : ‖fderiv ℝ (g t) z‖ ≤ Cq * g t z ^ (1 / 2 : ℝ) * w ^ (1 / 2 : ℝ)) :
    g t z + ‖fderiv ℝ (g t) z‖ + g t z * ‖score g t z‖ ^ 2 ≤
      (C₀ + Cq * (C₀ + 1) + Cq ^ 2) * w := by
  set G := g t z
  set D := ‖fderiv ℝ (g t) z‖
  have hD0 : 0 ≤ D := norm_nonneg _
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at hgrad
  have hsG := Real.sq_sqrt hp.le
  have hsw := Real.sq_sqrt hw
  have hs0 := Real.sqrt_nonneg G
  have hs1 := Real.sqrt_nonneg w
  have hab : Real.sqrt G * Real.sqrt w ≤ G + w := by
    nlinarith [sq_nonneg (Real.sqrt G - Real.sqrt w)]
  have hC₀ : 0 ≤ C₀ := by
    by_contra hneg
    push Not at hneg
    nlinarith
  have hDle : D ≤ Cq * (C₀ + 1) * w := by
    calc D ≤ Cq * Real.sqrt G * Real.sqrt w := hgrad
      _ = Cq * (Real.sqrt G * Real.sqrt w) := by ring
      _ ≤ Cq * (G + w) := mul_le_mul_of_nonneg_left hab hCq
      _ ≤ Cq * (C₀ * w + w) := by gcongr
      _ = Cq * (C₀ + 1) * w := by ring
  have hψ : ‖score g t z‖ ≤ D / G := norm_score_le_div hd hp
  have hψ2 : G * ‖score g t z‖ ^ 2 ≤ Cq ^ 2 * w := by
    have h1 : G * ‖score g t z‖ ^ 2 ≤ G * (D / G) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hψ 2) hp.le
    have h2 : G * (D / G) ^ 2 = D ^ 2 / G := by field_simp
    have h3 : D ^ 2 ≤ Cq ^ 2 * G * w := by
      have : D ^ 2 ≤ (Cq * Real.sqrt G * Real.sqrt w) ^ 2 := pow_le_pow_left₀ hD0 hgrad 2
      calc D ^ 2 ≤ (Cq * Real.sqrt G * Real.sqrt w) ^ 2 := this
        _ = Cq ^ 2 * Real.sqrt G ^ 2 * Real.sqrt w ^ 2 := by ring
        _ = Cq ^ 2 * G * w := by rw [hsG, hsw]
    refine h1.trans ?_
    rw [h2, div_le_iff₀ hp]
    nlinarith
  nlinarith

/-- **`N^{o(1)}` part of `eq:score`** (rev3 L552-564, "then `s` arbitrarily small and `α`
arbitrarily close to one"; B.2.8; risk M): if `w ≤ C₀ N g` (`g_t ≳ h W_t`) and
`|∇g| + N^{α-1}|∇²g| ≤ K g^{1-2s} w^{2s}`, then `|ψ| + |∇ψ| ≤ (2KC₀ + K²C₀²) N^{1-α+4s}`
(`|ψ| ≤ |∇g|/g`, `|∇ψ| ≤ |∇²g|/g + (|∇g|/g)²`, `g^{-2s} w^{2s} ≤ (C₀ N)^{2s}`). -/
theorem score_Nσ_clause {g : ℝ → Phase → ℝ} {t : ℝ} (hC2 : ContDiff ℝ 2 (g t))
    (hp : ∀ z, 0 < g t z) {z : Phase} {N C₀ K s α w : ℝ} (hN : 1 ≤ N) (hC₀ : 1 ≤ C₀)
    (hK : 0 ≤ K) (hs : 0 < s) (hs2 : s < 1 / 2) (hα : α < 1) (hw : 0 ≤ w)
    (hratio : w ≤ C₀ * N * g t z)
    (hsα : ‖fderiv ℝ (g t) z‖ + (N⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (g t) z‖ ≤
      K * g t z ^ (1 - 2 * s) * w ^ (2 * s)) :
    ‖score g t z‖ + ‖fderiv ℝ (score g t) z‖ ≤ (2 * K * C₀ + K ^ 2 * C₀ ^ 2) * N ^ (1 - α + 4 * s) := by
  have hG0 : 0 < g t z := hp z
  have hd : DifferentiableAt ℝ (g t) z := hC2.differentiable (by norm_num) z
  have hN0 : 0 < N := by linarith
  set G := g t z with hGdef
  set D1 := ‖fderiv ℝ (g t) z‖ with hD1
  set D2 := ‖iteratedFDeriv ℝ 2 (g t) z‖ with hD2
  have hD10 : 0 ≤ D1 := norm_nonneg _
  have hD20 : 0 ≤ D2 := norm_nonneg _
  set r := w / G with hr
  have hr0 : 0 ≤ r := div_nonneg hw hG0.le
  have hrle : r ≤ C₀ * N := by
    rw [hr, div_le_iff₀ hG0]; linarith
  set Q := K * r ^ (2 * s) with hQdef
  have hQ : K * G ^ (1 - 2 * s) * w ^ (2 * s) = G * Q := by
    rw [hQdef, hr, Real.div_rpow hw hG0.le, Real.rpow_sub hG0, Real.rpow_one]
    have : 0 < G ^ (2 * s) := Real.rpow_pos_of_pos hG0 _
    field_simp
  have hs2' : 0 ≤ 2 * s := by linarith
  have hr2s : r ^ (2 * s) ≤ C₀ * N ^ (2 * s) := by
    calc r ^ (2 * s) ≤ (C₀ * N) ^ (2 * s) := Real.rpow_le_rpow hr0 hrle hs2'
      _ = C₀ ^ (2 * s) * N ^ (2 * s) := Real.mul_rpow (by linarith) hN0.le
      _ ≤ C₀ * N ^ (2 * s) := by
          gcongr
          exact Real.rpow_le_self_of_one_le hC₀ (by linarith)
  have hQle : Q ≤ K * C₀ * N ^ (2 * s) := by
    rw [hQdef, mul_assoc]; exact mul_le_mul_of_nonneg_left hr2s hK
  have hQ0 : 0 ≤ Q := mul_nonneg hK (Real.rpow_nonneg hr0 _)
  have hpN : (N⁻¹) ^ (1 - α) = (N ^ (1 - α))⁻¹ := Real.inv_rpow hN0.le _
  have hNa : 0 < N ^ (1 - α) := Real.rpow_pos_of_pos hN0 _
  rw [hQ, hpN] at hsα
  have hD1le : D1 / G ≤ Q := by
    rw [div_le_iff₀ hG0]
    have : 0 ≤ (N ^ (1 - α))⁻¹ * D2 := by positivity
    linarith
  have hD2le : D2 / G ≤ N ^ (1 - α) * Q := by
    rw [div_le_iff₀ hG0]
    have h1 : (N ^ (1 - α))⁻¹ * D2 ≤ G * Q := by linarith
    rw [inv_mul_le_iff₀ hNa] at h1
    linarith
  have hψ := norm_score_le_div hd hG0
  have hdψ := norm_fderiv_score_le hC2 hp z
  set e := 1 - α + 4 * s with he
  have hNe1 : N ^ (2 * s) ≤ N ^ e := Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hNe2 : N ^ (1 - α) * N ^ (2 * s) ≤ N ^ e := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hNe3 : N ^ (2 * s) * N ^ (2 * s) ≤ N ^ e := by
    rw [← Real.rpow_add hN0]; exact Real.rpow_le_rpow_of_exponent_le hN (by linarith)
  have hC0 : 0 ≤ C₀ := by linarith
  have hKC : 0 ≤ K * C₀ := mul_nonneg hK hC0
  have hNs : 0 ≤ N ^ (2 * s) := Real.rpow_nonneg hN0.le _
  have t1 : ‖score g t z‖ ≤ K * C₀ * N ^ e :=
    hψ.trans (hD1le.trans (hQle.trans (mul_le_mul_of_nonneg_left hNe1 hKC)))
  have t2 : D2 / G ≤ K * C₀ * N ^ e := by
    refine hD2le.trans ?_
    calc N ^ (1 - α) * Q ≤ N ^ (1 - α) * (K * C₀ * N ^ (2 * s)) :=
          mul_le_mul_of_nonneg_left hQle hNa.le
      _ = K * C₀ * (N ^ (1 - α) * N ^ (2 * s)) := by ring
      _ ≤ K * C₀ * N ^ e := mul_le_mul_of_nonneg_left hNe2 hKC
  have t3 : (D1 / G) ^ 2 ≤ K ^ 2 * C₀ ^ 2 * N ^ e := by
    have h1 : (D1 / G) ^ 2 ≤ (K * C₀ * N ^ (2 * s)) ^ 2 :=
      pow_le_pow_left₀ (div_nonneg hD10 hG0.le) (hD1le.trans hQle) 2
    refine h1.trans ?_
    calc (K * C₀ * N ^ (2 * s)) ^ 2 = K ^ 2 * C₀ ^ 2 * (N ^ (2 * s) * N ^ (2 * s)) := by ring
      _ ≤ K ^ 2 * C₀ ^ 2 * N ^ e := mul_le_mul_of_nonneg_left hNe3 (by positivity)
  calc ‖score g t z‖ + ‖fderiv ℝ (score g t) z‖ ≤ K * C₀ * N ^ e + (D2 / G + (D1 / G) ^ 2) :=
        add_le_add t1 hdψ
    _ ≤ K * C₀ * N ^ e + (K * C₀ * N ^ e + K ^ 2 * C₀ ^ 2 * N ^ e) := by gcongr
    _ = (2 * K * C₀ + K ^ 2 * C₀ ^ 2) * N ^ e := by ring

/-! ### Regularity in `(t, z)` -/

/-- **Joint differentiability of the score** (B.2.8, G51; risk M): for `G ∈ C²` positive and a
jointly `C¹` family `Φ` with `(t, z) ↦ ∇Φ_t(z)` differentiable at `(t, z)`, the score of
`g_t = G ∘ Φ_t` is differentiable at `(t, z)`: `ψ = (G∘Φ)⁻¹ (∇G(Φ) ∘ ∇Φ ∘ inr)` (Riesz). -/
theorem score_differentiableAt_comp {G : Phase → ℝ} (hG : ContDiff ℝ 2 G)
    (hGp : ∀ z, 0 < G z) {Φ : ℝ → Phase → Phase}
    (hΦ : ContDiff ℝ 1 (fun q : ℝ × Phase => Φ q.1 q.2)) {t : ℝ} {z : Phase}
    (hD : DifferentiableAt ℝ (fun q : ℝ × Phase => fderiv ℝ (Φ q.1) q.2) (t, z)) :
    DifferentiableAt ℝ (fun q : ℝ × Phase => score (fun t z => G (Φ t z)) q.1 q.2) (t, z) := by
  have hGd : Differentiable ℝ G := hG.differentiable (by norm_num)
  have hDG : ContDiff ℝ 1 (fderiv ℝ G) := hG.fderiv_right (m := 1) (by norm_num)
  have hΦt : ∀ t, Differentiable ℝ (Φ t) := fun t =>
    (hΦ.comp (contDiff_const.prodMk contDiff_id)).differentiable one_ne_zero
  have e : (fun q : ℝ × Phase => score (fun t z => G (Φ t z)) q.1 q.2) = fun q =>
      velocityRiesz ((G (Φ q.1 q.2))⁻¹ • ((fderiv ℝ G (Φ q.1 q.2)).comp (fderiv ℝ (Φ q.1) q.2))) := by
    funext q
    have hd : DifferentiableAt ℝ (fun z => G (Φ q.1 z)) q.2 := (hGd _).comp q.2 (hΦt q.1 q.2)
    rw [score_eq_toDual_symm_smul (g := fun t z => G (Φ t z)) (t := q.1) hd (hGp _)]
    congr 3
    exact fderiv_comp q.2 (hGd _) (hΦt q.1 q.2)
  rw [e]
  have hq1 : DifferentiableAt ℝ (fun q : ℝ × Phase => Φ q.1 q.2) (t, z) :=
    hΦ.differentiable one_ne_zero _
  have hA : DifferentiableAt ℝ (fun q : ℝ × Phase => (G (Φ q.1 q.2))⁻¹) (t, z) :=
    ((hGd _).comp (t, z) hq1).inv (hGp _).ne'
  have hB : DifferentiableAt ℝ (fun q : ℝ × Phase => fderiv ℝ G (Φ q.1 q.2)) (t, z) :=
    (hDG.differentiable one_ne_zero _).comp (t, z) hq1
  exact velocityRiesz.differentiableAt.comp (t, z) (hA.smul (hB.clm_comp hD))

/-! ### The initial reference density -/

section Initial

variable {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ}

/-- **Elementary properties of `g_0`** (rev3 `eq:g`, L544-550; B.2.8; risk L): with
`|φ_h ∗ f_in - f_in| ≤ C h W/2`, `G = (φ_h ∗ f_in + C h W)/(1 + C h)` is a positive `C²`
probability density with `G ≥ f_in/(1 + Ch)`, `G ≍ f_in + h W`, `|G - f_in| ≲ h W`, `G ≲ W`. -/
theorem initialRef_basic (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ}
    (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    {Cg : ℝ} (hCg0 : 0 < Cg) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ h : ℝ, 0 < h → h ≤ 1 →
      (∀ z, |(∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') - fin z| ≤ Cg * h * W z / 2) →
      ∀ G : Phase → ℝ, G = (fun z => ((∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') +
          Cg * h * W z) / (1 + Cg * h)) →
      ContDiff ℝ 2 G ∧ (∀ z, 0 < G z) ∧ (∫ z, G z = 1) ∧ (∀ z, fin z / (1 + Cg * h) ≤ G z) ∧
      (∀ z, G z ≤ C₀ * (fin z + h * W z) ∧ fin z + h * W z ≤ C₀ * G z) ∧
      (∀ z, |G z - fin z| ≤ C₀ * h * W z) ∧ (∀ z, G z ≤ C₀ * W z) := by
  obtain ⟨A, hA0, hA⟩ := hfin.exists_fin_le
  have hk0 : 0 ≤ (1 + Cg) * (1 + 2 / Cg) := by positivity
  refine ⟨(1 + Cg) * (1 + 2 / Cg) + Cg * (2 + A) + A + 1, ?_, ?_⟩
  · nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
  intro h hh0 hh1 hM G hGdef
  set C₀ := (1 + Cg) * (1 + 2 / Cg) + Cg * (2 + A) + A + 1 with hC₀
  set M : Phase → ℝ := fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z' with hMdef
  have hMnn : ∀ z, 0 ≤ M z := fun z => mollify_nonneg_of_nonneg hϕ0 hfin.nonneg hh0 z
  have hMC2 : ContDiff ℝ 2 M := contDiff_mollify hϕc hϕs hfin.integrable hh0
  have hMint : ∫ z, M z = 1 :=
    (integral_mollify hϕ1 hfin.integrable hh0).trans
      hfin.integral_eq_one
  have hMi : Integrable M := integrable_of_integral_eq_one hMint
  have hc : 0 < Cg * h := mul_pos hCg0 hh0
  have hcle : Cg * h ≤ Cg := by nlinarith
  have hd : 0 < 1 + Cg * h := by linarith
  have hGz : ∀ z, G z = (M z + Cg * h * W z) / (1 + Cg * h) := fun z => by rw [hGdef]
  have hGup : ∀ z, G z ≤ fin z + 3 / 2 * (Cg * h) * W z := by
    intro z
    have h1 := (abs_le.1 (hM z)).2
    have hWz := (hfin.W_pos z).le
    rw [hGz]
    refine (div_le_self (by have := hMnn z; positivity) (by linarith)).trans ?_
    linarith
  have hGlo : ∀ z, fin z + Cg * h * W z / 2 ≤ (1 + Cg * h) * G z := by
    intro z
    have h1 := (abs_le.1 (hM z)).1
    rw [hGz, mul_div_cancel₀ _ hd.ne']
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hGdef]
    exact (hMC2.add (contDiff_const.mul hfin.W_contDiff)).div_const _
  · intro z
    rw [hGz]
    have := hfin.W_pos z
    have := hMnn z
    positivity
  · rw [hGdef, integral_div, integral_add hMi (hfin.W_integrable.const_mul _),
      integral_const_mul, hMint, hfin.W_integral, mul_one, div_self hd.ne']
  · intro z
    rw [div_le_iff₀ hd, mul_comm]
    have := hGlo z
    have := (hfin.W_pos z).le
    nlinarith
  · intro z
    have hX := hfin.nonneg z
    have hWz := (hfin.W_pos z).le
    have hhW : 0 ≤ h * W z := mul_nonneg hh0.le hWz
    have hGnn : 0 ≤ G z := by
      rw [hGz]; have := hMnn z; positivity
    constructor
    · have h1 : 0 ≤ C₀ - 1 := by nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
      have h2 : 0 ≤ C₀ - 3 / 2 * Cg := by nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
      have := hGup z
      nlinarith [mul_nonneg h1 hX, mul_nonneg h2 hhW]
    · have e : (1 + 2 / Cg) * (fin z + Cg * h * W z / 2) =
          fin z + h * W z + 2 / Cg * fin z + Cg * h * W z / 2 := by
        field_simp
        ring
      have hk : 0 ≤ 1 + 2 / Cg := by positivity
      have h3 : fin z + h * W z ≤ (1 + 2 / Cg) * (fin z + Cg * h * W z / 2) := by
        rw [e]
        have : 0 ≤ 2 / Cg * fin z := by positivity
        have : 0 ≤ Cg * h * W z / 2 := by positivity
        linarith
      have h4 : (1 + 2 / Cg) * (fin z + Cg * h * W z / 2) ≤ (1 + 2 / Cg) * ((1 + Cg) * G z) := by
        refine mul_le_mul_of_nonneg_left ((hGlo z).trans ?_) hk
        exact mul_le_mul_of_nonneg_right (by linarith) hGnn
      have h5 : (1 + 2 / Cg) * ((1 + Cg) * G z) ≤ C₀ * G z := by
        rw [← mul_assoc, mul_comm (1 + 2 / Cg)]
        refine mul_le_mul_of_nonneg_right ?_ hGnn
        nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
      linarith
  · intro z
    have hX := hfin.nonneg z
    have hWz := (hfin.W_pos z).le
    have e : (G z - fin z) * (1 + Cg * h) = (M z - fin z) + Cg * h * W z - Cg * h * fin z := by
      rw [hGz]; field_simp; ring
    have h1 : |G z - fin z| ≤ |G z - fin z| * (1 + Cg * h) :=
      le_mul_of_one_le_right (abs_nonneg _) (by linarith)
    have h2 : |G z - fin z| * (1 + Cg * h) = |(M z - fin z) + Cg * h * W z - Cg * h * fin z| := by
      rw [← e, abs_mul, abs_of_pos hd]
    have h3 : |(M z - fin z) + Cg * h * W z - Cg * h * fin z| ≤
        |M z - fin z| + Cg * h * W z + Cg * h * fin z := by
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg (by positivity : 0 ≤ Cg * h * fin z)]
      refine add_le_add_left ((abs_add_le _ _).trans ?_) _
      rw [abs_of_nonneg (by positivity : 0 ≤ Cg * h * W z)]
    have h4 : Cg * h * fin z ≤ Cg * h * (A * W z) := mul_le_mul_of_nonneg_left (hA z) hc.le
    have h5 : Cg * (3 / 2 + A) * (h * W z) ≤ C₀ * (h * W z) := by
      refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hh0.le hWz)
      nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
    have h6 := hM z
    nlinarith
  · intro z
    have hWz := (hfin.W_pos z).le
    have := hGup z
    have := hA z
    have h1 : 3 / 2 * (Cg * h) * W z ≤ 3 / 2 * Cg * W z := by nlinarith
    have h2 : A + 3 / 2 * Cg ≤ C₀ := by nlinarith [mul_nonneg hCg0.le (by linarith : 0 ≤ 2 + A)]
    nlinarith

/-- **The `s, α` bound at `t = 0`** (rev3 L555-561; B.2.8; risk M given the mollifier bounds):
`|∇G| + h^{1-α}|∇²G| ≤ C_{s,α} G^{1-2s} W^{2s}`. From `exists_norm_fderiv_mollify_le`,
`exists_norm_hess_mollify_le`, `|∇W| + |∇²W| ≲ W`, `h W ≤ (f_in + hW)^{1-2s} W^{2s}` and
`f_in + h W ≤ C₀ G` (`initialRef_basic`). -/
theorem initialRef_sα (hfin : IsLongDatum W n fin) {ϕ : Phase → ℝ}
    (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    {Cg : ℝ} (hCg0 : 0 < Cg) {C₀ : ℝ} (hC₀ : 1 ≤ C₀) :
    ∃ Csα₀ : ℝ → ℝ → ℝ, ∀ h : ℝ, 0 < h → h ≤ 1 →
      ∀ G : Phase → ℝ, G = (fun z => ((∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z') +
          Cg * h * W z) / (1 + Cg * h)) →
      (∀ z, fin z + h * W z ≤ C₀ * G z) →
      ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ Csα₀ s α ∧ ∀ z,
        ‖fderiv ℝ G z‖ + h ^ (1 - α) * ‖iteratedFDeriv ℝ 2 G z‖ ≤
          Csα₀ s α * G z ^ (1 - 2 * s) * W z ^ (2 * s) := by
  obtain ⟨CW1', hCW1'⟩ := hfin.W_grad
  obtain ⟨CW2', hCW2'⟩ := hfin.W_hess
  set CW1 := max CW1' 0
  set CW2 := max CW2' 0
  have hCW1 : ∀ z, ‖fderiv ℝ W z‖ ≤ CW1 * W z := fun z =>
    (hCW1' z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hfin.W_pos z).le)
  have hCW2 : ∀ z, ‖iteratedFDeriv ℝ 2 W z‖ ≤ CW2 * W z := fun z =>
    (hCW2' z).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hfin.W_pos z).le)
  choose! C1 hC1 using fun s (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) =>
    hfin.exists_norm_fderiv_mollify_le hϕc hϕ0 hϕs hϕ1 hs
  choose! C2 hC2 using fun s (hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2)) α
    (hα : α ∈ Set.Ioo (0 : ℝ) 1) => hfin.exists_norm_hess_mollify_le hϕc hϕ0 hϕs hϕ1 hs hα
  refine ⟨fun s α => C₀ * (C1 s + C2 s α + Cg * (CW1 + CW2)),
    fun h hh0 hh1 G hGdef hcomp s hs α hα => ?_⟩
  have hC10 := (hC1 s hs).1
  have hC20 := (hC2 s hs α hα).1
  have hC₀0 : 0 ≤ C₀ := by linarith
  have hCW10 : 0 ≤ CW1 := le_max_right _ _
  have hCW20 : 0 ≤ CW2 := le_max_right _ _
  refine ⟨by positivity, fun z => ?_⟩
  set M : Phase → ℝ := fun z => ∫ z', (h ^ 6)⁻¹ * ϕ (h⁻¹ • (z - z')) * fin z' with hMdef
  have hMnn : ∀ z, 0 ≤ M z := fun z => mollify_nonneg_of_nonneg hϕ0 hfin.nonneg hh0 z
  have hMC2 : ContDiff ℝ 2 M := contDiff_mollify hϕc hϕs hfin.integrable hh0
  set d := 1 + Cg * h with hd_def
  have hd1 : 1 ≤ d := by have := mul_pos hCg0 hh0; linarith
  have hd0 : 0 < d := by linarith
  set c := Cg * h with hc_def
  have hc0 : 0 ≤ c := (mul_pos hCg0 hh0).le
  have hGe : G = d⁻¹ • M + (d⁻¹ * c) • W := by
    funext y
    simp only [hGdef, hMdef, hd_def, hc_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hMd : DifferentiableAt ℝ M z := hMC2.differentiable (by norm_num) z
  have hWd : DifferentiableAt ℝ W z := hfin.W_contDiff.differentiable (by norm_num) z
  have hD1 : fderiv ℝ G z = d⁻¹ • fderiv ℝ M z + (d⁻¹ * c) • fderiv ℝ W z := by
    rw [hGe]
    exact ((hMd.hasFDerivAt.const_smul d⁻¹).add (hWd.hasFDerivAt.const_smul (d⁻¹ * c))).fderiv
  have hD2 : iteratedFDeriv ℝ 2 G z =
      d⁻¹ • iteratedFDeriv ℝ 2 M z + (d⁻¹ * c) • iteratedFDeriv ℝ 2 W z := by
    rw [hGe, iteratedFDeriv_add_apply (f := d⁻¹ • M) (g := (d⁻¹ * c) • W)
      ((hMC2.const_smul d⁻¹).contDiffAt) ((hfin.W_contDiff.const_smul (d⁻¹ * c)).contDiffAt),
      iteratedFDeriv_const_smul_apply hMC2.contDiffAt,
      iteratedFDeriv_const_smul_apply hfin.W_contDiff.contDiffAt]
  have hdi : d⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have hdi0 : 0 ≤ d⁻¹ := by positivity
  have hdc : d⁻¹ * c ≤ c := by nlinarith
  have hWz := (hfin.W_pos z).le
  have n1 : ‖fderiv ℝ G z‖ ≤ ‖fderiv ℝ M z‖ + c * (CW1 * W z) := by
    rw [hD1]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdi0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hdi)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul hdc (hCW1 z) (norm_nonneg _) hc0
  have n2 : ‖iteratedFDeriv ℝ 2 G z‖ ≤ ‖iteratedFDeriv ℝ 2 M z‖ + c * (CW2 * W z) := by
    rw [hD2]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdi0]
      exact (mul_le_of_le_one_left (norm_nonneg _) hdi)
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul hdc (hCW2 z) (norm_nonneg _) hc0
  set p := h ^ (1 - α) with hp
  have hp0 : 0 < p := Real.rpow_pos_of_pos hh0 _
  have hp1 : p ≤ 1 := Real.rpow_le_one hh0.le hh1 (by linarith [hα.2])
  set Φ := (fin z + h * W z) ^ (1 - 2 * s) * W z ^ (2 * s) with hΦ
  have hs0 : 0 ≤ 1 - 2 * s := by linarith [hs.2]
  have hs1 : 0 ≤ 2 * s := by linarith [hs.1]
  have hX := hfin.nonneg z
  have hhW : 0 < h * W z := mul_pos hh0 (hfin.W_pos z)
  have hhWΦ : h * W z ≤ Φ := by
    have e : h * W z = (h * W z) ^ (1 - 2 * s) * (h * W z) ^ (2 * s) := by
      rw [← Real.rpow_add hhW]; norm_num
    rw [e, hΦ]
    refine mul_le_mul (Real.rpow_le_rpow hhW.le (by linarith) hs0) ?_ (by positivity)
      (by positivity)
    rw [Real.mul_rpow hh0.le hWz]
    exact mul_le_of_le_one_left (by positivity) (Real.rpow_le_one hh0.le hh1 hs1)
  have m1 := (hC1 s hs).2 h hh0 hh1 z
  have m2 := (hC2 s hs α hα).2 h hh0 hh1 z
  have hGnn : 0 ≤ G z := by
    rw [hGdef]; have := hMnn z; positivity
  have hΦG : Φ ≤ C₀ * (G z ^ (1 - 2 * s) * W z ^ (2 * s)) := by
    rw [hΦ, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (fin z + h * W z) ^ (1 - 2 * s) ≤ (C₀ * G z) ^ (1 - 2 * s) :=
          Real.rpow_le_rpow (by positivity) (hcomp z) hs0
      _ = C₀ ^ (1 - 2 * s) * G z ^ (1 - 2 * s) := Real.mul_rpow hC₀0 hGnn
      _ ≤ C₀ * G z ^ (1 - 2 * s) := by
          gcongr
          exact Real.rpow_le_self_of_one_le hC₀ (by linarith)
  have hcW : c * ((CW1 + CW2) * W z) ≤ Cg * (CW1 + CW2) * Φ := by
    have : c * ((CW1 + CW2) * W z) = Cg * (CW1 + CW2) * (h * W z) := by rw [hc_def]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_left hhWΦ (by positivity)
  have hΦ0 : 0 ≤ Φ := by positivity
  calc ‖fderiv ℝ G z‖ + p * ‖iteratedFDeriv ℝ 2 G z‖
      ≤ (‖fderiv ℝ M z‖ + c * (CW1 * W z)) + p * (‖iteratedFDeriv ℝ 2 M z‖ + c * (CW2 * W z)) :=
        add_le_add n1 (mul_le_mul_of_nonneg_left n2 hp0.le)
    _ ≤ ‖fderiv ℝ M z‖ + p * ‖iteratedFDeriv ℝ 2 M z‖ + c * ((CW1 + CW2) * W z) := by
        have : p * (c * (CW2 * W z)) ≤ c * (CW2 * W z) :=
          mul_le_of_le_one_left (by positivity) hp1
        nlinarith
    _ ≤ C1 s * Φ + C2 s α * Φ + Cg * (CW1 + CW2) * Φ := by
        have m1' : ‖fderiv ℝ M z‖ ≤ C1 s * Φ := by rw [hΦ, ← mul_assoc]; exact m1
        have m2' : p * ‖iteratedFDeriv ℝ 2 M z‖ ≤ C2 s α * Φ := by rw [hΦ, ← mul_assoc]; exact m2
        linarith
    _ = (C1 s + C2 s α + Cg * (CW1 + CW2)) * Φ := by ring
    _ ≤ (C1 s + C2 s α + Cg * (CW1 + CW2)) * (C₀ * (G z ^ (1 - 2 * s) * W z ^ (2 * s))) :=
        mul_le_mul_of_nonneg_left hΦG (by positivity)
    _ = C₀ * (C1 s + C2 s α + Cg * (CW1 + CW2)) * G z ^ (1 - 2 * s) * W z ^ (2 * s) := by ring

end Initial

/-! ### Assembly -/

/-- **`referenceDensity_bounds` for the explicit formula** (rev3 `eq:g`, R3.2.2, `eq:score`,
L544-564; B.2.8). Same statement as `referenceDensity_bounds` with the mollifier hypotheses
unbundled, `Cg` admissible, and `g_t(z) = G_N(φ_{0,t} z)` for the explicit `G_N` of `eq:g`.
Route: `initialRef_basic`, `initialRef_sα` at `t = 0` (constants uniform in `h = 1/N`);
`characteristic_bounds_long` for the flow; transport by `f_t = f_in ∘ φ_{0,t}`, measure
preservation and `sα_comp_le`; `score_clause` at `(s, α) = (1/4, 1/2)`; `score_Nσ_clause` at
`s = min(σ/8, 1/8)`, `α = max(1 - σ/2, 1/2)`; regularity from
`characteristic_contDiff_one_joint`, `characteristic_fderiv_differentiableAt_long` and
`score_differentiableAt_comp`. -/
theorem refDensity_bounds_core {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {T : ℝ} (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hfin : IsLongDatum W n fin)
    {ϕ : Phase → ℝ} (hϕc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ϕ) (hϕ0 : ∀ z, 0 ≤ ϕ z)
    (hϕs : ∀ z : Phase, ϕ z ≠ 0 → ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < 1) (hϕ1 : ∫ z, ϕ z = 1)
    {Cg : ℝ} (hCg0 : 0 < Cg)
    (hCg : ∀ N : ℕ, 1 ≤ N → ∀ z : Phase,
      |(∫ z', (((N : ℝ)⁻¹) ^ 6)⁻¹ * ϕ (((N : ℝ)⁻¹)⁻¹ • (z - z')) * fin z') - fin z| ≤
        Cg * (N : ℝ)⁻¹ * W z / 2)
    (G : ℕ → Phase → ℝ)
    (hG : ∀ N z, G N z =
      ((∫ z', (((N : ℝ)⁻¹) ^ 6)⁻¹ * ϕ (((N : ℝ)⁻¹)⁻¹ • (z - z')) * fin z') +
        Cg * (N : ℝ)⁻¹ * W z) / (1 + Cg * (N : ℝ)⁻¹)) :
    ∃ C : ℝ, ∃ Cσ : ℝ → ℝ, ∃ Csα : ℝ → ℝ → ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
      ∀ N : ℕ, 2 ≤ N →
        ContDiff ℝ 1 (fun q : ℝ × Phase => G N (φ 0 q.1 q.2)) ∧
        (∀ t ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
          DifferentiableAt ℝ (fun q : ℝ × Phase => score (fun t z => G N (φ 0 t z)) q.1 q.2)
            (t, z)) ∧
        ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
        ContDiff ℝ 2 (fun z => G N (φ 0 t z)) ∧
        (∀ z, 0 < G N (φ 0 t z)) ∧
        (∫ z, G N (φ 0 t z) = 1) ∧
        (∀ z, fin z / (1 + Cg * (N : ℝ)⁻¹) ≤ G N (φ 0 0 z)) ∧
        (∀ z, G N (φ 0 t z) ≤ C * (f t z + (N : ℝ)⁻¹ * W (φ 0 t z)) ∧
          f t z + (N : ℝ)⁻¹ * W (φ 0 t z) ≤ C * G N (φ 0 t z)) ∧
        (∀ z, |G N (φ 0 t z) - f t z| ≤ C * (N : ℝ)⁻¹ * W (φ 0 t z)) ∧
        (∀ z, G N (φ 0 t z) + ‖fderiv ℝ (fun z => G N (φ 0 t z)) z‖ +
            G N (φ 0 t z) * ‖score (fun t z => G N (φ 0 t z)) t z‖ ^ 2 ≤ C * W (φ 0 t z)) ∧
        (∀ σ : ℝ, 0 < σ → ∀ z, ‖score (fun t z => G N (φ 0 t z)) t z‖ +
            ‖fderiv ℝ (score (fun t z => G N (φ 0 t z)) t) z‖ ≤ Cσ σ * (N : ℝ) ^ σ) ∧
        (∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ z,
          ‖fderiv ℝ (fun z => G N (φ 0 t z)) z‖ +
              ((N : ℝ)⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (fun z => G N (φ 0 t z)) z‖ ≤
            Csα s α * G N (φ 0 t z) ^ (1 - 2 * s) * W (φ 0 t z) ^ (2 * s)) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C₀, hC₀, hI⟩ := initialRef_basic hfin hϕc hϕ0 hϕs hϕ1 hCg0
  obtain ⟨Csα₀, hS⟩ := initialRef_sα hfin hϕc hϕ0 hϕs hϕ1 hCg0 hC₀
  obtain ⟨Cφ₀, hF⟩ := characteristic_bounds_long hω' hT hfin
  set Cφ := max Cφ₀ 0 with hCφ
  have hCφ0 : 0 ≤ Cφ := le_max_right _ _
  set Λ := Cφ + 2 * (Cφ ^ 2 + Cφ) with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  set Kq := Λ * Csα₀ (1 / 4) (1 / 2) with hKq
  set sσ : ℝ → ℝ := fun σ => min (σ / 8) (1 / 8) with hsσ
  set ασ : ℝ → ℝ := fun σ => max (1 - σ / 2) (1 / 2) with hασ
  refine ⟨C₀ + Kq * (C₀ + 1) + Kq ^ 2,
    fun σ => 2 * (Λ * Csα₀ (sσ σ) (ασ σ)) * C₀ + (Λ * Csα₀ (sσ σ) (ασ σ)) ^ 2 * C₀ ^ 2,
    fun s α => Λ * Csα₀ s α, ?_⟩
  intro f hf hf0 φ hφ N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hh0 : 0 < (N : ℝ)⁻¹ := by positivity
  have hh1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
  obtain ⟨hGC2, hGpos, hGint, hGlow, hGcomp, hGdiff, hGW⟩ :=
    hI (N : ℝ)⁻¹ hh0 hh1 (hCg N (by omega)) (G N) (funext (hG N))
  have hGsα := hS (N : ℝ)⁻¹ hh0 hh1 (G N) (funext (hG N)) (fun z => (hGcomp z).2)
  have hft : ∀ t z, f t z = fin (φ 0 t z) := fun t z => by
    rw [← hf0, vpSolution_comp_characteristic hω' hf hφ 0 t z]
  have hFj := characteristic_contDiff_one_joint hω' hf hφ
  have hFd := characteristic_fderiv_differentiableAt_long hω' hT hfin hf hf0 hφ
  refine ⟨(hGC2.of_le (by norm_num)).comp hFj,
    fun t ht z => score_differentiableAt_comp hGC2 hGpos hFj (hFd t ht z), fun t ht => ?_⟩
  obtain ⟨hφC2, hφb⟩ := hF f hf hf0 φ hφ t ht
  have hφb' : ∀ z, ‖fderiv ℝ (φ 0 t) z‖ ≤ Cφ ∧ ‖iteratedFDeriv ℝ 2 (φ 0 t) z‖ ≤ Cφ :=
    fun z => ⟨(hφb z).1.trans (le_max_left _ _), (hφb z).2.trans (le_max_left _ _)⟩
  have hgC2 : ContDiff ℝ 2 (fun z => G N (φ 0 t z)) := hGC2.comp hφC2
  have hgd : Differentiable ℝ (fun z => G N (φ 0 t z)) := hgC2.differentiable (by norm_num)
  have hsαt : ∀ s ∈ Set.Ioo (0 : ℝ) (1 / 2), ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ z,
      ‖fderiv ℝ (fun z => G N (φ 0 t z)) z‖ +
          ((N : ℝ)⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (fun z => G N (φ 0 t z)) z‖ ≤
        Λ * Csα₀ s α * G N (φ 0 t z) ^ (1 - 2 * s) * W (φ 0 t z) ^ (2 * s) := by
    intro s hs α hα z
    have key := sα_comp_le hGC2 hφC2 (hφb' z).1 (hφb' z).2 hh0 hh1 hα.2
      ((hGsα s hs α hα).2 (φ 0 t z))
    calc ‖fderiv ℝ (fun z => G N (φ 0 t z)) z‖ +
          ((N : ℝ)⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (fun z => G N (φ 0 t z)) z‖
        = ‖fderiv ℝ (G N ∘ φ 0 t) z‖ +
          ((N : ℝ)⁻¹) ^ (1 - α) * ‖iteratedFDeriv ℝ 2 (G N ∘ φ 0 t) z‖ := rfl
      _ ≤ _ := key
      _ = _ := by ring
  have hW0 : ∀ z, 0 < W (φ 0 t z) := fun z => hfin.W_pos _
  refine ⟨hgC2, fun z => hGpos _, ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_,
    fun σ hσ z => ?_, hsαt⟩
  · rw [(IsVlasovCharacteristic.measurePreserving_of_classical hω' hf hφ 0 t).integral_comp
      (IsVlasovCharacteristic.measurableEmbedding hω' hf hφ 0 t) (G N)]
    exact hGint
  · rw [hφ.self]; exact hGlow z
  · rw [hft]
    obtain ⟨h1, h2⟩ := hGcomp (φ 0 t z)
    have hKq0 : 0 ≤ Kq * (C₀ + 1) + Kq ^ 2 := by
      have := (hGsα (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).1
      have : 0 ≤ Kq := mul_nonneg hΛ0 this
      positivity
    have hp1 : 0 ≤ fin (φ 0 t z) + (N : ℝ)⁻¹ * W (φ 0 t z) :=
      add_nonneg (hfin.nonneg _) (mul_nonneg hh0.le (hW0 z).le)
    have hp2 : 0 ≤ G N (φ 0 t z) := (hGpos _).le
    constructor <;> nlinarith
  · rw [hft]
    have hKq0 : 0 ≤ Kq * (C₀ + 1) + Kq ^ 2 := by
      have := (hGsα (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).1
      have : 0 ≤ Kq := mul_nonneg hΛ0 this
      positivity
    have := hGdiff (φ 0 t z)
    have hp : 0 ≤ (N : ℝ)⁻¹ * W (φ 0 t z) := mul_nonneg hh0.le (hW0 z).le
    nlinarith
  · have hCs0 := (hGsα (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩).1
    have hKq0 : 0 ≤ Kq := mul_nonneg hΛ0 hCs0
    have hq := hsαt (1 / 4) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩ z
    have e1 : (1 - 2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    have e2 : (2 * (1 / 4 : ℝ)) = 1 / 2 := by norm_num
    rw [e1, e2] at hq
    have hnn : 0 ≤ ((N : ℝ)⁻¹) ^ (1 - (1 / 2 : ℝ)) *
        ‖iteratedFDeriv ℝ 2 (fun z => G N (φ 0 t z)) z‖ := by positivity
    have hgrad : ‖fderiv ℝ (fun z => G N (φ 0 t z)) z‖ ≤
        Kq * G N (φ 0 t z) ^ (1 / 2 : ℝ) * W (φ 0 t z) ^ (1 / 2 : ℝ) := by
      rw [hKq]; linarith
    exact score_clause (g := fun t z => G N (φ 0 t z)) (hgd z) (hGpos _) (hW0 z).le hKq0
      (hGW _) hgrad
  · dsimp only
    set s := sσ σ with hs_def
    set α := ασ σ with hα_def
    have hs : s ∈ Set.Ioo (0 : ℝ) (1 / 2) := by
      rw [hs_def, hsσ]; constructor
      · exact lt_min (by positivity) (by norm_num)
      · exact (min_le_right _ _).trans_lt (by norm_num)
    have hα : α ∈ Set.Ioo (0 : ℝ) 1 := by
      rw [hα_def, hασ]; constructor
      · exact lt_of_lt_of_le (by norm_num) (le_max_right _ _)
      · exact max_lt (by linarith) (by norm_num)
    have hK0 : 0 ≤ Λ * Csα₀ s α := mul_nonneg hΛ0 (hGsα s hs α hα).1
    have hq := hsαt s hs α hα z
    have hratio : W (φ 0 t z) ≤ C₀ * N * G N (φ 0 t z) := by
      have h2 := (hGcomp (φ 0 t z)).2
      have h3 := hfin.nonneg (φ 0 t z)
      have hNW : (N : ℝ) * ((N : ℝ)⁻¹ * W (φ 0 t z)) = W (φ 0 t z) := by field_simp
      have hNpos : (0 : ℝ) < N := by linarith
      nlinarith
    have key := score_Nσ_clause (g := fun t z => G N (φ 0 t z)) (t := t) hgC2
      (fun z => hGpos _) hN1 hC₀ hK0 hs.1 hs.2 hα.2 (hW0 z).le hratio hq
    refine key.trans ?_
    have hexp : 1 - α + 4 * s ≤ σ := by
      have h1 : 1 - σ / 2 ≤ α := le_max_left _ _
      have h2 : s ≤ σ / 8 := min_le_left _ _
      linarith
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hN1 hexp) (by positivity)

end CoulombCutoff
