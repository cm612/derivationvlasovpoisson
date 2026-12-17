module

public import CoulombCutoff.Short.S4Average.Good
public import CoulombCutoff.Short.S4Average.Centring
public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Two partners: centring of `g` and the second moment of `X`

Auxiliary results for rev4 L698-712 (node A.S4.19; R4.4.17b; Q11), used by `TwoPartners.lean` and
`LaplaceTail.lean`.
* `gP_integral_snd_eq_zero`: `g = g^τ` is centred in its second variable, `∫ g(y, z) dμ_t(z) = 0`
  for every `y` (rev4 L704: "since `g` is centred in the second variable").  This is the
  `v`-derivative of the centring `∫ P^τ(y, z) dμ_t(z) = 0` (`centred_primitive`), taken under the
  integral sign.
* `integral_sum_inner_eq_zero`, `second_moment_le`: the deterministic computations, for a
  finite measure and a bounded family `G_i = g(y_i, ·)`:
  `∫ ∑_i G_i · a_i = 0` if each `G_i` is centred, and
  `n ∫ (∑_{i∈s} G_i · a_i)² ≤ ∑_{i,i'∈s} Γ_{ii'} |a_i| |a_{i'}| ≤ B S` with
  `Γ_{ii'} = n ∫ |G_i| |G_{i'}|` (Cauchy–Schwarz pointwise, Fubini for the finite sums, then
  `|a_i| |a_{i'}| ≤ (|a_i|² + |a_{i'}|²)/2` and symmetry of `Γ`: `sum_sym_mul_le`).
* `two_partner_second_moment_of_nonneg`: the statement of A.S4.19 with the extra hypothesis
  `0 ≤ B` (needed when `I ∩ 𝒢 = ∅`, where the row hypothesis is vacuous).

Differs from the paper: `gP_integral_snd_eq_zero` is stated for every `y`; its proof
(`AvgCtx.integral_gP_snd_eq_zero`, `Centring.lean`) needs the differentiability of
`v ↦ P^τ((x, v), z')` at the given point for `μ_t`-a.e. `z'`, which the paper uses without
comment.

Main declarations: `gP_integral_snd_eq_zero`, `integral_sum_inner_eq_zero`, `sum_sym_mul_le`,
`second_moment_le`, `two_partner_second_moment_of_nonneg`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`g` is centred in its second variable** (rev4 L704; A.S4.19): `∫ g^τ(y, z) dμ_t(z) = 0`.
Route: `F(v) := ∫ P^τ((x, v), z') dμ_t(z') = 0` for all `v` (`centred_primitive`); `P^τ` is
Lipschitz in `v` uniformly in `z'`, and for `μ_t`-a.e. `z'` it is differentiable in `v` at the
given point (characteristic flow differentiable in `z`; `K^τ` differentiable off a null set by
Rademacher, transport of `μ_t` to `μ_{t+s} ≪ dz` and Fubini in `(s, z')`), so
`hasFDerivAt_integral_of_dominated_loc_of_lip` gives `0 = ∇F = ∫ g dμ_t`
(`AvgCtx.integral_gP_snd_eq_zero`, `Centring.lean`). -/
theorem gP_integral_snd_eq_zero :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ N : ℕ, 1 ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ y : Phase, ∫ z, c.gP N (tauScale N) t y z ∂(vlasovMeasure c.f t) = 0 :=
  fun _ hχ _ hω _ hT _ hc' _ _ _ hN1 _ hc _ ht y =>
    AvgCtx.integral_gP_snd_eq_zero hχ hω hT hc' hc hN1 (tauScale_pos hN1) (tauScale_le_one hN1) ht y

/-- Centring of `∑_{i∈s} G_i(z) · a_i` from the centring of each `G_i`. -/
theorem integral_sum_inner_eq_zero {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {ι : Type*} (s : Finset ι) (G : ι → α → E) (hG : ∀ i ∈ s, Integrable (G i) μ)
    (h0 : ∀ i ∈ s, ∫ z, G i z ∂μ = 0) (a : ι → E) :
    ∫ z, ∑ i ∈ s, inner ℝ (G i z) (a i) ∂μ = 0 := by
  rw [integral_finsetSum s (fun i hi => (hG i hi).inner_const (a i))]
  refine Finset.sum_eq_zero fun i hi => ?_
  simp_rw [real_inner_comm (a i)]
  rw [integral_inner (hG i hi), h0 i hi, inner_zero_right]

/-- For a symmetric non-negative kernel `Γ` on `s`,
`∑_{i,i'∈s} Γ_{ii'} x_i x_{i'} ≤ ∑_{i∈s} x_i² ∑_{i'∈s} Γ_{ii'}`
(`x_i x_{i'} ≤ (x_i² + x_{i'}²)/2` and symmetry). -/
theorem sum_sym_mul_le {ι : Type*} (s : Finset ι) (Γ : ι → ι → ℝ)
    (hΓ0 : ∀ i ∈ s, ∀ i' ∈ s, 0 ≤ Γ i i') (hΓs : ∀ i ∈ s, ∀ i' ∈ s, Γ i i' = Γ i' i)
    (x : ι → ℝ) :
    ∑ i ∈ s, ∑ i' ∈ s, Γ i i' * (x i * x i') ≤ ∑ i ∈ s, x i ^ 2 * ∑ i' ∈ s, Γ i i' := by
  have h1 : ∑ i ∈ s, ∑ i' ∈ s, Γ i i' * (x i * x i') ≤
      ∑ i ∈ s, ∑ i' ∈ s, (Γ i i' * x i ^ 2 / 2 + Γ i i' * x i' ^ 2 / 2) := by
    refine Finset.sum_le_sum fun i hi => Finset.sum_le_sum fun i' hi' => ?_
    have h := mul_le_mul_of_nonneg_left (two_mul_le_add_sq (x i) (x i')) (hΓ0 i hi i' hi')
    linarith
  have h2 : ∑ i ∈ s, ∑ i' ∈ s, Γ i i' * x i' ^ 2 / 2 =
      ∑ i ∈ s, ∑ i' ∈ s, Γ i i' * x i ^ 2 / 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun i' hi' => ?_
    rw [hΓs i' hi' i hi]
  have h3 : ∑ i ∈ s, ∑ i' ∈ s, (Γ i i' * x i ^ 2 / 2 + Γ i i' * x i' ^ 2 / 2) =
      ∑ i ∈ s, x i ^ 2 * ∑ i' ∈ s, Γ i i' := by
    simp_rw [Finset.sum_add_distrib]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  linarith

/-- **The second moment of `∑_{i∈s} G_i · a_i`** (the deterministic part of A.S4.19): for a finite
measure, bounded a.e.-strongly measurable `G_i` (`i ∈ s ⊆ I`), `∑_{i∈I} |a_i|² ≤ S`, `0 ≤ B` and
the row bound `∑_{i'∈s} n ∫ |G_i| |G_{i'}| ≤ B` for `i ∈ s`,
`n ∫ (∑_{i∈s} G_i · a_i)² ≤ B S`. -/
theorem second_moment_le {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsFiniteMeasure μ]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ι : Type*} (s I : Finset ι) (hsI : s ⊆ I) (G : ι → α → E)
    (hGm : ∀ i ∈ s, AEStronglyMeasurable (G i) μ) (K : ℝ) (hGb : ∀ i ∈ s, ∀ z, ‖G i z‖ ≤ K)
    (a : ι → E) (n : ℝ) (hn : 0 ≤ n) (S B : ℝ) (hB : 0 ≤ B)
    (hS : ∑ i ∈ I, ‖a i‖ ^ 2 ≤ S)
    (hrow : ∀ i ∈ s, ∑ i' ∈ s, n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ ≤ B) :
    n * ∫ z, (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2 ∂μ ≤ B * S := by
  have hint : ∀ i ∈ s, ∀ i' ∈ s, Integrable (fun z => ‖G i z‖ * ‖G i' z‖) μ := by
    intro i hi i' hi'
    refine Integrable.of_bound ((hGm i hi).norm.mul (hGm i' hi').norm) (K * K)
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_norm, abs_norm]
    exact mul_le_mul (hGb i hi z) (hGb i' hi' z) (norm_nonneg _)
      ((norm_nonneg _).trans (hGb i hi z))
  have hpt : ∀ z, (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2 ≤
      ∑ i ∈ s, ∑ i' ∈ s, (‖a i‖ * ‖a i'‖) * (‖G i z‖ * ‖G i' z‖) := by
    intro z
    have h1 : |∑ i ∈ s, inner ℝ (G i z) (a i)| ≤ ∑ i ∈ s, ‖G i z‖ * ‖a i‖ :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
    have h2 : (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2 ≤ (∑ i ∈ s, ‖G i z‖ * ‖a i‖) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    refine h2.trans (le_of_eq ?_)
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hXm : AEStronglyMeasurable (fun z => (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2) μ :=
    (Finset.aestronglyMeasurable_fun_sum s fun i hi =>
      ((hGm i hi).inner aestronglyMeasurable_const)).pow 2
  have hRint : Integrable
      (fun z => ∑ i ∈ s, ∑ i' ∈ s, (‖a i‖ * ‖a i'‖) * (‖G i z‖ * ‖G i' z‖)) μ :=
    integrable_finsetSum s fun i hi => integrable_finsetSum s fun i' hi' =>
      (hint i hi i' hi').const_mul _
  have hXint : Integrable (fun z => (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2) μ :=
    hRint.mono' hXm (Filter.Eventually.of_forall fun z => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hpt z)
  have hI : ∫ z, (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2 ∂μ ≤
      ∑ i ∈ s, ∑ i' ∈ s, (‖a i‖ * ‖a i'‖) * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ := by
    refine (integral_mono hXint hRint hpt).trans (le_of_eq ?_)
    rw [integral_finsetSum s fun i hi => integrable_finsetSum s fun i' hi' =>
      (hint i hi i' hi').const_mul _]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [integral_finsetSum s fun i' hi' => (hint i hi i' hi').const_mul _]
    refine Finset.sum_congr rfl fun i' _ => ?_
    rw [integral_const_mul]
  have hΓ : n * ∫ z, (∑ i ∈ s, inner ℝ (G i z) (a i)) ^ 2 ∂μ ≤
      ∑ i ∈ s, ∑ i' ∈ s, (n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ) * (‖a i‖ * ‖a i'‖) := by
    refine (mul_le_mul_of_nonneg_left hI hn).trans (le_of_eq ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i' _ => ?_
    ring
  have hsym := sum_sym_mul_le s (fun i i' => n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ)
    (fun i _ i' _ => mul_nonneg hn (integral_nonneg fun z => by positivity))
    (fun i _ i' _ => by
      congr 1
      exact integral_congr_ae (Filter.Eventually.of_forall fun z => mul_comm _ _))
    (fun i => ‖a i‖)
  have hrowB : ∑ i ∈ s, ‖a i‖ ^ 2 * ∑ i' ∈ s, n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ ≤
      B * ∑ i ∈ s, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [mul_comm B]
    exact mul_le_mul_of_nonneg_left (hrow i hi) (sq_nonneg _)
  have hsub : ∑ i ∈ s, ‖a i‖ ^ 2 ≤ S :=
    (Finset.sum_le_sum_of_subset_of_nonneg hsI fun i _ _ => sq_nonneg _).trans hS
  have hBS := mul_le_mul_of_nonneg_left hsub hB
  have hsym' : ∑ i ∈ s, ∑ i' ∈ s, (n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ) * (‖a i‖ * ‖a i'‖) ≤
      ∑ i ∈ s, ‖a i‖ ^ 2 * ∑ i' ∈ s, n * ∫ z, ‖G i z‖ * ‖G i' z‖ ∂μ := hsym
  linarith

/-- **Conditional second moment of `X`, with `0 ≤ B`** (A.S4.19; R4.4.17b; Q11): the statement of
`two_partner_second_moment` with the additional hypothesis `0 ≤ B` (when `I ∩ 𝒢 ≠ ∅` it follows
from the row hypothesis, `Γ ≥ 0`; when `I ∩ 𝒢 = ∅`, `X = 0` and the row hypothesis is vacuous).
Proof: `gP_sup_bound`, `gP_measurable` (bounded measurable `g`), `gP_integral_snd_eq_zero` with
`integral_sum_inner_eq_zero` for the centring, `second_moment_le` with `Γ = N ∫ |g| |g|`. -/
theorem two_partner_second_moment_of_nonneg :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ (Z : Config N) (I 𝒢 : Finset (Fin N)) (S B : ℝ), 0 ≤ B →
      (∑ i ∈ I, ‖c.aVec N t Z I i‖ ^ 2 ≤ S) →
      (∀ i ∈ I ∩ 𝒢, ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i') ≤ B) →
      (∫ z, c.Xfun N t Z I 𝒢 z ∂(vlasovMeasure c.f t) = 0) ∧
      ((N : ℝ) * ∫ z, c.Xfun N t Z I 𝒢 z ^ 2 ∂(vlasovMeasure c.f t) ≤ B * S) := by
  intro χ hχ ω hω T hT c' hc' C Ψ
  obtain ⟨Cs, κs, Ns, hs⟩ := gP_sup_bound χ hχ ω hω T hT c' hc' C Ψ
  refine ⟨max Ns 1, fun N hN c hc t ht Z I 𝒢 S B hB hS hrow => ?_⟩
  have hNs : Ns ≤ N := (le_max_left _ _).trans hN
  have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hprob := vlasovMeasure_isProbability (hc.2.2.bounds t hmem)
  have hgm := gP_measurable χ hχ ω hω T hT c' hc' C Ψ N c hc t ht
  have hGm : ∀ y : Phase, Measurable (fun z => c.gP N (tauScale N) t y z) := fun y =>
    (hgm.comp (measurable_prodMk_left (x := y)) : Measurable
      ((fun p : Phase × Phase => c.gP N (tauScale N) t p.1 p.2) ∘ Prod.mk y))
  have hGb : ∀ y z, ‖c.gP N (tauScale N) t y z‖ ≤
      Cs * Real.log N ^ κs * tauScale N * Mscale N := hs N hNs c hc t ht
  have hGi : ∀ y, Integrable (fun z => c.gP N (tauScale N) t y z) (vlasovMeasure c.f t) :=
    fun y => Integrable.of_bound (hGm y).aestronglyMeasurable _
      (Filter.Eventually.of_forall (hGb y))
  refine ⟨?_, ?_⟩
  · unfold AvgCtx.Xfun
    exact integral_sum_inner_eq_zero (I ∩ 𝒢) (fun i z => c.gP N (tauScale N) t (Z i) z)
      (fun i _ => hGi (Z i))
      (fun i _ => gP_integral_snd_eq_zero χ hχ ω hω T hT c' hc' C Ψ N hN1 c hc t ht (Z i)) _
  · unfold AvgCtx.Xfun
    exact second_moment_le (I ∩ 𝒢) I Finset.inter_subset_left
      (fun i z => c.gP N (tauScale N) t (Z i) z) (fun i _ => (hGm (Z i)).aestronglyMeasurable) _
      (fun i _ z => hGb (Z i) z) _ (N : ℝ) (Nat.cast_nonneg N) S B hB hS hrow

end CoulombCutoff
