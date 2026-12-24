module
public import RepulsiveChaos.Restart.Rest.Remaining.Defs
public import RepulsiveChaos.Likelihood.Outer.NearForce
public import RepulsiveChaos.Likelihood.Identity
public import RepulsiveChaos.Infra.Flow

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem coreRadius_pos {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) : 0 < coreRadius δ N := by
  unfold coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

theorem radiusR_pos {δ : ℝ} {N : ℕ} (hN : 1 ≤ N) : 0 < radiusR δ N := by
  unfold radiusR
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

/-- (IP3-1) Centring algebra: for a SYMMETRIC `U` (`pairScore` is symmetric: both factors change sign under the swap, `K` odd),
`|centreKernel μ U z z'| ≤ |U z z'| + |∫ U z a dμ| + |∫ U z' a dμ| + |∫∫ U|`.  (`centreKernel` unfolds; `∫ U a z' = ∫ U z' a` by symmetry.)  [~12 lines] -/
theorem centre_kernel_split (μ : Measure Phase) (U : Phase → Phase → ℝ) (hU : ∀ z z', U z z' = U z' z) (z z' : Phase) :
    |centreKernel μ U z z'| ≤ |U z z'| + |∫ a, U z a ∂μ| + |∫ a, U z' a ∂μ| + |∫ a, ∫ b, U a b ∂μ ∂μ| := by
  have hsym : (∫ a, U a z' ∂μ) = ∫ a, U z' a ∂μ :=
    integral_congr_ae (ae_of_all μ fun a => hU a z')
  unfold centreKernel
  rw [hsym]
  refine abs_le.2 ⟨?_, ?_⟩ <;>
    linarith [neg_abs_le (U z z'), le_abs_self (U z z'), neg_abs_le (∫ a, U z a ∂μ), le_abs_self (∫ a, U z a ∂μ),
      neg_abs_le (∫ a, U z' a ∂μ), le_abs_self (∫ a, U z' a ∂μ), neg_abs_le (∫ a, ∫ b, U a b ∂μ ∂μ),
      le_abs_self (∫ a, ∫ b, U a b ∂μ ∂μ), abs_nonneg (U z z'), abs_nonneg (∫ a, U z a ∂μ),
      abs_nonneg (∫ a, U z' a ∂μ), abs_nonneg (∫ a, ∫ b, U a b ∂μ ∂μ)]

/-- The near kernel is odd. -/
theorem nearForce_odd (χ : ℝ → ℝ) (δ σ : ℝ) (N : ℕ) (x : Pos) :
    nearForce χ δ σ N (-x) = -nearForce χ δ σ N x := by
  unfold nearForce radialForce
  rw [norm_neg, coreForce_odd, smul_neg]

/-- The pair score is symmetric in its two phase arguments. -/
theorem pairScore_symm (f : ℝ → Phase → ℝ) (K : Pos → Pos) (hK : ∀ x, K (-x) = -K x) (t : ℝ) (z z' : Phase) :
    pairScore f K t z z' = pairScore f K t z' z := by
  unfold pairScore
  rw [← neg_sub z.1 z'.1, hK, ← neg_sub (score f t z) (score f t z'), inner_neg_neg]

/-- (IP3-2) Size of the near kernel `K = nearForce χ δ σ N` (from `coreForce_bound_proof`/`coreForce_norm_away` and `RadialCutoff`: `0 ≤ χ ≤ 1`, `χ = 1` on `[0,1]`, `χ = 0` on `[2,∞)`):
`‖K x‖ ≤ ‖x‖⁻²` for `x ≠ 0` (`‖coreForce x‖ = ‖x‖⁻²` for `‖x‖ ≥ core`; for `‖x‖ < core` it is `core⁻³ (‖x‖/core)^{-σ} ‖x‖ ≤ core⁻² (‖x‖/core)^{1-σ} ≤ ‖x‖⁻²`),
`K x = 0` for `‖x‖ > 2R`, `K x = coreForce x` for `‖x‖ ≤ R`, `K` odd and bounded by `core⁻²`.  [~30 lines] -/
theorem nearForce_facts (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hσ : 0 < σ) (hσ' : σ < 1) (N : ℕ) (hN : 1 ≤ N) :
    (∀ x : Pos, x ≠ 0 → ‖nearForce χ δ σ N x‖ ≤ (‖x‖^2)⁻¹) ∧ (∀ x : Pos, 2*radiusR δ N < ‖x‖ → nearForce χ δ σ N x = 0) ∧
    (∀ x : Pos, ‖x‖ ≤ radiusR δ N → nearForce χ δ σ N x = coreForce (coreRadius δ N) σ x) ∧
    (∀ x : Pos, ‖nearForce χ δ σ N x‖ ≤ (coreRadius δ N)⁻¹^2) := by
  have hε : 0 < coreRadius δ N := coreRadius_pos hN
  have hR : 0 < radiusR δ N := radiusR_pos hN
  refine ⟨fun x _ => ?_, fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · unfold nearForce radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    calc χ (‖x‖/radiusR δ N) * ‖coreForce (coreRadius δ N) σ x‖
        ≤ 1 * ‖CoulombCutoff.coulombKernel 1 x‖ :=
          mul_le_mul (hχ.range _).2 (outer_core_le_coulomb hε hσ hσ' x) (norm_nonneg _) zero_le_one
      _ = (‖x‖^2)⁻¹ := by
          rw [CoulombCutoff.norm_coulombKernel_eq, abs_one, one_mul, Real.rpow_neg (norm_nonneg _), Real.rpow_two, one_mul]
  · have h0 : χ (‖x‖/radiusR δ N) = 0 := hχ.outer _ ((le_div_iff₀ hR).mpr (by linarith))
    unfold nearForce radialForce
    rw [h0, zero_smul]
  · have h1 : χ (‖x‖/radiusR δ N) = 1 := hχ.inner _ ((div_le_one hR).mpr hx)
    unfold nearForce radialForce
    rw [h1, one_smul]
  · unfold nearForce radialForce
    rw [norm_smul, Real.norm_of_nonneg (hχ.range _).1]
    calc χ (‖x‖/radiusR δ N) * ‖coreForce (coreRadius δ N) σ x‖
        ≤ 1 * (coreRadius δ N)^(-2:ℝ) :=
          mul_le_mul (hχ.range _).2 ((coreForce_bound_proof hε hσ hσ').2 x) (norm_nonneg _) zero_le_one
      _ = (coreRadius δ N)⁻¹^2 := by
          rw [one_mul, Real.rpow_neg hε.le, Real.rpow_two, inv_pow]

/-- Integral of a function bounded by `B` against a probability measure is bounded by `B`. -/
theorem abs_integral_le_of_bound (μ : Measure Phase) [IsProbabilityMeasure μ] {g : Phase → ℝ} {B : ℝ}
    (h : ∀ a, |g a| ≤ B) : |∫ a, g a ∂μ| ≤ B := by
  have := norm_integral_le_of_norm_le_const (μ := μ) (f := g) (C := B)
    (ae_of_all μ fun a => by simpa [Real.norm_eq_abs] using h a)
  simpa [Real.norm_eq_abs] using this

/-- (IP3-8) Crude bound (all arrays): `|charge N * remSlice| ≤ C N^2 q core⁻² ... `: precisely `|centredScore f K u z z'| ≤ 4 · 2 Cs core⁻²` (`‖K‖ ≤ core⁻²`, `|score| ≤ Cs`, centring terms are averages of `|pairScore|`),
so `|charge N * remSlice χ tuning s S u| ≤ N² q · 8 Cs core⁻² = 8 Cs N core⁻²`, polynomial in `N`: `≤ N^4` for `N ≥ N₀` (`core⁻² = N^{4/3 - 2δ}`).  [~25 lines] -/
theorem crude_slice_bound (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) (tuning : StepTuning) :
    ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ s : PhysicalStep N, s.f = f → s.δ = δ → s.σ = σ → ∀ S : Finset (Fin N), ∀ u ∈ Icc 0 T,
      |charge N * remSlice χ tuning s S u| ≤ (N:ℝ)^4 := by
  refine ⟨⌈8*Cdata⌉₊ + 2, fun f hf N hN hN2 s hsf hsδ hsσ S u hu => ?_⟩
  subst hsf hsδ hsσ
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have h8N : 8*Cdata ≤ (N:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast (by omega : ⌈8*Cdata⌉₊ ≤ N))
  have hC := hf.C_pos
  have hu' : u ∈ paddedWindow T pad := by
    unfold paddedWindow
    exact ⟨by linarith [hu.1, hf.pad_pos], by linarith [hu.2, hf.T_pos, hf.pad_pos]⟩
  have hsc : ∀ z : Phase, ‖score s.f u z‖ ≤ Cdata := by
    intro z
    have h := hf.field_score_derivatives u hu' z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at h
    linarith [norm_nonneg (E s.f u z.1)]
  have hKb : ∀ x : Pos, ‖nearForce χ s.δ s.σ N x‖ ≤ (coreRadius s.δ N)⁻¹^2 :=
    (nearForce_facts s.δ s.σ χ hχ hδ hσ (by linarith) N hN1).2.2.2
  have hodd : ∀ x : Pos, nearForce χ s.δ s.σ N (-x) = -nearForce χ s.δ s.σ N x := nearForce_odd χ s.δ s.σ N
  have hM0 : (0:ℝ) ≤ (coreRadius s.δ N)⁻¹^2 := by positivity
  have hpair : ∀ z z' : Phase, |pairScore s.f (nearForce χ s.δ s.σ N) u z z'| ≤ 2*Cdata*(coreRadius s.δ N)⁻¹^2 := by
    intro z z'
    unfold pairScore
    calc |inner ℝ (score s.f u z - score s.f u z') (nearForce χ s.δ s.σ N (z.1-z'.1))|
        ≤ ‖score s.f u z - score s.f u z'‖ * ‖nearForce χ s.δ s.σ N (z.1-z'.1)‖ := abs_real_inner_le_norm _ _
      _ ≤ (2*Cdata) * (coreRadius s.δ N)⁻¹^2 :=
          mul_le_mul (by linarith [norm_sub_le (score s.f u z) (score s.f u z'), hsc z, hsc z']) (hKb _)
            (norm_nonneg _) (by linarith)
  have hc : ∀ z z' : Phase, |centredScore s.f (nearForce χ s.δ s.σ N) u z z'| ≤ 8*Cdata*(coreRadius s.δ N)⁻¹^2 := by
    intro z z'
    haveI : IsProbabilityMeasure (markLaw s.f u) := (markLaw_facts hf u hu').1
    have hsymm := pairScore_symm s.f (nearForce χ s.δ s.σ N) hodd u
    have hin : ∀ a, |∫ b, pairScore s.f (nearForce χ s.δ s.σ N) u a b ∂markLaw s.f u| ≤ 2*Cdata*(coreRadius s.δ N)⁻¹^2 :=
      fun a => abs_integral_le_of_bound _ (fun b => hpair a b)
    have h1 := centre_kernel_split (markLaw s.f u) (pairScore s.f (nearForce χ s.δ s.σ N) u) hsymm z z'
    have h2 := abs_integral_le_of_bound (markLaw s.f u) (fun a => hpair z a)
    have h3 := abs_integral_le_of_bound (markLaw s.f u) (fun a => hpair z' a)
    have h4 := abs_integral_le_of_bound (markLaw s.f u) hin
    have h5 := hpair z z'
    unfold centredScore
    linarith
  have hrem : |remSlice χ tuning s S u| ≤ (N:ℝ) * ((N:ℝ) * (8*Cdata*(coreRadius s.δ N)⁻¹^2)) := by
    unfold remSlice
    have hterm : ∀ i j : Fin N, |(if excludedPair tuning s S i j then (0:ℝ) else
        centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))| ≤ 8*Cdata*(coreRadius s.δ N)⁻¹^2 := by
      intro i j
      split_ifs
      · simpa using mul_nonneg (mul_nonneg (by norm_num) hC.le) hM0
      · exact hc _ _
    calc |∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), (if excludedPair tuning s S i j then (0:ℝ) else
            centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))|
        ≤ ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), |(if excludedPair tuning s S i j then (0:ℝ) else
            centredScore s.f (nearForce χ s.δ s.σ N) u (physical s u i) (physical s u j))| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ i : Fin N, ∑ j : Fin N, 8*Cdata*(coreRadius s.δ N)⁻¹^2 :=
          Finset.sum_le_sum fun i _ => (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun j _ _ => abs_nonneg _)).trans (Finset.sum_le_sum fun j _ => hterm i j)
      _ = (N:ℝ) * ((N:ℝ) * (8*Cdata*(coreRadius s.δ N)⁻¹^2)) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM2 : (coreRadius s.δ N)⁻¹^2 ≤ (N:ℝ)^2 := by
    have hlow : (N:ℝ)⁻¹ ≤ coreRadius s.δ N := by
      unfold coreRadius
      rw [← Real.rpow_neg_one]
      exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have hcr : 0 < coreRadius s.δ N := coreRadius_pos hN1
    calc (coreRadius s.δ N)⁻¹^2 ≤ ((N:ℝ)⁻¹)⁻¹^2 := by gcongr
      _ = (N:ℝ)^2 := by simp
  have hcharge : |charge N * remSlice χ tuning s S u| = (N:ℝ)⁻¹ * |remSlice χ tuning s S u| := by
    unfold charge
    rw [abs_mul, abs_of_nonneg (by positivity)]
  rw [hcharge]
  have hM := (coreRadius s.δ N)⁻¹^2
  calc (N:ℝ)⁻¹ * |remSlice χ tuning s S u|
      ≤ (N:ℝ)⁻¹ * ((N:ℝ) * ((N:ℝ) * (8*Cdata*(coreRadius s.δ N)⁻¹^2))) :=
        mul_le_mul_of_nonneg_left hrem (by positivity)
    _ = (N:ℝ) * (8*Cdata*(coreRadius s.δ N)⁻¹^2) := by field_simp
    _ ≤ (N:ℝ) * (8*Cdata*(N:ℝ)^2) := by gcongr
    _ = 8*Cdata*(N:ℝ)^3 := by ring
    _ ≤ (N:ℝ) * (N:ℝ)^3 := by gcongr
    _ = (N:ℝ)^4 := by ring

end RepulsiveChaos.RestartRest
