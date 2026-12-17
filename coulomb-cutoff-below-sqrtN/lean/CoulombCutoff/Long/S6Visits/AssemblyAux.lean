module

public import CoulombCutoff.Long.S6Visits.Concentration
public import CoulombCutoff.Long.S6Visits.Grid
public import CoulombCutoff.Long.S6Visits.Flux
public import CoulombCutoff.Long.S1Intro.Visits
public import CoulombCutoff.Long.S1Intro.VacuumAux
public import CoulombCutoff.Long.Statement
public import CoulombCutoff.Infra.Flow.Existence
public import CoulombCutoff.Infra.VP.Characteristics

/-!
# Auxiliary lemmas for the assembly of Theorem 3 (rev3 §6.1)

Glue for `visit_law_dStar` (node B.6.8, rev3 L2026-2133): the bookkeeping that the paper leaves
implicit in "after summation and division by `ε²`", "apply the estimate simultaneously to the
grid intervals" and "`N < N₀` is absorbed in `C`".

* `collisionDensity`: the density `α(t) = (π/2) ∫∫ |v - v'| f_t f_t` of `𝒜`, with
  `collisionRate_Icc_eq` (`𝒜([a,b]) = ∫_a^b α`), `collisionDensity_nonneg` and
  `collisionDensity_intervalIntegrable` (from `collisionIntegrand_integrable`, B.6.1);
* `pairEncounterCount_mono`, `pairEncounterCount_le_sq`: `C_I` is monotone in `I` and `≤ N²`;
* `visit_scales`: `ε ≤ η ≤ d_* ≤ 1`, `N⁻¹ ≤ η`, `d_*⁻² ≤ N` (from `visit_parameters`);
* `visit_interval_estimate`: the arithmetic of one interval (rev3 L2089-2126): from the cylinder
  comparison, the concentration of the counts and the sums of the probabilities,
  `|C_I/(N²ε²) - 𝒜(I)| ≤ E d_*`;
* `IsCutoffKernel.rescale`: the class `eq:core` is invariant under the parabolic rescaling
  `x ↦ λ^{-2} K(x/λ)` (`ε ↦ λε`);
* `collisionRate_le_uniform`: a bound on `𝒜([0,T])` uniform over the solutions `f` with
  `f 0 = f_in` (see below);
* `pairSumBad`, `extraSumBad`: the exceptional sets of `pair_count_sum`, `extra_count_sum`;
* `measure_le_of_cover`, `exists_not_mem_of_measure_lt`: union bounds for outer measures.

Differs from the paper: the paper's constants depend on the datum through the (unique) solution,
so it bounds `𝒜([0,T])` by `eq:flux` for that solution. Here the constant `C` of
`visit_law_dStar` is chosen before `f` (as in `VisitsStatement`) and no uniqueness theorem is
used; the uniform bound `collisionRate_le_uniform` is derived from the pieces themselves (the
lower cylinder count is at most `N₁²` at one fixed `N₁`, chosen from the constants only; a cutoff
kernel at `N₁` is obtained by rescaling).

Main declarations: `collisionDensity`, `visit_interval_estimate`, `collisionRate_le_uniform`,
`pairSumBad`, `extraSumBad`, `measure_le_of_cover`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### The density of `𝒜` -/

/-- The density `α(t) = (π/2) ∫∫ |v - v'| f_t(x,v) f_t(x,v') dx dv dv'` of the mass `𝒜(I) = ∫_I α`
(rev3 L2028, L2127-2133; B.6.8). -/
noncomputable def collisionDensity (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  Real.pi / 2 * ∫ q : Pos × Pos × Pos, ‖q.2.1 - q.2.2‖ * f t (q.1, q.2.1) * f t (q.1, q.2.2)

/-- `α ≥ 0` for a nonnegative `f` (B.6.8). -/
theorem collisionDensity_nonneg {f : ℝ → Phase → ℝ} (hf : ∀ t z, 0 ≤ f t z) (t : ℝ) :
    0 ≤ collisionDensity f t := by
  unfold collisionDensity
  refine mul_nonneg (by positivity) (integral_nonneg fun q => ?_)
  exact mul_nonneg (mul_nonneg (norm_nonneg _) (hf _ _)) (hf _ _)

/-- `𝒜([a, b]) = ∫_a^b α` (B.6.8). -/
theorem collisionRate_Icc_eq (f : ℝ → Phase → ℝ) {a b : ℝ} (hab : a ≤ b) :
    collisionRate f (Set.Icc a b) = ∫ t in a..b, collisionDensity f t := by
  unfold collisionRate collisionDensity
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le hab,
    integral_Icc_eq_integral_Ioc]

/-- `α` is integrable on `[0, T]` (from `collisionIntegrand_integrable`, B.6.1; B.6.8). -/
theorem collisionDensity_intervalIntegrable {ω T : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    {W : Phase → ℝ} {n : ℝ} {fin : Phase → ℝ} (hdat : IsLongDatum W n fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) :
    IntervalIntegrable (collisionDensity f) volume 0 T := by
  have h := (collisionIntegrand_integrable ω hω T hT W n fin hdat f hf hf0).integral_prod_left
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hT.le]
  exact h.const_mul _

/-! ### The count `C_I` -/

/-- `C_I` is monotone in the interval (B.6.8). -/
theorem pairEncounterCount_mono {N : ℕ} (Φ : ℝ → Config N → Config N) (ε : ℝ) (Z₀ : Config N)
    {a b a' b' : ℝ} (ha : a' ≤ a) (hb : b ≤ b') :
    pairEncounterCount Φ ε (Set.Icc a b) Z₀ ≤ pairEncounterCount Φ ε (Set.Icc a' b') Z₀ := by
  unfold pairEncounterCount
  refine Set.ncard_le_ncard ?_ (Set.toFinite _)
  rintro p ⟨hp, t, ht, hd⟩
  exact ⟨hp, t, Set.Icc_subset_Icc ha hb ht, hd⟩

/-- `C_I ≤ N²` (B.6.8). -/
theorem pairEncounterCount_le_sq {N : ℕ} (Φ : ℝ → Config N → Config N) (ε : ℝ) (I : Set ℝ)
    (Z₀ : Config N) : (pairEncounterCount Φ ε I Z₀ : ℝ) ≤ (N : ℝ) ^ 2 := by
  have : pairEncounterCount Φ ε I Z₀ ≤ N ^ 2 := by
    unfold pairEncounterCount
    calc _ ≤ (Set.univ : Set (Fin N × Fin N)).ncard :=
          Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = N ^ 2 := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin, sq]
  exact_mod_cast this

/-! ### Scales -/

/-- The scales of §6.1 (rev3 L2043-2045; B.6.2, B.6.8): `ε ≤ η ≤ d_* ≤ 1`, `N⁻¹ ≤ η` and
`d_*^{-2} ≤ N`, for `N ≥ 1`. -/
theorem visit_scales {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) :
    0 < cutoffScale β N ∧ 0 < etaScale β N ∧ 0 < dStar β κ N ∧
    cutoffScale β N ≤ etaScale β N ∧ etaScale β N ≤ dStar β κ N ∧ dStar β κ N ≤ 1 ∧
    (N : ℝ)⁻¹ ≤ etaScale β N ∧ (dStar β κ N ^ 2)⁻¹ ≤ N := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hεdef : cutoffScale β N = (N : ℝ) ^ (-β) := rfl
  have hηdef : etaScale β N = (N : ℝ) ^ (-(1 - β) / 2) := by
    unfold etaScale
    rw [hεdef, show (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) by
      rw [sub_eq_add_neg, Real.rpow_add hN0, Real.rpow_one], ← Real.rpow_mul hN0.le]
    congr 1
    ring
  have hε0 : 0 < cutoffScale β N := by rw [hεdef]; exact Real.rpow_pos_of_pos hN0 _
  have hη0 : 0 < etaScale β N := by rw [hηdef]; exact Real.rpow_pos_of_pos hN0 _
  have hp0 : 0 < pLong β κ N := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hN0 _) _
  have hd0 : 0 < dStar β κ N := by
    unfold dStar
    exact Real.rpow_pos_of_pos (by positivity) _
  obtain ⟨c, hc, hpar⟩ := visit_parameters hβ hκ
  obtain ⟨h1, h2, -, -⟩ := hpar N hN
  have hL1 : 1 ≤ lScale N := Real.one_le_rpow hN1 (by norm_num)
  have hLc : lScale N ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hηd : etaScale β N ≤ dStar β κ N :=
    h1.trans (mul_le_of_le_one_left hd0.le hLc)
  have hβ1 := hβ.1
  have hβ2 := hβ.2
  refine ⟨hε0, hη0, hd0, ?_, hηd, h2.trans hLc, ?_, ?_⟩
  · rw [hεdef, hηdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · rw [← Real.rpow_neg_one, hηdef]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  · have hη2 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ etaScale β N := by
      rw [hηdef]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hN0 _
    have hsq : (N : ℝ)⁻¹ ≤ dStar β κ N ^ 2 := by
      have : (N : ℝ)⁻¹ = (N : ℝ) ^ (-(1 / 2 : ℝ)) * (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hN0, ← Real.rpow_neg_one]
        norm_num
      rw [this, sq]
      exact mul_le_mul (hη2.trans hηd) (hη2.trans hηd) hpos.le hd0.le
    calc (dStar β κ N ^ 2)⁻¹ ≤ ((N : ℝ)⁻¹)⁻¹ := inv_anti₀ (by positivity) hsq
      _ = N := inv_inv _

/-! ### The arithmetic of one interval -/

/-- The slow tests summed over the `K ≤ 2h₀/H + 1` subintervals (rev3 L2105-2111; B.6.8): with
`H = d_* ε/η`, `ε, η ≤ d_* ≤ 1`, `K ε³η³ ≤ ε² d_* (2h₀ + 1)` (the paper's `η⁴/d_* ≲ d_*`). -/
theorem visit_slow_le {ε η d H h₀ mS Csl : ℝ} {K : ℕ} (hε : 0 < ε) (hη : 0 < η)
    (hεη : ε ≤ η) (hηd : η ≤ d) (hd1 : d ≤ 1) (hH : H = d * ε / η) (hh₀ : 0 ≤ h₀)
    (hK : (K : ℝ) ≤ 2 * h₀ / H + 1) (hmS : mS ≤ K * (Csl * ε ^ 3 * η ^ 3)) :
    mS ≤ |Csl| * (ε ^ 2 * d) * (2 * h₀ + 1) := by
  have hd0 : 0 < d := hη.trans_le hηd
  have hεd : ε ≤ d := hεη.trans hηd
  have hη1 : η ≤ 1 := hηd.trans hd1
  have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  have hp : 0 ≤ ε ^ 3 * η ^ 3 := by positivity
  have h1 : mS ≤ (2 * h₀ / H + 1) * (|Csl| * (ε ^ 3 * η ^ 3)) := by
    calc mS ≤ K * (Csl * ε ^ 3 * η ^ 3) := hmS
      _ ≤ K * (|Csl| * (ε ^ 3 * η ^ 3)) := by
          rw [mul_assoc Csl]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_abs_self _) hp) hK0
      _ ≤ (2 * h₀ / H + 1) * (|Csl| * (ε ^ 3 * η ^ 3)) :=
          mul_le_mul_of_nonneg_right hK (by positivity)
  have h2 : 2 * h₀ / H * (ε ^ 3 * η ^ 3) = 2 * h₀ * (ε ^ 2 * η ^ 4) / d := by
    rw [hH]; field_simp
  have hη4 : η ^ 4 ≤ d ^ 2 := by
    have h3 : η ^ 2 ≤ 1 := pow_le_one₀ hη.le hη1
    have h4 := pow_le_pow_left₀ hη.le hηd 2
    calc η ^ 4 = η ^ 2 * η ^ 2 := by ring
      _ ≤ 1 * η ^ 2 := mul_le_mul_of_nonneg_right h3 (sq_nonneg _)
      _ ≤ d ^ 2 := by rw [one_mul]; exact h4
  have h5 : 2 * h₀ * (ε ^ 2 * η ^ 4) / d ≤ 2 * h₀ * (ε ^ 2 * d) := by
    rw [div_le_iff₀ hd0]
    calc 2 * h₀ * (ε ^ 2 * η ^ 4) = (2 * h₀ * ε ^ 2) * η ^ 4 := by ring
      _ ≤ (2 * h₀ * ε ^ 2) * d ^ 2 := mul_le_mul_of_nonneg_left hη4 (by positivity)
      _ = 2 * h₀ * (ε ^ 2 * d) * d := by ring
  have h6 : ε ^ 3 * η ^ 3 ≤ ε ^ 2 * d := by
    have : η ^ 3 ≤ 1 := pow_le_one₀ hη.le hη1
    calc ε ^ 3 * η ^ 3 ≤ ε ^ 3 * 1 := mul_le_mul_of_nonneg_left this (by positivity)
      _ = ε ^ 2 * ε := by ring
      _ ≤ ε ^ 2 * d := mul_le_mul_of_nonneg_left hεd (sq_nonneg ε)
  have h7 : (2 * h₀ / H + 1) * (ε ^ 3 * η ^ 3) ≤ (ε ^ 2 * d) * (2 * h₀ + 1) := by
    rw [add_mul, h2, one_mul]
    have : (ε ^ 2 * d) * (2 * h₀ + 1) = 2 * h₀ * (ε ^ 2 * d) + ε ^ 2 * d := by ring
    linarith
  calc mS ≤ (2 * h₀ / H + 1) * (|Csl| * (ε ^ 3 * η ^ 3)) := h1
    _ = |Csl| * ((2 * h₀ / H + 1) * (ε ^ 3 * η ^ 3)) := by ring
    _ ≤ |Csl| * ((ε ^ 2 * d) * (2 * h₀ + 1)) := mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    _ = |Csl| * (ε ^ 2 * d) * (2 * h₀ + 1) := by ring

/-- **One interval** (rev3 L2089-2126, R3.6.4-R3.6.5; B.6.8): the comparison
`L ≤ C_I ≤ U + E_a + E_b + S` with the cylinder, endpoint and slow counts, the concentration of
each count around `binom(N,2) m`, the sums `∑ m^± = 2ε²(𝒜 + O(d_*))` and the bounds
`m_{a,b} ≤ C ε³`, `m_k^{slow} ≤ C ε³ η³` (`K ≤ 2h₀/H + 1` subintervals) give
`|C_I/(N²ε²) - 𝒜| ≤ E d_*`, with `ε, η ≤ d_*` (so `ε, η⁴/d_* ≲ d_*`) and `𝒜/N ≤ A d_*`. -/
theorem visit_interval_estimate {N ε η d H h₀ 𝒜 A Cnt L U Ea Eb Sl mL mU ma mb mS Cs Cp Ce Cend
      Csl : ℝ} {K : ℕ} (hN : 1 ≤ N) (hε : 0 < ε) (hη : 0 < η) (hεη : ε ≤ η) (hηd : η ≤ d)
    (hd1 : d ≤ 1) (hNd : N⁻¹ ≤ d) (hH : H = d * ε / η) (hh₀ : 0 ≤ h₀)
    (hK : (K : ℝ) ≤ 2 * h₀ / H + 1) (h𝒜0 : 0 ≤ 𝒜) (h𝒜A : 𝒜 ≤ A)
    (hL : L ≤ Cnt) (hU : Cnt ≤ U + Ea + Eb + Sl)
    (hpL : |L - N * (N - 1) / 2 * mL| ≤ Cp * N ^ 2 * ε ^ 2 * d)
    (hpU : |U - N * (N - 1) / 2 * mU| ≤ Cp * N ^ 2 * ε ^ 2 * d)
    (hea : |Ea - N * (N - 1) / 2 * ma| ≤ Ce * N ^ 2 * ε ^ 2 * d)
    (heb : |Eb - N * (N - 1) / 2 * mb| ≤ Ce * N ^ 2 * ε ^ 2 * d)
    (hes : |Sl - N * (N - 1) / 2 * mS| ≤ Ce * N ^ 2 * ε ^ 2 * d)
    (hmL : |mL - 2 * ε ^ 2 * 𝒜| ≤ Cs * ε ^ 2 * d) (hmU : |mU - 2 * ε ^ 2 * 𝒜| ≤ Cs * ε ^ 2 * d)
    (hma0 : 0 ≤ ma) (hma : ma ≤ Cend * ε ^ 3) (hmb0 : 0 ≤ mb) (hmb : mb ≤ Cend * ε ^ 3)
    (hmS0 : 0 ≤ mS) (hmS : mS ≤ K * (Csl * ε ^ 3 * η ^ 3)) :
    |Cnt / (N ^ 2 * ε ^ 2) - 𝒜| ≤
      (A + |Cs| + |Cp| + |Cend| + 3 * |Ce| + |Csl| * (2 * h₀ + 1)) * d := by
  set B : ℝ := N * (N - 1) / 2 with hB
  have hN0 : 0 < N := by linarith
  have hNN1 : N * (N - 1) = N ^ 2 - N := by ring
  have hB0 : 0 ≤ B := div_nonneg (mul_nonneg hN0.le (by linarith)) (by norm_num)
  have hBN : B ≤ N ^ 2 / 2 := by
    rw [hB]; exact div_le_div_of_nonneg_right (by linarith) (by norm_num)
  have hd0 : 0 < d := hη.trans_le hηd
  have hεd : ε ≤ d := hεη.trans hηd
  have hX : 0 < N ^ 2 * ε ^ 2 := by positivity
  have hε2d : 0 ≤ ε ^ 2 * d := by positivity
  have hN2 : 0 ≤ N ^ 2 * ε ^ 2 * d := by positivity
  have hA0 : 0 ≤ A := h𝒜0.trans h𝒜A
  -- the basic one-sided bounds
  have hmU' : mU ≤ 2 * ε ^ 2 * 𝒜 + |Cs| * (ε ^ 2 * d) := by
    have h1 := (abs_le.1 hmU).2
    have h2 : Cs * (ε ^ 2 * d) ≤ |Cs| * (ε ^ 2 * d) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cs) hε2d
    linarith
  have hmL' : 2 * ε ^ 2 * 𝒜 - |Cs| * (ε ^ 2 * d) ≤ mL := by
    have h1 := (abs_le.1 hmL).1
    have h2 : Cs * (ε ^ 2 * d) ≤ |Cs| * (ε ^ 2 * d) :=
      mul_le_mul_of_nonneg_right (le_abs_self Cs) hε2d
    linarith
  have hCp : Cp * N ^ 2 * ε ^ 2 * d ≤ |Cp| * (N ^ 2 * ε ^ 2 * d) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cp) hN2
    linarith
  have hCe : Ce * N ^ 2 * ε ^ 2 * d ≤ |Ce| * (N ^ 2 * ε ^ 2 * d) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Ce) hN2
    linarith
  have hU' := (abs_le.1 hpU).2
  have hL' := (abs_le.1 hpL).1
  have hEa' := (abs_le.1 hea).2
  have hEb' := (abs_le.1 heb).2
  have hSl' := (abs_le.1 hes).2
  -- the products with `binom(N,2)`
  have hx0 : 0 ≤ N * (ε ^ 2 * 𝒜) := mul_nonneg hN0.le (mul_nonneg (sq_nonneg ε) h𝒜0)
  have hNN : N * (N - 1) * (ε ^ 2 * 𝒜) = N ^ 2 * (ε ^ 2 * 𝒜) - N * (ε ^ 2 * 𝒜) := by ring
  have hBs : B * (|Cs| * (ε ^ 2 * d)) ≤ N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d)) :=
    mul_le_mul_of_nonneg_right hBN (by positivity)
  have hBmU : B * mU ≤ N ^ 2 * (ε ^ 2 * 𝒜) + N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d)) := by
    calc B * mU ≤ B * (2 * ε ^ 2 * 𝒜 + |Cs| * (ε ^ 2 * d)) := mul_le_mul_of_nonneg_left hmU' hB0
      _ = N * (N - 1) * (ε ^ 2 * 𝒜) + B * (|Cs| * (ε ^ 2 * d)) := by rw [hB]; ring
      _ ≤ N ^ 2 * (ε ^ 2 * 𝒜) + N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d)) := by linarith
  have hNA : N * (ε ^ 2 * 𝒜) ≤ N ^ 2 * (ε ^ 2 * d) * A := by
    have h1 : N ≤ N ^ 2 * d := by
      have := mul_le_mul_of_nonneg_left hNd (sq_nonneg N)
      rwa [sq, mul_assoc, mul_inv_cancel₀ hN0.ne', mul_one, ← sq] at this
    calc N * (ε ^ 2 * 𝒜) ≤ N * (ε ^ 2 * A) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h𝒜A (sq_nonneg ε)) hN0.le
      _ ≤ N ^ 2 * d * (ε ^ 2 * A) := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = N ^ 2 * (ε ^ 2 * d) * A := by ring
  have hBmL : N ^ 2 * (ε ^ 2 * 𝒜) - N ^ 2 * (ε ^ 2 * d) * A - N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d))
      ≤ B * mL := by
    calc N ^ 2 * (ε ^ 2 * 𝒜) - N ^ 2 * (ε ^ 2 * d) * A - N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d))
        ≤ N * (N - 1) * (ε ^ 2 * 𝒜) - B * (|Cs| * (ε ^ 2 * d)) := by linarith
      _ = B * (2 * ε ^ 2 * 𝒜 - |Cs| * (ε ^ 2 * d)) := by rw [hB]; ring
      _ ≤ B * mL := mul_le_mul_of_nonneg_left hmL' hB0
  have hε3 : ε ^ 3 ≤ ε ^ 2 * d := by
    rw [pow_succ]; exact mul_le_mul_of_nonneg_left hεd (sq_nonneg ε)
  have hBm : ∀ m : ℝ, 0 ≤ m → m ≤ Cend * ε ^ 3 →
      B * m ≤ N ^ 2 / 2 * (|Cend| * (ε ^ 2 * d)) := by
    intro m hm0 hm
    have h1 : m ≤ |Cend| * (ε ^ 2 * d) :=
      hm.trans ((mul_le_mul_of_nonneg_right (le_abs_self Cend) (by positivity)).trans
        (mul_le_mul_of_nonneg_left hε3 (abs_nonneg _)))
    exact (mul_le_mul_of_nonneg_right hBN hm0).trans
      (mul_le_mul_of_nonneg_left h1 (by positivity))
  have hmS' := visit_slow_le hε hη hεη hηd hd1 hH hh₀ hK hmS
  have hBmS : B * mS ≤ N ^ 2 / 2 * (|Csl| * (ε ^ 2 * d) * (2 * h₀ + 1)) :=
    (mul_le_mul_of_nonneg_right hBN hmS0).trans (mul_le_mul_of_nonneg_left hmS' (by positivity))
  have hBma := hBm ma hma0 hma
  have hBmb := hBm mb hmb0 hmb
  -- the two bounds on `C_I`
  set E := A + |Cs| + |Cp| + |Cend| + 3 * |Ce| + |Csl| * (2 * h₀ + 1) with hE
  have hup : Cnt ≤ N ^ 2 * ε ^ 2 * (𝒜 + E * d) := by
    have h0 : 0 ≤ N ^ 2 * (ε ^ 2 * d) * (A + |Cs| / 2 + |Csl| * (2 * h₀ + 1) / 2) := by
      positivity
    have hE' : N ^ 2 * ε ^ 2 * (𝒜 + E * d) = N ^ 2 * (ε ^ 2 * 𝒜) +
        N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d)) + |Cp| * (N ^ 2 * ε ^ 2 * d) +
        2 * (N ^ 2 / 2 * (|Cend| * (ε ^ 2 * d))) + 3 * (|Ce| * (N ^ 2 * ε ^ 2 * d)) +
        N ^ 2 / 2 * (|Csl| * (ε ^ 2 * d) * (2 * h₀ + 1)) +
        N ^ 2 * (ε ^ 2 * d) * (A + |Cs| / 2 + |Csl| * (2 * h₀ + 1) / 2) := by rw [hE]; ring
    rw [hE']
    linarith
  have hlow : N ^ 2 * ε ^ 2 * (𝒜 - E * d) ≤ Cnt := by
    have h0 : 0 ≤ N ^ 2 * (ε ^ 2 * d) * (|Cs| / 2 + |Cend| + 3 * |Ce| + |Csl| * (2 * h₀ + 1)) := by
      positivity
    have hE' : N ^ 2 * ε ^ 2 * (𝒜 - E * d) = N ^ 2 * (ε ^ 2 * 𝒜) - N ^ 2 * (ε ^ 2 * d) * A -
        N ^ 2 / 2 * (|Cs| * (ε ^ 2 * d)) - |Cp| * (N ^ 2 * ε ^ 2 * d) -
        N ^ 2 * (ε ^ 2 * d) * (|Cs| / 2 + |Cend| + 3 * |Ce| + |Csl| * (2 * h₀ + 1)) := by
      rw [hE]; ring
    rw [hE']
    linarith
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hX]
    linarith
  · rw [sub_le_comm, le_div_iff₀ hX]
    linarith

/-! ### Cutoff kernels under rescaling -/

/-- **Parabolic rescaling of cutoff kernels** (A.Set.4; B.6.8): if `K_ε` is in the class
`eq:core` at scale `ε`, then `x ↦ λ^{-2} K_ε(x/λ)` is in the class at scale `λε`, with the same
constant. -/
theorem IsCutoffKernel.rescale {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (h : IsCutoffKernel ω ε C₀ Kε) {l : ℝ} (hl : 0 < l) :
    IsCutoffKernel ω (l * ε) C₀ (fun x => (l ^ 2)⁻¹ • Kε (l⁻¹ • x)) := by
  have hl2 : 0 < (l ^ 2)⁻¹ := by positivity
  have hli : 0 < l⁻¹ := inv_pos.2 hl
  refine ⟨fun x => ?_, fun x hx => ?_, fun x y => ?_⟩
  · simp only [smul_neg, h.odd]
  · have hx' : ε ≤ ‖l⁻¹ • x‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hli, le_inv_mul_iff₀ hl]; exact hx
    rw [h.eq_outside _ hx']
    have hxpos : 0 < ‖x‖ := lt_of_lt_of_le (mul_pos hl hε) hx
    unfold coulombKernel
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hli, smul_smul, smul_smul]
    congr 1
    field_simp
  · have h1 := h.lipschitz (l⁻¹ • x) (l⁻¹ • y)
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hli] at h1
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hl2]
    calc (l ^ 2)⁻¹ * ‖Kε (l⁻¹ • x) - Kε (l⁻¹ • y)‖
        ≤ (l ^ 2)⁻¹ * (C₀ * (ε ^ 3)⁻¹ * (l⁻¹ * ‖x - y‖)) := mul_le_mul_of_nonneg_left h1 hl2.le
      _ = C₀ * ((l * ε) ^ 3)⁻¹ * ‖x - y‖ := by field_simp

/-! ### Union bounds -/

/-- Union bound for an outer measure (B.6.8): if every point of `Tg` outside `S₀` lies in one of
the sets `B p`, `p ∈ P`, then `μ Tg ≤ μ S₀ + #P sup_p μ (B p)`. -/
theorem measure_le_of_cover {X ι : Type*} [MeasurableSpace X] (μ : Measure X) {Tg S₀ : Set X}
    (P : Finset ι) (B : ι → Set X) {a b : ℝ} (hS₀ : μ S₀ ≤ ENNReal.ofReal a)
    (hB : ∀ p ∈ P, μ (B p) ≤ ENNReal.ofReal b)
    (hsub : ∀ x ∈ Tg, x ∉ S₀ → ∃ p ∈ P, x ∈ B p) :
    μ Tg ≤ ENNReal.ofReal a + ENNReal.ofReal (P.card * b) := by
  have hcov : Tg ⊆ S₀ ∪ ⋃ p ∈ P, B p := fun x hx => by
    by_cases h : x ∈ S₀
    · exact Or.inl h
    · obtain ⟨p, hp, hxp⟩ := hsub x hx h
      exact Or.inr (Set.mem_biUnion hp hxp)
  calc μ Tg ≤ μ (S₀ ∪ ⋃ p ∈ P, B p) := measure_mono hcov
    _ ≤ μ S₀ + μ (⋃ p ∈ P, B p) := measure_union_le _ _
    _ ≤ ENNReal.ofReal a + ∑ p ∈ P, μ (B p) := add_le_add hS₀ (measure_biUnion_finset_le _ _)
    _ ≤ ENNReal.ofReal a + ∑ p ∈ P, ENNReal.ofReal b := add_le_add le_rfl (Finset.sum_le_sum hB)
    _ = ENNReal.ofReal a + ENNReal.ofReal (P.card * b) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]

/-- A point outside two sets of small total outer measure exists (B.6.8). -/
theorem exists_not_mem_of_measure_lt {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {S₀ S₁ : Set X} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h₀ : μ S₀ ≤ ENNReal.ofReal a) (h₁ : μ S₁ ≤ ENNReal.ofReal b) (hab : a + b < 1) :
    ∃ x, x ∉ S₀ ∧ x ∉ S₁ := by
  by_contra h
  push Not at h
  have hcov : (Set.univ : Set X) ⊆ S₀ ∪ S₁ := fun x _ => by
    by_cases hx : x ∈ S₀
    · exact Or.inl hx
    · exact Or.inr (h x hx)
  have : (1 : ENNReal) ≤ ENNReal.ofReal (a + b) := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (S₀ ∪ S₁) := measure_mono hcov
      _ ≤ μ S₀ + μ S₁ := measure_union_le _ _
      _ ≤ ENNReal.ofReal a + ENNReal.ofReal b := add_le_add h₀ h₁
      _ = ENNReal.ofReal (a + b) := (ENNReal.ofReal_add ha hb).symm
  have h2 : ENNReal.ofReal (a + b) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 hab
  exact absurd this (not_le.2 h2)

/-- The grid points are monotone (B.6.6, B.6.8). -/
theorem grid_mono {M : ℕ} {s : ℕ → ℝ} (hmon : ∀ i < M, s i < s (i + 1)) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ M) : s i ≤ s j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k hik ih => exact (ih (by omega)).trans (hmon k (by omega)).le

/-! ### The exceptional sets of the concentration pieces -/

/-- The exceptional set of `pair_count_sum` (B.6.5) for `I = [a, b]`, the sign `σ` and the
reference measures `μ_t` (B.6.8). -/
def pairSumBad {N : ℕ} (Φ : ℝ → Config N → Config N) (μ : ℝ → Measure Phase)
    (β κ C C₁ C₂ a b σ : ℝ) : Set (Config N) :=
  {Z₀ | C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
          |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
            ((pairTestCount (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N)
                (cutoffScale β N) (partitionLen a b (visitStep β κ N) k))
                (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
              (N : ℝ) * (N - 1) / 2 *
                pairProb (μ (partitionStart a (visitStep β κ N) k))
                  (cylinderTest σ C₁ C₂ (visitStep β κ N) (etaScale β N) (cutoffScale β N)
                    (partitionLen a b (visitStep β κ N) k)))|}

/-- The exceptional set of `extra_count_sum` (B.6.5) for `I = [a, b]` (B.6.8). -/
def extraSumBad {N : ℕ} (Φ : ℝ → Config N → Config N) (μ : ℝ → Measure Phase)
    (β κ C C₁ C₃ a b : ℝ) : Set (Config N) :=
  {Z₀ |
    C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
        |(pairTestCount (endpointTest (cutoffScale β N)) (Φ a Z₀) : ℝ) -
          (N : ℝ) * (N - 1) / 2 * pairProb (μ a) (endpointTest (cutoffScale β N))| ∨
    C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
        |(pairTestCount (endpointTest (cutoffScale β N)) (Φ b Z₀) : ℝ) -
          (N : ℝ) * (N - 1) / 2 * pairProb (μ b) (endpointTest (cutoffScale β N))| ∨
    C * (N : ℝ) ^ 2 * cutoffScale β N ^ 2 * dStar β κ N <
      |∑ k ∈ Finset.range ⌈(b - a) / visitStep β κ N⌉₊,
        ((pairTestCount (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N))
            (Φ (partitionStart a (visitStep β κ N) k) Z₀) : ℝ) -
          (N : ℝ) * (N - 1) / 2 *
            pairProb (μ (partitionStart a (visitStep β κ N) k))
              (slowTest C₁ C₃ (etaScale β N) (cutoffScale β N)))|}

/-! ### A uniform bound on `𝒜` -/

/-- The lower cylinder count bounds `𝒜` (B.6.8): if `L ≤ C_I ≤ N²`, `L` is within
`C_p N²ε²d` of `binom(N,2) m` and `m` within `C_s ε² d` of `2ε²𝒜`, then
`𝒜 ≤ N²(1 + |C_p| ε² d)/(N(N-1)ε²) + |C_s| d/2`. -/
theorem visit_rate_le_of_count {N ε d 𝒜 Cnt L m Cs Cp : ℝ} (hN : 2 ≤ N) (hε : 0 < ε)
    (hd : 0 ≤ d) (hL : L ≤ Cnt) (hCnt : Cnt ≤ N ^ 2)
    (hp : |L - N * (N - 1) / 2 * m| ≤ Cp * N ^ 2 * ε ^ 2 * d)
    (hm : |m - 2 * ε ^ 2 * 𝒜| ≤ Cs * ε ^ 2 * d) :
    𝒜 ≤ N ^ 2 * (1 + |Cp| * ε ^ 2 * d) / (N * (N - 1) * ε ^ 2) + |Cs| * d / 2 := by
  have hN1 : 0 < N - 1 := by linarith
  have hN0 : 0 < N := by linarith
  have hX : 0 < N * (N - 1) * ε ^ 2 := by positivity
  have h1 := (abs_le.1 hp).1
  have h2 := (abs_le.1 hm).1
  have hCp : Cp * N ^ 2 * ε ^ 2 * d ≤ |Cp| * (N ^ 2 * ε ^ 2 * d) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cp) (by positivity : 0 ≤ N ^ 2 * ε ^ 2 * d)
    linarith
  have hCs : Cs * ε ^ 2 * d ≤ |Cs| * (ε ^ 2 * d) := by
    have := mul_le_mul_of_nonneg_right (le_abs_self Cs) (by positivity : 0 ≤ ε ^ 2 * d)
    linarith
  have hB0 : 0 ≤ N * (N - 1) / 2 := by positivity
  have h3 : N * (N - 1) / 2 * (2 * ε ^ 2 * 𝒜 - |Cs| * (ε ^ 2 * d)) ≤ N * (N - 1) / 2 * m :=
    mul_le_mul_of_nonneg_left (by linarith) hB0
  have h4 : N * (N - 1) * ε ^ 2 * 𝒜 ≤
      N ^ 2 * (1 + |Cp| * ε ^ 2 * d) + N * (N - 1) * ε ^ 2 * (|Cs| * d / 2) := by
    have e1 : N * (N - 1) / 2 * (2 * ε ^ 2 * 𝒜 - |Cs| * (ε ^ 2 * d)) =
        N * (N - 1) * ε ^ 2 * 𝒜 - N * (N - 1) * ε ^ 2 * (|Cs| * d / 2) := by ring
    have e2 : N ^ 2 * (1 + |Cp| * ε ^ 2 * d) = N ^ 2 + |Cp| * (N ^ 2 * ε ^ 2 * d) := by ring
    rw [e2]
    linarith
  have h5 : 𝒜 ≤ (N ^ 2 * (1 + |Cp| * ε ^ 2 * d) + N * (N - 1) * ε ^ 2 * (|Cs| * d / 2)) /
      (N * (N - 1) * ε ^ 2) := by
    rw [le_div_iff₀ hX]; linarith
  rwa [add_div, mul_div_cancel_left₀ _ hX.ne'] at h5

/-- **Uniform bound on `𝒜([0,T])`** (B.6.8): for the parameters fixed and `C₀` such that a cutoff
kernel of constant `C₀` exists at some scale `N^{-β}`, `∫_0^T α ≤ A` for every solution `f` with
`f 0 = f_in` satisfying the hypotheses of Theorem 3, with `A` independent of `f`.

Proof: fix `N₁ ≥ N₀` (the threshold of `cylinder_tests`) with `(|C_*| + |C_pair|)/N₁ < 1`,
where `C_*` is the constant of `eq:max` (`hmain` with `D = 1`) and `C_pair` that of
`pair_count_sum` with `D = 1`; rescale the given kernel to the scale `N₁^{-β}` and take a flow at
`N₁` (`exists_particleFlow`). For `I = [a,b] ⊆ [0,T]` with `|I| ≤ 2h₀`, a configuration outside
both exceptional sets exists; on it the lower cylinder count is `≤ C_I ≤ N₁²` and within
`C_pair N₁²ε₁²d₁` of `binom(N₁,2) ∑ m_k^-`, which is `≥ binom(N₁,2)(2ε₁²𝒜(I) - C_sum ε₁²d₁)`
(`sum_cylinder_prob`). Hence `𝒜(I) ≤ B₁` with `B₁` depending on the constants only; cut `[0, T]`
into `⌈T/h₀⌉` such intervals. -/
theorem collisionRate_le_uniform (hmain : LongMainStatement) (G : ℝ) {ω T β c κ : ℝ}
    {W : Phase → ℝ} {n : ℝ} {fin ϕ : Phase → ℝ} {Cg : ℝ}
    (hdata : LongData ω T β c κ W n fin ϕ Cg) (C₀ : ℝ)
    (hK : ∃ N : ℕ, 2 ≤ N ∧ ∃ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε) :
    ∃ A : ℝ, ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      (β ≤ 67 / 120 ∨ DispersionHyp ω f T c) →
      (∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x : Pos, ‖fderiv ℝ (selfField ω f t) x‖ ≤ G) →
      ∫ t in (0 : ℝ)..T, collisionDensity f t ≤ A := by
  have hT := hdata.time_pos
  obtain ⟨h₀, hh₀, hcyl⟩ := cylinder_tests G
  obtain ⟨Cs, hCs⟩ := hmain ω hdata.sign T hT β hdata.beta_mem c hdata.c_pos C₀ 1 1
    one_pos one_pos W n fin hdata.datum
  obtain ⟨C₁, C₂, C₃, hC₁, hC₂, hC₃, N₀, hcyl'⟩ := hcyl ω hdata.sign T hT β
    hdata.beta_mem c hdata.c_pos C₀ κ hdata.kappa_mem W n fin hdata.datum Cs
  obtain ⟨Csum, hsum⟩ := sum_cylinder_prob ω T β c κ W n fin ϕ Cg hdata C₁ C₂ h₀ hC₁ hC₂ hh₀
  obtain ⟨Cp, hpair⟩ := pair_count_sum ω T β c κ W n fin ϕ Cg hdata C₀ C₁ C₂ h₀ 1 hC₁ hC₂ hh₀
    one_pos
  -- the fixed `N₁`, chosen from the constants only
  set N₁ : ℕ := max (max 2 N₀) (⌈|Cs| + |Cp|⌉₊ + 1) with hN₁
  have hN₁2 : 2 ≤ N₁ := le_max_of_le_left (le_max_left _ _)
  have hN₁0 : N₀ ≤ N₁ := le_max_of_le_left (le_max_right _ _)
  have hN₁r : (2 : ℝ) ≤ N₁ := by exact_mod_cast hN₁2
  have hN₁pos : (0 : ℝ) < N₁ := by linarith
  have hN₁C : |Cs| + |Cp| < N₁ := by
    have h1 : (⌈|Cs| + |Cp|⌉₊ + 1 : ℕ) ≤ N₁ := le_max_right _ _
    have h2 := Nat.le_ceil (|Cs| + |Cp|)
    have h3 : ((⌈|Cs| + |Cp|⌉₊ + 1 : ℕ) : ℝ) ≤ N₁ := by exact_mod_cast h1
    push_cast at h3
    linarith
  -- a cutoff kernel and a flow at `N₁`
  obtain ⟨N', hN', K', hK'⟩ := hK
  have hε' : 0 < cutoffScale β N' :=
    Real.rpow_pos_of_pos (by have : (2 : ℝ) ≤ N' := by exact_mod_cast hN'
                             linarith) _
  have hε₁ : 0 < cutoffScale β N₁ := Real.rpow_pos_of_pos hN₁pos _
  have hl0 : 0 < cutoffScale β N₁ / cutoffScale β N' := div_pos hε₁ hε'
  have hK₁ := hK'.rescale hε' hl0
  rw [div_mul_cancel₀ _ hε'.ne'] at hK₁
  have hC₀ : 0 ≤ C₀ := by
    -- the Lipschitz bound at two distinct points forces `C₀ ≥ 0`
    by_contra hneg
    push Not at hneg
    obtain ⟨x, hx⟩ := exists_ne (0 : Pos)
    have h1 := hK'.lipschitz x 0
    have hx0 : 0 < ‖x - 0‖ := by rw [sub_zero]; exact norm_pos_iff.2 hx
    have : C₀ * (cutoffScale β N' ^ 3)⁻¹ * ‖x - 0‖ < 0 :=
      mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hneg (by positivity)) hx0
    linarith [norm_nonneg (K' x - K' 0)]
  obtain ⟨Φ₁, hΦ₁⟩ := exists_particleFlow (N := N₁) hε₁ hC₀ hK₁
  obtain ⟨-, -, hd₁, -, -, -, -, -⟩ :=
    visit_scales hdata.beta_mem hdata.kappa_mem (N := N₁) (by omega)
  refine ⟨⌈T / h₀⌉₊ * ((N₁ : ℝ) ^ 2 * (1 + |Cp| * cutoffScale β N₁ ^ 2 * dStar β κ N₁) /
      ((N₁ : ℝ) * (N₁ - 1) * cutoffScale β N₁ ^ 2) + |Csum| * dStar β κ N₁ / 2), ?_⟩
  intro f hf hf0 hdisp hG
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hdata.sign
  obtain ⟨φ, hφ⟩ := exists_vlasovCharacteristic hω' hf
  have hsol : LongSolution ω T β c fin f φ := ⟨hf, hf0, hdisp, hφ⟩
  have := initialLaw_isProb_of_isLongDatum hdata.datum N₁
  have hα0 := collisionDensity_nonneg hf.nonneg
  have hαint := collisionDensity_intervalIntegrable hdata.sign hT hdata.datum hf hf0
  -- one short interval: a good configuration exists at `N₁`
  have hshort : ∀ a b : ℝ, 0 ≤ a → a ≤ b → b ≤ T → b - a ≤ 2 * h₀ →
      collisionRate f (Set.Icc a b) ≤
        (N₁ : ℝ) ^ 2 * (1 + |Cp| * cutoffScale β N₁ ^ 2 * dStar β κ N₁) /
          ((N₁ : ℝ) * (N₁ - 1) * cutoffScale β N₁ ^ 2) + |Csum| * dStar β κ N₁ / 2 := by
    intro a b ha hab hb hlen
    have hNi : (0 : ℝ) ≤ (N₁ : ℝ) ^ (-(1 : ℝ)) := (Real.rpow_pos_of_pos hN₁pos _).le
    have hS₀ := (hCs f hf hf0 hdisp φ hφ N₁ hN₁2 _ hK₁ Φ₁ hΦ₁).2.1
    have hS₁ := hpair f φ hsol N₁ hN₁2 _ hK₁ Φ₁ hΦ₁ a b ha hab hb hlen (-1) (by simp)
    have hlt : |Cs| * (N₁ : ℝ) ^ (-(1 : ℝ)) + |Cp| * (N₁ : ℝ) ^ (-(1 : ℝ)) < 1 := by
      rw [← add_mul, Real.rpow_neg_one, ← div_eq_mul_inv, div_lt_one hN₁pos]
      exact hN₁C
    obtain ⟨Z₀, hZ₀, hZ₁⟩ := exists_not_mem_of_measure_lt (initialLaw fin N₁)
      (by positivity) (by positivity)
      (hS₀.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hNi)))
      (hS₁.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_abs_self _) hNi)))
      hlt
    simp only [Set.mem_ofPred_eq, not_not] at hZ₀
    simp only [Set.mem_ofPred_eq, not_lt] at hZ₁
    obtain ⟨hlow, -⟩ := hcyl' f φ hsol hG N₁ hN₁2 hN₁0 _ hK₁ Φ₁ hΦ₁ Z₀ hZ₀.1 a b ha hab hb hlen
    have hlowR := (Nat.cast_le (α := ℝ)).2 hlow
    push_cast at hlowR
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at hZ₁
    have hsL := hsum f φ hsol N₁ hN₁2 a b ha hab hb hlen (-1) (by simp)
    exact visit_rate_le_of_count hN₁r hε₁ hd₁.le hlowR
      (pairEncounterCount_le_sq Φ₁ (cutoffScale β N₁) (Set.Icc a b) Z₀) hZ₁ hsL
  -- cut `[0, T]` into `⌈T/h₀⌉` intervals of length `≤ h₀`
  set s : ℕ → ℝ := fun j => min (j * h₀) T with hs
  have hs0 : s 0 = 0 := by simp [hs, hT.le]
  have hsJ : s ⌈T / h₀⌉₊ = T := by
    refine min_eq_right ?_
    have := Nat.le_ceil (T / h₀)
    rwa [div_le_iff₀ hh₀] at this
  have hsj : ∀ j : ℕ, 0 ≤ s j ∧ s j ≤ s (j + 1) ∧ s (j + 1) ≤ T ∧ s (j + 1) - s j ≤ 2 * h₀ := by
    intro j
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨le_min (by positivity) hT.le, min_le_min_right T (by push_cast; nlinarith),
      min_le_right _ _, ?_⟩
    have : s (j + 1) ≤ s j + h₀ := by
      simp only [hs]
      push_cast
      rw [← min_add_add_right]
      exact min_le_min (by linarith) (by linarith)
    linarith
  have hint : ∀ k < ⌈T / h₀⌉₊, IntervalIntegrable (collisionDensity f) volume (s k) (s (k + 1)) := by
    intro k _
    obtain ⟨h1, h2, h3, -⟩ := hsj k
    refine hαint.mono_set ?_
    rw [Set.uIcc_of_le h2, Set.uIcc_of_le hT.le]
    exact Set.Icc_subset_Icc h1 h3
  have hsum' := intervalIntegral.sum_integral_adjacent_intervals hint
  rw [hs0, hsJ] at hsum'
  rw [← hsum']
  have hle := Finset.sum_le_card_nsmul (Finset.range ⌈T / h₀⌉₊)
    (fun k => ∫ t in (s k)..(s (k + 1)), collisionDensity f t) _ (fun k _ => by
      obtain ⟨h1, h2, h3, h4⟩ := hsj k
      rw [← collisionRate_Icc_eq f h2]
      exact hshort _ _ h1 h2 h3 h4)
  rwa [Finset.card_range, nsmul_eq_mul] at hle

end CoulombCutoff
