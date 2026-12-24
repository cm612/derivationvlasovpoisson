import Mathlib
import ThermalChaos.Chaos.LongTime
import ThermalChaos.Chaos.Marginals
import ThermalChaos.Infra.Flow

/-! # Gate E2b, Part E main part: proof plan of the Chaos block (blueprint, NOT part of the library).

Plain file, namespace `ThermalChaos.ChaosProofs`.  Split lemmas of `Chaos/{CommonEvent,LongTime,Marginals}`
with `sorry` (docstring = route, size, `[R]`), and PROVED assemblies:
* `marginal_tv_common_set_of_plan` from the generalised `marginal_tv_general`
* `long_time_tv_of_plan`           from `marginal_tv_general`, `long_time_mass`, `long_time_entropy`
* `exp_Tlong`                      `e^{A T_N} = √(log N)`
Findings: (a) `long_time_tv` cannot use the frozen `marginal_tv_common_set` (it needs the polynomial error
`C N^{-α}`; in the long-time case the discarded mass is only `o(1)`, `~ e^{-cκ√log N}`), hence the generalised
`marginal_tv_general` below; (b) the frozen `likelihood_bound` and `jump_mean` have `T` fixed BEFORE the constant,
so they cannot be used for `T_N → ∞`: the explicit-time versions `lt_likelihood_bound`, `lt_jump_mean`
below are needed by `long_time_entropy`; (c) `common_set_entropy` and `long_time_entropy` share the abstract
`kl_on_common_set`. -/

namespace ThermalChaos.ChaosProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal
set_option linter.unusedVariables false
set_option linter.style.haveILetI false

/-! ## MG. marginals -/

/-- Conditioning on a set of almost full mass moves the law of any measurable image by at most
`P(Gᶜ)` in total variation:  `|P(f⁻¹A) - P(f⁻¹A | G)| ≤ P(Gᶜ)`.  For `μ = initialLaw`,
`f = fun Z i => (killedFlow t Z) (Fin.castLE hk i)`.  40 lines [R: the `tvDist` characterisation as a sup over
measurable sets; if Mathlib has only the `L¹` form, use `Measure.restrict` and the Hahn set]. -/
theorem tv_map_conditioned_le {α β' : Type*} [MeasurableSpace α] [MeasurableSpace β'] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : Set α) (hG : MeasurableSet G) (hpos : 0 < μ G) (f : α → β')
    (hf : Measurable f) (ν : Measure β') [IsProbabilityMeasure ν] :
    tvDist (μ.map f) ν / 2 ≤ tvDist ((conditioned μ G).map f) ν / 2 + (μ Gᶜ).toReal := by
  sorry

/-- Generalised A13a: the error `P(Gᶜ)` is arbitrary (the frozen statement needs `P(Gᶜ) ≤ C N^{-α}`), the entropy
bound arbitrary `C₁ ≥ 0`.  Route: `tv_map_conditioned_le` with the `k`-marginal map `Z ↦ Z ∘ castLE`
(`marginal g hk (F t) = (initialLaw.map (killedFlow t)).map ...`, `Measure.map_map`), then `laws_symmetric` and
`block_marginal_tv` for `P_t = conditionalF G t` (probability since `P(G) > 0`: `conditioned` is
`(P G)⁻¹ • restrict`, `ENNReal.inv_mul_cancel`).  25 lines on top of `tv_map_conditioned_le`. -/
theorem marginal_tv_general (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ) (N : ℕ)
    (hN : 2 ≤ N) (G : Set (Config g N)) (hGm : MeasurableSet G) (hsym : SymmetricEvent g G)
    (hpos : 0 < initialLaw g β ρ N G) (C₁ : ℝ) (hC₁ : 0 ≤ C₁)
    (hkl : ∀ t ∈ Icc 0 T, klDiv (conditionalF g s β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C₁) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) / 2 ≤
        (initialLaw g β ρ N Gᶜ).toReal + Real.sqrt (C₁ * k / N) := by
  sorry

/-- `marginal_tv_common_set` PROVED from the generalised statement. -/
theorem marginal_tv_common_set_of_plan (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) (C α : ℝ) (hC : 0 < C)
    (G : Set (Config g N)) (hG : CommonSet g s β T C α ρ N G) :
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) / 2 ≤
        C * (N:ℝ)^(-α) + Real.sqrt (C * k / N) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hG
  intro k hk1 hk t ht
  have h := marginal_tv_general g hg s β Cρ T hβ hCρ ρ heq N hN G h1 h2 h4 C hC.le h6 k hk1 hk t ht
  have h7 : (initialLaw g β ρ N Gᶜ).toReal ≤ C * (N:ℝ)^(-α) :=
    ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le (Real.rpow_nonneg (Nat.cast_nonneg _) _)) h5
  linarith

/-! ## KL. entropy on the common set (shared by A12d and A14a) -/

/-- Abstract entropy bound.  `G = 𝒢_{M_*}` measurable symmetric, `P(G) ≥ 1/2`, `E[m 1_G] ≤ Cm P(G)` for the
least level `m`, `∫_G J(X(t)) ≤ δ` for `t ≤ T`, likelihood bound
`likelihoodFactor ≤ exp(Λ m + β(D + J)(X(t)))` on levels `m`, and the `R ≤ 100`-integral `Cr` of `e^{2βD}`
(`RowEstimate (1)`, `k = 0`, `λ = 2β`).  Then
`H(P_t | Q) ≤ 2(Λ Cm + 2βδ + log 2) + log Cr` (attraction).
Proof: `dP_t/dQ (Y) = likelihoodFactor/P(G) ≤ 2 likelihoodFactor` on `Z(t)(G)` (`sublaw_density`,
`flow_likelihood`, `conditioned`), `klDiv_withDensity_eq_integral_log` (Part A) gives
`H = ∫ log(dP_t/dQ) dP_t ≤ Λ E[m|G] + β E_t D + β E_t J + log 2`; `gibbs_variational` (Partition) with
`f = 2βD 1_{R ≤ 100}`: `2β E_t D ≤ H + log Cr`; absorb half of `H` (finite: on `G` condition (iv), `r ≥ q²`,
so `D, J` are bounded and `dP_t/dQ ≤ C(N)`).  150 lines, cut into `kl_density` 60, `kl_variational` 40,
`kl_absorb` 30 [R: `llr` integrability and `sublaw_density` bookkeeping on the killed space]. -/
theorem kl_on_common_set (g : Geometry) (hg : ValidGeometry g) (β Cρ a A T : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g .attract β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (Mst : ℕ) (hM : 1 ≤ Mst) (hT : 0 ≤ T) (Λ Cm δ Cr : ℝ) (hΛ : 0 ≤ Λ) (hCm : 0 ≤ Cm) (hδ : 0 ≤ δ)
    (hCr : 1 ≤ Cr)
    (hlik : ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N, ENNReal.ofReal T < stopTime g .attract a ρ (m : ℝ) A Z →
      ∀ t ∈ Icc 0 T, likelihoodFactor g .attract β ρ Z t ≤
        Real.exp (Λ * m + β * (Dval g a ρ (configPos (liveFlow g .attract t Z)) +
          Jval g (configPos (liveFlow g .attract t Z)))))
    (hmass : ENNReal.ofReal (1/2) ≤
      initialLaw g β ρ N (commonLevel g .attract a ρ A T N (Mst : ℝ)))
    (hmean : ∫⁻ Z in commonLevel g .attract a ρ A T N (Mst : ℝ),
        (leastLevel g .attract a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
      ENNReal.ofReal Cm * initialLaw g β ρ N (commonLevel g .attract a ρ A T N (Mst : ℝ)))
    (hJ : ∀ t ∈ Icc 0 T, ∫⁻ Z in commonLevel g .attract a ρ A T N (Mst : ℝ),
        ENNReal.ofReal (Jval g (configPos (liveFlow g .attract t Z))) ∂initialLaw g β ρ N ≤
      ENNReal.ofReal δ)
    (hR : ∫⁻ X, (if Rval g a X ≤ 100 then ENNReal.ofReal (Real.exp (2 * β * Dval g a ρ X)) else 0)
        ∂(Measure.pi fun _ : Fin N => mu g ρ) ≤ ENNReal.ofReal Cr) :
    ∀ t ∈ Icc 0 T, klDiv (conditionalF g .attract β ρ (commonLevel g .attract a ρ A T N (Mst : ℝ)) t)
      (Q g β ρ N) ≤ ENNReal.ofReal (2 * (Λ * Cm + 2 * β * δ + Real.log 2) + Real.log Cr) := by
  sorry

/-! ## CE. the common event (A12a) -/

/-- Structural facts of `𝒢_n` (`stopTime_facts` 1, 3, 4): measurable, symmetric, `⊆ {T < ζ}`, and the least
level `m` of `Z ∈ 𝒢_n` satisfies `1 ≤ m ≤ n`, `T < τ_m(Z)` (`Nat.sInf_mem`, `n` itself belongs to the set).
25 lines. -/
theorem ce_structure (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (A T : ℝ)
    (hA : 0 ≤ A) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    MeasurableSet (commonLevel g s a ρ A T N (n : ℝ)) ∧
    SymmetricEvent g (commonLevel g s a ρ A T N (n : ℝ)) ∧
    (∀ Z ∈ commonLevel g s a ρ A T N (n : ℝ), ENNReal.ofReal T < lifetime g s Z) ∧
    (∀ Z ∈ commonLevel g s a ρ A T N (n : ℝ), 1 ≤ leastLevel g s a ρ A T Z ∧ leastLevel g s a ρ A T Z ≤ n ∧
      ENNReal.ofReal T < stopTime g s a ρ (leastLevel g s a ρ A T Z : ℝ) A Z) := by
  sorry

/-- Layer-cake for the least level: `∫_{𝒢_n} m ≤ P(𝒢_n) + Σ_{j=1}^{n} P(𝒢_jᶜ)` (for `Z ∈ 𝒢_n`,
`m(Z) ≤ 1 + #{1 ≤ j < m, Z ∉ 𝒢_j} ≤ 1 + Σ_{j ≤ n} 1_{Z ∉ 𝒢_j}`, `𝒢_j` increasing in `j` by `stopTime_facts` 3;
`lintegral_finset_sum`).  30 lines. -/
theorem ce_layer_cake (g : Geometry) (hg : ValidGeometry g) (s : Sign) (Cρ a : ℝ) (hCρ : 0 < Cρ)
    (ha : 0 < a) (ha' : a < 1/16) (ρ : Position g → ℝ) (hρ : probabilityDensity g Cρ ρ) (A T : ℝ)
    (hA : 0 ≤ A) (β : ℝ) (N : ℕ) (hN : 2 ≤ N) (n : ℕ) (hn : 1 ≤ n) :
    ∫⁻ Z in commonLevel g s a ρ A T N (n : ℝ), (leastLevel g s a ρ A T Z : ℝ≥0∞) ∂initialLaw g β ρ N ≤
      initialLaw g β ρ N (commonLevel g s a ρ A T N (n : ℝ)) +
      ∑ j ∈ Finset.Icc 1 n, initialLaw g β ρ N (commonLevel g s a ρ A T N (j : ℝ))ᶜ := by
  sorry

/-- Arithmetic of `A12a` (real analysis only): from `LossEstimate` constants `(c, C)` and `κ ≤ 1/(12 (C+1))`
with `M_* = ⌊κ log N⌋`: for `N ≥ N₁(κ)`, `1 ≤ M_*`, every `j ≤ M_*`: `C e^{-c j} + C e^{C j}/N ≤ C' N^{-α}`
(`α = min(cκ, 11/12)/2`), `C' N^{-α} ≤ 1/2`, and `Σ_{j ≤ M_*} (C e^{-cj} + C e^{Cj}/N) ≤ C'`.  60 lines.
Correction (chief, 2026-12-24, found by dot W1): the power bound holds at `j = M_*` only (at `j = 1` the left side is `≥ C e^{-c}`); the assembly uses it only there, and the sum bound for the mean level. -/
theorem ce_arith (c C κ : ℝ) (hc : 0 < c) (hC : 0 < C) (hκ : 0 < κ) (hκ' : κ ≤ 1 / (12 * (C + 1))) :
    ∃ C' α : ℝ, 0 < C' ∧ 0 < α ∧ ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 1 ≤ ⌊κ * Real.log N⌋₊ ∧
      (C * Real.exp (-c * ⌊κ * Real.log N⌋₊) + C * Real.exp (C * ⌊κ * Real.log N⌋₊) / N ≤ C' * (N:ℝ)^(-α)) ∧
      C' * (N:ℝ)^(-α) ≤ 1/2 ∧
      ∑ j ∈ Finset.Icc 1 ⌊κ * Real.log N⌋₊, (C * Real.exp (-c * j) + C * Real.exp (C * j) / N) ≤ C' := by
  sorry

/-! ## LK. likelihood and jump mean (A12b, A12c) -/

/-- Explicit-time likelihood bound (needed by `long_time_entropy`; the frozen `likelihood_bound` has `T`
before `C`): `likelihoodFactor ≤ exp(C (1 + e^{AT}) m + σβ(D + J))` on `{T < τ_m}`, `C` independent of
`T, A`.  Proof of the frozen statement with `K(t) ≤ 2 m e^{AT}`: `|L| < K(t)`, `split_decomposition` twice,
`|B(Z)| ≤ m` (`InitGood`).  40 lines; the frozen `likelihood_bound` is the corollary at fixed `A, T`. -/
theorem lt_likelihood_bound (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ A T : ℝ, 0 ≤ A → 0 ≤ T → ∀ a : ℝ, 0 < a → a < 1/16 → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ m : ℕ, 1 ≤ m → ∀ Z : Config g N,
        ENNReal.ofReal T < stopTime g s a ρ (m : ℝ) A Z → ∀ t ∈ Icc 0 T,
          likelihoodFactor g s β ρ Z t ≤
            Real.exp (C * (1 + Real.exp (A * T)) * m + s.val * β * (Dval g a ρ (configPos (liveFlow g s t Z)) +
              Jval g (configPos (liveFlow g s t Z)))) := by
  sorry

/-- Explicit-time jump mean (A12b and A14a): `E[J(X(t)) 1_{τ_M > T}] ≤ C e^{β(M + 2 M e^{AT})}/N` for `M ≥ 1`
(uniform in `T`): `1_G ≤ 1_{t < τ_M}`, `velocity_integration` (1), on `¬TwoClosePairs` `S^{1/2} J ≤ Σ_{i<j} 1_{r_ij<q}
(q/r_ij)^{3/2}`, `marked_pair` with `p = 3/2`, `RowEstimate (1)` `k = 2`, `N² q³ = 1/N`.  50 lines. -/
theorem lt_jump_mean (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ A T : ℝ, 0 ≤ A → 0 ≤ T → ∀ ρ : Position g → ℝ,
      Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ M : ℝ, 1 ≤ M → ∀ t ∈ Icc 0 T,
        ∫⁻ Z in commonLevel g s a ρ A T N M,
          ENNReal.ofReal (Jval g (configPos (liveFlow g s t Z))) ∂initialLaw g β ρ N ≤
        ENNReal.ofReal (C * Real.exp (β * (M + 2 * M * Real.exp (A * T))) / N) := by
  sorry

/-! ## LT. long time -/

theorem exp_Tlong (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 3 ≤ N) :
    Real.exp (A * Tlong A N) = Real.sqrt (Real.log N) := by
  have hl : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  unfold Tlong
  have : A * ((2 * A)⁻¹ * Real.log (Real.log N)) = Real.log (Real.log N) / 2 := by
    field_simp
  rw [this, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hl]
  congr 1; ring

/-- Analytic core of `long_time_mass`: for constants `c, C, A, κ > 0` with `C κ ≤ 1/2`, `M_N = ⌊κ √log N⌋`,
`T_N = Tlong A N` (`e^{A T_N} = √log N`, `exp_Tlong`): `C e^{-c M_N} + C(1+T_N) e^{C M_N e^{AT_N}}/N → 0`.
`M_N √log N ≤ κ log N` so the second term is `≤ C(1 + log log N) N^{-1/2}`; the first `≤ C e^{c} e^{-cκ√log N}`.
30 lines. -/
theorem lt_loss_tendsto (c C A κ : ℝ) (hc : 0 < c) (hC : 0 < C) (hA : 0 < A) (hκ : 0 < κ)
    (hCκ : C * κ ≤ 1/2) (ε : ℝ) (hε : 0 < ε) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
      C * Real.exp (-c * MstarSqrt κ N) + timeWeight C (MstarSqrt κ N) A (Tlong A N) / N ≤ ε := by
  sorry

/-- positivity of the time horizon `T_N = (2A)^{-1} log log N` for `N ≥ 16` (`log 16 > e`; `N ≥ 3` gives only
`log log N > 0` for `N ≥ 3`: `log 3 > 1`, true since `e < 3`).  5 lines. -/
theorem Tlong_pos (A : ℝ) (hA : 0 < A) (N : ℕ) (hN : 3 ≤ N) : 0 < Tlong A N := by
  have h3 : (1:ℝ) < Real.log 3 := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have := Real.exp_one_lt_d9
    linarith
  have h : Real.log 3 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  unfold Tlong
  have : 0 < Real.log (Real.log N) := Real.log_pos (by linarith)
  positivity

/- `long_time_entropy` is `kl_on_common_set` with `Λ = C(1+e^{AT_N}) = C(1+√log N)`, `Cm`
(layer cake and loss arithmetic as in `ce_arith`), `δ = C e^{β(M_N + 2 M_N √log N)}/N ≤ C N^{-1/2}` by `lt_jump_mean`
(`3βκ log N ≤ (1/4) log N` for `κ ≤ κ₀`), and `Cr` from `RowEstimate (1)`:
`KL ≤ 2 Λ Cm + C ≤ C √log N`.  Assembly, 80 lines, from `ce_structure`, `ce_layer_cake`,
`lt_likelihood_bound`, `lt_jump_mean`, `lt_loss_tendsto`, `kl_on_common_set`; `common_set_entropy` is the same
with `T` fixed.  (The frozen statements are not re-proved in this plan file.) -/

/-- `long_time_tv` PROVED from `marginal_tv_general`, `long_time_mass`, `long_time_entropy`. -/
theorem long_time_tv_of_plan (g : Geometry) (hg : ValidGeometry g) (β Cρ a : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (hrow : RowEstimate g β Cρ a) (A : ℝ) (hA : 0 < A)
    (hloss : LongLossEstimate g .attract β Cρ a A) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
      Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k:ℝ) * Real.sqrt (Real.log N) ≤ η * N →
          ∀ t ∈ Icc 0 (Tlong A N),
            tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε := by
  intro ε hε
  obtain ⟨κe, hκe, hent⟩ := long_time_entropy g hg β Cρ a hβ hCρ hrow A hA hloss
  obtain ⟨κm, hκm, hmass⟩ := long_time_mass g hg β Cρ a hβ hCρ hrow A hA hloss
  set κ := min κe κm with hκ
  have hκ0 : 0 < κ := lt_min hκe hκm
  obtain ⟨C, hC, N₀, hE⟩ := hent κ hκ0 (min_le_left _ _)
  obtain ⟨N₁, hM⟩ := hmass κ hκ0 (min_le_right _ _) (ε / 2) (by linarith)
  refine ⟨ε ^ 2 / (4 * C), by positivity, max (max N₀ N₁) 3, fun ρ heq N hN hN3 k hk1 hk hkη t ht => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2 : 2 ≤ N := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hE ρ heq N hN0 hN3 _ rfl
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have hmg := marginal_tv_general g hg .attract β Cρ (Tlong A N) hβ hCρ ρ heq N hN2 _ h1 h2 h4
    (C * Real.sqrt (Real.log N)) (by positivity) h6 k hk1 hk t ht
  have hmass' := hM ρ heq N hN1 hN3
  have hq : (initialLaw g β ρ N (commonLevel g .attract a ρ A (Tlong A N) N (MstarSqrt κ N))ᶜ).toReal ≤
      ε / 2 := ENNReal.toReal_le_of_le_ofReal (by linarith) hmass'
  refine hmg.trans ?_
  have hNp : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsq : Real.sqrt (C * Real.sqrt (Real.log N) * k / N) ≤ ε / 2 := by
    rw [Real.sqrt_le_left (by linarith)]
    have : C * Real.sqrt (Real.log N) * k / N = C * ((k:ℝ) * Real.sqrt (Real.log N)) / N := by ring
    rw [this, div_le_iff₀ hNp]
    calc C * ((k:ℝ) * Real.sqrt (Real.log N)) ≤ C * (ε ^ 2 / (4 * C) * N) := by gcongr
      _ = (ε / 2) ^ 2 * N := by field_simp; ring
  linarith

end ThermalChaos.ChaosProofs
