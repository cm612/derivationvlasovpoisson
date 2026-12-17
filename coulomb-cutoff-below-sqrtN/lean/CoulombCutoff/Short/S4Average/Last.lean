module

public import CoulombCutoff.Short.S4Average.Colouring
public import CoulombCutoff.Short.S4Average.CommonLabel

/-!
# The last sum: `eq:last`

Realises `eq:last` (rev4 (4.10), L664-666, proved in L667-737; node A.S4.22; R4.4.17):
`|∑_{i,j∈𝒢} ∑_{k≠i} g_{ij} · C_{ik}| = o(p)`, by cases `j = k` (`common_label_bound`, A.S4.17) and
`j ≠ k` (colouring: each distinct triple `(i,j,k)` is kept, with `i,k ∈ I`, `j ∈ J`, with
probability `1/8`, so the triple sum is `8 E_ξ ∑_{j∈J∩𝒢} X_j`; failing colourings contribute
`N^{-10}` times a polynomial deterministic bound; the others `≤ p N^{-0.001}`; A.S4.20-21).
Lean form: `lastSum_eq_diag_add_triple` (the split, deterministic) and `last_sum_le`: with
`𝒢 = goodSet K Z`, `K = C₀ (log N)^{κ₀}`, outside a set of parameter `A`, on the event
`ActiveBounds K ∧ IsGoodFor K 𝒢`, `|lastSum| ≤ δ p`, for every `δ > 0` (`N₀` depends on `A, δ`).
Differs from the paper: `i ≠ j` is imposed in the sums (the diagonal `g_{ii}` does not occur in the
pair sum `∑_{i<j}`); events are written explicitly.

Main declarations: `lastSum_eq_diag_add_triple`, `last_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `∑_{k≠i} = (k = j) + (k ∉ {i, j})` (A.S4.22), for `j ≠ i`. -/
theorem lastSum_eq_diag_add_triple (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) :
    c.lastSum N t Z 𝒢 = c.lastSumDiag N t Z 𝒢 + c.lastSumTriple N t Z 𝒢 := by
  unfold AvgCtx.lastSum lastSumOf AvgCtx.lastSumDiag AvgCtx.lastSumTriple
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact (Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨Finset.ne_of_mem_erase hj, Finset.mem_univ j⟩)).symm

/-- **Deterministic bound on the colour sum** (A.S4.22, "the deterministic bounds"): on the event
`ActiveBounds K`, if every `i ∈ 𝒢` has weight one, then for every colouring
`|∑_{j∈J∩𝒢} X_j| ≤ N (K D₀ τ M)(K D₀ M)` (`∑_k |C_{ik}|` and `∑_j |g_{ij}|` from `eq:active`). -/
theorem AvgCtx.abs_colourSum_le (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (K : ℝ)
    (𝒢 : Finset (Fin N)) (hact : c.ActiveBounds N t Z K)
    (hw : ∀ i ∈ 𝒢, c.weight N t Z i = 1) (ξ : Fin N → Bool) :
    |c.colourSum N t Z ξ 𝒢| ≤ (N : ℝ) * ((K * D0Scale N * tauScale N * Mscale N) *
      (K * D0Scale N * Mscale N)) := by
  unfold AvgCtx.colourSum AvgCtx.Xfun
  obtain ⟨I, hI⟩ : ∃ I, I = colourClass ξ false := ⟨_, rfl⟩
  obtain ⟨J, hJ⟩ : ∃ J, J = colourClass ξ true := ⟨_, rfl⟩
  rw [← hI, ← hJ]
  obtain ⟨Bg, hBg⟩ : ∃ Bg, Bg = K * D0Scale N * tauScale N * Mscale N := ⟨_, rfl⟩
  obtain ⟨Ba, hBa⟩ : ∃ Ba, Ba = K * D0Scale N * Mscale N := ⟨_, rfl⟩
  rw [← hBg, ← hBa]
  have hpos : ∀ i ∈ 𝒢, 0 < c.weight N t Z i := fun i hi => by rw [hw i hi]; norm_num
  have ha : ∀ i ∈ 𝒢, ‖c.aVec N t Z I i‖ ≤ Ba := fun i hi => by
    rw [hBa]
    refine (norm_sum_le _ _).trans (le_trans ?_ (hact i (hpos i hi)).1)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => norm_nonneg _)
  have hg : ∀ i ∈ I ∩ 𝒢, ∑ j ∈ J ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ ≤ Bg := fun i hi => by
    have hi𝒢 := (Finset.mem_inter.1 hi).2
    have hiI := (Finset.mem_inter.1 hi).1
    rw [hBg]
    refine le_trans ?_ (hact i (hpos i hi𝒢)).2
    calc ∑ j ∈ J ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖
        ≤ ∑ j ∈ Finset.univ.erase i, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => norm_nonneg _)
          refine Finset.mem_erase.2 ⟨fun hji => ?_, Finset.mem_univ j⟩
          have hjJ := (Finset.mem_inter.1 hj).1
          rw [hJ, colourClass, Finset.mem_filter] at hjJ
          rw [hI, colourClass, Finset.mem_filter] at hiI
          rw [hji] at hjJ
          rw [hjJ.2] at hiI
          exact Bool.noConfusion hiI.2
      _ ≤ ∑ j ∈ Finset.univ.erase i, (‖c.gP N (tauScale N) t (Z i) (Z j)‖ +
          ‖c.gP N (tauScale N) t (Z j) (Z i)‖) :=
          Finset.sum_le_sum fun j _ => le_add_of_nonneg_right (norm_nonneg _)
  have hBB : 0 ≤ Bg * Ba := by
    have h1 : Bg * Ba = K ^ 2 * (D0Scale N * tauScale N * Mscale N * (D0Scale N * Mscale N)) := by
      rw [hBg, hBa]; ring
    rw [h1]
    unfold D0Scale tauScale Mscale
    positivity
  calc |∑ j ∈ J ∩ 𝒢, ∑ i ∈ I ∩ 𝒢, inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (c.aVec N t Z I i)|
      ≤ ∑ j ∈ J ∩ 𝒢, ∑ i ∈ I ∩ 𝒢,
          ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.aVec N t Z I i‖ :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
            abs_real_inner_le_norm _ _))
    _ = ∑ i ∈ I ∩ 𝒢, (∑ j ∈ J ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖) *
          ‖c.aVec N t Z I i‖ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
    _ ≤ ∑ _i ∈ I ∩ 𝒢, Bg * Ba := by
        refine Finset.sum_le_sum fun i hi => mul_le_mul (hg i hi)
          (ha i (Finset.mem_inter.1 hi).2) (norm_nonneg _) ?_
        exact (Finset.sum_nonneg fun _ _ => norm_nonneg _).trans (hg i hi)
    _ = ((I ∩ 𝒢).card : ℝ) * (Bg * Ba) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N : ℝ) * (Bg * Ba) := by
        refine mul_le_mul_of_nonneg_right ?_ hBB
        have := Finset.card_le_univ (I ∩ 𝒢)
        rw [Fintype.card_fin] at this
        exact_mod_cast this

/-- Average of a function bounded by `b` where `P` holds and by `D` everywhere:
`|∫ h| ≤ b + μ(¬P) D` on a finite probability space. -/
theorem abs_integral_le_of_bounds {Ω : Type*} [MeasurableSpace Ω] [Finite Ω]
    [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (h : Ω → ℝ)
    (P : Ω → Prop) {b D : ℝ} (hb : 0 ≤ b) (hD : ∀ ξ, |h ξ| ≤ D) (hP : ∀ ξ, P ξ → |h ξ| ≤ b) :
    |∫ ξ, h ξ ∂μ| ≤ b + (μ {ξ | ¬ P ξ}).toReal * D := by
  have hF : MeasurableSet {ξ | ¬ P ξ} := (Set.toFinite _).measurableSet
  have hpt : ∀ ξ, |h ξ| ≤ b + Set.indicator {ξ | ¬ P ξ} (fun _ => D) ξ := fun ξ => by
    by_cases hξ : P ξ
    · have : ξ ∉ {ξ | ¬ P ξ} := fun h' => h' hξ
      rw [Set.indicator_of_notMem this, add_zero]
      exact hP ξ hξ
    · have : ξ ∈ {ξ | ¬ P ξ} := hξ
      rw [Set.indicator_of_mem this]
      linarith [hD ξ]
  calc |∫ ξ, h ξ ∂μ| ≤ ∫ ξ, |h ξ| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ξ, (b + Set.indicator {ξ | ¬ P ξ} (fun _ => D) ξ) ∂μ :=
        integral_mono Integrable.of_finite Integrable.of_finite hpt
    _ = b + (μ {ξ | ¬ P ξ}).toReal * D := by
        rw [integral_add (integrable_const b) Integrable.of_finite, integral_const,
          integral_indicator_const D hF]
        simp [Measure.real]

/-- **`eq:last`** (A.S4.22; R4.4.17). -/
theorem last_sum_le :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀) (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z) ∧
          δ * pScale N <
            |c.lastSum N t Z (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)|} := by
  intro χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ A hA δ hδ
  obtain ⟨N₁, h1⟩ := common_label_bound χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ (A + 1) (by linarith)
    (δ / 2) (by positivity)
  obtain ⟨K₂, N₂, h2⟩ := colouring_good χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ (A + 1) (by linarith)
  have ev1 : ∀ᶠ N : ℕ in Filter.atTop, (N : ℝ) ^ (-(1 / 1000 : ℝ)) ≤ δ / 32 :=
    ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 1000)).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds (by positivity))
  have ev2 : ∀ᶠ N : ℕ in Filter.atTop,
      Real.log N ^ (2 * κ₀) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) ≤ 1 :=
    (averaging_exponent_inequalities.2.2.2.2.2.2.2.2.1 (2 * κ₀)).2.eventually
      (ge_mem_nhds one_pos)
  have ev3 : ∀ᶠ N : ℕ in Filter.atTop, C₀ ^ 2 * (N : ℝ) ^ (-(9 : ℝ)) ≤ δ / 32 := by
    have := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 9)).comp
      tendsto_natCast_atTop_atTop).const_mul (C₀ ^ 2)
    rw [mul_zero] at this
    exact this.eventually (ge_mem_nhds (by positivity))
  obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 (ev1.and (ev2.and ev3))
  refine ⟨max (max N₁ N₂) (max N₃ 1), fun N hN c hc t ht => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN2 : N₂ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNone : 1 ≤ N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  obtain ⟨e1, e2, e3⟩ := hN₃ N hN3
  have E1 := h1 N hN1 c hc t ht
  have E2 := h2 N hN2 c hc t ht
  have : IsProbabilityMeasure (colourLaw N) := by unfold colourLaw; infer_instance
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hNone
  have hp1 : 1 ≤ pScale N := Real.one_le_rpow (by exact_mod_cast hNone) (by norm_num)
  obtain ⟨K, hK⟩ : ∃ K, K = C₀ * Real.log N ^ κ₀ := ⟨_, rfl⟩
  rw [← hK] at E1 E2 ⊢
  -- the key deterministic step
  have hkey : ∀ Z : Config N, c.ActiveBounds N t Z K →
      c.IsGoodFor N t Z K (c.goodSet N t K Z) →
      |c.lastSumDiag N t Z (c.goodSet N t K Z)| ≤ δ / 2 * pScale N →
      colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ (c.goodSet N t K Z)| ≤
          (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
        ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
          K₂ * (shortCutoff N)⁻¹)} ≤ ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) →
      |c.lastSum N t Z (c.goodSet N t K Z)| ≤ δ * pScale N := by
    intro Z hact hgood hdiag hfail
    obtain ⟨𝒢, h𝒢⟩ : ∃ 𝒢, 𝒢 = c.goodSet N t K Z := ⟨_, rfl⟩
    rw [← h𝒢] at hgood hdiag hfail ⊢
    obtain ⟨D, hD⟩ : ∃ D, D = (N : ℝ) * ((K * D0Scale N * tauScale N * Mscale N) *
        (K * D0Scale N * Mscale N)) := ⟨_, rfl⟩
    have hcs := abs_integral_le_of_bounds (colourLaw N) (fun ξ => c.colourSum N t Z ξ 𝒢)
      (fun ξ => |c.colourSum N t Z ξ 𝒢| ≤ (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
        ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
          K₂ * (shortCutoff N)⁻¹)
      (b := (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N) (D := D) (by positivity)
      (fun ξ => hD ▸ c.abs_colourSum_le N t Z K 𝒢 hact (fun i hi => (hgood.2 i hi).1) ξ)
      (fun ξ hξ => hξ.1)
    have hfail' : (colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ 𝒢| ≤
          (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
        ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
          K₂ * (shortCutoff N)⁻¹)}).toReal ≤ (N : ℝ) ^ (-(10 : ℝ)) :=
      ENNReal.toReal_le_of_le_ofReal (by positivity) hfail
    have hD0 : 0 ≤ D := (abs_nonneg _).trans
      (hD ▸ c.abs_colourSum_le N t Z K 𝒢 hact (fun i hi => (hgood.2 i hi).1) (fun _ => false))
    -- `D N^{-10} ≤ C₀² N^{-9}`
    have hDN : D * (N : ℝ) ^ (-(10 : ℝ)) ≤ C₀ ^ 2 * (N : ℝ) ^ (-(9 : ℝ)) := by
      have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hNone)
      have hK2 : K ^ 2 = C₀ ^ 2 * Real.log N ^ (2 * κ₀) := by
        rw [hK, mul_pow, ← Real.rpow_natCast (Real.log N ^ κ₀) 2, ← Real.rpow_mul hlog0]
        norm_num [mul_comm]
      have hD' : D = (N : ℝ) * (C₀ ^ 2 * (Real.log N ^ (2 * κ₀) *
          (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2))) := by
        rw [hD, show C₀ ^ 2 * (Real.log N ^ (2 * κ₀) *
            (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2)) =
            K ^ 2 * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) by rw [hK2]; ring]
        ring
      have hN9 : (N : ℝ) * (N : ℝ) ^ (-(10 : ℝ)) = (N : ℝ) ^ (-(9 : ℝ)) := by
        rw [show (-(9 : ℝ)) = 1 + (-(10 : ℝ)) by norm_num, Real.rpow_add hNpos, Real.rpow_one]
      have hX0 : 0 ≤ Real.log N ^ (2 * κ₀) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) := by
        unfold D0Scale tauScale Mscale; positivity
      calc D * (N : ℝ) ^ (-(10 : ℝ))
          = C₀ ^ 2 * (Real.log N ^ (2 * κ₀) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2)) *
              ((N : ℝ) * (N : ℝ) ^ (-(10 : ℝ))) := by rw [hD']; ring
        _ ≤ C₀ ^ 2 * 1 * ((N : ℝ) * (N : ℝ) ^ (-(10 : ℝ))) := by
            gcongr
        _ = C₀ ^ 2 * (N : ℝ) ^ (-(9 : ℝ)) := by rw [hN9, mul_one]
    -- the triple sum
    have htriple : c.lastSumTriple N t Z 𝒢 = 8 * ∫ ξ, c.colourSum N t Z ξ 𝒢 ∂(colourLaw N) := by
      rw [colourSum_expectation]; ring
    have hT8 : |c.lastSumTriple N t Z 𝒢| ≤ δ / 2 * pScale N := by
      rw [htriple, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h3 : (colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ 𝒢| ≤
          (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
        ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
          K₂ * (shortCutoff N)⁻¹)}).toReal * D ≤ δ / 32 * pScale N := by
        calc _ ≤ (N : ℝ) ^ (-(10 : ℝ)) * D := mul_le_mul_of_nonneg_right hfail' hD0
          _ ≤ C₀ ^ 2 * (N : ℝ) ^ (-(9 : ℝ)) := by rw [mul_comm]; exact hDN
          _ ≤ δ / 32 := e3
          _ ≤ δ / 32 * pScale N := le_mul_of_one_le_right (by positivity) hp1
      have h4 : (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ≤ δ / 32 * pScale N :=
        mul_le_mul_of_nonneg_right e1 (by positivity)
      nlinarith
    rw [lastSum_eq_diag_add_triple]
    calc |c.lastSumDiag N t Z 𝒢 + c.lastSumTriple N t Z 𝒢|
        ≤ |c.lastSumDiag N t Z 𝒢| + |c.lastSumTriple N t Z 𝒢| := abs_add_le _ _
      _ ≤ δ / 2 * pScale N + δ / 2 * pScale N := add_le_add hdiag hT8
      _ = δ * pScale N := by ring
  -- union bound
  unfold ParamExceptional at E1 E2 ⊢
  have hsub : {Z : Config N | c.ActiveBounds N t Z K ∧
      c.IsGoodFor N t Z K (c.goodSet N t K Z) ∧
      δ * pScale N < |c.lastSum N t Z (c.goodSet N t K Z)|} ⊆
      {Z | c.ActiveBounds N t Z K ∧
        δ / 2 * pScale N < |c.lastSumDiag N t Z (c.goodSet N t K Z)|} ∪
      {Z | c.ActiveBounds N t Z K ∧ c.IsGoodFor N t Z K (c.goodSet N t K Z) ∧
        ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) <
          colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ (c.goodSet N t K Z)| ≤
              (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
            ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
              K₂ * (shortCutoff N)⁻¹)}} := by
    rintro Z ⟨hact, hgood, hlast⟩
    by_contra hnot
    rw [Set.mem_union, not_or] at hnot
    have hd : |c.lastSumDiag N t Z (c.goodSet N t K Z)| ≤ δ / 2 * pScale N :=
      not_lt.1 fun h => hnot.1 ⟨hact, h⟩
    have hf := not_lt.1 fun h => hnot.2 ⟨hact, hgood, h⟩
    exact absurd (hkey Z hact hgood hd hf) (not_le.2 hlast)
  have hexp : 2 * Real.exp (-((A + 1) * pScale N)) ≤ Real.exp (-(A * pScale N)) := by
    have h2e : 2 * Real.exp (-pScale N) ≤ 1 := by
      have h1 : Real.exp (-pScale N) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      have h2 : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have h3 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      nlinarith [Real.exp_pos (-1)]
    have : Real.exp (-((A + 1) * pScale N)) = Real.exp (-pScale N) * Real.exp (-(A * pScale N)) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    nlinarith [Real.exp_pos (-(A * pScale N))]
  calc _ ≤ _ := measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
        ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) := add_le_add E1 E2
    _ = ENNReal.ofReal (2 * Real.exp (-((A + 1) * pScale N))) := by
        rw [two_mul, ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
    _ ≤ ENNReal.ofReal (Real.exp (-(A * pScale N))) := ENNReal.ofReal_le_ofReal hexp

end CoulombCutoff
