module

public import CoulombCutoff.Short.S4Average.LaplaceTail
public import CoulombCutoff.Short.S4Average.ColouringAux
public import CoulombCutoff.Short.S4Average.CommonLabel
public import CoulombCutoff.Short.S3Product.ForceAssembly
public import CoulombCutoff.Infra.Probability.FubiniMarkov
public import Mathlib.Probability.UniformOn

/-!
# Two partners: colouring, Fubini and Markov

Realises rev4 L730-737 (node A.S4.21; R4.4.17c; Q16, D11): "by Fubini and Markov, outside an
exception of probability at most `e^{-Ap}` the proportion of failing colourings is at most
`N^{-10}`, using an increased parameter in `eq:force`.  Their contribution to the average is
negligible by the deterministic bounds `eq:caps` and `|C_{ik}| ≲ M`.  The chosen `𝒢` is independent
of the colouring, and each distinct triple is kept with probability `1/8`."
Lean form: `colourLaw N` is the uniform law on `Fin N → Bool`; a colouring *fails* at `Z` if
`|∑_{j∈J∩𝒢} X_j| > p N^{-0.001}` or `∑_{i∈I}|a_i|² > K₂/ε`, where `𝒢 = goodSet K Z` and
`K = C₀ (log N)^{κ₀}`.  The statement: with parameter `A`, on the event `ActiveBounds K ∧
IsGoodFor K 𝒢`, the failing proportion is `≤ N^{-10}`; `K₂, N₀` depend on `A, C₀, κ₀` and the
data bounds.  It uses `two_partner_tail` (union over the `exp(O(p log N))` prescribed sets,
`|𝒢ᶜ| ≤ K p`), `force_sq_sum_le` (A.S3.6, for each colouring, with parameter `A' > A`, the colouring
being independent of the points) and `measure_exceptional_times_le`-type Fubini–Markov
(A.I6.12; there on `[0,T]`, here on the finite colour space: the same product-space argument).
Differs from the paper: the passage from "proportion of failing colourings small" to the triple
sum is in `Last.lean`.  `two_partner_tail` has no size hypothesis on `𝒢` (DEVLOG 2026-12-17):
here `|𝒢ᶜ| ≤ C₀ (log N)^{κ₀} p` is not `≤ K₁ p` for a constant `K₁`.  The prescribed sets are
those with `|𝒢ᶜ| ≤ m = ⌊|C₀| (log N)^{κ₀} p⌋`, at most `N^{2m}` of them; the tail is applied with
`K₃ = |C₀|`, `K₄ = C₀²`, `κ = 2|κ₀|`, the bounds `∑_{i'∈I∩𝒢} Γ ≤ K D₀τ³M` and
`|X_j| ≤ K² D₀²τM²` being read off `eq:good` and `eq:active` (both at labels of `𝒢`, where
`w = 1`).  Fubini–Markov is `measure_lt_colour_measure_le`, applied to measurable hulls of the
bad events (so no measurability of `goodSet` is needed).
Proof of `colourSum_expectation`: `colourSum_eq_sum_triple` writes the colour sum over all triples
with the indicator of `ξ_j = 1, ξ_i = ξ_k = 0`, whose probability is `colourLaw_real_triple`.

Main declarations: `colourLaw`, `colouring_good`, `colourSum_expectation`; helpers
`colourLaw_pattern`, `colourLaw_real_triple`, `colourSum_eq_sum_triple`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The uniform law of a random 2-colouring of the labels (rev4 L694; A.S4.21). -/
noncomputable def colourLaw (N : ℕ) : Measure (Fin N → Bool) :=
  Measure.pi (fun _ : Fin N => ProbabilityTheory.uniformOn (Set.univ : Set Bool))

/-- The colour law is a probability measure. -/
instance colourLaw_isProbabilityMeasure (N : ℕ) : IsProbabilityMeasure (colourLaw N) := by
  unfold colourLaw; infer_instance

/-- Prescribing the colours on a set `T` of labels has probability `2^{-|T|}` (A.S4.21). -/
theorem colourLaw_pattern (N : ℕ) (T : Finset (Fin N)) (b : Fin N → Bool) :
    colourLaw N {ξ | ∀ l ∈ T, ξ l = b l} = (2⁻¹ : ENNReal) ^ T.card := by
  classical
  have hset : {ξ : Fin N → Bool | ∀ l ∈ T, ξ l = b l} =
      Set.univ.pi (fun l => if l ∈ T then ({b l} : Set Bool) else Set.univ) := by
    ext ξ
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
    refine ⟨fun h l => ?_, fun h l hl => ?_⟩
    · split_ifs with hl
      · exact h l hl
      · exact Set.mem_univ _
    · simpa [hl] using h l
  have hval : ∀ l, ProbabilityTheory.uniformOn (Set.univ : Set Bool)
      (if l ∈ T then ({b l} : Set Bool) else Set.univ) = if l ∈ T then 2⁻¹ else 1 := by
    intro l
    split_ifs
    · rw [ProbabilityTheory.uniformOn_univ]
      simp
    · exact measure_univ
  rw [hset, colourLaw, Measure.pi_pi]
  simp_rw [hval]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

/-- The probability that `j` is coloured `true` and `i, k` are coloured `false`: `1/8` for
distinct labels ("each distinct triple is kept with probability `1/8`"), `0` if `j ∈ {i, k}`,
`1/4` if `i = k ≠ j`. -/
theorem colourLaw_real_triple (N : ℕ) (i j k : Fin N) :
    (colourLaw N).real {ξ | ξ j = true ∧ ξ i = false ∧ ξ k = false} =
      if j ≠ i ∧ k ≠ i ∧ k ≠ j then 1 / 8 else if j = i ∨ k = j then 0 else 1 / 4 := by
  classical
  by_cases hji : j = i
  · subst hji
    have : {ξ : Fin N → Bool | ξ j = true ∧ ξ j = false ∧ ξ k = false} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, h2, -⟩; rw [h1] at h2; exact Bool.noConfusion h2
    simp [this]
  by_cases hkj : k = j
  · subst hkj
    have : {ξ : Fin N → Bool | ξ k = true ∧ ξ i = false ∧ ξ k = false} = ∅ := by
      ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨h1, -, h2⟩; rw [h1] at h2; exact Bool.noConfusion h2
    simp [this]
  by_cases hki : k = i
  · subst hki
    have : {ξ : Fin N → Bool | ξ j = true ∧ ξ k = false ∧ ξ k = false} =
        {ξ | ∀ l ∈ ({j, k} : Finset (Fin N)), ξ l = decide (l = j)} := by
      ext ξ
      simp only [Set.mem_ofPred_eq, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq, decide_true, Ne.symm hji, decide_false, and_self]
    rw [measureReal_def, this, colourLaw_pattern, Finset.card_pair hji]
    simp [hji, hkj]
    norm_num
  · have : {ξ : Fin N → Bool | ξ j = true ∧ ξ i = false ∧ ξ k = false} =
        {ξ | ∀ l ∈ ({j, i, k} : Finset (Fin N)), ξ l = decide (l = j)} := by
      ext ξ
      simp [Ne.symm hji, hkj]
    have hcard : ({j, i, k} : Finset (Fin N)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hki)]
      simp [hji, Ne.symm hkj]
    rw [measureReal_def, this, colourLaw_pattern, hcard]
    simp [hji, hkj, hki]
    norm_num

/-- The colour sum as a sum over all triples `(j, i, k)`, `i, j ∈ 𝒢`, weighted by the indicator
that `j ∈ J` and `i, k ∈ I` (rev4 L694-701). -/
theorem colourSum_eq_sum_triple (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N)
    (𝒢 : Finset (Fin N)) (ξ : Fin N → Bool) :
    c.colourSum N t Z ξ 𝒢 = ∑ j ∈ 𝒢, ∑ i ∈ 𝒢, ∑ k,
      (if ξ j = true ∧ ξ i = false ∧ ξ k = false then (1 : ℝ) else 0) *
        inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (Cik c.ω c.f t Z i k) := by
  classical
  have hcl : ∀ b, colourClass ξ b ∩ 𝒢 = 𝒢.filter (fun l => ξ l = b) := by
    intro b; ext l; simp [colourClass, and_comm]
  unfold AvgCtx.colourSum AvgCtx.Xfun AvgCtx.aVec
  rw [hcl, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hcl, Finset.sum_filter]
  by_cases hj : ξ j = true
  · simp only [hj, ↓reduceIte]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : ξ i = false
    · simp only [hi, ↓reduceIte]
      rw [inner_sum, colourClass, Finset.sum_filter]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hk : ξ k = false
      · simp [hk]
      · simp [hk]
    · simp [hi]
  · simp [hj]

/-- **Most colourings are good** (A.S4.21; R4.4.17c; Q16, D11). -/
theorem colouring_good :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ C₀ κ₀ : ℝ, ∀ A : ℝ, 1 ≤ A → ∃ K₂ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
      ParamExceptional A N (vlasovMeasure c.f t)
        {Z | c.ActiveBounds N t Z (C₀ * Real.log N ^ κ₀) ∧
          c.IsGoodFor N t Z (C₀ * Real.log N ^ κ₀) (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z) ∧
          ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) <
            colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ (c.goodSet N t (C₀ * Real.log N ^ κ₀) Z)| ≤
                (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N ∧
              ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
                K₂ * (shortCutoff N)⁻¹)}} := by
  classical
  intro χ hχ ω hω T hT c' hc' C Ψ C₀ κ₀ A hA
  obtain ⟨N₁, K₂, hF⟩ := force_sq_sum_le c' C hc' ω hω (A + 1) (by linarith)
  obtain ⟨c₀, hc₀, N₂, hTail⟩ := two_partner_tail χ hχ ω hω T hT c' hc' C Ψ K₂ |C₀|
    (C₀ ^ 2) (2 * |κ₀|)
  obtain ⟨N₃, hNum⟩ := colouring_numerics C₀ κ₀ A c₀ hc₀
  refine ⟨K₂, max (max N₁ N₂) (max N₃ 3), fun N hN c hc t ht => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, hN₃, hN3⟩ := hN
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
  have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hL1 : 1 ≤ Real.log N := Gamma_one_le_log hN3
  have hp1 := one_le_pScale hN1
  -- notation: the parameter `K`, the threshold `θ`, the prescribed sets, the bad events
  set K : ℝ := C₀ * Real.log N ^ κ₀ with hK
  set ν : Measure (Config N) := Measure.pi (fun _ : Fin N => vlasovMeasure c.f t) with hν
  set θ : ℝ := (N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N with hθ
  set m : ℕ := ⌊|C₀| * Real.log N ^ κ₀ * pScale N⌋₊ with hm
  set P : Finset (Finset (Fin N)) := Finset.univ.filter (fun 𝒢 => 𝒢ᶜ.card ≤ m) with hP
  set F1 : (Fin N → Bool) → Set (Config N) := fun ξ => {Z | K₂ * (shortCutoff N)⁻¹ <
      ∑ i : Fin N, ‖∑ k ∈ colourClass ξ false, Cik ω c.f t Z i k‖ ^ 2} with hF1
  set E : (Fin N → Bool) → Finset (Fin N) → Set (Config N) := fun ξ 𝒢 =>
      {Z | θ < |c.colourSum N t Z ξ 𝒢| ∧
          (∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
            K₂ * (shortCutoff N)⁻¹) ∧
          (∀ i ∈ colourClass ξ false ∩ 𝒢, ∑ i' ∈ colourClass ξ false ∩ 𝒢,
            c.Gamma N t (Z i) (Z i') ≤
              |C₀| * Real.log N ^ (2 * |κ₀|) * D0Scale N * tauScale N ^ 3 * Mscale N) ∧
          (∀ j ∈ colourClass ξ true ∩ 𝒢,
            |c.Xfun N t Z (colourClass ξ false) 𝒢 (Z j)| ≤
              C₀ ^ 2 * Real.log N ^ (2 * |κ₀|) * D0Scale N ^ 2 * tauScale N * Mscale N ^ 2)}
    with hE
  set B : (Fin N → Bool) → Set (Config N) := fun ξ =>
      toMeasurable ν (F1 ξ) ∪ ⋃ 𝒢 ∈ P, toMeasurable ν (E ξ 𝒢) with hB
  have hBm : ∀ ξ, MeasurableSet (B ξ) := fun ξ =>
    (measurableSet_toMeasurable _ _).union
      (Finset.measurableSet_biUnion _ fun 𝒢 _ => measurableSet_toMeasurable _ _)
  -- each slice is small: `eq:force` with parameter `A + 1` and the tail for each prescribed `𝒢`
  have hBν : ∀ ξ, ν (B ξ) ≤ ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
      (P.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ)))) := by
    intro ξ
    have hSB : SlicedBounds ω c.f t c' C := hc.2.1 ▸ AvgCtx.slicedBounds_of_fits hc hmem
    calc ν (B ξ) ≤ ν (toMeasurable ν (F1 ξ)) + ν (⋃ 𝒢 ∈ P, toMeasurable ν (E ξ 𝒢)) :=
          measure_union_le _ _
      _ ≤ ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) + ∑ _𝒢 ∈ P,
            ENNReal.ofReal (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ)))) := by
          refine add_le_add ?_ ?_
          · rw [measure_toMeasurable]
            exact hF N hN₁ c.f t hSB (colourClass ξ false)
          · refine (measure_biUnion_finset_le _ _).trans (Finset.sum_le_sum fun 𝒢 _ => ?_)
            rw [measure_toMeasurable]
            exact hTail N hN₂ c hc t ht ξ 𝒢
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- on the event, every failing colouring lies in `B`
  have hsub : {Z | c.ActiveBounds N t Z K ∧ c.IsGoodFor N t Z K (c.goodSet N t K Z) ∧
      ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) <
        colourLaw N {ξ | ¬ (|c.colourSum N t Z ξ (c.goodSet N t K Z)| ≤ θ ∧
          ∑ i ∈ colourClass ξ false, ‖c.aVec N t Z (colourClass ξ false) i‖ ^ 2 ≤
            K₂ * (shortCutoff N)⁻¹)}} ⊆
      {Z | ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) < colourLaw N {ξ | Z ∈ B ξ}} := by
    rintro Z ⟨hAB, hGood, hlt⟩
    refine hlt.trans_le (measure_mono fun ξ hξ => ?_)
    simp only [Set.mem_ofPred_eq] at hξ ⊢
    set 𝒢 := c.goodSet N t K Z with h𝒢
    set I := colourClass ξ false with hI
    set J := colourClass ξ true with hJ
    have hL0 : 0 ≤ Real.log N := by linarith
    have hLk : 0 ≤ Real.log N ^ κ₀ := Real.rpow_nonneg hL0 κ₀
    have hp0 : 0 < pScale N := by linarith
    have hD0 : 0 < D0Scale N := Real.rpow_pos_of_pos hNpos _
    have hτ := tauScale_pos hN1
    have hM : 0 < Mscale N := lt_of_lt_of_le one_pos (one_le_Mscale hN1)
    -- `K ≥ 0` (from the count) and `K ≤ |C₀| (log N)^{2|κ₀|}`
    have hK0 : 0 ≤ K := by
      by_contra hneg
      have : K * pScale N < 0 := mul_neg_of_neg_of_pos (not_le.1 hneg) hp0
      have := hGood.1
      have : (0 : ℝ) ≤ ((𝒢ᶜ.card : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
    have hKabs : K ≤ |C₀| * Real.log N ^ κ₀ := mul_le_mul_of_nonneg_right (le_abs_self _) hLk
    have hKle : K ≤ |C₀| * Real.log N ^ (2 * |κ₀|) :=
      hKabs.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self κ₀, abs_nonneg κ₀]))
        (abs_nonneg _))
    have hKsq : K ^ 2 ≤ C₀ ^ 2 * Real.log N ^ (2 * |κ₀|) := by
      have e : K ^ 2 = C₀ ^ 2 * Real.log N ^ (2 * κ₀) := by
        rw [hK, mul_pow, ← Real.rpow_natCast (Real.log N ^ κ₀), ← Real.rpow_mul hL0]
        norm_num [mul_comm]
      rw [e]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hL1 (by linarith [le_abs_self κ₀])) (sq_nonneg _)
    by_cases hs : ∑ i ∈ I, ‖c.aVec N t Z I i‖ ^ 2 ≤ K₂ * (shortCutoff N)⁻¹
    · -- the colour sum is large: `Z ∈ E ξ 𝒢` with `𝒢` prescribed
      have hcs : θ < |c.colourSum N t Z ξ 𝒢| := by
        by_contra h
        exact hξ ⟨not_lt.1 h, hs⟩
      have h𝒢P : 𝒢 ∈ P := by
        rw [hP, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Nat.le_floor ?_⟩
        exact hGood.1.trans (mul_le_mul_of_nonneg_right hKabs hp0.le)
      have hZE : Z ∈ E ξ 𝒢 := by
        refine ⟨hcs, hs, fun i hi => ?_, fun j hj => ?_⟩
        · -- the row bound of `Γ` restricted to `I ∩ 𝒢`
          have hrow := (hGood.2 i (Finset.mem_inter.1 hi).2).2
          calc ∑ i' ∈ I ∩ 𝒢, c.Gamma N t (Z i) (Z i')
              ≤ ∑ i' ∈ 𝒢, c.Gamma N t (Z i) (Z i') :=
                Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
                  fun i' _ _ => mul_nonneg (Nat.cast_nonneg N)
                    (integral_nonneg fun z => mul_nonneg (norm_nonneg _) (norm_nonneg _))
            _ ≤ K * D0Scale N * tauScale N ^ 3 * Mscale N := hrow
            _ = K * (D0Scale N * tauScale N ^ 3 * Mscale N) := by ring
            _ ≤ (|C₀| * Real.log N ^ (2 * |κ₀|)) * (D0Scale N * tauScale N ^ 3 * Mscale N) :=
                mul_le_mul_of_nonneg_right hKle (by positivity)
            _ = _ := by ring
        · -- `|X_j| ≤ (K D₀ τ M) (K D₀ M)` by `eq:active` at `j` and at `i ∈ I ∩ 𝒢`
          obtain ⟨hjJ, hj𝒢⟩ := Finset.mem_inter.1 hj
          have hwj := (hGood.2 j hj𝒢).1
          have hgj := (hAB j (by rw [hwj]; norm_num)).2
          have ha : ∀ i ∈ I ∩ 𝒢, ‖c.aVec N t Z I i‖ ≤ K * D0Scale N * Mscale N := by
            intro i hi
            have hwi := (hGood.2 i (Finset.mem_inter.1 hi).2).1
            have hCi := (hAB i (by rw [hwi]; norm_num)).1
            refine (norm_sum_le _ _).trans (le_trans ?_ hCi)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun k _ _ => norm_nonneg _
          have hsubj : I ∩ 𝒢 ⊆ Finset.univ.erase j := by
            intro i hi
            refine Finset.mem_erase.2 ⟨fun hij => ?_, Finset.mem_univ _⟩
            have h1 : ξ i = false := by
              have := (Finset.mem_inter.1 hi).1
              simpa [hI, colourClass] using this
            have h2 : ξ j = true := by simpa [hJ, colourClass] using hjJ
            rw [hij, h2] at h1
            exact Bool.noConfusion h1
          have hgsum : ∑ i ∈ I ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ ≤
              K * D0Scale N * tauScale N * Mscale N := by
            refine le_trans ?_ hgj
            refine (Finset.sum_le_sum_of_subset_of_nonneg hsubj fun i _ _ => norm_nonneg _).trans ?_
            exact Finset.sum_le_sum fun i _ => le_add_of_nonneg_left (norm_nonneg _)
          have hKDM : 0 ≤ K * D0Scale N * Mscale N := by positivity
          calc |c.Xfun N t Z I 𝒢 (Z j)|
              ≤ ∑ i ∈ I ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * ‖c.aVec N t Z I i‖ := by
                unfold AvgCtx.Xfun
                exact (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun i _ => abs_real_inner_le_norm _ _)
            _ ≤ ∑ i ∈ I ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖ * (K * D0Scale N * Mscale N) :=
                Finset.sum_le_sum fun i hi =>
                  mul_le_mul_of_nonneg_left (ha i hi) (norm_nonneg _)
            _ = (∑ i ∈ I ∩ 𝒢, ‖c.gP N (tauScale N) t (Z i) (Z j)‖) *
                  (K * D0Scale N * Mscale N) := by rw [Finset.sum_mul]
            _ ≤ (K * D0Scale N * tauScale N * Mscale N) * (K * D0Scale N * Mscale N) :=
                mul_le_mul_of_nonneg_right hgsum hKDM
            _ = K ^ 2 * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) := by ring
            _ ≤ (C₀ ^ 2 * Real.log N ^ (2 * |κ₀|)) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) :=
                mul_le_mul_of_nonneg_right hKsq (by positivity)
            _ = _ := by ring
      exact Or.inr (Set.mem_biUnion h𝒢P (subset_toMeasurable _ _ hZE))
    · -- the square sum is large: `Z ∈ F1 ξ`
      refine Or.inl (subset_toMeasurable _ _ ?_)
      show K₂ * (shortCutoff N)⁻¹ < ∑ i : Fin N, ‖∑ k ∈ I, Cik ω c.f t Z i k‖ ^ 2
      refine (not_le.1 hs).trans_le ?_
      rw [← hc.2.1]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        fun i _ _ => sq_nonneg _
  have hη0 : ENNReal.ofReal ((N : ℝ) ^ (-(10 : ℝ))) ≠ 0 := by
    rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hmark := measure_lt_colour_measure_le (colourLaw N) ν B hBm _ _ hBν hη0
    ENNReal.ofReal_ne_top
  unfold ParamExceptional
  refine (measure_mono hsub).trans (hmark.trans ?_)
  -- numerics: `|P| ≤ N^{2m}`, `m ≤ |C₀| (log N)^{κ₀} p`
  have hmle : (m : ℝ) ≤ |C₀| * Real.log N ^ κ₀ * pScale N :=
    Nat.floor_le (by have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ Real.log N) κ₀; positivity)
  have hcard : (P.card : ℝ) ≤ (N : ℝ) ^ (2 * m) := by
    exact_mod_cast card_filter_card_compl_le hN2 m
  have h2e : 0 ≤ 2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ))) := by positivity
  have hδ : ENNReal.ofReal (Real.exp (-((A + 1) * pScale N))) +
      (P.card : ENNReal) * ENNReal.ofReal (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ)))) ≤
      ENNReal.ofReal (Real.exp (-((A + 1) * pScale N)) +
        (N : ℝ) ^ (2 * m) * (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ))))) := by
    rw [ENNReal.ofReal_add (Real.exp_pos _).le (mul_nonneg (by positivity) h2e),
      ENNReal.ofReal_mul (p := (N : ℝ) ^ (2 * m)) (by positivity), ← ENNReal.ofReal_natCast]
    exact add_le_add le_rfl (mul_le_mul_left (ENNReal.ofReal_le_ofReal hcard) _)
  refine (ENNReal.div_le_div_right hδ _).trans ?_
  rw [← ENNReal.ofReal_div_of_pos (by positivity)]
  exact ENNReal.ofReal_le_ofReal (hNum N hN₃ m hmle)

/-- **Expectation of the colour sum** (REVIEW_FINDINGS F25'; A.S4.21: "each distinct triple is
kept with probability `1/8`"): for fixed `Z` and a fixed set `𝒢` (independent of the colouring),
`E_ξ ∑_{j∈J∩𝒢} X_j = (1/8) ∑_{i≠j∈𝒢} ∑_{k∉{i,j}} g^τ_{ij} · C_{ik}`.  The terms `k = i` vanish
since `C_{ii} = 0`, and `k = j` is excluded as `k ∈ I`, `j ∈ J`. -/
theorem colourSum_expectation (c : AvgCtx) (N : ℕ) (t : ℝ) (Z : Config N) (𝒢 : Finset (Fin N)) :
    ∫ ξ, c.colourSum N t Z ξ 𝒢 ∂(colourLaw N) = (1 / 8) * c.lastSumTriple N t Z 𝒢 := by
  classical
  set x : Fin N → Fin N → Fin N → ℝ := fun i j k =>
    inner ℝ (c.gP N (tauScale N) t (Z i) (Z j)) (Cik c.ω c.f t Z i k) with hx
  have hint : ∀ i j k, ∫ ξ, (if ξ j = true ∧ ξ i = false ∧ ξ k = false then (1 : ℝ) else 0) *
      x i j k ∂(colourLaw N) =
      if j ≠ i then (if k ≠ i ∧ k ≠ j then 1 / 8 * x i j k else 0) else 0 := by
    intro i j k
    rw [integral_mul_const]
    have e : (fun ξ : Fin N → Bool =>
        if ξ j = true ∧ ξ i = false ∧ ξ k = false then (1 : ℝ) else 0) =
        Set.indicator {ξ | ξ j = true ∧ ξ i = false ∧ ξ k = false} 1 := by
      funext ξ; simp [Set.indicator_apply]
    rw [e, integral_indicator_one (MeasurableSet.of_discrete), colourLaw_real_triple]
    by_cases hji : j = i
    · simp [hji]
    by_cases hkj : k = j
    · simp [hkj]
    by_cases hki : k = i
    · simp [hx, hki, Cik]
    · simp [hji, hkj, hki]
  have hsum : ∫ ξ, c.colourSum N t Z ξ 𝒢 ∂(colourLaw N) = ∑ j ∈ 𝒢, ∑ i ∈ 𝒢, ∑ k,
      (if j ≠ i then (if k ≠ i ∧ k ≠ j then 1 / 8 * x i j k else 0) else 0) := by
    calc ∫ ξ, c.colourSum N t Z ξ 𝒢 ∂(colourLaw N)
        = ∫ ξ, ∑ j ∈ 𝒢, ∑ i ∈ 𝒢, ∑ k,
            (if ξ j = true ∧ ξ i = false ∧ ξ k = false then (1 : ℝ) else 0) * x i j k
              ∂(colourLaw N) := by
          congr 1
          funext ξ
          exact colourSum_eq_sum_triple c N t Z 𝒢 ξ
      _ = _ := by
          rw [integral_finsetSum _ fun j _ => Integrable.of_finite]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [integral_finsetSum _ fun i _ => Integrable.of_finite]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [integral_finsetSum _ fun k _ => Integrable.of_finite]
          exact Finset.sum_congr rfl fun k _ => hint i j k
  rw [hsum, Finset.sum_comm]
  unfold AvgCtx.lastSumTriple
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, ← Finset.filter_ne' 𝒢 i, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hji : j = i
  · simp [hji]
  · have e : (Finset.univ.erase i).erase j = Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j) := by
      ext k; simp [and_comm]
    simp only [ne_eq, hji, not_false_eq_true, ↓reduceIte]
    rw [e, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs <;> simp [hx]

end CoulombCutoff
