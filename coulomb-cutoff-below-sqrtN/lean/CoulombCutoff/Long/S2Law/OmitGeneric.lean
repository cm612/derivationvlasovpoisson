module

public import CoulombCutoff.Short.S3Product.OmitSum
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The omission lemma at a generic threshold `D₀ = N^θ` (rev3 Lemma 12, `lem:delete`)

Port of rev4's steps (3) and (4) of the omission lemma (`omit_base_le`, A.S3.11, and
`omit_failure_prob_le`, A.S3.12) from the rev4 parameters `D₀ = N^{1/200}`, `p = N^{7/50}`,
`Λ ≤ C (log N)^C` to the rev3 parameters of Lemma 12 (L876-901; node B.2.7): threshold
`D₀ = N^θ`, removal budget `p ≥ N^θ` and `Λ` with `e Λ ≤ N^{θ/6}` (rev3: `Λ = C₁ N^{σ₀}`,
`σ₀ = θ/12`). The union bound `omit_union_bound` (A.S3.10), the greedy rule and the subfamily
extraction `exists_small_subfamily` are reused unchanged.

* `omit_base_le_gen`: `e N min(1, Λ/(N u))/k_D(u) ≤ D^{-1/3}` whenever `e Λ ≤ D^{1/6}` (the
  rev4 proof, with the numerical exponents kept abstract);
* `omit_failure_prob_le_gen`: the greedy removal set at threshold `N^θ` has at least `p`
  elements with probability at most `e^{-(θ/6) p log N}`, for `N ≥ N₀(θ)`.

Differs from the paper: none (rev3 states the step without proof; this is rev4's argument).

Main declarations: `omit_base_le_gen`, `omit_failure_prob_le_gen`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Base bound at a generic threshold** (rev4 A.S3.11, generic form): for `D > 0`, `Λ ≥ 0`
with `e Λ ≤ D^{1/6}`, every level satisfies `e N min(1, Λ/(N u_m)) / k_D(u_m) ≤ D^{-1/3}`
(since `e N min(1, Λ/(N u))/k ≤ e Λ/u · u/√D = e Λ/√D`). -/
theorem omit_base_le_gen {N : ℕ} (hN : 0 < N) {D Λ : ℝ} (hD : 0 < D) (hΛ : 0 ≤ Λ)
    (hΛD : Real.exp 1 * Λ ≤ D ^ (1 / 6 : ℝ)) (m : ℕ) :
    Real.exp 1 * N * min 1 (Λ / (N * omitLevel m)) / omitGroupSize D (omitLevel m) ≤
      D ^ (-(1 / 3 : ℝ)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hu := omitLevel_pos m
  set u := omitLevel m with hudef
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.2 hD
  have hk : Real.sqrt D / u ≤ (omitGroupSize D u : ℝ) := Nat.le_ceil _
  have hkpos : 0 < Real.sqrt D / u := by positivity
  have hmin : Real.exp 1 * N * min 1 (Λ / (N * u)) ≤ Real.exp 1 * Λ / u := by
    calc Real.exp 1 * N * min 1 (Λ / (N * u)) ≤ Real.exp 1 * N * (Λ / (N * u)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = Real.exp 1 * Λ / u := by field_simp
  have hnn : 0 ≤ Real.exp 1 * N * min 1 (Λ / (N * u)) := by
    have : 0 ≤ Λ / (N * u) := by positivity
    have := le_min zero_le_one this
    positivity
  have h1 : Real.exp 1 * N * min 1 (Λ / (N * u)) / (omitGroupSize D u : ℝ) ≤
      (Real.exp 1 * Λ / u) / (Real.sqrt D / u) :=
    div_le_div₀ (by positivity) hmin hkpos hk
  refine h1.trans ?_
  have h2 : (Real.exp 1 * Λ / u) / (Real.sqrt D / u) = Real.exp 1 * Λ / Real.sqrt D := by
    field_simp
  rw [h2, div_le_iff₀ hsq, Real.sqrt_eq_rpow, ← Real.rpow_add hD]
  calc Real.exp 1 * Λ ≤ D ^ (1 / 6 : ℝ) := hΛD
    _ = D ^ (-(1 / 3 : ℝ) + 1 / 2) := by norm_num

/-- **Summation over lengths and levels at a generic threshold** (rev4 A.S3.12, generic form;
rev3 Lemma 12, B.2.7). For `θ > 0` there are `c > 0` (namely `θ/6`) and `N₀` such that for
`N ≥ N₀`, every probability `μ`, measurable `0 ≤ H ≤ 2` with `N ∫ H(z,·) dμ ≤ Λ`, `1 ≤ Λ`,
`e Λ ≤ N^{θ/6}`, and every `p ≥ N^θ`: the greedy removal set at threshold `N^θ` has at least `p`
elements with probability at most `e^{-c p log N}`. Proof: rev4's, with `D₀ = N^θ`. -/
theorem omit_failure_prob_le_gen {θ : ℝ} (hθ : 0 < θ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ (μ : Measure Phase), IsProbabilityMeasure μ →
      ∀ (H : Phase → Phase → ℝ), Measurable (Function.uncurry H) →
      (∀ z z', 0 ≤ H z z' ∧ H z z' ≤ 2) → ∀ Λ : ℝ, 1 ≤ Λ →
      Real.exp 1 * Λ ≤ (N : ℝ) ^ (θ / 6) →
      (∀ z, (N : ℝ) * ∫ z', H z z' ∂μ ≤ Λ) → ∀ p : ℝ, (N : ℝ) ^ θ ≤ p →
        Measure.pi (fun _ : Fin N => μ)
          {Z | p ≤ ((omitGreedy H ((N : ℝ) ^ θ) Z).card : ℝ)} ≤
          ENNReal.ofReal (Real.exp (-(c * p * Real.log N))) := by
  classical
  obtain ⟨C₀, hC₀⟩ := omit_union_bound
  set B0 : ℝ := max C₀ 0 with hB0
  set B : ℝ := B0 + 4 with hB
  have hB0nn : 0 ≤ B0 := le_max_right _ _
  have hBpos : 0 < B := by linarith
  have hlim := (tendsto_rpow_atTop hθ).comp tendsto_natCast_atTop_atTop
  have hev1 : ∀ᶠ N : ℕ in Filter.atTop, (24 * (1 + B) / θ) ^ 2 ≤ (N : ℝ) ^ θ :=
    hlim.eventually (Filter.eventually_ge_atTop _)
  have hev2 : ∀ᶠ N : ℕ in Filter.atTop, 12 * (1 + B) / θ ≤ (N : ℝ) ^ θ :=
    hlim.eventually (Filter.eventually_ge_atTop _)
  have hev3 : ∀ᶠ N : ℕ in Filter.atTop, (1 : ℝ) ≤ (N : ℝ) ^ θ :=
    hlim.eventually (Filter.eventually_ge_atTop _)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1
    (hev1.and (hev2.and (hev3.and (Filter.eventually_ge_atTop 3))))
  refine ⟨θ / 6, by positivity, N₂, fun N hN μ hμ H hH hb Λ hΛ1 hΛ hI p hpD => ?_⟩
  obtain ⟨hD1, hp1, hD1', hN3⟩ := hN₂ N hN
  have hNr : (3 : ℝ) ≤ N := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < N := by linarith
  have hN1r : (1 : ℝ) ≤ N := by linarith
  set D : ℝ := (N : ℝ) ^ θ with hDdef
  set K : ℕ := omitLevelCount N with hKdef
  have hDpos : 0 < D := by linarith
  have hppos : 0 < p := by linarith
  have hsqD : 24 * (1 + B) / θ ≤ Real.sqrt D := Real.le_sqrt_of_sq_le hD1
  have hsqpos : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hlogN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hNpos]
    have := Real.exp_one_lt_d9
    linarith
  have hlogD : Real.log D = θ * Real.log N := by
    rw [hDdef, Real.log_rpow hNpos]
  have hD16 : D ^ (1 / 6 : ℝ) = (N : ℝ) ^ (θ / 6) := by
    rw [hDdef, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have hbase : ∀ m : ℕ, Real.exp 1 * N * min 1 (Λ / (N * omitLevel m)) /
      omitGroupSize D (omitLevel m) ≤ D ^ (-(1 / 3 : ℝ)) := fun m =>
    omit_base_le_gen (by omega) hDpos (by linarith) (hD16 ▸ hΛ) m
  -- group sizes
  have hk_lb : ∀ m : ℕ, Real.sqrt D / 2 ≤ (omitGroupSize D (omitLevel m) : ℝ) := by
    intro m
    have hu := omitLevel_pos m
    have hu2 := omitLevel_le_two m
    have h1 : Real.sqrt D / omitLevel m ≤ (omitGroupSize D (omitLevel m) : ℝ) := Nat.le_ceil _
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_left hsqpos.le hu hu2
  -- one term
  have hterm : ∀ (l : ℕ) (mm : Fin l → Fin K),
      p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ) →
      Measure.pi (fun _ : Fin N => μ)
        {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
          IsOmitConfig H D Z l c (fun a => (mm a : ℕ)) g} ≤
        ENNReal.ofReal ((N : ℝ) ^ (C₀ * l) * D ^ (-(p / 3))) := by
    intro l mm hsum
    have h := hC₀ N (by omega) μ hμ H hH hb Λ hΛ1 hI D hDpos l (fun a => (mm a : ℕ))
      (fun a => (mm a).2)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hbd : ∀ a : Fin l, 0 ≤ Real.exp 1 * N * min 1 (Λ / (N * omitLevel (mm a))) /
          omitGroupSize D (omitLevel (mm a)) := by
      intro a
      have hu := omitLevel_pos (mm a)
      have : 0 ≤ Λ / (N * omitLevel (mm a)) := by
        have : 0 ≤ Λ := by linarith
        positivity
      have := le_min zero_le_one this
      positivity
    calc ∏ a, (Real.exp 1 * N * min 1 (Λ / (N * omitLevel (mm a))) /
            omitGroupSize D (omitLevel (mm a))) ^ omitGroupSize D (omitLevel (mm a))
        ≤ ∏ a : Fin l, (D ^ (-(1 / 3 : ℝ))) ^ omitGroupSize D (omitLevel (mm a)) :=
          Finset.prod_le_prod₀ (fun a _ => pow_nonneg (hbd a) _) fun a _ =>
            pow_le_pow_left₀ (hbd a) (hbase _) _
      _ = (D ^ (-(1 / 3 : ℝ))) ^ (∑ a : Fin l, omitGroupSize D (omitLevel (mm a))) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = D ^ (-(1 / 3 : ℝ) * ((∑ a : Fin l, omitGroupSize D (omitLevel (mm a)) : ℕ) : ℝ)) := by
          rw [Real.rpow_mul hDpos.le, Real.rpow_natCast]
      _ ≤ D ^ (-(p / 3)) := by
          refine Real.rpow_le_rpow_of_exponent_le hD1' ?_
          push_cast
          linarith
  set L : ℕ := ⌊2 * p / Real.sqrt D⌋₊ + 1 with hLdef
  set E : (l : ℕ) → (Fin l → Fin K) → Set (Config N) := fun l mm =>
    {Z | ∃ (c : Fin l → Fin N) (g : Fin l → Finset (Fin N)),
          IsOmitConfig H D Z l c (fun a => (mm a : ℕ)) g} with hE
  have hsub : {Z : Config N | p ≤ ((omitGreedy H D Z).card : ℝ)} ⊆
      ⋃ l ∈ Finset.range (L + 1), ⋃ mm ∈ (Finset.univ : Finset (Fin l → Fin K)).filter
        (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ)), E l mm := by
    intro Z hZ
    obtain ⟨l, c, m, g, hcfg, hR⟩ := omitGreedy_spec H hDpos Z
    have hcard : ((omitGreedy H D Z).card : ℝ) = ∑ a, (omitGroupSize D (omitLevel (m a)) : ℝ) := by
      rw [hR, Finset.card_biUnion (fun a _ b _ hab => hcfg.2.1 a b hab)]
      push_cast
      exact Finset.sum_congr rfl fun a _ => by rw [hcfg.2.2.1 a]
    have hsum : p ≤ ∑ a, (omitGroupSize D (omitLevel (m a)) : ℝ) := hcard ▸ hZ
    obtain ⟨T, hT1, hT2, hT3⟩ := exists_small_subfamily (fun a => omitGroupSize D (omitLevel (m a)))
      (s := Real.sqrt D / 2) hppos (fun a => hk_lb _) hsum
    have hcfg' := hcfg.restrict T
    have hTL : T.card ≤ L := by
      have h1 : (T.card : ℝ) - 1 < 2 * p / Real.sqrt D := by
        rw [lt_div_iff₀ hsqpos]; linarith
      have h2 : (((T.card - 1 : ℕ)) : ℝ) ≤ 2 * p / Real.sqrt D := by
        rw [Nat.cast_sub hT2]; simp only [Nat.cast_one]; exact h1.le
      have := Nat.le_floor h2
      omega
    simp only [Set.mem_iUnion]
    refine ⟨T.card, Finset.mem_range.2 (by omega),
      fun a => ⟨m (T.orderEmbOfFin rfl a), hcfg.1 _⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [sum_orderEmbOfFin T (fun x => (omitGroupSize D (omitLevel (m x)) : ℝ))]
      exact hT1
    · exact ⟨_, _, hcfg'⟩
  have hmeas_le : Measure.pi (fun _ : Fin N => μ) {Z | p ≤ ((omitGreedy H D Z).card : ℝ)} ≤
      ENNReal.ofReal (((L : ℝ) + 1) * ((N : ℝ) ^ B) ^ L * D ^ (-(p / 3))) := by
    have hKle : K ≤ N ^ 4 := by
      have h1 : Nat.log 2 (N ^ 3) ≤ N ^ 3 := Nat.log_le_self _ _
      have h2 : 8 ≤ N ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ N ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have h3 : 2 * N ^ 3 ≤ N ^ 4 := by
        calc 2 * N ^ 3 ≤ N * N ^ 3 := Nat.mul_le_mul_right _ (by omega)
          _ = N ^ 4 := by ring
      rw [hKdef]; unfold omitLevelCount; omega
    have hKN : ∀ l ≤ L, (K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ B) ^ L := by
      intro l hl
      have hK : (K : ℝ) ≤ (N : ℝ) ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        exact_mod_cast hKle
      have hC : (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ B0) ^ l := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
        refine Real.rpow_le_rpow_of_exponent_le hN1r ?_
        have : C₀ ≤ B0 := le_max_left _ _
        exact mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)
      calc (K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l) ≤ ((N : ℝ) ^ (4 : ℝ)) ^ l * ((N : ℝ) ^ B0) ^ l :=
            mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) hK _) hC (by positivity) (by positivity)
        _ = ((N : ℝ) ^ B) ^ l := by
            rw [← mul_pow, ← Real.rpow_add hNpos, hB]; congr 2; ring
        _ ≤ ((N : ℝ) ^ B) ^ L :=
            pow_le_pow_right₀ (Real.one_le_rpow hN1r hBpos.le) hl
    have hlbl : ∀ l ∈ Finset.range (L + 1),
        Measure.pi (fun _ : Fin N => μ) (⋃ mm ∈ (Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ)), E l mm) ≤
        ENNReal.ofReal (((N : ℝ) ^ B) ^ L * D ^ (-(p / 3))) := by
      intro l hl
      have hl' : l ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hl)
      refine (measure_biUnion_finset_le _ _).trans ?_
      refine (Finset.sum_le_sum fun mm hmm => hterm l mm (Finset.mem_filter.1 hmm).2).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
        ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hcardle : (((Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ))).card : ℝ) ≤
          (K : ℝ) ^ l := by
        have : ((Finset.univ : Finset (Fin l → Fin K)).filter
          (fun mm => p ≤ ∑ a, (omitGroupSize D (omitLevel (mm a)) : ℝ))).card ≤ K ^ l := by
          calc _ ≤ (Finset.univ : Finset (Fin l → Fin K)).card := Finset.card_filter_le _ _
            _ = K ^ l := by simp
        exact_mod_cast this
      have hDnn : 0 ≤ D ^ (-(p / 3)) := by positivity
      calc _ ≤ (K : ℝ) ^ l * ((N : ℝ) ^ (C₀ * l) * D ^ (-(p / 3))) :=
            mul_le_mul_of_nonneg_right hcardle (by positivity)
        _ = ((K : ℝ) ^ l * (N : ℝ) ^ (C₀ * l)) * D ^ (-(p / 3)) := by ring
        _ ≤ ((N : ℝ) ^ B) ^ L * D ^ (-(p / 3)) := mul_le_mul_of_nonneg_right (hKN l hl') hDnn
    refine (measure_mono hsub).trans ?_
    refine (measure_biUnion_finset_le _ _).trans ?_
    refine (Finset.sum_le_sum hlbl).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    push_cast; ring
  refine hmeas_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hLle : (L : ℝ) ≤ 2 * p / Real.sqrt D + 1 := by
    rw [hLdef]; push_cast
    have := Nat.floor_le (show 0 ≤ 2 * p / Real.sqrt D by positivity)
    linarith
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have e1 : ((N : ℝ) ^ B) ^ L = Real.exp ((L : ℝ) * (Real.log N * B)) := by
    rw [Real.rpow_def_of_pos hNpos, ← Real.exp_natCast_mul]
  have e2 : D ^ (-(p / 3)) = Real.exp (-(θ * p * Real.log N / 3)) := by
    rw [Real.rpow_def_of_pos hDpos, hlogD]; congr 1; ring
  have e3 : (L : ℝ) + 1 ≤ Real.exp L := by linarith [Real.add_one_le_exp (L : ℝ)]
  have h4 : (1 + B) * (2 * p / Real.sqrt D) ≤ θ * p / 12 := by
    rw [← mul_div_assoc, div_le_iff₀ hsqpos]
    have h41 : (1 + B) * (2 * p) = θ * p / 12 * (24 * (1 + B) / θ) := by
      field_simp; ring
    rw [h41]
    exact mul_le_mul_of_nonneg_left hsqD (by positivity)
  have h5 : (1 + B) ≤ θ * p / 12 := by
    have h51 : 12 * (1 + B) / θ ≤ p := hp1.trans hpD
    rw [div_le_iff₀ hθ] at h51
    linarith
  have h6 : (L : ℝ) + (L : ℝ) * (Real.log N * B) ≤ θ * p * Real.log N / 6 := by
    have hlogL : (L : ℝ) ≤ L * Real.log N := by nlinarith
    calc (L : ℝ) + (L : ℝ) * (Real.log N * B) ≤ L * Real.log N * (1 + B) := by nlinarith
      _ ≤ (2 * p / Real.sqrt D + 1) * Real.log N * (1 + B) := by
          have : 0 ≤ Real.log N * (1 + B) := by positivity
          nlinarith
      _ = ((1 + B) * (2 * p / Real.sqrt D) + (1 + B)) * Real.log N := by ring
      _ ≤ (θ * p / 12 + θ * p / 12) * Real.log N :=
          mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      _ = θ * p * Real.log N / 6 := by ring
  rw [e1, e2]
  calc ((L : ℝ) + 1) * Real.exp ((L : ℝ) * (Real.log N * B)) *
        Real.exp (-(θ * p * Real.log N / 3))
      ≤ Real.exp L * Real.exp ((L : ℝ) * (Real.log N * B)) *
          Real.exp (-(θ * p * Real.log N / 3)) := by
        gcongr
    _ = Real.exp ((L : ℝ) + (L : ℝ) * (Real.log N * B) + -(θ * p * Real.log N / 3)) := by
        rw [← Real.exp_add, ← Real.exp_add]
    _ ≤ Real.exp (-(θ / 6 * p * Real.log N)) := by
        apply Real.exp_le_exp.2
        nlinarith

end CoulombCutoff
