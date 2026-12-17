module

public import CoulombCutoff.Short.S4Average.LaplaceTail

/-!
# Two partners: auxiliary results for the colouring step

Auxiliary results for rev4 L730-737 (node A.S4.21; R4.4.17c), used by `Colouring.lean`.
* The union over the prescribed sets (with `two_partner_tail`, A.S4.20) is taken over the
  `≤ N^{2m}` sets with `|𝒢ᶜ| ≤ m`, `m = ⌊|C₀| (log N)^{κ₀} p⌋`.
* `card_filter_card_compl_le`: there are at most `N^{2m}` sets `𝒢 ⊆ [N]` with `|𝒢ᶜ| ≤ m`
  ("the `exp(O(p log N))` possible choices of `𝒢`").
* `measure_lt_colour_measure_le`: Fubini–Markov on a finite colour space (the product-space
  argument of `measure_exceptional_times_le`, A.I6.12): if every slice `B ξ` has `ν`-measure
  `≤ δ`, then `ν{Z | η < P{ξ | Z ∈ B ξ}} ≤ δ / η`.
* `colouring_numerics`: `N^{10} (e^{-(A+1)p} + N^{2m} · 2 e^{-c₀ N^{0.141}}) ≤ e^{-Ap}` for
  `m ≤ |C₀| (log N)^{κ₀} p` and `N` large.

Main declarations: `card_filter_card_compl_le`,
`measure_lt_colour_measure_le`, `colouring_numerics`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Counting the prescribed sets** (A.S4.21, "the `exp(O(p log N))` possible choices of `𝒢`"):
for `N ≥ 2` there are at most `N^{2m}` sets `𝒢 ⊆ [N]` with `|𝒢ᶜ| ≤ m`. -/
theorem card_filter_card_compl_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    ((Finset.univ : Finset (Finset (Fin N))).filter (fun 𝒢 => 𝒢ᶜ.card ≤ m)).card ≤
      N ^ (2 * m) := by
  classical
  have hsub : (Finset.univ : Finset (Finset (Fin N))).filter (fun 𝒢 => 𝒢ᶜ.card ≤ m) ⊆
      (Finset.range (m + 1)).biUnion
        (fun k => (Finset.powersetCard k (Finset.univ : Finset (Fin N))).image compl) := by
    intro 𝒢 h𝒢
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h𝒢
    rw [Finset.mem_biUnion]
    refine ⟨𝒢ᶜ.card, Finset.mem_range.2 (by omega), Finset.mem_image.2 ⟨𝒢ᶜ,
      Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, rfl⟩, compl_compl 𝒢⟩⟩
  have hm : m + 1 ≤ N ^ m :=
    (Nat.lt_two_pow_self (n := m)).trans_le (Nat.pow_le_pow_left hN m)
  calc _ ≤ ((Finset.range (m + 1)).biUnion
        (fun k => (Finset.powersetCard k (Finset.univ : Finset (Fin N))).image compl)).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (m + 1),
          ((Finset.powersetCard k (Finset.univ : Finset (Fin N))).image compl).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _k ∈ Finset.range (m + 1), N ^ m := by
        refine Finset.sum_le_sum fun k hk => Finset.card_image_le.trans ?_
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
        exact (Nat.choose_le_pow N k).trans
          (Nat.pow_le_pow_right (by omega) (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)))
    _ = (m + 1) * N ^ m := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    _ ≤ N ^ m * N ^ m := Nat.mul_le_mul_right _ hm
    _ = N ^ (2 * m) := by ring

/-- **Fubini–Markov on a finite colour space** (A.S4.21; the product-space argument of
`measure_exceptional_times_le`, A.I6.12): if every slice `B ξ` is measurable with
`ν (B ξ) ≤ δ`, then the set of `Z` for which the `P`-proportion of `ξ` with `Z ∈ B ξ` exceeds
`η` has `ν`-measure at most `δ / η`. -/
theorem measure_lt_colour_measure_le {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (P : Measure ι) [IsProbabilityMeasure P]
    (ν : Measure Ω) (B : ι → Set Ω) (hB : ∀ ξ, MeasurableSet (B ξ)) (δ η : ENNReal)
    (hδ : ∀ ξ, ν (B ξ) ≤ δ) (hη0 : η ≠ 0) (hηtop : η ≠ ⊤) :
    ν {Z | η < P {ξ | Z ∈ B ξ}} ≤ δ / η := by
  classical
  set F : Ω → ENNReal := fun Z => ∑ ξ, (B ξ).indicator 1 Z * P {ξ} with hF
  have hPF : ∀ Z, P {ξ | Z ∈ B ξ} = F Z := by
    intro Z
    rw [← lintegral_indicator_one ((Set.toFinite _).measurableSet), lintegral_fintype]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    by_cases h : Z ∈ B ξ <;> simp [h]
  have hFm : Measurable F :=
    Finset.measurable_sum _ fun ξ _ => (measurable_one.indicator (hB ξ)).mul_const _
  have hsum : ∑ ξ, P {ξ} = 1 := by
    have h := lintegral_fintype (μ := P) (fun _ => (1 : ENNReal))
    simp only [lintegral_const, measure_univ, one_mul] at h
    exact h.symm
  have hint : ∫⁻ Z, F Z ∂ν ≤ δ := by
    rw [hF, lintegral_finsetSum _ fun ξ _ => (measurable_one.indicator (hB ξ)).mul_const _]
    calc ∑ ξ, ∫⁻ Z, (B ξ).indicator 1 Z * P {ξ} ∂ν = ∑ ξ, ν (B ξ) * P {ξ} := by
          refine Finset.sum_congr rfl fun ξ _ => ?_
          rw [lintegral_mul_const _ (measurable_one.indicator (hB ξ)),
            lintegral_indicator_one (hB ξ)]
      _ ≤ ∑ ξ, δ * P {ξ} := Finset.sum_le_sum fun ξ _ => mul_le_mul_left (hδ ξ) _
      _ = δ := by rw [← Finset.mul_sum, hsum, mul_one]
  calc ν {Z | η < P {ξ | Z ∈ B ξ}} ≤ ν {Z | η ≤ F Z} := by
        refine measure_mono fun Z hZ => ?_
        simp only [Set.mem_ofPred_eq] at hZ ⊢
        rw [← hPF]
        exact hZ.le
    _ ≤ (∫⁻ Z, F Z ∂ν) / η := meas_ge_le_lintegral_div hFm.aemeasurable hη0 hηtop
    _ ≤ δ / η := ENNReal.div_le_div_right hint η

/-- **Numerology of the colouring step** (A.S4.21): for `N` large and
`m ≤ |C₀| (log N)^{κ₀} p`, `(e^{-(A+1)p} + N^{2m} · 2 e^{-c₀ N^{0.141}}) / N^{-10} ≤ e^{-Ap}`. -/
theorem colouring_numerics (C₀ κ₀ A c₀ : ℝ) (hc₀ : 0 < c₀) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ m : ℕ, (m : ℝ) ≤ |C₀| * Real.log N ^ κ₀ * pScale N →
      (Real.exp (-((A + 1) * pScale N)) +
          (N : ℝ) ^ (2 * m) * (2 * Real.exp (-(c₀ * (N : ℝ) ^ (141 / 1000 : ℝ))))) /
        (N : ℝ) ^ (-(10 : ℝ)) ≤ Real.exp (-(A * pScale N)) := by
  obtain ⟨N₁, h1⟩ := eventually_log_rpow_mul_le 11 1 (-(7 / 50)) (by norm_num)
  obtain ⟨N₂, h2⟩ := eventually_log_rpow_mul_le (36 / c₀) 1 (-(141 / 1000)) (by norm_num)
  obtain ⟨N₃, h3⟩ := eventually_log_rpow_mul_le (6 * |C₀| / c₀) (κ₀ + 1) (-(1 / 1000))
    (by norm_num)
  obtain ⟨N₄, h4⟩ := eventually_log_rpow_mul_le (3 * |A| / c₀) 0 (-(1 / 1000)) (by norm_num)
  refine ⟨max (max N₁ N₂) (max (max N₃ N₄) 3), fun N hN m hm => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN₁, hN₂⟩, ⟨hN₃, hN₄⟩, hN3⟩ := hN
  have hNpos : (0 : ℝ) < N := by
    have : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    linarith
  have hL1 : 1 ≤ Real.log N := Gamma_one_le_log hN3
  -- `K (log N)^κ N^{-e} ≤ 1` gives `K (log N)^κ ≤ N^e`
  have conv : ∀ K κ e : ℝ, K * (Real.log N ^ κ * (N : ℝ) ^ (-e)) ≤ 1 →
      K * Real.log N ^ κ ≤ (N : ℝ) ^ e := by
    intro K κ e h
    have hpos : 0 < (N : ℝ) ^ e := Real.rpow_pos_of_pos hNpos e
    rw [Real.rpow_neg hNpos.le] at h
    have e1 : K * Real.log N ^ κ = K * (Real.log N ^ κ * ((N : ℝ) ^ e)⁻¹) * (N : ℝ) ^ e := by
      field_simp
    rw [e1]
    calc _ ≤ 1 * (N : ℝ) ^ e := mul_le_mul_of_nonneg_right h hpos.le
      _ = _ := one_mul _
  have i1 := conv 11 1 (7 / 50) (h1 N hN₁)
  have i2 := conv (36 / c₀) 1 (141 / 1000) (h2 N hN₂)
  have i3 := conv (6 * |C₀| / c₀) (κ₀ + 1) (1 / 1000) (h3 N hN₃)
  have i4 := conv (3 * |A| / c₀) 0 (1 / 1000) (h4 N hN₄)
  rw [Real.rpow_one] at i1 i2
  rw [Real.rpow_zero, mul_one] at i4
  set L := Real.log N with hL
  set p := pScale N with hp
  have hp' : p = (N : ℝ) ^ (7 / 50 : ℝ) := rfl
  have hq : (N : ℝ) ^ (141 / 1000 : ℝ) = (N : ℝ) ^ (1 / 1000 : ℝ) * p := by
    rw [hp', ← Real.rpow_add hNpos]
    norm_num
  set q := (N : ℝ) ^ (141 / 1000 : ℝ) with hqdef
  set r := (N : ℝ) ^ (1 / 1000 : ℝ) with hr
  have hp0 : 0 ≤ p := by rw [hp']; positivity
  rw [← hp'] at i1
  have hL0 : 0 ≤ L := by linarith
  -- the three parts of `12 L + 2 m L + A p ≤ c₀ q`
  have j1 : 12 * L ≤ c₀ * q / 3 := by
    have := mul_le_mul_of_nonneg_left i2 (show 0 ≤ c₀ / 3 by positivity)
    have e : c₀ / 3 * (36 / c₀ * L) = 12 * L := by field_simp; ring
    linarith
  have j2 : 2 * (m : ℝ) * L ≤ c₀ * q / 3 := by
    have hLk : L ^ (κ₀ + 1) = L ^ κ₀ * L := Real.rpow_add_one (by linarith) κ₀
    have a1 : 2 * (m : ℝ) * L ≤ 2 * (|C₀| * L ^ κ₀ * p) * L := by
      have := mul_le_mul_of_nonneg_right hm hL0
      linarith
    have a2 := mul_le_mul_of_nonneg_left i3 (show 0 ≤ c₀ * p / 3 by positivity)
    have e : c₀ * p / 3 * (6 * |C₀| / c₀ * L ^ (κ₀ + 1)) = 2 * (|C₀| * L ^ κ₀ * p) * L := by
      rw [hLk]; field_simp; ring
    rw [hq]
    nlinarith
  have j3 : A * p ≤ c₀ * q / 3 := by
    have a2 := mul_le_mul_of_nonneg_left i4 (show 0 ≤ c₀ * p / 3 by positivity)
    have e : c₀ * p / 3 * (3 * |A| / c₀) = |A| * p := by field_simp
    have a3 : A * p ≤ |A| * p := mul_le_mul_of_nonneg_right (le_abs_self A) hp0
    rw [hq]
    nlinarith
  -- exponential form
  have hD : (N : ℝ) ^ (-(10 : ℝ)) = Real.exp (-(10 * L)) := by
    rw [Real.rpow_def_of_pos hNpos, ← hL]; ring_nf
  have hNm : (N : ℝ) ^ (2 * m) = Real.exp ((2 * m : ℕ) * L) := by
    rw [Real.exp_natCast_mul, hL, Real.exp_log hNpos]
  have e1 : Real.exp (-((A + 1) * p)) / Real.exp (-(10 * L)) =
      Real.exp (-(A * p)) * Real.exp (10 * L - p) := by
    rw [← Real.exp_sub, ← Real.exp_add]; ring_nf
  have e2 : Real.exp ((2 * m : ℕ) * L) * (2 * Real.exp (-(c₀ * q))) / Real.exp (-(10 * L)) =
      Real.exp (-(A * p)) * (2 * Real.exp (10 * L + 2 * m * L + A * p - c₀ * q)) := by
    calc Real.exp ((2 * m : ℕ) * L) * (2 * Real.exp (-(c₀ * q))) / Real.exp (-(10 * L))
        = 2 * (Real.exp ((2 * m : ℕ) * L) * Real.exp (-(c₀ * q)) * Real.exp (-(-(10 * L)))) := by
          rw [div_eq_mul_inv, ← Real.exp_neg]; ring
      _ = 2 * Real.exp ((2 * m : ℕ) * L + -(c₀ * q) + -(-(10 * L))) := by
          rw [← Real.exp_add, ← Real.exp_add]
      _ = Real.exp (-(A * p)) * (2 * Real.exp (10 * L + 2 * m * L + A * p - c₀ * q)) := by
          rw [mul_left_comm, ← Real.exp_add]
          congr 2
          push_cast
          ring
  have k1 : Real.exp (10 * L - p) ≤ 1 / 2 :=
    (Real.exp_le_exp.2 (by linarith)).trans Real.exp_neg_one_lt_half.le
  have k2 : 2 * Real.exp (10 * L + 2 * m * L + A * p - c₀ * q) ≤ 1 / 2 := by
    have h1 : Real.exp (10 * L + 2 * m * L + A * p - c₀ * q) ≤ Real.exp (-1) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith)
    have h2 : Real.exp (-1) * Real.exp (-1) ≤ 1 / 2 * (1 / 2) :=
      mul_le_mul Real.exp_neg_one_lt_half.le Real.exp_neg_one_lt_half.le (Real.exp_pos _).le
        (by norm_num)
    linarith
  rw [hD, hNm, add_div, e1, e2]
  have hE := Real.exp_pos (-(A * p))
  nlinarith

end CoulombCutoff
