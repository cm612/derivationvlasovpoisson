module

public import CoulombCutoff.Long.S6Visits.SumProb
public import CoulombCutoff.Short.S4Average.Pairs

/-!
# Hoeffding decomposition and concentration of a pair count (rev3 §6.1, auxiliary)

Auxiliary file for `pair_ustat_concentration` (rev3 L2113-2121, R3.6.5; node B.6.5). For a symmetric
measurable two-point test `P` and a probability measure `μ` on phase space write
`1_P(z, z') = m + (r(z) - m) + (r(z') - m) + H(z, z')` with the row probability
`r(z) = μ{z' : P z z'}` (`ustatRow`), `m = pairProb μ P` and the doubly centred kernel `H`
(`ustatKer`). Then (`ustat_count_decomp`)
`#{i < j : P(Z_i, Z_j)} - binom(N,2) m = (N - 1) ∑_i (r(Z_i) - m) + ∑_{i<j} H(Z_i, Z_j)`.

* the linear part is a sum of i.i.d. centred variables bounded by `ρ` with variance `≤ 2 ρ m`:
  `bernstein_signed` (`ustat_linear_tail`);
* the degenerate part is controlled by `eq:glz` for the undecoupled sum and Markov at `q`
  (`glz_tail` of Stage A, `CoulombCutoff/Short/S4Average/Pairs.lean`), with the four norms
  `‖H‖₂ ≤ √(8m)`, `‖H‖_op ≤ 4ρ` (Schur's test, through `glz_norms_of_bounds`),
  `‖H‖_row ≤ √(8ρ)`, `‖H‖_∞ ≤ 2` (`ustat_degenerate_tail`).

Differs from the paper: the paper's `‖H‖_{L²} = O(√m)` and row norm `O(ε)` are the explicit
`√(8m)`, `√(8ρ)`; the pointwise bound `H² ≤ 2 (1_P + r(z) + r(z') + m)` replaces the orthogonality of
the Hoeffding projections (not needed for upper bounds).

Main declarations: `ustatRow`, `ustatKer`, `ustat_count_decomp`, `ustat_linear_tail`,
`ustat_degenerate_tail`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- The indicator `1_P(z, z')` of a two-point test (auxiliary; B.6.5). -/
noncomputable def ustatInd (P : Phase → Phase → Prop) (z z' : Phase) : ℝ :=
  Set.indicator {p : Phase × Phase | P p.1 p.2} (fun _ => (1 : ℝ)) (z, z')

/-- The row probability `r(z) = μ{z' : P z z'}` (auxiliary; B.6.5). -/
noncomputable def ustatRow (μ : Measure Phase) (P : Phase → Phase → Prop) (z : Phase) : ℝ :=
  (μ {z' | P z z'}).toReal

/-- The doubly centred kernel `H = 1_P - r(z) - r(z') + m` (auxiliary; B.6.5). -/
noncomputable def ustatKer (μ : Measure Phase) (P : Phase → Phase → Prop) (z z' : Phase) : ℝ :=
  ustatInd P z z' - ustatRow μ P z - ustatRow μ P z' + pairProb μ P

theorem ustatInd_eq (P : Phase → Phase → Prop) (z z' : Phase) [Decidable (P z z')] :
    ustatInd P z z' = if P z z' then 1 else 0 := by
  unfold ustatInd
  by_cases h : P z z'
  · rw [Set.indicator_of_mem (by exact h)]; simp [h]
  · rw [Set.indicator_of_notMem (by exact h)]; simp [h]

theorem ustatInd_nonneg (P : Phase → Phase → Prop) (z z' : Phase) : 0 ≤ ustatInd P z z' := by
  classical
  rw [ustatInd_eq]; split_ifs <;> norm_num

theorem ustatInd_le_one (P : Phase → Phase → Prop) (z z' : Phase) : ustatInd P z z' ≤ 1 := by
  classical
  rw [ustatInd_eq]; split_ifs <;> norm_num

theorem ustatInd_symm {P : Phase → Phase → Prop} (hs : ∀ z z', P z z' ↔ P z' z) (z z' : Phase) :
    ustatInd P z z' = ustatInd P z' z := by
  classical
  rw [ustatInd_eq, ustatInd_eq]
  by_cases h : P z z'
  · simp [h, (hs z z').1 h]
  · have h' : ¬ P z' z := fun h' => h ((hs z' z).1 h')
    simp [h, h']

theorem ustatInd_measurable {P : Phase → Phase → Prop}
    (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) :
    Measurable (Function.uncurry (ustatInd P)) := by
  have : Function.uncurry (ustatInd P) =
      Set.indicator {p : Phase × Phase | P p.1 p.2} (fun _ => (1 : ℝ)) := by
    funext p; rfl
  rw [this]
  exact measurable_const.indicator hS

/-- The pair count as a double sum of indicators (auxiliary; B.6.5). -/
theorem pairTestCount_eq_sum (P : Phase → Phase → Prop) {N : ℕ} (Z : Config N) :
    (pairTestCount P Z : ℝ) = ∑ i, ∑ j ∈ Finset.Ioi i, ustatInd P (Z i) (Z j) := by
  classical
  unfold pairTestCount
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_ofPred, Finset.card_filter, Nat.cast_sum,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.filter_lt_eq_Ioi, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ustatInd_eq]
  by_cases h1 : i < j <;> by_cases h2 : P (Z i) (Z j) <;> simp [h1, h2]

/-- `∑_{i<j} (b_{ij} + b_{ji}) = ∑_i ∑_{j≠i} b_{ij}` (auxiliary; B.6.5). -/
theorem ustat_sum_Ioi_add_swap {N : ℕ} (b : Fin N → Fin N → ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (b i j + b j i) = ∑ i, ∑ j ∈ Finset.univ.erase i, b i j := by
  have hsplit : ∀ i : Fin N, ∑ j ∈ Finset.univ.erase i, b i j =
      ∑ j ∈ Finset.Ioi i, b i j + ∑ j ∈ Finset.Iio i, b i j := by
    intro i
    have e : Finset.univ.erase i = Finset.Ioi i ∪ Finset.Iio i := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_Ioi,
        Finset.mem_Iio]
      constructor
      · intro h
        rcases lt_or_gt_of_ne h with h | h
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · exact ne_of_gt h
        · exact ne_of_lt h
    rw [e, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro j h1 h2
    simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2
    exact lt_asymm h1 h2
  have hswap : ∑ i, ∑ j ∈ Finset.Iio i, b i j = ∑ i, ∑ j ∈ Finset.Ioi i, b j i := by
    rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
    intro i j
    simp
  simp_rw [hsplit, Finset.sum_add_distrib, hswap]

/-- `∑_{i<j} (a_i + a_j + c) = (N - 1) ∑_i a_i + c N (N - 1)/2` (auxiliary; B.6.5). -/
theorem ustat_sum_Ioi_linear {N : ℕ} (hN : 1 ≤ N) (a : Fin N → ℝ) (c : ℝ) :
    ∑ i, ∑ j ∈ Finset.Ioi i, (a i + a j + c) =
      ((N : ℝ) - 1) * ∑ i, a i + (N : ℝ) * (N - 1) / 2 * c := by
  have h := ustat_sum_Ioi_add_swap (fun i _ => a i + c / 2)
  have e1 : ∀ i : Fin N, ∑ j ∈ Finset.Ioi i, (a i + a j + c) =
      ∑ j ∈ Finset.Ioi i, ((a i + c / 2) + (a j + c / 2)) :=
    fun i => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [e1]
  rw [h]
  have hc : ∀ i : Fin N, ∑ _j ∈ Finset.univ.erase i, (a i + c / 2) =
      ((N : ℝ) - 1) * (a i + c / 2) := by
    intro i
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hN, Nat.cast_one]
  simp_rw [hc]
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

/-- **Hoeffding decomposition of the pair count** (rev3 L2115-2116; B.6.5):
`#{i<j : P} - binom(N,2) m = (N - 1) ∑_i (r(Z_i) - m) + ∑_{i<j} H(Z_i, Z_j)`. -/
theorem ustat_count_decomp (μ : Measure Phase) (P : Phase → Phase → Prop) {N : ℕ} (hN : 1 ≤ N)
    (Z : Config N) :
    (pairTestCount P Z : ℝ) - (N : ℝ) * (N - 1) / 2 * pairProb μ P =
      ((N : ℝ) - 1) * ∑ i, (ustatRow μ P (Z i) - pairProb μ P) +
        ∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j) := by
  rw [pairTestCount_eq_sum]
  have e : ∀ i j : Fin N, ustatInd P (Z i) (Z j) =
      ((ustatRow μ P (Z i) - pairProb μ P) + (ustatRow μ P (Z j) - pairProb μ P) + pairProb μ P) +
        ustatKer μ P (Z i) (Z j) := by
    intro i j; unfold ustatKer; ring
  simp_rw [e, Finset.sum_add_distrib (f := fun j => _ + _ + _)]
  have := ustat_sum_Ioi_linear hN (fun i => ustatRow μ P (Z i) - pairProb μ P) (pairProb μ P)
  simp only [Finset.sum_add_distrib] at this ⊢
  linarith

section Facts

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → Prop}

theorem ustatRow_measurable (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) :
    Measurable (ustatRow μ P) :=
  (measurable_measure_prodMk_left hS).ennreal_toReal

omit [IsProbabilityMeasure μ] in
theorem ustatRow_nonneg (z : Phase) : 0 ≤ ustatRow μ P z := ENNReal.toReal_nonneg

theorem ustatRow_le_one (z : Phase) : ustatRow μ P z ≤ 1 := by
  unfold ustatRow
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

omit [IsProbabilityMeasure μ] in
theorem ustatRow_le {ρ : ℝ} (hρ : 0 ≤ ρ) (hrow : ∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ)
    (z : Phase) : ustatRow μ P z ≤ ρ :=
  ENNReal.toReal_le_of_le_ofReal hρ (hrow z)

omit [IsProbabilityMeasure μ] in
theorem ustatRow_eq_integral (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) (z : Phase) :
    ustatRow μ P z = ∫ z', ustatInd P z z' ∂μ := by
  have : (fun z' => ustatInd P z z') = Set.indicator {z' | P z z'} (1 : Phase → ℝ) := by
    funext z'; rfl
  rw [this, integral_indicator_one (s := {z' | P z z'}) (measurable_prodMk_left hS)]
  rfl

theorem integral_ustatRow (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) :
    ∫ z, ustatRow μ P z ∂μ = pairProb μ P := by
  unfold pairProb ustatRow
  rw [Measure.real, Measure.prod_apply hS]
  exact integral_toReal (f := fun z => μ (Prod.mk z ⁻¹' {p : Phase × Phase | P p.1 p.2}))
    (measurable_measure_prodMk_left hS).aemeasurable
    (Filter.Eventually.of_forall fun z => measure_lt_top _ _)

omit [IsProbabilityMeasure μ] in
theorem pairProb_nonneg' : 0 ≤ pairProb μ P := ENNReal.toReal_nonneg

theorem pairProb_le_one' : pairProb μ P ≤ 1 := by
  unfold pairProb
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one)

/-- A bounded measurable real function is integrable for `μ` (auxiliary). -/
theorem ustat_integrable {f : Phase → ℝ} (hf : Measurable f) {B : ℝ} (hB : ∀ z, |f z| ≤ B) :
    Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun z => by simpa using hB z)

theorem ustatKer_measurable (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) :
    Measurable (Function.uncurry (ustatKer μ P)) := by
  have h1 := ustatInd_measurable hS
  have h2 := ustatRow_measurable (μ := μ) hS
  show Measurable (fun p : Phase × Phase =>
    ustatInd P p.1 p.2 - ustatRow μ P p.1 - ustatRow μ P p.2 + pairProb μ P)
  exact ((h1.sub (h2.comp measurable_fst)).sub (h2.comp measurable_snd)).add measurable_const

omit [IsProbabilityMeasure μ] in
theorem ustatKer_symm (hs : ∀ z z', P z z' ↔ P z' z) (z z' : Phase) :
    ustatKer μ P z z' = ustatKer μ P z' z := by
  unfold ustatKer; rw [ustatInd_symm hs]; ring

/-- `|H| ≤ G` and `H² ≤ 2 G` with `G = 1_P + r(z) + r(z') + m` (auxiliary; B.6.5). -/
theorem ustatKer_bounds (z z' : Phase) :
    |ustatKer μ P z z'| ≤ 2 ∧
    |ustatKer μ P z z'| ≤
      ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P ∧
    ustatKer μ P z z' ^ 2 ≤
      2 * (ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) := by
  have a0 := ustatInd_nonneg P z z'
  have a1 := ustatInd_le_one P z z'
  have b0 := ustatRow_nonneg (μ := μ) (P := P) z
  have b1 := ustatRow_le_one (μ := μ) (P := P) z
  have c0 := ustatRow_nonneg (μ := μ) (P := P) z'
  have c1 := ustatRow_le_one (μ := μ) (P := P) z'
  have d0 := pairProb_nonneg' (μ := μ) (P := P)
  have d1 := pairProb_le_one' (μ := μ) (P := P)
  have h1 : |ustatKer μ P z z'| ≤ 2 := by
    unfold ustatKer; rw [abs_le]; constructor <;> linarith
  have h2 : |ustatKer μ P z z'| ≤
      ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P := by
    unfold ustatKer; rw [abs_le]; constructor <;> linarith
  refine ⟨h1, h2, ?_⟩
  rw [← sq_abs]
  have h0 := abs_nonneg (ustatKer μ P z z')
  nlinarith

/-- `∫ G(z, ·) dμ = 2 (r(z) + m)` (auxiliary; B.6.5). -/
theorem ustat_integral_G (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) (z : Phase) :
    ∫ z', (ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) ∂μ =
      2 * (ustatRow μ P z + pairProb μ P) := by
  have hI : Integrable (fun z' => ustatInd P z z') μ :=
    ustat_integrable ((ustatInd_measurable hS).comp (measurable_const.prodMk measurable_id))
      (B := 1) fun z' => by
        rw [abs_of_nonneg (ustatInd_nonneg P z z')]; exact ustatInd_le_one P z z'
  have hR : Integrable (fun z' => ustatRow μ P z') μ :=
    ustat_integrable (ustatRow_measurable hS) (B := 1) fun z' => by
      rw [abs_of_nonneg (ustatRow_nonneg z')]; exact ustatRow_le_one z'
  rw [integral_add (f := fun z' => ustatInd P z z' + ustatRow μ P z + ustatRow μ P z')
      (g := fun _ => pairProb μ P) ((hI.add (integrable_const _)).add hR) (integrable_const _),
    integral_add (f := fun z' => ustatInd P z z' + ustatRow μ P z)
      (g := fun z' => ustatRow μ P z') (hI.add (integrable_const _)) hR,
    integral_add (f := fun z' => ustatInd P z z') (g := fun _ => ustatRow μ P z) hI
      (integrable_const _), ← ustatRow_eq_integral hS, integral_ustatRow hS]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The kernel `H` is centred in the second variable (auxiliary; B.6.5). -/
theorem ustatKer_centred (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) (z : Phase) :
    ∫ z', ustatKer μ P z z' ∂μ = 0 := by
  have hI : Integrable (fun z' => ustatInd P z z') μ :=
    ustat_integrable ((ustatInd_measurable hS).comp (measurable_const.prodMk measurable_id))
      (B := 1) fun z' => by
        rw [abs_of_nonneg (ustatInd_nonneg P z z')]; exact ustatInd_le_one P z z'
  have hR : Integrable (fun z' => ustatRow μ P z') μ :=
    ustat_integrable (ustatRow_measurable hS) (B := 1) fun z' => by
      rw [abs_of_nonneg (ustatRow_nonneg z')]; exact ustatRow_le_one z'
  unfold ustatKer
  rw [integral_add (f := fun z' => ustatInd P z z' - ustatRow μ P z - ustatRow μ P z')
      (g := fun _ => pairProb μ P) ((hI.sub (integrable_const _)).sub hR) (integrable_const _),
    integral_sub (f := fun z' => ustatInd P z z' - ustatRow μ P z)
      (g := fun z' => ustatRow μ P z') (hI.sub (integrable_const _)) hR,
    integral_sub (f := fun z' => ustatInd P z z') (g := fun _ => ustatRow μ P z) hI
      (integrable_const _), ← ustatRow_eq_integral hS, integral_ustatRow hS]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  ring

end Facts

/-- **Linear part** (rev3 L2117-2118, R3.6.5; B.6.5): Bernstein (`bernstein_signed`) for the i.i.d.
centred sum `∑_i (r(Z_i) - m)` with `|r - m| ≤ ρ ≤ (R + 1)/N` and variance `≤ 2 ρ m`. -/
theorem ustat_linear_tail (μ : Measure Phase) [IsProbabilityMeasure μ] {P : Phase → Phase → Prop}
    (hS : MeasurableSet {p : Phase × Phase | P p.1 p.2}) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hrow : ∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ) {N : ℕ} (hN : 1 ≤ N) {R : ℝ}
    (hNR : (N : ℝ) * ρ ≤ R) (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | Real.sqrt (2 * (2 * R * pairProb μ P) * t) + 2 / 3 * ((R + 1) / N) * t ≤
          |∑ i, (ustatRow μ P (Z i) - pairProb μ P)|} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hRm := ustatRow_measurable (μ := μ) hS
  have hm0 : 0 ≤ pairProb μ P := pairProb_nonneg'
  have hmρ : pairProb μ P ≤ ρ := visitRef_pairProb_le hS hρ hrow
  have hR0 : 0 ≤ R := le_trans (by positivity) hNR
  have hρN : ρ ≤ (R + 1) / N := by
    rw [le_div_iff₀ hN0]; nlinarith
  have hb : 0 < (R + 1) / N := by positivity
  have hRi : Integrable (ustatRow μ P) μ :=
    ustat_integrable hRm (B := 1) fun w => by
      rw [abs_of_nonneg (ustatRow_nonneg w)]; exact ustatRow_le_one w
  refine bernstein_signed (Measure.pi fun _ : Fin N => μ)
    (fun i Z => ustatRow μ P (Z i) - pairProb μ P) _ _ hb (by positivity)
    (fun i => (hRm.comp (measurable_pi_apply i)).sub measurable_const)
    (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ w => ustatRow μ P w - pairProb μ P)
      (fun _ => (hRm.sub measurable_const).aemeasurable))
    (fun i => ?_) (fun i => Filter.Eventually.of_forall fun Z => ?_) ?_ t ht
  · rw [integral_pi_eval_real μ i (fun w => ustatRow μ P w - pairProb μ P)
      (hRm.sub measurable_const), integral_sub hRi (integrable_const _), integral_ustatRow hS]
    simp
  · have h1 := ustatRow_nonneg (μ := μ) (P := P) (Z i)
    have h2 := ustatRow_le hρ hrow (Z i)
    rw [abs_le]; constructor <;> linarith
  · have hpt : ∀ w, (ustatRow μ P w - pairProb μ P) ^ 2 ≤
        ρ * (ustatRow μ P w + pairProb μ P) := by
      intro w
      have h1 := ustatRow_nonneg (μ := μ) (P := P) w
      have h2 := ustatRow_le hρ hrow w
      nlinarith
    have hsq : ∀ i : Fin N, ∫ Z, (ustatRow μ P (Z i) - pairProb μ P) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) = ∫ w, (ustatRow μ P w - pairProb μ P) ^ 2 ∂μ :=
      fun i => integral_pi_eval_real μ i (fun w => (ustatRow μ P w - pairProb μ P) ^ 2)
        ((hRm.sub measurable_const).pow_const 2)
    simp_rw [hsq]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hI : ∫ w, (ustatRow μ P w - pairProb μ P) ^ 2 ∂μ ≤ ρ * (2 * pairProb μ P) := by
      calc ∫ w, (ustatRow μ P w - pairProb μ P) ^ 2 ∂μ
          ≤ ∫ w, ρ * (ustatRow μ P w + pairProb μ P) ∂μ :=
            integral_mono_of_nonneg (Filter.Eventually.of_forall fun w => sq_nonneg _)
              ((hRi.add (integrable_const _)).const_mul ρ) (Filter.Eventually.of_forall hpt)
        _ = ρ * (2 * pairProb μ P) := by
            rw [integral_const_mul, integral_add hRi (integrable_const _), integral_ustatRow hS]
            simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
            ring
    calc (N : ℝ) * ∫ w, (ustatRow μ P w - pairProb μ P) ^ 2 ∂μ
        ≤ (N : ℝ) * (ρ * (2 * pairProb μ P)) := by gcongr
      _ = 2 * ((N : ℝ) * ρ) * pairProb μ P := by ring
      _ ≤ 2 * R * pairProb μ P := by gcongr

/-- **Degenerate part** (rev3 L2115-2117, R3.6.5; B.6.5): `eq:glz` and Markov (`glz_tail`) for the
doubly centred kernel, with `‖H‖₂ ≤ √(8m)`, `‖H‖_op ≤ 4ρ` (Schur), `‖H‖_row ≤ √(8ρ)`,
`‖H‖_∞ ≤ 2`. -/
theorem ustat_degenerate_tail : ∃ Cg : ℝ, 0 < Cg ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ]
    (P : Phase → Phase → Prop), MeasurableSet {p : Phase × Phase | P p.1 p.2} →
    (∀ z z', P z z' ↔ P z' z) → ∀ ρ : ℝ, 0 ≤ ρ → (∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ) →
    ∀ N : ℕ, 1 ≤ N → ∀ q : ℝ, 2 ≤ q → ∀ u : ℝ, 0 < u →
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)|} ≤
      ENNReal.ofReal ((Cg * (Real.sqrt q * Real.sqrt (8 * pairProb μ P) + q * (4 * ρ) +
        q ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ) + q ^ 2 / N * 2) / u) ^ q) := by
  obtain ⟨Cg, hCg, hG⟩ := glz_tail
  refine ⟨Cg, hCg, fun μ _ P hS hs ρ hρ hrow N hN q hq u hu => ?_⟩
  have hm0 : 0 ≤ pairProb μ P := pairProb_nonneg'
  have hmρ : pairProb μ P ≤ ρ := visitRef_pairProb_le hS hρ hrow
  have hHm := ustatKer_measurable (μ := μ) hS
  have hRm := ustatRow_measurable (μ := μ) hS
  have hb := fun z z' => ustatKer_bounds (μ := μ) (P := P) z z'
  have hGm : ∀ z, Measurable (fun z' =>
      ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) := fun z =>
    ((((ustatInd_measurable hS).comp (measurable_const.prodMk measurable_id)).add
      measurable_const).add hRm).add measurable_const
  have hGi : ∀ z, Integrable (fun z' =>
      ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) μ := fun z =>
    ustat_integrable (hGm z) (B := 4) fun z' => by
      have := ustatInd_nonneg P z z'; have := ustatInd_le_one P z z'
      have := ustatRow_nonneg (μ := μ) (P := P) z; have := ustatRow_le_one (μ := μ) (P := P) z
      have := ustatRow_nonneg (μ := μ) (P := P) z'
      have := ustatRow_le_one (μ := μ) (P := P) z'
      have := pairProb_le_one' (μ := μ) (P := P)
      rw [abs_le]; constructor <;> linarith
  have hrowm : ∀ z, Measurable (fun z' => ustatKer μ P z z') := fun z =>
    hHm.comp (measurable_const.prodMk measurable_id)
  have hrowabs : ∀ z, ∫ z', |ustatKer μ P z z'| ∂μ ≤ 4 * ρ := by
    intro z
    have hr := ustatRow_le hρ hrow z
    calc ∫ z', |ustatKer μ P z z'| ∂μ
        ≤ ∫ z', (ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) (hGi z)
            (Filter.Eventually.of_forall fun z' => (hb z z').2.1)
      _ = 2 * (ustatRow μ P z + pairProb μ P) := ustat_integral_G hS z
      _ ≤ 4 * ρ := by linarith
  have hcolabs : ∀ z', ∫ z, |ustatKer μ P z z'| ∂μ ≤ 4 * ρ := by
    intro z'
    simp_rw [ustatKer_symm (μ := μ) hs _ z']
    exact hrowabs z'
  have hsqG : ∀ z, ∫ z', ustatKer μ P z z' ^ 2 ∂μ ≤ 4 * (ustatRow μ P z + pairProb μ P) := by
    intro z
    calc ∫ z', ustatKer μ P z z' ^ 2 ∂μ
        ≤ ∫ z', 2 * (ustatInd P z z' + ustatRow μ P z + ustatRow μ P z' + pairProb μ P) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
            ((hGi z).const_mul 2) (Filter.Eventually.of_forall fun z' => (hb z z').2.2)
      _ = 4 * (ustatRow μ P z + pairProb μ P) := by
          rw [integral_const_mul, ustat_integral_G hS z]; ring
  have hrowsq : ∀ z, ∫ z', ustatKer μ P z z' ^ 2 ∂μ ≤ 8 * ρ := by
    intro z
    have hr := ustatRow_le hρ hrow z
    linarith [hsqG z]
  obtain ⟨-, hop, hrn, hsup⟩ := glz_norms_of_bounds μ (ustatKer μ P) hHm (by positivity)
    hrowabs hcolabs hrowsq (fun z z' => (hb z z').1)
  have h2 : HNorm2 μ (ustatKer μ P) ≤ ENNReal.ofReal (Real.sqrt (8 * pairProb μ P)) := by
    unfold HNorm2
    have hmeas2 : Measurable (fun p : Phase × Phase => ustatKer μ P p.1 p.2) := hHm
    refine eLpNorm_two_le_of_integral_sq_le hmeas2.aestronglyMeasurable (B := 2)
      (fun x => (hb x.1 x.2).1) ?_
    have hint : Integrable (fun p : Phase × Phase => ustatKer μ P p.1 p.2 ^ 2) (μ.prod μ) :=
      Integrable.of_bound (hmeas2.pow_const 2).aestronglyMeasurable (2 ^ 2)
        (Filter.Eventually.of_forall fun x => by
          rw [Real.norm_eq_abs, abs_pow]
          exact pow_le_pow_left₀ (abs_nonneg _) (hb x.1 x.2).1 2)
    have hRi : Integrable (ustatRow μ P) μ :=
      ustat_integrable hRm (B := 1) fun w => by
        rw [abs_of_nonneg (ustatRow_nonneg w)]; exact ustatRow_le_one w
    rw [integral_prod _ hint]
    calc ∫ z, ∫ z', ustatKer μ P z z' ^ 2 ∂μ ∂μ
        ≤ ∫ z, 4 * (ustatRow μ P z + pairProb μ P) ∂μ :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun z =>
            integral_nonneg fun _ => sq_nonneg _)
            ((hRi.add (integrable_const _)).const_mul 4) (Filter.Eventually.of_forall hsqG)
      _ = 8 * pairProb μ P := by
          rw [integral_const_mul, integral_add hRi (integrable_const _), integral_ustatRow hS]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          ring
  exact hG μ (ustatKer μ P) hHm (fun z z' => ustatKer_symm hs z z') (ustatKer_centred hS)
    (Real.sqrt_nonneg _) (by positivity) (Real.sqrt_nonneg _) (by norm_num) h2 hop hrn hsup
    N hN q hq u hu

/-- Arithmetic of the linear threshold (auxiliary; B.6.5):
`(N - 1) (√(2 (2 R m) K p) + (2/3) ((R + 1)/N) K p) ≤ C₁ (N √(p m) + p²)`. -/
theorem ustat_arith_linear {N R m K p : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R) (hK : 0 ≤ K)
    (hp : 1 ≤ p) :
    (N - 1) * (Real.sqrt (2 * (2 * R * m) * (K * p)) + 2 / 3 * ((R + 1) / N) * (K * p)) ≤
      (2 * Real.sqrt (R * K) + 2 / 3 * (R + 1) * K) * (N * Real.sqrt (p * m) + p ^ 2) := by
  have hN0 : 0 < N := by linarith
  have e1 : Real.sqrt (2 * (2 * R * m) * (K * p)) = 2 * Real.sqrt (R * K) * Real.sqrt (p * m) := by
    rw [show 2 * (2 * R * m) * (K * p) = 2 ^ 2 * ((R * K) * (p * m)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
      Real.sqrt_mul (by positivity)]
    ring
  rw [e1]
  have hs1 : 0 ≤ Real.sqrt (R * K) := Real.sqrt_nonneg _
  have hs2 : 0 ≤ Real.sqrt (p * m) := Real.sqrt_nonneg _
  have h1 : (N - 1) * (2 * Real.sqrt (R * K) * Real.sqrt (p * m)) ≤
      2 * Real.sqrt (R * K) * (N * Real.sqrt (p * m)) := by nlinarith [mul_nonneg hs1 hs2]
  have h2 : (N - 1) * (2 / 3 * ((R + 1) / N) * (K * p)) ≤ 2 / 3 * (R + 1) * K * p ^ 2 := by
    have h3 : (N - 1) * ((R + 1) / N) ≤ R + 1 := by
      rw [mul_div_assoc', div_le_iff₀ hN0]; nlinarith
    have hp2 : p ≤ p ^ 2 := by nlinarith
    calc (N - 1) * (2 / 3 * ((R + 1) / N) * (K * p))
        = 2 / 3 * K * p * ((N - 1) * ((R + 1) / N)) := by ring
      _ ≤ 2 / 3 * K * p * (R + 1) := by gcongr
      _ = 2 / 3 * (R + 1) * K * p := by ring
      _ ≤ 2 / 3 * (R + 1) * K * p ^ 2 := by gcongr
  have h4 : 0 ≤ 2 * Real.sqrt (R * K) * p ^ 2 := by positivity
  have h5 : 0 ≤ 2 / 3 * (R + 1) * K * (N * Real.sqrt (p * m)) := by positivity
  nlinarith

/-- Arithmetic of the degenerate threshold (auxiliary; B.6.5): with `q = K p`,
`N (√q √(8m) + 4 q ρ + q^{3/2} N^{-1/2} √(8ρ) + 2 q²/N) ≤ C₂' (N √(p m) + p²)`. -/
theorem ustat_arith_degenerate {N R m ρ K p : ℝ} (hN : 1 ≤ N) (hR : 0 ≤ R) (hNR : N * ρ ≤ R) (hK : 1 ≤ K) (hp : 1 ≤ p) :
    N * (Real.sqrt (K * p) * Real.sqrt (8 * m) + K * p * (4 * ρ) +
        (K * p) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ) + (K * p) ^ 2 / N * 2) ≤
      (Real.sqrt (8 * K) + 4 * K * R + Real.sqrt (8 * R) * K ^ 2 + 2 * K ^ 2) *
        (N * Real.sqrt (p * m) + p ^ 2) := by
  have hN0 : 0 < N := by linarith
  have hq1 : 1 ≤ K * p := by nlinarith
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have e1 : Real.sqrt (K * p) * Real.sqrt (8 * m) = Real.sqrt (8 * K) * Real.sqrt (p * m) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; ring
  have hsN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsN0 : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have e3 : N * ((K * p) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ)) =
      (K * p) ^ (3 / 2 : ℝ) * Real.sqrt (8 * (N * ρ)) := by
    rw [show 8 * (N * ρ) = N * (8 * ρ) by ring, Real.sqrt_mul hN0.le]
    field_simp
    rw [hsN]
  have h3 : (K * p) ^ (3 / 2 : ℝ) * Real.sqrt (8 * (N * ρ)) ≤ Real.sqrt (8 * R) * K ^ 2 * p ^ 2 := by
    have hq32 : (K * p) ^ (3 / 2 : ℝ) ≤ (K * p) ^ 2 := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le hq1 (by norm_num)
    have hsq : Real.sqrt (8 * (N * ρ)) ≤ Real.sqrt (8 * R) := Real.sqrt_le_sqrt (by linarith)
    calc (K * p) ^ (3 / 2 : ℝ) * Real.sqrt (8 * (N * ρ))
        ≤ (K * p) ^ 2 * Real.sqrt (8 * R) := by
          gcongr
      _ = Real.sqrt (8 * R) * K ^ 2 * p ^ 2 := by ring
  have h2 : N * (K * p * (4 * ρ)) ≤ 4 * K * R * p ^ 2 := by
    calc N * (K * p * (4 * ρ)) = 4 * K * p * (N * ρ) := by ring
      _ ≤ 4 * K * p * R := by gcongr
      _ = 4 * K * R * p := by ring
      _ ≤ 4 * K * R * p ^ 2 := by gcongr
  have h4 : N * ((K * p) ^ 2 / N * 2) = 2 * K ^ 2 * p ^ 2 := by
    field_simp
  have hexp : N * (Real.sqrt (K * p) * Real.sqrt (8 * m) + K * p * (4 * ρ) +
        (K * p) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ) + (K * p) ^ 2 / N * 2) =
      Real.sqrt (8 * K) * (N * Real.sqrt (p * m)) + N * (K * p * (4 * ρ)) +
        N * ((K * p) ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ)) +
        N * ((K * p) ^ 2 / N * 2) := by
    rw [e1]; ring
  rw [hexp, e3, h4]
  have hs8 : 0 ≤ Real.sqrt (8 * K) := Real.sqrt_nonneg _
  have hs8R : 0 ≤ Real.sqrt (8 * R) := Real.sqrt_nonneg _
  have hX : 0 ≤ N * Real.sqrt (p * m) := by positivity
  have hK0 : 0 ≤ K := by linarith
  have hA : 0 ≤ (4 * K * R + Real.sqrt (8 * R) * K ^ 2 + 2 * K ^ 2) * (N * Real.sqrt (p * m)) := by
    positivity
  have hB : 0 ≤ Real.sqrt (8 * K) * p ^ 2 := by positivity
  nlinarith

/-- **U-statistic concentration of a pair count** (rev3 L2113-2121, R3.6.5; B.6.5): the statement
of `pair_ustat_concentration`, proved from the Hoeffding decomposition `ustat_count_decomp`, the
linear tail `ustat_linear_tail` (Bernstein) and the degenerate tail `ustat_degenerate_tail`
(`eq:glz` + Markov at `q = (A + 2) p`), with `3 e^{-(A+2) p} ≤ e^{-A p}` for `p ≥ 1`. -/
theorem ustat_concentration (A R : ℝ) (hA : 1 ≤ A) (hR : 0 ≤ R) : ∃ C : ℝ,
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (P : Phase → Phase → Prop),
    MeasurableSet {p : Phase × Phase | P p.1 p.2} → (∀ z z', P z z' ↔ P z' z) →
    ∀ ρ : ℝ, 0 ≤ ρ → (∀ z, μ {z' | P z z'} ≤ ENNReal.ofReal ρ) →
    ∀ N : ℕ, 2 ≤ N → ∀ p : ℝ, 1 ≤ p → p ≤ N → (N : ℝ) * ρ ≤ R →
      Measure.pi (fun _ : Fin N => μ)
          {Z | C * (N * Real.sqrt (p * pairProb μ P) + p ^ 2) <
            |(pairTestCount P Z : ℝ) - (N : ℝ) * (N - 1) / 2 * pairProb μ P|} ≤
        ENNReal.ofReal (Real.exp (-(A * p))) := by
  obtain ⟨Cg, hCg, hG⟩ := ustat_degenerate_tail
  set K : ℝ := A + 2 with hK
  have hK1 : 1 ≤ K := by linarith
  set C₁ : ℝ := 2 * Real.sqrt (R * K) + 2 / 3 * (R + 1) * K with hC₁
  set C₂ : ℝ := Real.exp 1 * Cg *
    (Real.sqrt (8 * K) + 4 * K * R + Real.sqrt (8 * R) * K ^ 2 + 2 * K ^ 2) with hC₂
  refine ⟨C₁ + C₂, fun μ _ P hS hs ρ hρ hrow N hN p hp hpN hNR => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set m := pairProb μ P with hm
  have hm0 : 0 ≤ m := pairProb_nonneg'
  set X : ℝ := N * Real.sqrt (p * m) + p ^ 2 with hX
  set t : ℝ := K * p with ht
  have ht2 : 2 ≤ t := by nlinarith
  set Lin : ℝ := Real.sqrt (2 * (2 * R * m) * t) + 2 / 3 * ((R + 1) / N) * t with hLin
  set E : ℝ := Real.sqrt t * Real.sqrt (8 * m) + t * (4 * ρ) +
    t ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ) + t ^ 2 / N * 2 with hE
  have hE0 : 0 < E := by
    have : 0 < t ^ 2 / N * 2 := by positivity
    have : 0 ≤ t ^ (3 / 2 : ℝ) / Real.sqrt N * Real.sqrt (8 * ρ) := by positivity
    have : 0 ≤ Real.sqrt t * Real.sqrt (8 * m) := by positivity
    have : 0 ≤ t * (4 * ρ) := by positivity
    linarith
  set u : ℝ := Real.exp 1 * Cg * E with hu
  have hu0 : 0 < u := by positivity
  have hA1 : ((N : ℝ) - 1) * Lin ≤ C₁ * X := ustat_arith_linear (m := m) hNr hR (by linarith) hp
  have hA2 : (N : ℝ) * u ≤ C₂ * X := by
    have h := ustat_arith_degenerate (m := m) hNr hR hNR hK1 hp
    have he : 0 ≤ Real.exp 1 * Cg := by positivity
    calc (N : ℝ) * u = Real.exp 1 * Cg * (N * E) := by rw [hu]; ring
      _ ≤ Real.exp 1 * Cg * ((Real.sqrt (8 * K) + 4 * K * R + Real.sqrt (8 * R) * K ^ 2 +
            2 * K ^ 2) * X) := by gcongr
      _ = C₂ * X := by rw [hC₂]; ring
  -- the inclusion
  have hsub : {Z : Config N | (C₁ + C₂) * X <
      |(pairTestCount P Z : ℝ) - (N : ℝ) * (N - 1) / 2 * m|} ⊆
      {Z | Lin ≤ |∑ i, (ustatRow μ P (Z i) - m)|} ∪
      {Z | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)|} := by
    intro Z hZ
    simp only [Set.mem_ofPred_eq] at hZ
    rw [ustat_count_decomp μ P hN1 Z] at hZ
    by_contra hc
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_le] at hc
    obtain ⟨hc1, hc2⟩ := hc
    have hN1' : 0 ≤ (N : ℝ) - 1 := by linarith
    have hb1 : ((N : ℝ) - 1) * |∑ i, (ustatRow μ P (Z i) - m)| ≤ C₁ * X :=
      le_trans (mul_le_mul_of_nonneg_left hc1.le hN1') hA1
    have hb2 : |∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)| < C₂ * X := by
      have e : |∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)| =
          (N : ℝ) * |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)| := by
        rw [abs_mul, abs_inv, abs_of_pos hN0, ← mul_assoc, mul_inv_cancel₀ hN0.ne', one_mul]
      rw [e]
      exact lt_of_lt_of_le (mul_lt_mul_of_pos_left hc2 hN0) hA2
    have htri := abs_add_le (((N : ℝ) - 1) * ∑ i, (ustatRow μ P (Z i) - m))
      (∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j))
    rw [abs_mul, abs_of_nonneg hN1'] at htri
    linarith
  have hlin := ustat_linear_tail μ hS hρ hrow hN1 hNR t (by linarith)
  have hdeg := hG μ P hS hs ρ hρ hrow N hN1 t ht2 u hu0
  have hratio : Cg * E / u = Real.exp (-1) := by
    rw [hu, Real.exp_neg]; field_simp
  rw [hratio, ← Real.exp_mul] at hdeg
  have hexp : Real.exp (-1 * t) = Real.exp (-t) := by ring_nf
  rw [hexp] at hdeg
  calc Measure.pi (fun _ : Fin N => μ) _
      ≤ Measure.pi (fun _ : Fin N => μ) ({Z | Lin ≤ |∑ i, (ustatRow μ P (Z i) - m)|} ∪
        {Z | u ≤ |(N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, ustatKer μ P (Z i) (Z j)|}) :=
        measure_mono hsub
    _ ≤ _ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (2 * Real.exp (-t)) + ENNReal.ofReal (Real.exp (-t)) := add_le_add hlin hdeg
    _ = ENNReal.ofReal (3 * Real.exp (-t)) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf
    _ ≤ ENNReal.ofReal (Real.exp (-(A * p))) := by
        apply ENNReal.ofReal_le_ofReal
        have h3 : (3 : ℝ) ≤ Real.exp (2 * p) := by
          have := Real.add_one_le_exp (2 * p); linarith
        have e : Real.exp (-t) = Real.exp (-(A * p)) * Real.exp (-(2 * p)) := by
          rw [← Real.exp_add, ht, hK]; ring_nf
        rw [e]
        have h4 : 3 * Real.exp (-(2 * p)) ≤ 1 := by
          rw [Real.exp_neg]
          rw [mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        have h5 := Real.exp_pos (-(A * p))
        nlinarith

end CoulombCutoff
