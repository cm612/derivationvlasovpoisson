module

public import CoulombCutoff.Long.S5Paths.Group
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S2Log.Defs
public import CoulombCutoff.Long.S1Intro.Defs

/-!
# rev3 §5.2: auxiliary facts for the fixed-time far field (node B.5.2)

Auxiliary lemmas for `far_field_prob` (rev3 L1590-1598): the union of the conditional vector
Bernstein bounds over the labels, the Cauchy-Schwarz bound `|∫ a|² ≤ ∫ |a|²` on a probability
space, the reduction of the integral of a function of the position against `μ_t = g_t dz` to the
spatial density, and the elementary numerics `6 N e^{-2𝒫} ≤ e^{-𝒫}` for large `N`.

Main declarations: `row_union_vector`, `sq_norm_integral_le`, `integral_vlasov_fst`,
`exists_union_numerics`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Union over the labels of the conditional Bernstein bound for vector rows. -/
theorem row_union_vector {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (Y : α → α → Pos) (hY : Measurable (Function.uncurry Y))
    (b v : ℝ) (hb : 0 < b) (hv : 0 ≤ v)
    (hcent : ∀ z (j : Fin 3), ∫ z', (Y z z') j ∂μ = 0)
    (hbd : ∀ z z' (j : Fin 3), |(Y z z') j| ≤ b)
    (hvar : ∀ z, ∫ z', ‖Y z z'‖ ^ 2 ∂μ ≤ v) (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} ≤
      ENNReal.ofReal (6 * N * Real.exp (-t)) := by
  have hrow : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
      {Z | Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} ≤
      ENNReal.ofReal (6 * Real.exp (-t)) := by
    intro i
    have h := row_bernstein_signed_vector μ i (Finset.univ.erase i) (Finset.notMem_erase i _)
      Y hY b v hb hv hcent hbd hvar t ht
    simpa [Finset.card_erase_of_mem, Finset.mem_univ] using h
  have hset : {Z : Fin N → α | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} =
      ⋃ i ∈ (Finset.univ : Finset (Fin N)), {Z | Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * v) * t) +
          2 / 3 * b * t) ≤ ‖∑ k ∈ Finset.univ.erase i, Y (Z i) (Z k)‖} := by
    ext Z; simp
  rw [hset]
  refine (measure_biUnion_finset_le _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => hrow i).trans ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply le_of_eq; congr 1; ring

/-- `‖∫ a‖² ≤ ∫ ‖a‖²` on a probability space (`a` bounded and measurable). -/
theorem sq_norm_integral_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (a : α → Pos) (ha : Measurable a) {B : ℝ}
    (hB : ∀ z, ‖a z‖ ≤ B) :
    ‖∫ z, a z ∂μ‖ ^ 2 ≤ ∫ z, ‖a z‖ ^ 2 ∂μ := by
  have hint : Integrable (fun z => ‖a z‖) μ :=
    Integrable.of_bound ha.norm.aestronglyMeasurable B (Filter.Eventually.of_forall fun z => by
      simpa using hB z)
  have hint2 : Integrable (fun z => ‖a z‖ ^ 2) μ :=
    Integrable.of_bound (ha.norm.pow_const 2).aestronglyMeasurable (B ^ 2)
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hB z) 2)
  have h1 : ‖∫ z, a z ∂μ‖ ≤ ∫ z, ‖a z‖ ∂μ := norm_integral_le_integral_norm _
  have h2 : (∫ z, ‖a z‖ ∂μ) ^ 2 ≤ ∫ z, ‖a z‖ ^ 2 ∂μ := by
    have := (convexOn_pow 2).map_integral_le (μ := μ) (g := fun x : ℝ => x ^ 2) (f := fun z => ‖a z‖)
      (continuous_pow 2).continuousOn isClosed_Ici
      (Filter.Eventually.of_forall fun z => Set.mem_Ici.2 (norm_nonneg _)) hint hint2
    simpa using this
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans h2

/-- Integrals of bounded functions of the position against `μ_t = g_t dz` reduce to the spatial
density: `∫ G(z.1) dμ_t = ∫ ρ_t(y) • G(y) dy`. -/
theorem integral_vlasov_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {g : ℝ → Phase → ℝ} {t : ℝ} (hnn : ∀ z, 0 ≤ g t z) (hint : Integrable (g t))
    (G : Pos → E) (hG : StronglyMeasurable G) {B : ℝ} (hB : ∀ x, ‖G x‖ ≤ B) :
    ∫ z, G z.1 ∂(vlasovMeasure g t) = ∫ y, spatialDensity g t y • G y := by
  unfold vlasovMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀ (f := fun z => ENNReal.ofReal (g t z))
    (ENNReal.measurable_ofReal.comp_aemeasurable hint.aemeasurable)
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hnn _)]
  have hGm : StronglyMeasurable (fun z : Phase => G z.1) := hG.comp_measurable measurable_fst
  have hI : Integrable (fun z : Phase => g t z • G z.1) :=
    hint.smul_of_top_left (memLp_top_of_bound hGm.aestronglyMeasurable B
      (Filter.Eventually.of_forall fun z => hB _))
  rw [Measure.volume_eq_prod, integral_prod _ (by simpa [Measure.volume_eq_prod] using hI)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [spatialDensity]
  rw [integral_smul_const]

/-- For `r > 0` and large `N`: `6 N e^{-2 L^{r}} ≤ e^{-L^{r}}`, `L = N^{1/42}` (the union bound over
the labels at `t = 2𝒫`). -/
theorem exists_union_numerics {r : ℝ} (hr : 0 < r) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 6 * (N : ℝ) * Real.exp (-(2 * lScale N ^ r)) ≤
      Real.exp (-(lScale N ^ r)) := by
  set e : ℝ := r / 42 with he
  have he0 : 0 < e := by positivity
  have hP : ∀ N : ℕ, lScale N ^ r = (N : ℝ) ^ e := by
    intro N
    unfold lScale
    rw [← Real.rpow_mul (by positivity), he]; congr 1; ring
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ 1 / 2 * ‖x ^ e‖ :=
    (isLittleO_log_rpow_atTop he0).def (by norm_num)
  have h2 : ∀ᶠ x : ℝ in Filter.atTop, 2 * Real.log 6 ≤ x ^ e :=
    (tendsto_rpow_atTop he0).eventually_ge_atTop _
  have h3 : ∀ᶠ x : ℝ in Filter.atTop, 1 ≤ x := Filter.eventually_ge_atTop 1
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 (h1.and (h2.and h3))
  refine ⟨⌈X⌉₊, fun N hN => ?_⟩
  have hNX : X ≤ (N : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hN)
  obtain ⟨a1, a2, a3⟩ := hX N hNX
  have hN0 : (0 : ℝ) < N := by linarith
  have hx0 : 0 ≤ (N : ℝ) ^ e := Real.rpow_nonneg hN0.le _
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hx0] at a1
  have hlog : Real.log (6 * (N : ℝ)) ≤ (N : ℝ) ^ e := by
    rw [Real.log_mul (by norm_num) hN0.ne']
    linarith [le_abs_self (Real.log (N : ℝ))]
  rw [hP]
  have : 6 * (N : ℝ) ≤ Real.exp ((N : ℝ) ^ e) := by
    calc 6 * (N : ℝ) = Real.exp (Real.log (6 * N)) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.2 hlog
  calc 6 * (N : ℝ) * Real.exp (-(2 * (N : ℝ) ^ e)) ≤ Real.exp ((N : ℝ) ^ e) *
        Real.exp (-(2 * (N : ℝ) ^ e)) := by gcongr
    _ = Real.exp (-((N : ℝ) ^ e)) := by rw [← Real.exp_add]; congr 1; ring

/-- The centred row kernel `Y(z, z') = N⁻¹ (F(x - x') - m(x))`, `m(x) = ∫ F(x - x') dμ`. -/
noncomputable def centredRow (μ : Measure Phase) (F : Pos → Pos) (N : ℕ) (z z' : Phase) : Pos :=
  (N : ℝ)⁻¹ • (F (z.1 - z'.1) - ∫ w : Phase, F (z.1 - w.1) ∂μ)

/-- Pointwise bound on `centredRow`. -/
theorem centredRow_norm_le (μ : Measure Phase) [IsProbabilityMeasure μ] (F : Pos → Pos) {A1 : ℝ}
    (hFb : ∀ x, ‖F x‖ ≤ A1) (N : ℕ) (z z' : Phase) :
    ‖centredRow μ F N z z'‖ ≤ 2 * A1 / N := by
  have hm : ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖ ≤ A1 := by
    have := norm_integral_le_of_norm_le_const (μ := μ) (f := fun w : Phase => F (z.1 - w.1))
      (C := A1) (Filter.Eventually.of_forall fun w => hFb _)
    simpa using this
  unfold centredRow
  rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast]
  have := (norm_sub_le _ _).trans (add_le_add (hFb (z.1 - z'.1)) hm)
  calc (N : ℝ)⁻¹ * ‖F (z.1 - z'.1) - ∫ w : Phase, F (z.1 - w.1) ∂μ‖ ≤ (N : ℝ)⁻¹ * (A1 + A1) := by
        gcongr
    _ = 2 * A1 / N := by ring

/-- Joint measurability of `centredRow`. -/
theorem centredRow_measurable (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Pos → Pos}
    (hF : Continuous F) (N : ℕ) : Measurable (Function.uncurry (centredRow μ F N)) := by
  have hFm : StronglyMeasurable (fun p : Pos × Phase => F (p.1 - p.2.1)) :=
    (hF.comp (continuous_fst.sub (continuous_fst.comp continuous_snd))).stronglyMeasurable
  have hmmeas : Measurable (fun x : Pos => ∫ w : Phase, F (x - w.1) ∂μ) :=
    (hFm.integral_prod_right' (ν := μ)).measurable
  have h1 : Measurable (fun p : Phase × Phase => F (p.1.1 - p.2.1)) :=
    (hF.comp ((continuous_fst.comp continuous_fst).sub
      (continuous_fst.comp continuous_snd))).measurable
  have h2 : Measurable (fun p : Phase × Phase => ∫ w : Phase, F (p.1.1 - w.1) ∂μ) :=
    hmmeas.comp (measurable_fst.fst)
  exact (h1.sub h2).const_smul (N : ℝ)⁻¹

/-- `centredRow` is centred in the second variable. -/
theorem centredRow_centred (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Pos → Pos}
    (hF : Continuous F) {A1 : ℝ} (hFb : ∀ x, ‖F x‖ ≤ A1) (N : ℕ) (z : Phase) (j : Fin 3) :
    ∫ z', (centredRow μ F N z z') j ∂μ = 0 := by
  have hint_a : Integrable (fun z' : Phase => F (z.1 - z'.1)) μ :=
    Integrable.of_bound ((hF.comp (continuous_const.sub continuous_fst)).aestronglyMeasurable) A1
      (Filter.Eventually.of_forall fun z' => hFb _)
  have hYm : Measurable (fun z' => centredRow μ F N z z') :=
    (centredRow_measurable μ hF N).of_uncurry_left
  have hYint : Integrable (fun z' => centredRow μ F N z z') μ :=
    Integrable.of_bound hYm.aestronglyMeasurable (2 * A1 / N)
      (Filter.Eventually.of_forall fun z' => centredRow_norm_le μ F hFb N z z')
  have hv : ∫ z', centredRow μ F N z z' ∂μ = 0 := by
    unfold centredRow
    rw [integral_smul, integral_sub hint_a (integrable_const _), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul, sub_self, smul_zero]
  have h2 : ∫ z', (centredRow μ F N z z') j ∂μ = (∫ z', centredRow μ F N z z' ∂μ) j :=
    (EuclideanSpace.proj (𝕜 := ℝ) j).integral_comp_comm hYint
  rw [h2, hv]
  rfl

/-- Second moment of `centredRow`. -/
theorem centredRow_var (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Pos → Pos}
    (hF : Continuous F) {A1 A2 : ℝ} (hFb : ∀ x, ‖F x‖ ≤ A1)
    (hsec : ∀ x, ∫ z' : Phase, ‖F (x - z'.1)‖ ^ 2 ∂μ ≤ A2) {N : ℕ} (hN : 0 < N) (z : Phase) :
    ∫ z', ‖centredRow μ F N z z'‖ ^ 2 ∂μ ≤ 4 * A2 / (N : ℝ) ^ 2 := by
  have hFa : Measurable (fun z' : Phase => F (z.1 - z'.1)) :=
    (hF.comp (continuous_const.sub continuous_fst)).measurable
  have hmz : ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖ ^ 2 ≤ A2 :=
    (sq_norm_integral_le μ (fun w : Phase => F (z.1 - w.1)) hFa (B := A1) (fun w => hFb _)).trans
      (hsec z.1)
  have hbd2 : ∀ z', ‖centredRow μ F N z z'‖ ^ 2 ≤ (N : ℝ)⁻¹ ^ 2 *
      (2 * ‖F (z.1 - z'.1)‖ ^ 2 + 2 * ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖ ^ 2) := by
    intro z'
    unfold centredRow
    rw [norm_smul, Real.norm_eq_abs, abs_inv, Nat.abs_cast, mul_pow]
    gcongr
    have := norm_sub_le (F (z.1 - z'.1)) (∫ w : Phase, F (z.1 - w.1) ∂μ)
    nlinarith [norm_nonneg (F (z.1 - z'.1)), norm_nonneg (∫ w : Phase, F (z.1 - w.1) ∂μ),
      sq_nonneg (‖F (z.1 - z'.1)‖ - ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖),
      norm_nonneg (F (z.1 - z'.1) - ∫ w : Phase, F (z.1 - w.1) ∂μ)]
  have hi1 : Integrable (fun z' : Phase => ‖F (z.1 - z'.1)‖ ^ 2) μ :=
    Integrable.of_bound (hFa.norm.pow_const 2).aestronglyMeasurable (A1 ^ 2)
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hFb _) 2)
  have hYm : Measurable (fun z' => centredRow μ F N z z') :=
    (centredRow_measurable μ hF N).of_uncurry_left
  have hi2 : Integrable (fun z' : Phase => ‖centredRow μ F N z z'‖ ^ 2) μ :=
    Integrable.of_bound ((hYm.norm.pow_const 2).aestronglyMeasurable) ((2 * A1 / N) ^ 2)
      (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (centredRow_norm_le μ F hFb N z z') 2)
  calc ∫ z', ‖centredRow μ F N z z'‖ ^ 2 ∂μ
      ≤ ∫ z', (N : ℝ)⁻¹ ^ 2 * (2 * ‖F (z.1 - z'.1)‖ ^ 2 +
          2 * ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖ ^ 2) ∂μ :=
        integral_mono hi2 ((hi1.const_mul 2 |>.add (integrable_const _)).const_mul _) hbd2
    _ = (N : ℝ)⁻¹ ^ 2 * (2 * ∫ z', ‖F (z.1 - z'.1)‖ ^ 2 ∂μ +
          2 * ‖∫ w : Phase, F (z.1 - w.1) ∂μ‖ ^ 2) := by
        rw [integral_const_mul, integral_add (hi1.const_mul 2) (integrable_const _),
          integral_const_mul, integral_const]
        simp
    _ ≤ (N : ℝ)⁻¹ ^ 2 * (2 * A2 + 2 * A2) := by
        gcongr
        · exact hsec z.1
    _ = 4 * A2 / (N : ℝ) ^ 2 := by field_simp; ring


/-- Union bound over the labels for the centred rows of `F`. -/
theorem far_row_union (μ : Measure Phase) [IsProbabilityMeasure μ] {F : Pos → Pos}
    (hF : Continuous F) {A1 A2 : ℝ} (hA1 : 0 < A1) (hA2 : 0 ≤ A2) (hFb : ∀ x, ‖F x‖ ≤ A1)
    (hsec : ∀ x, ∫ z' : Phase, ‖F (x - z'.1)‖ ^ 2 ∂μ ≤ A2) {N : ℕ} (hN : 0 < N) (t : ℝ)
    (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ i : Fin N, Real.sqrt 3 * (Real.sqrt (2 * (((N - 1 : ℕ) : ℝ) * (4 * A2 / (N : ℝ) ^ 2)) * t) +
          2 / 3 * (2 * A1 / N) * t) ≤
        ‖∑ k ∈ Finset.univ.erase i, centredRow μ F N (Z i) (Z k)‖} ≤
      ENNReal.ofReal (6 * N * Real.exp (-t)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  refine row_union_vector μ (centredRow μ F N) (centredRow_measurable μ hF N) (2 * A1 / N)
    (4 * A2 / (N : ℝ) ^ 2) (by positivity) (by positivity)
    (fun z j => centredRow_centred μ hF hFb N z j) (fun z z' j => ?_)
    (fun z => centredRow_var μ hF hFb hsec hN z) t ht
  have := PiLp.norm_apply_le (centredRow μ F N z z') j
  rw [Real.norm_eq_abs] at this
  exact this.trans (centredRow_norm_le μ F hFb N z z')

/-- The row sum of `centredRow` in terms of the plain row sum and the mean. -/
theorem sum_centredRow (μ : Measure Phase) (F : Pos → Pos) {N : ℕ} (_hN : 0 < N) (Z : Config N)
    (i : Fin N) :
    ∑ k ∈ Finset.univ.erase i, centredRow μ F N (Z i) (Z k) =
      (N : ℝ)⁻¹ • ∑ k ∈ Finset.univ.erase i, F ((Z i).1 - (Z k).1) -
        (((N - 1 : ℕ) : ℝ) / N) • ∫ w : Phase, F ((Z i).1 - w.1) ∂μ := by
  unfold centredRow
  rw [← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_erase_of_mem
    (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin, smul_sub]
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, div_eq_inv_mul]

end CoulombCutoff
