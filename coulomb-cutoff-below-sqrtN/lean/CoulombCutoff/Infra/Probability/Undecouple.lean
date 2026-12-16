module

public import CoulombCutoff.Infra.Probability.GLZ

/-!
# `eq:glz` for the undecoupled U-statistic

Realises `eq:glz` of rev4 (R4.3.2; node A.I6.5), derived from the decoupled inequality (A.I6.4) by
random 2-colouring and Jensen (rev4 L403--407): for i.i.d. `z₁,…,z_N ~ μ`, symmetric `H` centred in
each variable and `q ≥ 2`,
`‖N⁻¹ ∑_{i<j} H(z_i, z_j)‖_q ≤ C (√q ‖H‖₂ + q ‖H‖_op + q^{3/2} N^{-1/2} ‖H‖_row + q² N^{-1} ‖H‖_∞)`.
Differs from the paper: absolute constant explicit as an existential; centring for every `z`.
The paper's `|I|,|J| ≤ N` sizes are handled by padding the second sample with a fresh independent
sample and averaging it out (Jensen), which uses the centring of `H`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u



open MeasureTheory
open scoped ENNReal

/-- Jensen for `x ↦ x^q` on `ℝ≥0∞`-valued integrals over a probability measure (via Hölder). -/
theorem lintegral_rpow_jensen {γ : Type*} [MeasurableSpace γ] (ρ : Measure γ)
    [IsProbabilityMeasure ρ] (f : γ → ℝ≥0∞) (hf : AEMeasurable f ρ) {q : ℝ} (hq : 1 < q) :
    (∫⁻ c, f c ∂ρ) ^ q ≤ ∫⁻ c, f c ^ q ∂ρ := by
  have hq0 : 0 < q := by linarith
  obtain ⟨p, hpq⟩ : ∃ p : ℝ, p.HolderConjugate q := ⟨_, (Real.HolderConjugate.conjExponent hq).symm⟩
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq ρ hpq.symm (f := f) (g := fun _ => 1) hf
    aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ] at hH
  have := ENNReal.rpow_le_rpow hH hq0.le
  rwa [← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hq0.ne', ENNReal.rpow_one] at this

/-- Minkowski's integral inequality in the form `‖∫ g(·,c) dρ‖_{L^q(ν)} ≤ ‖g‖_{L^q(ν⊗ρ)}`, `q > 1`. -/
theorem eLpNorm_integral_snd_le {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    (ν : Measure β) [IsProbabilityMeasure ν] (ρ : Measure γ) [IsProbabilityMeasure ρ]
    (g : β × γ → ℝ) (hg : Measurable g) {q : ℝ} (hq : 1 < q) :
    eLpNorm (fun b => ∫ c, g (b, c) ∂ρ) (ENNReal.ofReal q) ν ≤
      eLpNorm g (ENNReal.ofReal q) (ν.prod ρ) := by
  have hq0 : 0 < q := by linarith
  have hp : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hq0.le
  have hm1 : AEStronglyMeasurable (fun b => ∫ c, g (b, c) ∂ρ) ν :=
    (hg.stronglyMeasurable.integral_prod_right').aestronglyMeasurable
  have hne : ENNReal.ofReal q ≠ 0 := by simpa using hq0
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hm1,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hne ENNReal.ofReal_ne_top hg.aestronglyMeasurable, hp]
  refine ENNReal.rpow_le_rpow ?_ (by positivity)
  rw [lintegral_prod _ ((hg.eNorm.pow_const q).aemeasurable)]
  refine lintegral_mono fun b => ?_
  calc ‖∫ c, g (b, c) ∂ρ‖ₑ ^ q ≤ (∫⁻ c, ‖g (b, c)‖ₑ ∂ρ) ^ q :=
        ENNReal.rpow_le_rpow (eNorm_integral_le_lintegral_eNorm _) hq0.le
    _ ≤ ∫⁻ c, ‖g (b, c)‖ₑ ^ q ∂ρ :=
        lintegral_rpow_jensen ρ _ (hg.comp measurable_prodMk_left).eNorm.aemeasurable hq



open MeasureTheory
open scoped ENNReal

/-- Exactly a quarter of the 2-colourings `σ : Fin N → Bool` have `σ i = false`, `σ j = true`, for `i ≠ j`. -/
theorem card_colouring {N : ℕ} {i j : Fin N} (hij : i ≠ j) :
    4 * (Finset.univ.filter fun σ : Fin N → Bool => σ i = false ∧ σ j = true).card = 2 ^ N := by
  classical
  have hset : (Finset.univ.filter fun σ : Fin N → Bool => σ i = false ∧ σ j = true) =
      Fintype.piFinset (fun k : Fin N => if k = i then ({false} : Finset Bool)
        else if k = j then {true} else Finset.univ) := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ k
      by_cases hk : k = i
      · subst hk; simp [h1]
      · by_cases hk' : k = j
        · subst hk'; simp [hk, h2]
        · simp [hk, hk']
    · intro h
      refine ⟨?_, ?_⟩
      · simpa using h i
      · simpa [hij.symm] using h j
  rw [hset, Fintype.card_piFinset]
  have : ∀ k : Fin N, (if k = i then ({false} : Finset Bool)
        else if k = j then {true} else Finset.univ).card = if k ∈ ({i, j} : Finset (Fin N)) then 1 else 2 := by
    intro k
    by_cases hk : k = i
    · simp [hk]
    · by_cases hk' : k = j
      · subst hk'; simp [Ne.symm hij]
      · simp [hk, hk']
  simp_rw [this]
  rw [Finset.prod_ite, Finset.prod_const_one, Finset.prod_const, one_mul]
  have hc : (Finset.univ.filter fun k : Fin N => k ∉ ({i, j} : Finset (Fin N))).card = N - 2 := by
    rw [Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_pair hij]
    simp
  have hN : 2 ≤ N := by
    have : ({i, j} : Finset (Fin N)).card ≤ Fintype.card (Fin N) := Finset.card_le_univ _
    rw [Finset.card_pair hij] at this; simpa using this
  rw [hc]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  simp [pow_add]
  ring

/-- Random 2-colouring identity: for symmetric `h`, `∑_{i<j} h i j = 2 · E_σ ∑_{σ i = 0, σ j = 1} h i j`. -/
theorem pair_sum_colouring {N : ℕ} (h : Fin N → Fin N → ℝ) (hs : ∀ i j, h i j = h j i) :
    ∑ i, ∑ j ∈ Finset.Ioi i, h i j =
      (2 / 2 ^ N : ℝ) * ∑ σ : Fin N → Bool, ∑ i, ∑ j,
        (if σ i = false ∧ σ j = true then h i j else 0) := by
  classical
  have hpow : (0 : ℝ) < 2 ^ N := by positivity
  have h1 : ∑ σ : Fin N → Bool, ∑ i, ∑ j, (if σ i = false ∧ σ j = true then h i j else 0) =
      ∑ i, ∑ j, (if i = j then 0 else (2 ^ N / 4 : ℝ) * h i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg hij, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      have hc := card_colouring hij
      have : ((Finset.univ.filter fun σ : Fin N → Bool => σ i = false ∧ σ j = true).card : ℝ)
          = 2 ^ N / 4 := by
        have : (4 : ℝ) * (Finset.univ.filter fun σ : Fin N → Bool => σ i = false ∧ σ j = true).card
            = 2 ^ N := by exact_mod_cast hc
        linarith
      rw [this]
  have h2 : ∑ i, ∑ j, (if i = j then 0 else h i j) = 2 * ∑ i, ∑ j ∈ Finset.Ioi i, h i j := by
    have hsplit : ∀ i, ∑ j, (if i = j then 0 else h i j) =
        ∑ j ∈ Finset.Ioi i, h i j + ∑ j ∈ Finset.Iio i, h i j := by
      intro i
      rw [← Finset.sum_filter_not_add_sum_filter Finset.univ (fun j => i = j)]
      have e1 : ∑ j ∈ Finset.univ.filter (fun j => i = j), (if i = j then (0:ℝ) else h i j) = 0 := by
        refine Finset.sum_eq_zero fun j hj => ?_
        simp only [Finset.mem_filter] at hj
        simp [hj.2]
      have e2 : (Finset.univ.filter (fun j => ¬ i = j)) = Finset.Ioi i ∪ Finset.Iio i := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
          Finset.mem_Ioi, Finset.mem_Iio]
        constructor
        · intro hj; rcases lt_or_gt_of_ne (Ne.symm hj) with h | h
          · exact Or.inr h
          · exact Or.inl h
        · rintro (h | h) <;> exact fun e => by subst e; exact lt_irrefl _ h
      rw [e1, add_zero, e2, Finset.sum_union (by
        rw [Finset.disjoint_left]; intro j h1 h2
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at h1 h2; exact lt_asymm h1 h2)]
      refine congrArg₂ _ ?_ ?_ <;> refine Finset.sum_congr rfl fun j hj => ?_ <;>
        simp only [Finset.mem_Ioi, Finset.mem_Iio] at hj
      · simp [hj.ne]
      · simp [hj.ne']
    have hswap : ∑ i, ∑ j ∈ Finset.Iio i, h i j = ∑ i, ∑ j ∈ Finset.Ioi i, h i j := by
      rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun j => Finset.Ioi j)]
      · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hs _ _
      · intro i j; simp
    simp_rw [hsplit, Finset.sum_add_distrib, hswap]; ring
  rw [h1]
  have : ∀ i j, (if i = j then (0:ℝ) else (2 ^ N / 4 : ℝ) * h i j) =
      (2 ^ N / 4 : ℝ) * (if i = j then 0 else h i j) := by
    intro i j; split_ifs <;> simp
  simp_rw [this, ← Finset.mul_sum]
  rw [h2]
  field_simp
  ring



open MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Integral of a function of one coordinate under a product probability measure. -/
theorem integral_pi_eval_real {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (j : Fin N) (F : α → ℝ) (hF : Measurable F) :
    ∫ W : Fin N → α, F (W j) ∂(Measure.pi fun _ : Fin N => μ) = ∫ y, F y ∂μ := by
  have := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  conv_rhs => rw [← this]
  rw [integral_map (measurable_pi_apply j).aemeasurable hF.aestronglyMeasurable]

/-- Integral of a function of two distinct coordinates under a product probability measure. -/
theorem integral_pi_pair {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} {i j : Fin N} (hij : i ≠ j) (F : α → α → ℝ) (hF : Measurable (Function.uncurry F)) (B : ℝ) (hB : ∀ x y, |F x y| ≤ B) :
    ∫ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ x, ∫ y, F x y ∂μ ∂μ := by
  have hind := (iIndepFun_pi (μ := fun _ : Fin N => μ) (X := fun _ => (id : α → α))
    (fun _ => aemeasurable_id)).indepFun hij
  have hmap := (indepFun_iff_map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable).1 hind
  have h1 := (measurePreserving_eval (fun _ : Fin N => μ) i).map_eq
  have h2 := (measurePreserving_eval (fun _ : Fin N => μ) j).map_eq
  change Measure.map (fun W : Fin N → α => (W i, W j)) _ = Measure.prod (Measure.map (fun W : Fin N → α => W i) _) (Measure.map (fun W : Fin N → α => W j) _) at hmap
  rw [h1, h2] at hmap
  have hm : Measurable (fun W : Fin N → α => (W i, W j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have : ∫ W : Fin N → α, F (W i) (W j) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ p, Function.uncurry F p ∂(Measure.map (fun W : Fin N → α => (W i, W j))
        (Measure.pi fun _ : Fin N => μ)) := by
    rw [integral_map hm.aemeasurable hF.aestronglyMeasurable]; rfl
  rw [this, hmap]
  refine integral_prod _ (Integrable.of_bound hF.aestronglyMeasurable B
    (Filter.Eventually.of_forall fun p => ?_))
  simpa [Function.uncurry] using hB p.1 p.2


/-- The coordinate swap `(Z, W) ↦ (A, B)` (`A_i = W_i, B_i = Z_i` where `σ i`) preserves `μ^{⊗N} ⊗ μ^{⊗N}`. -/
theorem colouring_perm_measurePreserving {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (σ : Fin N → Bool) :
    MeasurePreserving
      (fun p : (Fin N → α) × (Fin N → α) =>
        ((fun i => if σ i then p.2 i else p.1 i), (fun j => if σ j then p.1 j else p.2 j)))
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ))
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) := by
  have hE := measurePreserving_arrowProdEquivProdArrow α α (Fin N) (fun _ => μ) (fun _ => μ)
  have hP : MeasurePreserving (fun a : Fin N → α × α => fun i => if σ i then (a i).swap else a i)
      (Measure.pi fun _ : Fin N => μ.prod μ) (Measure.pi fun _ : Fin N => μ.prod μ) := by
    refine measurePreserving_pi (fun _ : Fin N => μ.prod μ) (fun _ : Fin N => μ.prod μ)
      (f := fun i (x : α × α) => if σ i then x.swap else x) fun i => ?_
    by_cases h : σ i
    · simpa [h] using Measure.measurePreserving_swap (μ := μ) (ν := μ)
    · have : (fun x : α × α => if σ i then x.swap else x) = id := by funext x; simp [h]
      rw [this]; exact MeasurePreserving.id _
  have := (hE.comp hP).comp hE.symm
  convert this using 1
  funext p
  simp only [Function.comp, MeasurableEquiv.arrowProdEquivProdArrow, MeasurableEquiv.coe_mk,
    MeasurableEquiv.symm_mk]
  ext i <;> by_cases h : σ i <;> simp [h, Equiv.arrowProdEquivProdArrow]

/-- Averaging the padded decoupled sum over the auxiliary sample leaves the colour-`(0,1)` sum, by centring of `H`. -/
theorem colouring_integral {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (H : α → α → ℝ) (hm : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (hc : ∀ z, ∫ z', H z z' ∂μ = 0) (B : ℝ)
    (hB : ∀ z z', |H z z'| ≤ B) (σ : Fin N → Bool) (Z : Fin N → α) :
    ∫ W : Fin N → α, (N : ℝ)⁻¹ * ∑ i, ∑ j,
        H (if σ i then W i else Z i) (if σ j then Z j else W j) ∂(Measure.pi fun _ : Fin N => μ) =
      (N : ℝ)⁻¹ * ∑ i, ∑ j, (if σ i = false ∧ σ j = true then H (Z i) (Z j) else 0) := by
  classical
  have hmi : ∀ (i : Fin N) (b : Bool), Measurable (fun W : Fin N → α => if b = true then W i else Z i) := by
    intro i b; cases b <;> simp <;> fun_prop
  have hmj : ∀ (i : Fin N) (b : Bool), Measurable (fun W : Fin N → α => if b = true then Z i else W i) := by
    intro i b; cases b <;> simp <;> fun_prop
  have hint : ∀ i j, Integrable (fun W : Fin N → α =>
      H (if σ i then W i else Z i) (if σ j then Z j else W j)) (Measure.pi fun _ : Fin N => μ) := by
    intro i j
    exact Integrable.of_bound (hm.comp ((hmi i (σ i)).prodMk (hmj j (σ j)))).aestronglyMeasurable B
      (Filter.Eventually.of_forall fun W => by simpa using hB _ _)
  rw [integral_const_mul]
  congr 1
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hint i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hHz : ∀ z, Measurable (H z) := fun z => hm.comp (measurable_const.prodMk measurable_id)
  have hHz' : ∀ z, Measurable (fun y => H y z) := fun z => hm.comp (measurable_id.prodMk measurable_const)
  cases hi : σ i <;> cases hj : σ j
  · simp only [hi, hj, Bool.false_eq_true, ↓reduceIte, true_and, and_false]
    rw [integral_pi_eval_real μ j (H (Z i)) (hHz _), hc]
  · simp [hi, hj]
  · simp only [hi, hj, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false]
    by_cases hij : i = j
    · subst hij; simp [hi] at hj
    · rw [integral_pi_pair μ hij H hm B hB]
      simp [hc]
  · simp only [hi, hj, Bool.false_eq_true, ↓reduceIte, reduceCtorEq, false_and, and_false]
    have : ∀ y, H y (Z j) = H (Z j) y := fun y => hs _ _
    simp only [this]
    rw [integral_pi_eval_real μ i (H (Z j)) (hHz _), hc]

/-- The colour-`(0,1)` sum is bounded in `L^q` by the decoupled sum (Jensen over the padding sample). -/
theorem colouring_moment_le {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} {q : ℝ} (hq : 1 < q) (H : α → α → ℝ)
    (hm : Measurable (Function.uncurry H))
    (hs : ∀ z z', H z z' = H z' z) (hc : ∀ z, ∫ z', H z z' ∂μ = 0) (B : ℝ)
    (hB : ∀ z z', |H z z'| ≤ B) (σ : Fin N → Bool) :
    eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j,
        (if σ i = false ∧ σ j = true then H (Z i) (Z j) else 0)) (ENNReal.ofReal q)
        (Measure.pi fun _ : Fin N => μ) ≤
      eLpNorm (fun p : (Fin N → α) × (Fin N → α) => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j))
        (ENNReal.ofReal q)
        ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) := by
  set g : (Fin N → α) × (Fin N → α) → ℝ :=
    fun p => (N : ℝ)⁻¹ * ∑ i, ∑ j, H (p.1 i) (p.2 j) with hg
  have hgm : Measurable g := by
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_)
    have hp : Measurable (fun p : (Fin N → α) × (Fin N → α) => (p.1 i, p.2 j)) := by fun_prop
    exact hm.comp hp
  have hΨ := colouring_perm_measurePreserving μ (N := N) σ
  set Ψ := (fun p : (Fin N → α) × (Fin N → α) =>
        ((fun i => if σ i then p.2 i else p.1 i), (fun j => if σ j then p.1 j else p.2 j))) with hΨdef
  have h1 : eLpNorm (g ∘ Ψ) (ENNReal.ofReal q)
      ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) =
      eLpNorm g (ENNReal.ofReal q)
        ((Measure.pi fun _ : Fin N => μ).prod (Measure.pi fun _ : Fin N => μ)) :=
    eLpNorm_comp_measurePreserving hgm.aestronglyMeasurable hΨ
  rw [← h1]
  have h2 := eLpNorm_integral_snd_le (Measure.pi fun _ : Fin N => μ)
    (Measure.pi fun _ : Fin N => μ) (g ∘ Ψ) (hgm.comp hΨ.measurable) hq
  refine le_trans (le_of_eq ?_) h2
  congr 1
  funext Z
  exact (colouring_integral μ H hm hs hc B hB σ Z).symm

/-- `eq:glz` (R4.3.2, A.I6.5): moment bound for `N⁻¹ ∑_{i<j} H(z_i, z_j)` under `μ^{⊗N}`. -/
theorem glz_undecoupled_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (α : Type u) [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
      (N : ℕ) (_ : 1 ≤ N) (q : ℝ) (_ : 2 ≤ q) (H : α → α → ℝ)
      (_ : Measurable (Function.uncurry H)) (_ : ∀ z z', H z z' = H z' z)
      (_ : ∀ z, ∫ z', H z z' ∂μ = 0),
      eLpNorm (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j))
          (ENNReal.ofReal q) (Measure.pi (fun _ : Fin N => μ)) ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H) := by
  obtain ⟨C0, hC0, hD⟩ := glz_decoupled_moment.{u}
  refine ⟨2 * C0, by positivity, ?_⟩
  intro α _ μ _ N hN q hq H hm hs hc
  have hq0 : 0 < q := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  set R : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt q) * HNorm2 μ H + ENNReal.ofReal q * opNormL2 μ H +
            ENNReal.ofReal (q ^ (3 / 2 : ℝ) / Real.sqrt N) * rowNorm μ H +
            ENNReal.ofReal (q ^ 2 / N) * supNorm H with hR
  by_cases hsup : supNorm H < ⊤
  swap
  · have htop : supNorm H = ⊤ := not_lt_top_iff.1 hsup
    have h1 : ENNReal.ofReal (q ^ 2 / N) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    have h2 : ENNReal.ofReal (2 * C0) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
    have : R = ⊤ := by
      rw [hR, htop, ENNReal.mul_top h1, add_top]
    rw [this, ENNReal.mul_top h2]
    exact le_top
  obtain ⟨B, hB0⟩ : ∃ B : ℝ, ∀ z z', |H z z'| ≤ B := by
    refine ⟨(supNorm H).toReal, fun z z' => ?_⟩
    have h1 : ‖H z z'‖ₑ ≤ supNorm H := le_iSup₂_of_le z z' le_rfl
    have := ENNReal.toReal_mono hsup.ne h1
    simpa using this
  have hq1 : 1 < q := by linarith
  have hDec := hD α μ N hN q hq H hm hs hc
  set X : (Fin N → Bool) → (Fin N → α) → ℝ := fun σ Z => (N : ℝ)⁻¹ * ∑ i, ∑ j,
        (if σ i = false ∧ σ j = true then H (Z i) (Z j) else 0) with hX
  have hS : (fun Z : Fin N → α => (N : ℝ)⁻¹ * ∑ i, ∑ j ∈ Finset.Ioi i, H (Z i) (Z j)) =
      (2 / 2 ^ N : ℝ) • ∑ σ : Fin N → Bool, X σ := by
    funext Z
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, hX]
    rw [← Finset.mul_sum, pair_sum_colouring (fun i j => H (Z i) (Z j)) (fun i j => hs _ _)]
    ring
  have hXσ : ∀ σ, eLpNorm (X σ) (ENNReal.ofReal q) (Measure.pi fun _ : Fin N => μ) ≤
      ENNReal.ofReal C0 * R := fun σ =>
    (colouring_moment_le μ hq1 H hm hs hc B hB0 σ).trans hDec
  rw [hS, eLpNorm_const_smul]
  refine le_trans (mul_le_mul_right ((eLpNorm_sum_le (by simpa using hq1.le)).trans
    (Finset.sum_le_sum fun σ _ => hXσ σ)) _) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul]
  have h2N : ‖(2 / 2 ^ N : ℝ)‖ₑ * ((2 ^ N : ℕ) : ℝ≥0∞) = 2 := by
    rw [Real.enorm_of_nonneg (by positivity), ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    have : (2 / 2 ^ N : ℝ) * ((2 ^ N : ℕ) : ℝ) = 2 := by push_cast; field_simp
    rw [this]; simp
  refine le_of_eq ?_
  calc ‖(2 / 2 ^ N : ℝ)‖ₑ * (((2 ^ N : ℕ) : ℝ≥0∞) * (ENNReal.ofReal C0 * R))
      = (‖(2 / 2 ^ N : ℝ)‖ₑ * ((2 ^ N : ℕ) : ℝ≥0∞)) * (ENNReal.ofReal C0 * R) := by ring
    _ = ENNReal.ofReal (2 * C0) * R := by
      rw [h2N, ENNReal.ofReal_mul (by norm_num)]; simp [mul_assoc]

end CoulombCutoff
