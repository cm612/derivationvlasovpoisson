module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

/-!
# Second moments for empirical U-type sums (abstract, product measure)

Abstract second-moment bounds for sums over tuples of distinct indices of an i.i.d.
sample `ω : Fin N → X` with law `Measure.pi (fun _ => μ)`.

* `be_map_tuple`, `be_integral_tuple`: an injective sub-tuple of the sample has law `pi μ`;
* `be_integral_zero_of_update`: a factor that does not see one coordinate, times a function
  integrating to zero in that coordinate, has integral zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Splitting off the coordinate `k` of an `(n+1)`-tuple: `ω ↦ (ω k, ω restricted to the rest)`. -/
abbrev beSplit {n : ℕ} (k : Fin (n + 1)) :
    (Fin (n + 1) → X) ≃ᵐ X × (Fin n → X) :=
  MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => X) k

/-- An injective sub-tuple of an i.i.d. sample has the product law. -/
theorem be_map_tuple {μ : Measure X} [IsProbabilityMeasure μ] {N n : ℕ} {p : Fin n → Fin N}
    (hp : Function.Injective p) :
    Measure.map (fun ω : Fin N → X => fun a : Fin n => ω (p a)) (Measure.pi fun _ : Fin N => μ)
      = Measure.pi fun _ : Fin n => μ := by
  have hi : iIndepFun (fun (i : Fin N) (ω : Fin N → X) => ω i)
      (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hi2 := hi.precomp hp
  rw [iIndepFun_iff_map_fun_eq_pi_map
    (f := fun a (ω : Fin N → X) => ω (p a)) (fun _ => (measurable_pi_apply _).aemeasurable)]
    at hi2
  rw [hi2]
  congr 1
  funext a
  exact (measurePreserving_eval (fun _ : Fin N => μ) (p a)).map_eq

/-- Integral of a function of an injective sub-tuple of the sample. -/
theorem be_integral_tuple {μ : Measure X} [IsProbabilityMeasure μ] {N n : ℕ} {p : Fin n → Fin N}
    (hp : Function.Injective p) (G : (Fin n → X) → ℝ) (hG : Measurable G) :
    ∫ ω, G (fun a => ω (p a)) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ x, G x ∂(Measure.pi fun _ : Fin n => μ) := by
  have hmeas : Measurable (fun ω : Fin N → X => fun a : Fin n => ω (p a)) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply (p a)
  conv_rhs => rw [← be_map_tuple hp]
  rw [integral_map hmeas.aemeasurable hG.aestronglyMeasurable]

/-- Integrating out one coordinate: if `A` does not depend on coordinate `k` and
`∫ B(ω with ω k replaced by x) dμ(x) = 0` for every `ω`, then `∫ A·B = 0`. -/
theorem be_integral_zero_of_update {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} (k : Fin N)
    {A B : (Fin N → X) → ℝ} (hA : Measurable A) (hB : Measurable B)
    (hAk : ∀ ω x, A (Function.update ω k x) = A ω)
    (hB0 : ∀ ω, ∫ x, B (Function.update ω k x) ∂μ = 0)
    (hint : Integrable (fun ω => A ω * B ω) (Measure.pi fun _ : Fin N => μ)) :
    ∫ ω, A ω * B ω ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by have := k.pos; omega⟩
  have : Nonempty X := nonempty_of_isProbabilityMeasure μ
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k
  set G : X × (Fin n → X) → ℝ := fun q => A ((beSplit k).symm q) * B ((beSplit k).symm q)
    with hG
  have hFe : Integrable G (μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    refine (hmp.integrable_comp_emb (beSplit k).measurableEmbedding).mp ?_
    simp only [hG, Function.comp_def, MeasurableEquiv.symm_apply_apply]
    exact hint
  have hlhs : ∫ ω, A ω * B ω ∂(Measure.pi fun _ : Fin (n + 1) => μ)
      = ∫ q, G q ∂(μ.prod (Measure.pi fun _ : Fin n => μ)) := by
    have h := hmp.integral_comp' G
    simp only [hG, MeasurableEquiv.symm_apply_apply] at h ⊢
    exact h
  rw [hlhs, integral_prod_symm _ hFe]
  have hy : ∀ y : Fin n → X, ∫ x, G (x, y) ∂μ = 0 := by
    intro y
    set x0 : X := Classical.arbitrary X with hx0
    have hupd : ∀ x, (beSplit k).symm (x, y)
        = Function.update ((beSplit k).symm (x0, y)) k x := by
      intro x
      simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    calc ∫ x, G (x, y) ∂μ
        = ∫ x, A ((beSplit k).symm (x0, y)) * B (Function.update ((beSplit k).symm (x0, y)) k x) ∂μ := by
          congr 1
          funext x
          simp only [hG]
          rw [hupd x, hAk]
      _ = A ((beSplit k).symm (x0, y)) * ∫ x, B (Function.update ((beSplit k).symm (x0, y)) k x) ∂μ :=
          integral_const_mul _ _
      _ = 0 := by rw [hB0, mul_zero]
  simp only [hy, integral_zero]

section Tuples

variable {μ : Measure X} [IsProbabilityMeasure μ]

open Classical in
/-- The tuple statistic: `f` evaluated along the sub-tuple `p` of the sample when `p` is
injective (distinct indices), and zero otherwise. -/
def beTuple {N n : ℕ} (f : (Fin n → X) → ℝ) (p : Fin n → Fin N) (ω : Fin N → X) : ℝ :=
  if Function.Injective p then f (fun a => ω (p a)) else 0

theorem be_measurable_tuple {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (p : Fin n → Fin N) : Measurable (beTuple f p) := by
  unfold beTuple
  split_ifs
  · exact hf.comp (measurable_pi_iff.mpr fun a => measurable_pi_apply (p a))
  · exact measurable_const

theorem be_integrable_sq_tuple {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    (p : Fin n → Fin N) : Integrable (fun ω => beTuple f p ω ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  unfold beTuple
  by_cases hp : Function.Injective p
  · simp only [if_pos hp]
    have hmeas : Measurable (fun ω : Fin N → X => fun a : Fin n => ω (p a)) :=
      measurable_pi_iff.mpr fun a => measurable_pi_apply (p a)
    have h2 : Integrable (fun x : Fin n → X => f x ^ 2)
        (Measure.map (fun ω : Fin N → X => fun a : Fin n => ω (p a)) (Measure.pi fun _ : Fin N => μ)) := by
      rw [be_map_tuple hp]
      exact hf2
    exact (integrable_map_measure (hf.pow_const 2).aestronglyMeasurable hmeas.aemeasurable).mp h2
  · simp only [if_neg hp]
    simp

/-- Pointwise AM-GM: `‖a b‖ ≤ (a² + b²)/2`. -/
theorem be_norm_mul_le (a b : ℝ) : ‖a * b‖ ≤ (a ^ 2 + b ^ 2) / 2 := by
  rw [Real.norm_eq_abs, abs_mul]
  nlinarith [sq_nonneg (|a| - |b|), sq_abs a, sq_abs b]

theorem be_integrable_mul_tuple {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    (p q : Fin n → Fin N) : Integrable (fun ω => beTuple f p ω * beTuple f q ω)
      (Measure.pi fun _ : Fin N => μ) := by
  have hint : Integrable (fun ω => (beTuple f p ω ^ 2 + beTuple f q ω ^ 2) / 2)
      (Measure.pi fun _ : Fin N => μ) :=
    ((be_integrable_sq_tuple hf hf2 p).add (be_integrable_sq_tuple hf hf2 q)).div_const 2
  exact hint.mono' ((be_measurable_tuple hf p).mul (be_measurable_tuple hf q)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => be_norm_mul_le _ _)

/-- For injective `p`, `∫ (beTuple f p)^2 = ∫ f^2` under the product law of the coordinates. -/
theorem be_integral_sq_tuple {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    {p : Fin n → Fin N} (hp : Function.Injective p) :
    ∫ ω, beTuple f p ω ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  have : (fun ω : Fin N → X => beTuple f p ω ^ 2)
      = fun ω => (fun x : Fin n → X => f x ^ 2) (fun a => ω (p a)) := by
    funext ω
    simp [beTuple, hp]
  rw [this, be_integral_tuple hp _ (hf.pow_const 2)]

/-- Vanishing of the cross term when `p` uses a coordinate that `q` does not see. -/
theorem be_integral_tuple_mul_eq_zero {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    (hc : ∀ (a : Fin n) (y : Fin n → X), ∫ x, f (Function.update y a x) ∂μ = 0)
    {p q : Fin n → Fin N} (hp : Function.Injective p) (hq : Function.Injective q)
    (a : Fin n) (ha : ∀ b, p a ≠ q b) :
    ∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  have hAk : ∀ ω x, beTuple f q (Function.update ω (p a) x) = beTuple f q ω := by
    intro ω x
    unfold beTuple
    rw [if_pos hq, if_pos hq]
    congr 1
    funext b
    exact Function.update_of_ne (ha b).symm _ _
  have hB0 : ∀ ω, ∫ x, beTuple f p (Function.update ω (p a) x) ∂μ = 0 := by
    intro ω
    have hc' : ∀ x, beTuple f p (Function.update ω (p a) x)
        = f (Function.update (fun b => ω (p b)) a x) := by
      intro x
      unfold beTuple
      rw [if_pos hp]
      congr 1
      exact Function.update_comp_eq_of_injective ω hp a x
    simp only [hc']
    exact hc _ _
  have := be_integral_zero_of_update (μ := μ) (p a) (A := beTuple f q) (B := beTuple f p)
    (be_measurable_tuple hf q) (be_measurable_tuple hf p) hAk hB0
    ((be_integrable_mul_tuple hf hf2 q p))
  rw [← this]
  congr 1
  funext ω
  ring

/-- Each second moment of a tuple statistic is bounded by `∫ f^2`. -/
theorem be_abs_integral_tuple_mul_le {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    {p q : Fin n → Fin N} (hp : Function.Injective p) (hq : Function.Injective q) :
    |∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ)|
      ≤ ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  set V := ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) with hV
  have hg : Integrable (fun ω => (beTuple f p ω ^ 2 + beTuple f q ω ^ 2) / 2)
      (Measure.pi fun _ : Fin N => μ) :=
    ((be_integrable_sq_tuple hf hf2 p).add (be_integrable_sq_tuple hf hf2 q)).div_const 2
  have hgV : ∫ ω, (beTuple f p ω ^ 2 + beTuple f q ω ^ 2) / 2 ∂(Measure.pi fun _ : Fin N => μ) = V := by
    rw [integral_div, integral_add (be_integrable_sq_tuple hf hf2 p)
      (be_integrable_sq_tuple hf hf2 q), be_integral_sq_tuple hf hp, be_integral_sq_tuple hf hq]
    ring
  have h := norm_integral_le_of_norm_le hg
    (Filter.Eventually.of_forall fun ω => be_norm_mul_le (beTuple f p ω) (beTuple f q ω))
  rw [hgV] at h
  simpa only [Real.norm_eq_abs] using h

/-- Two injective index tuples with the same range are related by a permutation. -/
theorem be_perm_of_forall_exists {N n : ℕ} {p q : Fin n → Fin N} (hp : Function.Injective p)
    (hq : Function.Injective q) (h : ∀ a, ∃ b, p a = q b) :
    ∃ τ : Equiv.Perm (Fin n), ∀ b, q b = p (τ b) := by
  choose g hg using h
  have ginj : Function.Injective g := by
    intro a a' e
    apply hp
    rw [hg a, hg a', e]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective g ⟨ginj, Finite.surjective_of_injective ginj⟩
  refine ⟨σ.symm, fun b => ?_⟩
  have hgσ : g (σ.symm b) = b := by
    show σ (σ.symm b) = b
    exact σ.apply_symm_apply b
  have := hg (σ.symm b)
  rw [hgσ] at this
  exact this.symm

/-- Term bound: the cross moment of two tuple statistics is at most `∫ f^2` times the number of
permutations `τ` with `q = p ∘ τ` (and zero unless `p` is injective). -/
theorem be_term_le {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    (hc : ∀ (a : Fin n) (y : Fin n → X), ∫ x, f (Function.update y a x) ∂μ = 0)
    (p q : Fin n → Fin N) :
    ∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ))
        * (if Function.Injective p then (1 : ℝ) else 0)
        * ∑ τ : Equiv.Perm (Fin n), (if q = fun b => p (τ b) then (1 : ℝ) else 0) := by
  have hV0 : 0 ≤ ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) :=
    integral_nonneg fun x => sq_nonneg _
  have hS0 : 0 ≤ ∑ τ : Equiv.Perm (Fin n), (if q = fun b => p (τ b) then (1 : ℝ) else 0) :=
    Finset.sum_nonneg fun τ _ => by split_ifs <;> norm_num
  by_cases hp : Function.Injective p
  · by_cases hq : Function.Injective q
    · by_cases h : ∀ a, ∃ b, p a = q b
      · obtain ⟨τ, hτ⟩ := be_perm_of_forall_exists hp hq h
        have hqτ : q = fun b => p (τ b) := funext hτ
        have hone : (1 : ℝ) ≤ ∑ τ : Equiv.Perm (Fin n), (if q = fun b => p (τ b) then (1 : ℝ) else 0) := by
          have := Finset.single_le_sum (f := fun τ' : Equiv.Perm (Fin n) =>
              (if q = fun b => p (τ' b) then (1 : ℝ) else 0))
            (fun τ' _ => by split_ifs <;> norm_num) (Finset.mem_univ τ)
          simpa [hqτ] using this
        have habs := be_abs_integral_tuple_mul_le (μ := μ) hf hf2 hp hq
        calc ∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ)
            ≤ |∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ)| := le_abs_self _
          _ ≤ _ := habs
          _ = (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ)) * 1 * 1 := by simp
          _ ≤ _ := by
            rw [if_pos hp]
            gcongr
      · push Not at h
        obtain ⟨a, ha⟩ := h
        rw [be_integral_tuple_mul_eq_zero hf hf2 hc hp hq a ha, if_pos hp]
        positivity
    · have : (fun ω => beTuple f p ω * beTuple f q ω) = fun _ => 0 := by
        funext ω
        simp [beTuple, hq]
      rw [this, integral_zero, if_pos hp]
      exact mul_nonneg (mul_nonneg hV0 zero_le_one) hS0
  · have : (fun ω => beTuple f p ω * beTuple f q ω) = fun _ => 0 := by
      funext ω
      simp [beTuple, hp]
    rw [this, integral_zero, if_neg hp]
    simp

/-- Second moment of a sum over injective `n`-tuples of centred statistics: the bound
`n! N^n ∫ f^2` (for `n = 2` this is the `2N²` bound, for `n = 3` the `6N³` bound). -/
theorem be_tuple_sum_sq_le {N n : ℕ} {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ))
    (hc : ∀ (a : Fin n) (y : Fin n → X), ∫ x, f (Function.update y a x) ∂μ = 0) :
    ∫ ω, (∑ p : Fin n → Fin N, beTuple f p ω) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      ≤ (Nat.factorial n : ℝ) * (N : ℝ) ^ n * ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
  have hV0 : 0 ≤ ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) :=
    integral_nonneg fun x => sq_nonneg _
  have hexp : ∀ ω, (∑ p : Fin n → Fin N, beTuple f p ω) ^ 2
      = ∑ p : Fin n → Fin N, ∑ q : Fin n → Fin N, beTuple f p ω * beTuple f q ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ =>
    be_integrable_mul_tuple hf hf2 p q))]
  calc ∑ p : Fin n → Fin N, ∫ ω, ∑ q : Fin n → Fin N, beTuple f p ω * beTuple f q ω
        ∂(Measure.pi fun _ : Fin N => μ)
      = ∑ p : Fin n → Fin N, ∑ q : Fin n → Fin N,
          ∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        exact integral_finsetSum _ (fun q _ => be_integrable_mul_tuple hf hf2 p q)
    _ ≤ ∑ p : Fin n → Fin N, ∑ q : Fin n → Fin N,
          (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ))
            * (if Function.Injective p then (1 : ℝ) else 0)
            * ∑ τ : Equiv.Perm (Fin n), (if q = fun b => p (τ b) then (1 : ℝ) else 0) := by
        refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => ?_
        exact be_term_le hf hf2 hc p q
    _ = ∑ p : Fin n → Fin N, (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ))
            * (if Function.Injective p then (1 : ℝ) else 0) * (Nat.factorial n : ℝ) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.mul_sum, Finset.sum_comm]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_const, Finset.card_univ,
          Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, mul_one]
    _ ≤ (Nat.factorial n : ℝ) * (N : ℝ) ^ n * ∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ) := by
        have hcount : ∑ p : Fin n → Fin N, (if Function.Injective p then (1 : ℝ) else 0)
            ≤ (N : ℝ) ^ n := by
          calc ∑ p : Fin n → Fin N, (if Function.Injective p then (1 : ℝ) else 0)
              ≤ ∑ _p : Fin n → Fin N, (1 : ℝ) := Finset.sum_le_sum fun p _ => by split_ifs <;> norm_num
            _ = (N : ℝ) ^ n := by simp
        calc _ = (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ)) * (Nat.factorial n : ℝ)
              * ∑ p : Fin n → Fin N, (if Function.Injective p then (1 : ℝ) else 0) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ => ?_
              ring
          _ ≤ (∫ x, f x ^ 2 ∂(Measure.pi fun _ : Fin n => μ)) * (Nat.factorial n : ℝ) * (N : ℝ) ^ n :=
              mul_le_mul_of_nonneg_left hcount (by positivity)
          _ = _ := by ring

end Tuples

end RieszChaos.Proofs
