module

public import CoulombCutoff.Short.S3Product.Disjoint
public import CoulombCutoff.Short.S3Product.ForceRows
public import CoulombCutoff.Short.S3Product.ForceOuter
public import CoulombCutoff.Short.S3Product.ForceInner
public import CoulombCutoff.Short.S3Product.Exponents

/-!
# The force error, assembly: `eq:force` (3.3b)

Realises the second estimate of `eq:force` (rev4 L476-492, R4.3.6, node A.S3.6; Q16, D11): for any
*fixed* prescribed `I`, with parameter `A`, `∑_i |∑_{k∈I} C_ik|² ≲_A ε⁻¹`.
Proof route (paper): split at `b = N^{-1/4}`; the outer part is `≲_A b` per row (A.S3.4), giving
`N b² ≲ ε⁻¹`; for the inner part expand `∑_i (∑_k L_ik)²`; the expectations are A.S3.5;
"in either sum the terms containing any one label cost `O_A((pM)²)`" (by `force_row_bound`
and symmetry), and since `p³ M² = o(ε⁻¹)` (A.S3.7) `eq:disjoint` (A.S3.1) applies to triples
and pairs separately with `n = ⌈A p⌉`.
Lean form: `force_inner_sq_sum_le` (inner part, the step using `eq:disjoint`) and
`force_sq_sum_le` (the statement of `eq:force` (3.3b)); the prescribed set `I` is fixed before the
points are drawn, as in Q16 (union over `I` is by colouring in A.S4.21, D11).
Differs from the paper: none beyond Q16 (the statement for a fixed `I`, not uniformly in `I`).

Main declarations: `force_inner_sq_sum_le`, `force_sq_sum_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

lemma injective_fin_three_iff {N : ℕ} (T : Fin 3 → Fin N) :
    Function.Injective T ↔ T 0 ≠ T 1 ∧ T 0 ≠ T 2 ∧ T 1 ≠ T 2 := by
  constructor
  · intro h
    refine ⟨fun e => by simpa using h e, fun e => by simpa using h e, fun e => by simpa using h e⟩
  · rintro ⟨h01, h02, h12⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma injective_fin_two_iff {N : ℕ} (T : Fin 2 → Fin N) :
    Function.Injective T ↔ T 0 ≠ T 1 := by
  constructor
  · intro h e; simpa using h e
  · intro h0 i j hij
    fin_cases i <;> fin_cases j <;> simp_all

lemma sum_erase_eq_ite {ι M : Type*} [DecidableEq ι] [AddCommMonoid M] (s : Finset ι) (a : ι)
    (g : ι → M) : ∑ b ∈ s.erase a, g b = ∑ b ∈ s, if b ≠ a then g b else 0 := by
  rw [← Finset.filter_ne' s a, Finset.sum_filter]

/-- Sums over ordered triples of distinct labels. -/
lemma sum_tuples_three {N : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin N → Fin N → Fin N → M) :
    ∑ T ∈ tuples N 3, F (T 0) (T 1) (T 2) =
      ∑ a, ∑ b ∈ Finset.univ.erase a, ∑ c ∈ (Finset.univ.erase a).erase b, F a b c := by
  classical
  have h1 : ∑ T ∈ tuples N 3, F (T 0) (T 1) (T 2) =
      ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N × Fin N)).filter
        (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2), F x.1 x.2.1 x.2.2 := by
    refine Finset.sum_bij' (fun T _ => (T 0, T 1, T 2)) (fun x _ => ![x.1, x.2.1, x.2.2]) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [tuples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simpa [injective_fin_three_iff] using (injective_fin_three_iff T).1 hT
    · intro x hx
      simp only [tuples, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [injective_fin_three_iff]
      simpa using hx
    · intro T _
      funext i; fin_cases i <;> rfl
    · intro x _; simp
    · intro T _; rfl
  rw [h1, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  simp only [sum_erase_eq_ite]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => ?_))
  by_cases hba : b = a
  · simp [hba]
  · simp only [hba, ne_eq, not_false_eq_true, ↓reduceIte]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp_all [eq_comm]

/-- Sums over ordered pairs of distinct labels. -/
lemma sum_tuples_two {N : ℕ} {M : Type*} [AddCommMonoid M] (F : Fin N → Fin N → M) :
    ∑ T ∈ tuples N 2, F (T 0) (T 1) = ∑ a, ∑ b ∈ Finset.univ.erase a, F a b := by
  classical
  have h1 : ∑ T ∈ tuples N 2, F (T 0) (T 1) =
      ∑ x ∈ (Finset.univ : Finset (Fin N × Fin N)).filter (fun x => x.1 ≠ x.2), F x.1 x.2 := by
    refine Finset.sum_bij' (fun T _ => (T 0, T 1)) (fun x _ => ![x.1, x.2]) ?_ ?_ ?_ ?_ ?_
    · intro T hT
      simp only [tuples, Finset.mem_filter, Finset.mem_univ, true_and] at hT
      simpa using (injective_fin_two_iff T).1 hT
    · intro x hx
      simp only [tuples, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      rw [injective_fin_two_iff]
      simpa using hx
    · intro T _
      funext i; fin_cases i <;> rfl
    · intro x _; simp
    · intro T _; rfl
  rw [h1, Finset.sum_filter]
  simp only [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_erase_eq_ite]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases ha : a = b <;> simp_all [eq_comm]


lemma triple_row_bound {N : ℕ} (ℓ : Fin N → Fin N → ℝ) (h0 : ∀ a b, 0 ≤ ℓ a b)
    (hs : ∀ a b, ℓ a b = ℓ b a) (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ a, ∑ b, ℓ a b ≤ R) (i : Fin N) :
    ∑ a, ∑ b, ∑ c, (if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0) ≤ 3 * R ^ 2 := by
  have hpt : ∀ a b c, (if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0) ≤
      (if a = i then ℓ a b * ℓ a c else 0) + (if b = i then ℓ a b * ℓ a c else 0) +
        (if c = i then ℓ a b * ℓ a c else 0) := by
    intro a b c
    have := mul_nonneg (h0 a b) (h0 a c)
    split_ifs <;> first | linarith | (exfalso; tauto)
  refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => Finset.sum_le_sum
    (fun c _ => hpt a b c)))).trans ?_
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b, ∑ c, (if a = i then ℓ a b * ℓ a c else 0) = (∑ b, ℓ i b) * ∑ c, ℓ i c := by
    rw [Finset.sum_mul_sum]
    simp [Finset.sum_ite_eq']
  have e2 : ∑ a, ∑ b, ∑ c, (if b = i then ℓ a b * ℓ a c else 0) =
      ∑ a, ℓ a i * ∑ c, ℓ a c := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [Finset.sum_ite_eq', Finset.mul_sum]
  have e3 : ∑ a, ∑ b, ∑ c, (if c = i then ℓ a b * ℓ a c else 0) =
      ∑ a, (∑ b, ℓ a b) * ℓ a i := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp [Finset.sum_ite_eq', Finset.sum_mul]
  have hρ : ∑ a, ℓ a i ≤ R := by
    simpa [hs _ i] using hrow i
  have b1 : (∑ b, ℓ i b) * ∑ c, ℓ i c ≤ R ^ 2 := by
    have := hrow i
    have h1 : 0 ≤ ∑ b, ℓ i b := Finset.sum_nonneg (fun b _ => h0 _ _)
    nlinarith
  have b2 : ∑ a, ℓ a i * ∑ c, ℓ a c ≤ R ^ 2 := by
    calc _ ≤ ∑ a, ℓ a i * R := Finset.sum_le_sum (fun a _ =>
          mul_le_mul_of_nonneg_left (hrow a) (h0 _ _))
      _ = (∑ a, ℓ a i) * R := by rw [Finset.sum_mul]
      _ ≤ R * R := mul_le_mul_of_nonneg_right hρ hR
      _ = R ^ 2 := by ring
  have b3 : ∑ a, (∑ b, ℓ a b) * ℓ a i ≤ R ^ 2 := by
    simpa [mul_comm] using b2
  rw [e1, e2, e3]
  linarith


lemma pair_row_bound {N : ℕ} (ℓ : Fin N → Fin N → ℝ) (h0 : ∀ a b, 0 ≤ ℓ a b)
    (hs : ∀ a b, ℓ a b = ℓ b a) (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ a, ∑ b, ℓ a b ≤ R) (i : Fin N) :
    ∑ a, ∑ b, (if a = i ∨ b = i then ℓ a b ^ 2 else 0) ≤ 2 * R ^ 2 := by
  have hsq : ∀ a, ∑ b, ℓ a b ^ 2 ≤ R ^ 2 := by
    intro a
    have h1 : ∑ b, ℓ a b ^ 2 ≤ (∑ b, ℓ a b) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      calc ∑ b, ℓ a b ^ 2 = ∑ b, ℓ a b * ℓ a b := by simp [sq]
        _ ≤ ∑ b, ∑ c, ℓ a b * ℓ a c := Finset.sum_le_sum (fun b _ =>
            Finset.single_le_sum (f := fun c => ℓ a b * ℓ a c)
              (fun c _ => mul_nonneg (h0 _ _) (h0 _ _)) (Finset.mem_univ b))
    have h2 : 0 ≤ ∑ b, ℓ a b := Finset.sum_nonneg (fun b _ => h0 _ _)
    nlinarith [hrow a]
  have hpt : ∀ a b, (if a = i ∨ b = i then ℓ a b ^ 2 else 0) ≤
      (if a = i then ℓ a b ^ 2 else 0) + (if b = i then ℓ a b ^ 2 else 0) := by
    intro a b
    have := sq_nonneg (ℓ a b)
    split_ifs <;> first | linarith | (exfalso; tauto)
  refine (Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => hpt a b))).trans ?_
  simp only [Finset.sum_add_distrib]
  have e1 : ∑ a, ∑ b, (if a = i then ℓ a b ^ 2 else 0) = ∑ b, ℓ i b ^ 2 := by
    simp [Finset.sum_ite_eq']
  have e2 : ∑ a, ∑ b, (if b = i then ℓ a b ^ 2 else 0) = ∑ a, ℓ a i ^ 2 := by
    simp [Finset.sum_ite_eq']
  have b2 : ∑ a, ℓ a i ^ 2 ≤ R ^ 2 := by
    calc ∑ a, ℓ a i ^ 2 = ∑ a, ℓ i a ^ 2 := by simp [hs _ i]
      _ ≤ R ^ 2 := hsq i
  rw [e1, e2]
  linarith [hsq i]

lemma exists_fin_three_iff {N : ℕ} (T : Fin 3 → Fin N) (i : Fin N) :
    (∃ a, T a = i) ↔ (T 0 = i ∨ T 1 = i ∨ T 2 = i) := by
  constructor
  · rintro ⟨a, h⟩
    fin_cases a <;> simp_all
  · rintro (h | h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩, ⟨2, h⟩]

lemma exists_fin_two_iff {N : ℕ} (T : Fin 2 → Fin N) (i : Fin N) :
    (∃ a, T a = i) ↔ (T 0 = i ∨ T 1 = i) := by
  constructor
  · rintro ⟨a, h⟩
    fin_cases a <;> simp_all
  · rintro (h | h)
    exacts [⟨0, h⟩, ⟨1, h⟩]

lemma tuple3_row {N : ℕ} (ℓ : Fin N → Fin N → ℝ) (h0 : ∀ a b, 0 ≤ ℓ a b)
    (hs : ∀ a b, ℓ a b = ℓ b a) (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ a, ∑ b, ℓ a b ≤ R) (i : Fin N) :
    ∑ T ∈ (tuples N 3).filter (fun I => ∃ a, I a = i), ℓ (T 0) (T 1) * ℓ (T 0) (T 2) ≤ 3 * R ^ 2 := by
  classical
  rw [Finset.sum_filter]
  have : ∀ T : Fin 3 → Fin N, (if ∃ a, T a = i then ℓ (T 0) (T 1) * ℓ (T 0) (T 2) else 0) =
      (fun a b c => if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0) (T 0) (T 1) (T 2) := by
    intro T
    simp only [exists_fin_three_iff]
  rw [Finset.sum_congr rfl (fun T _ => this T),
    sum_tuples_three (fun a b c => if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0)]
  refine le_trans ?_ (triple_row_bound ℓ h0 hs R hR hrow i)
  refine Finset.sum_le_sum (fun a _ => ?_)
  have hg : ∀ b c, 0 ≤ (if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0) := by
    intro b c
    split_ifs
    · exact mul_nonneg (h0 _ _) (h0 _ _)
    · exact le_rfl
  calc _ ≤ ∑ b ∈ Finset.univ.erase a, ∑ c, (if a = i ∨ b = i ∨ c = i then ℓ a b * ℓ a c else 0) :=
        Finset.sum_le_sum (fun b _ => Finset.sum_le_sum_of_subset_of_nonneg
          ((Finset.erase_subset _ _).trans (Finset.erase_subset _ _)) (fun c _ _ => hg b c))
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun b _ _ => Finset.sum_nonneg (fun c _ => hg b c))

lemma tuple2_row {N : ℕ} (ℓ : Fin N → Fin N → ℝ) (h0 : ∀ a b, 0 ≤ ℓ a b)
    (hs : ∀ a b, ℓ a b = ℓ b a) (R : ℝ) (hR : 0 ≤ R) (hrow : ∀ a, ∑ b, ℓ a b ≤ R) (i : Fin N) :
    ∑ T ∈ (tuples N 2).filter (fun I => ∃ a, I a = i), ℓ (T 0) (T 1) ^ 2 ≤ 2 * R ^ 2 := by
  classical
  rw [Finset.sum_filter]
  have : ∀ T : Fin 2 → Fin N, (if ∃ a, T a = i then ℓ (T 0) (T 1) ^ 2 else 0) =
      (fun a b => if a = i ∨ b = i then ℓ a b ^ 2 else 0) (T 0) (T 1) := by
    intro T
    simp only [exists_fin_two_iff]
  rw [Finset.sum_congr rfl (fun T _ => this T),
    sum_tuples_two (fun a b => if a = i ∨ b = i then ℓ a b ^ 2 else 0)]
  refine le_trans ?_ (pair_row_bound ℓ h0 hs R hR hrow i)
  refine Finset.sum_le_sum (fun a _ => ?_)
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) ?_
  intro b _ _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

/-- Expansion of the square of a row sum into distinct and diagonal parts. -/
lemma sq_sum_expand {N : ℕ} (ℓ : Fin N → Fin N → ℝ) :
    ∑ i, (∑ k ∈ Finset.univ.erase i, ℓ i k) ^ 2 =
      ∑ i, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k, ℓ i k * ℓ i k' +
      ∑ i, ∑ k ∈ Finset.univ.erase i, ℓ i k ^ 2 := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [← Finset.add_sum_erase _ _ hk, sq, add_comm]


/-- Generic exponential bound from `eq:disjoint` (A.S3.1) for the product law of weight `1`. -/
lemma exp_event_le {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N r : ℕ} (hr : 1 ≤ r) (Kf : (Fin r → Fin N) → (Fin r → α) → ℝ)
    (hKm : ∀ I, Measurable (Kf I)) (hK0 : ∀ I x, 0 ≤ Kf I x)
    (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) (Etot : ℝ)
    (hE : ∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
        ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal Etot)
    (hratio : 2 * Etot ≤ Real.exp (-1) * u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ ∑ I ∈ tuples N r, (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              (fun _ _ => (1 : ℝ)) I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ))) := by
  refine (disjoint_tuples_bound μ hr Kf hKm hK0 (fun _ _ => (1 : ℝ)) (fun _ => measurable_const)
    (fun _ _ => ⟨zero_le_one, le_rfl⟩) n hn u hu).trans ?_
  have h1 : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
        ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u ≤ ENNReal.ofReal (Real.exp (-1)) := by
    have h2 : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
        ∂Measure.pi (fun _ : Fin N => μ)) ≤ ENNReal.ofReal (2 * Etot) := by
      rw [ENNReal.ofReal_mul (by norm_num)]
      simpa using (by gcongr : 2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
        ∂Measure.pi (fun _ : Fin N => μ)) ≤ 2 * ENNReal.ofReal Etot)
    have h3 : ENNReal.ofReal (2 * Etot) ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal u := by
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hratio
    calc _ ≤ ENNReal.ofReal (Real.exp (-1)) * ENNReal.ofReal u / ENNReal.ofReal u :=
          ENNReal.div_le_div_right (h2.trans h3) _
      _ = _ := by
          refine ENNReal.mul_div_cancel_right ?_ ?_
          · simpa using hu
          · exact ENNReal.ofReal_ne_top
  calc _ ≤ ENNReal.ofReal (Real.exp (-1)) ^ n := pow_le_pow_left₀ bot_le h1 n
    _ = _ := by
        rw [← ENNReal.ofReal_pow (Real.exp_pos _).le, ← Real.exp_natCast_mul]
        congr 2
        ring

/-- The triple sum is the sum over ordered triples of distinct labels (lintegral form). -/
lemma lintegral_tuples_three {ω b : ℝ} {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] :
    ∑ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal
        ((fun (_ : Fin 3 → Fin N) (x : Fin 3 → Phase) =>
          ellPair ω b N (x 0) (x 1) * ellPair ω b N (x 0) (x 2)) T (fun a => Z (T a)))
        ∂Measure.pi (fun _ : Fin N => μ) =
      ∫⁻ Z, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).erase k, Lik ω b Z i k * Lik ω b Z i k')
        ∂Measure.pi (fun _ : Fin N => μ) := by
  have hem := measurable_ellPair ω b hN
  have hm : ∀ T : Fin 3 → Fin N, Measurable (fun Z : Fin N → Phase =>
      ENNReal.ofReal (ellPair ω b N (Z (T 0)) (Z (T 1)) * ellPair ω b N (Z (T 0)) (Z (T 2)))) := by
    intro T
    have h1 : Measurable (fun Z : Fin N → Phase => ellPair ω b N (Z (T 0)) (Z (T 1))) :=
      (hem.comp ((measurable_pi_apply (T 0)).prodMk (measurable_pi_apply (T 1))) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Fin N → Phase => (Z (T 0), Z (T 1))))
    have h2 : Measurable (fun Z : Fin N → Phase => ellPair ω b N (Z (T 0)) (Z (T 2))) :=
      (hem.comp ((measurable_pi_apply (T 0)).prodMk (measurable_pi_apply (T 2))) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Fin N → Phase => (Z (T 0), Z (T 2))))
    exact (h1.mul h2).ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun T _ => hm T)]
  refine lintegral_congr (fun Z => ?_)
  have hnn : ∀ T : Fin 3 → Fin N, 0 ≤ ellPair ω b N (Z (T 0)) (Z (T 1)) * ellPair ω b N (Z (T 0)) (Z (T 2)) :=
    fun T => mul_nonneg (ellPair_nonneg _ _ _ _ _) (ellPair_nonneg _ _ _ _ _)
  rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => hnn T)]
  congr 1
  exact sum_tuples_three (fun x y z => ellPair ω b N (Z x) (Z y) * ellPair ω b N (Z x) (Z z))

/-- The pair sum is the sum over ordered pairs of distinct labels (lintegral form). -/
lemma lintegral_tuples_two {ω b : ℝ} {N : ℕ} (hN : 1 ≤ N) (μ : Measure Phase)
    [IsProbabilityMeasure μ] :
    ∑ T ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal
        ((fun (_ : Fin 2 → Fin N) (x : Fin 2 → Phase) =>
          ellPair ω b N (x 0) (x 1) ^ 2) T (fun a => Z (T a)))
        ∂Measure.pi (fun _ : Fin N => μ) =
      ∫⁻ Z, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Lik ω b Z i k ^ 2)
        ∂Measure.pi (fun _ : Fin N => μ) := by
  have hem := measurable_ellPair ω b hN
  have hm : ∀ T : Fin 2 → Fin N, Measurable (fun Z : Fin N → Phase =>
      ENNReal.ofReal (ellPair ω b N (Z (T 0)) (Z (T 1)) ^ 2)) := by
    intro T
    have h1 : Measurable (fun Z : Fin N → Phase => ellPair ω b N (Z (T 0)) (Z (T 1))) :=
      (hem.comp ((measurable_pi_apply (T 0)).prodMk (measurable_pi_apply (T 1))) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Fin N → Phase => (Z (T 0), Z (T 1))))
    exact (h1.pow_const 2).ennreal_ofReal
  rw [← lintegral_finsetSum _ (fun T _ => hm T)]
  refine lintegral_congr (fun Z => ?_)
  have hnn : ∀ T : Fin 2 → Fin N, 0 ≤ ellPair ω b N (Z (T 0)) (Z (T 1)) ^ 2 :=
    fun T => sq_nonneg _
  rw [← ENNReal.ofReal_sum_of_nonneg (fun T _ => hnn T)]
  congr 1
  exact sum_tuples_two (fun x y => ellPair ω b N (Z x) (Z y) ^ 2)


/-- `L_ii = 0`. -/
lemma Lik_self (ω b : ℝ) {N : ℕ} (Z : Config N) (i : Fin N) : Lik ω b Z i i = 0 := by
  unfold Lik
  simp [maxCutoffKernel]

/-- `L_ik = L_ki`. -/
lemma Lik_symm {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (b : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) :
    Lik ω b Z i k = Lik ω b Z k i := by
  unfold Lik
  have h1 : ‖(Z i).1 - (Z k).1‖ = ‖(Z k).1 - (Z i).1‖ := norm_sub_rev _ _
  have h2 : ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ =
      ‖maxCutoffKernel ω (shortCutoff N) ((Z k).1 - (Z i).1)‖ := by
    rw [← neg_sub ((Z k).1) ((Z i).1), norm_maxCutoffKernel_neg hω]
  rw [h1, h2]

lemma Lik_nonneg (ω b : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) : 0 ≤ Lik ω b Z i k :=
  ellPair_nonneg _ _ _ _ _

/-- Row sums of `L` are controlled by the row sums of `C`. -/
lemma Lik_row_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t C : ℝ} {N : ℕ}
    (hN : 2 ≤ N) (hfield : ∀ x, ‖selfField ω f t x‖ ≤ C) (b : ℝ) (Z : Config N) (i : Fin N) :
    ∑ k, Lik ω b Z i k ≤ ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖) + C := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hpt : ∀ k ∈ Finset.univ.erase i, Lik ω b Z i k ≤ ‖Cik ω f t Z i k‖ + ((N : ℝ) - 1)⁻¹ * C := by
    intro k hk
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    refine le_trans ?_ (kernel_le_norm_Cik hN Z hik (hfield _))
    unfold Lik
    split_ifs
    · exact le_rfl
    · positivity
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Lik_self, zero_add]
  have h1 : ∑ k ∈ Finset.univ.erase i, Lik ω b Z i k ≤
      ∑ k ∈ Finset.univ.erase i, ‖Cik ω f t Z i k‖ + C := by
    refine (Finset.sum_le_sum hpt).trans ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one,
      ← mul_assoc, mul_inv_cancel₀ hN1.ne', one_mul]
  have h2 : ∑ k ∈ Finset.univ.erase i, ‖Cik ω f t Z i k‖ ≤
      ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun k _ _ => norm_nonneg _)).trans
      (Finset.sum_le_sum (fun k _ => le_add_of_nonneg_right (norm_nonneg _)))
  linarith

lemma eventually_scales : ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → 2 ≤ N ∧ 2 ≤ pScale N ∧
    pScale N ^ 3 * Mscale N ^ 2 * shortCutoff N ≤ 1 := by
  have h1 : Filter.Tendsto pScale Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 7 / 50)).comp tendsto_natCast_atTop_atTop
  have h2 := force_exponent_inequalities.2.1
  have e2 := h2.eventually (Iio_mem_nhds (zero_lt_one : (0 : ℝ) < 1))
  obtain ⟨a, ha⟩ := Filter.eventually_atTop.1 (h1.eventually_ge_atTop 2)
  obtain ⟨c, hc⟩ := Filter.eventually_atTop.1 e2
  refine ⟨max 2 (max a c), fun N hN => ⟨le_trans (le_max_left _ _) hN,
    ha N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN), ?_⟩⟩
  have hN1 : 1 ≤ N := by have := le_max_left 2 (max a c); omega
  have := hc N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  rw [Mscale_eq_MScale N hN1]
  exact (le_of_lt this)


/-- The triple kernel `ℓ(x₀,x₁)ℓ(x₀,x₂)`. -/
noncomputable def Kf3 (ω b : ℝ) (N : ℕ) : (Fin 3 → Fin N) → (Fin 3 → Phase) → ℝ :=
  fun _ x => ellPair ω b N (x 0) (x 1) * ellPair ω b N (x 0) (x 2)

/-- The pair kernel `ℓ(x₀,x₁)²`. -/
noncomputable def Kf2 (ω b : ℝ) (N : ℕ) : (Fin 2 → Fin N) → (Fin 2 → Phase) → ℝ :=
  fun _ x => ellPair ω b N (x 0) (x 1) ^ 2

lemma measurable_Kf3 (ω b : ℝ) {N : ℕ} (hN : 1 ≤ N) (T : Fin 3 → Fin N) :
    Measurable (Kf3 ω b N T) := by
  have hem := measurable_ellPair ω b hN
  have h1 : Measurable (fun x : Fin 3 → Phase => ellPair ω b N (x 0) (x 1)) :=
    (hem.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun x : Fin 3 → Phase => (x 0, x 1)))
  have h2 : Measurable (fun x : Fin 3 → Phase => ellPair ω b N (x 0) (x 2)) :=
    (hem.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 2)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun x : Fin 3 → Phase => (x 0, x 2)))
  exact h1.mul h2

lemma measurable_Kf2 (ω b : ℝ) {N : ℕ} (hN : 1 ≤ N) (T : Fin 2 → Fin N) :
    Measurable (Kf2 ω b N T) := by
  have hem := measurable_ellPair ω b hN
  have h1 : Measurable (fun x : Fin 2 → Phase => ellPair ω b N (x 0) (x 1)) :=
    (hem.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun x : Fin 2 → Phase => (x 0, x 1)))
  exact h1.pow_const 2

set_option maxHeartbeats 1600000 in
/-- Inner part, with parameter `A` (R4.3.6; A.S3.6): `∑_i (∑_{k ∈ I} L_ik)² ≲_A ε⁻¹`. -/
theorem force_inner_sq_sum_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | C_A * (shortCutoff N)⁻¹ <
            ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k) ^ 2} := by
  classical
  intro ω hω A hA
  obtain ⟨N₁, C_R, hR⟩ := force_row_bound c' C hc' ω hω (A + 1) (by linarith)
  obtain ⟨N₂, hN₂⟩ := eventually_scales
  set V := radialConst c' C with hV
  have hV0 : 0 ≤ V := radialConst_nonneg c' C
  set C₂ : ℝ := |C_R| + |C| with hC₂
  have hC₂0 : 0 ≤ C₂ := by positivity
  refine ⟨max N₁ N₂, 36 * (A + 2) * C₂ ^ 2 + 4 * Real.exp 1 * (V ^ 2 + 2 * V) + 1, ?_⟩
  intro N hN f t hb I
  obtain ⟨hN2, hp2, hpM⟩ := hN₂ N (le_trans (le_max_right _ _) hN)
  have hNR := hR N (le_trans (le_max_left _ _) hN) f t hb
  have hN1 : 1 ≤ N := by omega
  have hε := shortCutoff_pos hN1
  have hb0 := outerScale_pos hN1
  have hprob := hb.isProbabilityMeasure
  have hNbε := force_exponent_inequalities.2.2.2 N hN1
  have hM1 := one_le_Mscale hN1
  set μ := sliceMeasure f t with hμ
  set b := outerScale N with hbdef
  set p := pScale N with hp
  set M := Mscale N with hM
  set ε := shortCutoff N with hεdef
  have hp1 : 1 ≤ p := by linarith
  have hpM1 : 1 ≤ p * M := by nlinarith
  set CA : ℝ := 36 * (A + 2) * C₂ ^ 2 + 4 * Real.exp 1 * (V ^ 2 + 2 * V) + 1 with hCA
  set u : ℝ := CA * ε⁻¹ / 2 with hu
  set n : ℕ := ⌈(A + 1) * p⌉₊ with hn
  set R₀ : ℝ := C₂ * p * M with hR₀
  have hεi : 0 < ε⁻¹ := inv_pos.2 hε
  have hD0 : 0 ≤ V ^ 2 + 2 * V := by positivity
  have hCA0 : 0 < CA := by rw [hCA]; positivity
  have hu0 : 0 < u := by rw [hu]; positivity
  have hn_ge : (A + 1) * p ≤ n := Nat.le_ceil _
  have hn_le : (n : ℝ) ≤ (A + 2) * p := by
    have := Nat.ceil_lt_add_one (show 0 ≤ (A + 1) * p by positivity)
    nlinarith
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ n := by nlinarith
    exact_mod_cast this
  have hp3 : p ^ 3 * M ^ 2 ≤ ε⁻¹ := by
    have e : p ^ 3 * M ^ 2 = (p ^ 3 * M ^ 2 * ε) * ε⁻¹ := by field_simp
    rw [e]
    calc _ ≤ 1 * ε⁻¹ := by gcongr
      _ = _ := one_mul _
  have hnum : 18 * (n : ℝ) * R₀ ^ 2 ≤ u := by
    have h1 : 18 * (n : ℝ) * R₀ ^ 2 ≤ 18 * ((A + 2) * p) * (C₂ * p * M) ^ 2 := by
      rw [hR₀]; gcongr
    have h2 : 18 * ((A + 2) * p) * (C₂ * p * M) ^ 2 = 18 * (A + 2) * C₂ ^ 2 * (p ^ 3 * M ^ 2) := by
      ring
    have h3 : 18 * (A + 2) * C₂ ^ 2 * (p ^ 3 * M ^ 2) ≤ 18 * (A + 2) * C₂ ^ 2 * ε⁻¹ := by gcongr
    have h4 : CA * ε⁻¹ / 2 - 18 * (A + 2) * C₂ ^ 2 * ε⁻¹ =
        ε⁻¹ * (4 * Real.exp 1 * (V ^ 2 + 2 * V) + 1) / 2 := by rw [hCA]; ring
    have h5 : 0 ≤ ε⁻¹ * (4 * Real.exp 1 * (V ^ 2 + 2 * V) + 1) / 2 := by positivity
    rw [hu]
    linarith
  have hu_ge : 2 * Real.exp 1 * (V ^ 2 + 2 * V) * ε⁻¹ ≤ u := by
    have h4 : u - 2 * Real.exp 1 * (V ^ 2 + 2 * V) * ε⁻¹ =
        ε⁻¹ * (36 * (A + 2) * C₂ ^ 2 + 1) / 2 := by rw [hu, hCA]; ring
    have h5 : 0 ≤ ε⁻¹ * (36 * (A + 2) * C₂ ^ 2 + 1) / 2 := by positivity
    linarith
  have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
  have hrat : 2 * (V ^ 2 + 2 * V) * ε⁻¹ ≤ Real.exp (-1) * u := by
    have := mul_le_mul_of_nonneg_left hu_ge (Real.exp_pos (-1)).le
    have e : Real.exp (-1) * (2 * Real.exp 1 * (V ^ 2 + 2 * V) * ε⁻¹) =
        2 * (V ^ 2 + 2 * V) * ε⁻¹ := by
      calc _ = (Real.exp (-1) * Real.exp 1) * (2 * (V ^ 2 + 2 * V) * ε⁻¹) := by ring
        _ = _ := by rw [hexp, one_mul]
    linarith
  -- the expectations
  have hE3 : ∑ T ∈ tuples N 3, ∫⁻ Z, ENNReal.ofReal (Kf3 ω b N T (fun a => Z (T a)))
      ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal (V ^ 2 * ε⁻¹) := by
    refine (lintegral_tuples_three (ω := ω) (b := b) hN1 μ).le.trans ?_
    refine (lintegral_triple_sum_le hω hc' hb hN1 hb0).trans (ENNReal.ofReal_le_ofReal ?_)
    have e : (N : ℝ) ^ 3 * ((N : ℝ)⁻¹ * (V * b)) ^ 2 = V ^ 2 * ((N : ℝ) * b ^ 2) := by
      have : (N : ℝ) ≠ 0 := by positivity
      field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_left hNbε (by positivity)
  have hE2 : ∑ T ∈ tuples N 2, ∫⁻ Z, ENNReal.ofReal (Kf2 ω b N T (fun a => Z (T a)))
      ∂Measure.pi (fun _ : Fin N => μ) ≤ ENNReal.ofReal (2 * V * ε⁻¹) := by
    refine (lintegral_tuples_two (ω := ω) (b := b) hN1 μ).le.trans ?_
    exact lintegral_pair_sum_le hω hc' hb hN1 hb0
  have h3 := exp_event_le μ (N := N) (r := 3) (by norm_num) (Kf3 ω b N) (measurable_Kf3 ω b hN1)
    (fun I x => mul_nonneg (ellPair_nonneg _ _ _ _ _) (ellPair_nonneg _ _ _ _ _)) n hn1 u hu0
    (V ^ 2 * ε⁻¹) hE3 (by nlinarith [mul_nonneg hV0 hεi.le, mul_nonneg hV0 (mul_nonneg hV0 hεi.le)])
  have h2 := exp_event_le μ (N := N) (r := 2) (by norm_num) (Kf2 ω b N) (measurable_Kf2 ω b hN1)
    (fun I x => sq_nonneg _) n hn1 u hu0
    (2 * V * ε⁻¹) hE2 (by nlinarith [mul_nonneg hV0 hεi.le, mul_nonneg hV0 (mul_nonneg hV0 hεi.le)])
  have hl0 : ∀ (Z : Config N) a c, 0 ≤ Lik ω b Z a c := fun Z a c => Lik_nonneg ω b Z a c
  have hincl : {Z : Config N | CA * ε⁻¹ <
        ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω b Z i k) ^ 2} ⊆
      {Z : Config N | ∃ i : Fin N, C_R * p * M <
        ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖)} ∪
      {Z : Config N | u ≤ ∑ T ∈ tuples N 3, (fun _ _ => (1 : ℝ)) T Z * Kf3 ω b N T (fun a => Z (T a)) ∧
        ∀ i : Fin N, 2 * ((3 : ℕ) : ℝ) * (n : ℝ) *
          (∑ T ∈ (tuples N 3).filter (fun I => ∃ a, I a = i),
            (fun _ _ => (1 : ℝ)) T Z * Kf3 ω b N T (fun a => Z (T a))) ≤ u} ∪
      {Z : Config N | u ≤ ∑ T ∈ tuples N 2, (fun _ _ => (1 : ℝ)) T Z * Kf2 ω b N T (fun a => Z (T a)) ∧
        ∀ i : Fin N, 2 * ((2 : ℕ) : ℝ) * (n : ℝ) *
          (∑ T ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
            (fun _ _ => (1 : ℝ)) T Z * Kf2 ω b N T (fun a => Z (T a))) ≤ u} := by
    intro Z hZ
    by_cases hbad : Z ∈ {Z : Config N | ∃ i : Fin N, C_R * p * M <
        ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖)}
    · exact Or.inl (Or.inl hbad)
    have hrow : ∀ i, ∑ k, Lik ω b Z i k ≤ R₀ := by
      intro i
      have hb' : ∑ k, (‖Cik ω f t Z i k‖ + ‖Cik ω f t Z k i‖) ≤ C_R * p * M := by
        by_contra hcon
        exact hbad ⟨i, not_le.1 hcon⟩
      have h1 := Lik_row_le (f := f) (t := t) hN2 hb.field b Z i
      have h2 : C_R * p * M ≤ |C_R| * (p * M) := by
        have := le_abs_self C_R
        nlinarith [mul_pos (by linarith : (0:ℝ) < p) (by linarith : (0:ℝ) < M)]
      have h3 : C ≤ |C| * (p * M) := by
        have := le_abs_self C
        nlinarith [abs_nonneg C]
      have h4 : R₀ = |C_R| * (p * M) + |C| * (p * M) := by rw [hR₀, hC₂]; ring
      calc _ ≤ _ := h1
        _ ≤ C_R * p * M + C := add_le_add_left hb' C
        _ ≤ |C_R| * (p * M) + |C| * (p * M) := add_le_add h2 h3
        _ = R₀ := h4.symm
    have hR0 : 0 ≤ R₀ := mul_nonneg (mul_nonneg hC₂0 (by linarith)) (by linarith)
    have hls := Lik_symm hω b Z
    have hS3eq : ∑ T ∈ tuples N 3, (fun _ _ => (1 : ℝ)) T Z * Kf3 ω b N T (fun a => Z (T a)) =
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
          Lik ω b Z i k * Lik ω b Z i k' := by
      simp only [one_mul]
      exact sum_tuples_three (fun x y z => Lik ω b Z x y * Lik ω b Z x z)
    have hS2eq : ∑ T ∈ tuples N 2, (fun _ _ => (1 : ℝ)) T Z * Kf2 ω b N T (fun a => Z (T a)) =
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Lik ω b Z i k ^ 2 := by
      simp only [one_mul]
      exact sum_tuples_two (fun x y => Lik ω b Z x y ^ 2)
    have hbig : ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω b Z i k) ^ 2 ≤
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
          Lik ω b Z i k * Lik ω b Z i k' +
        ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Lik ω b Z i k ^ 2 := by
      rw [← sq_sum_expand (fun a c => Lik ω b Z a c)]
      refine Finset.sum_le_sum (fun i _ => ?_)
      refine pow_le_pow_left₀ (Finset.sum_nonneg (fun k _ => hl0 Z i k)) ?_ 2
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.erase_subset_erase _ (Finset.subset_univ I)) (fun k _ _ => hl0 Z i k)
    have hCAu : CA * ε⁻¹ = 2 * u := by rw [hu]; ring
    by_cases h3 : u ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
          Lik ω b Z i k * Lik ω b Z i k'
    · refine Or.inl (Or.inr ⟨by rw [hS3eq]; exact h3, fun i => ?_⟩)
      have hfil : ∑ T ∈ (tuples N 3).filter (fun I => ∃ a, I a = i),
          (fun _ _ => (1 : ℝ)) T Z * Kf3 ω b N T (fun a => Z (T a)) ≤ 3 * R₀ ^ 2 :=
        le_of_eq_of_le (Finset.sum_congr rfl (fun T _ => by simp only [one_mul]; rfl))
          (tuple3_row (fun a c => Lik ω b Z a c) (hl0 Z) hls R₀ hR0 hrow i)
      calc 2 * ((3 : ℕ) : ℝ) * (n : ℝ) * _ ≤ 2 * ((3 : ℕ) : ℝ) * (n : ℝ) * (3 * R₀ ^ 2) := by
            gcongr
        _ = 18 * (n : ℝ) * R₀ ^ 2 := by push_cast; ring
        _ ≤ u := hnum
    · refine Or.inr ⟨?_, fun i => ?_⟩
      · rw [hS2eq]
        have hZ' : CA * ε⁻¹ < ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω b Z i k) ^ 2 := hZ
        have h3' := not_le.1 h3
        linarith
      · have hfil : ∑ T ∈ (tuples N 2).filter (fun I => ∃ a, I a = i),
            (fun _ _ => (1 : ℝ)) T Z * Kf2 ω b N T (fun a => Z (T a)) ≤ 2 * R₀ ^ 2 :=
          le_of_eq_of_le (Finset.sum_congr rfl (fun T _ => by simp only [one_mul]; rfl))
            (tuple2_row (fun a c => Lik ω b Z a c) (hl0 Z) hls R₀ hR0 hrow i)
        have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
        calc 2 * ((2 : ℕ) : ℝ) * (n : ℝ) * _ ≤ 2 * ((2 : ℕ) : ℝ) * (n : ℝ) * (2 * R₀ ^ 2) := by
              gcongr
          _ = 8 * (n : ℝ) * R₀ ^ 2 := by push_cast; ring
          _ ≤ 18 * (n : ℝ) * R₀ ^ 2 := by gcongr; norm_num
          _ ≤ u := hnum
  have hq : Real.exp (-((A + 1) * p)) * 3 ≤ Real.exp (-(A * p)) := by
    have h1 : Real.exp (-((A + 1) * p)) = Real.exp (-(A * p)) * Real.exp (-p) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-p) ≤ 1 / 3 := by
      have h3 : (3 : ℝ) ≤ Real.exp p := by
        have := Real.add_one_le_exp p
        linarith
      rw [Real.exp_neg]
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    rw [h1]
    have := Real.exp_pos (-(A * p))
    nlinarith
  have hle : ∀ x y : ℝ, x ≤ y → ENNReal.ofReal (Real.exp (-y)) ≤ ENNReal.ofReal (Real.exp (-x)) :=
    fun x y hxy => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by linarith))
  have hnn : ((A + 1) * p) ≤ (n : ℝ) := hn_ge
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add hNR (h3.trans (hle _ _ hnn))))
      (h2.trans (hle _ _ hnn)))) |>.trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le,
    ← ENNReal.ofReal_add (by positivity) (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)


/-- Pointwise: a prescribed-set row sum of `C` is bounded by the outer row plus the inner `L` sum. -/
lemma norm_sum_Cik_le {ω : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (b : ℝ) {N : ℕ}
    (hN : 1 ≤ N) (I : Finset (Fin N)) (Z : Config N) (i : Fin N) :
    ‖∑ k ∈ I, Cik ω f t Z i k‖ ≤ ‖outerRow ω f t b I Z i‖ + ∑ k ∈ I.erase i, Lik ω b Z i k := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hCii : Cik ω f t Z i i = 0 := by simp [Cik]
  have h1 : ∑ k ∈ I, Cik ω f t Z i k = ∑ k ∈ I.erase i, Cik ω f t Z i k := by
    by_cases hi : i ∈ I
    · rw [← Finset.add_sum_erase _ _ hi, hCii, zero_add]
    · rw [Finset.erase_eq_of_notMem hi]
  have h2 : ∑ k ∈ I.erase i, Cik ω f t Z i k = outerRow ω f t b I Z i +
      ∑ k ∈ I.erase i, (if ‖(Z i).1 - (Z k).1‖ ≤ b then
        (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1) else 0) := by
    unfold outerRow
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun k hk => ?_)
    have hik : i ≠ k := (Finset.ne_of_mem_erase hk).symm
    simp only [Cik, hik, ↓reduceIte]
    by_cases hb : b < ‖(Z i).1 - (Z k).1‖
    · simp only [hb, not_le.2 hb, ↓reduceIte]; abel
    · simp only [hb, not_lt.1 hb, ↓reduceIte]; abel
  have h3 : ‖∑ k ∈ I.erase i, (if ‖(Z i).1 - (Z k).1‖ ≤ b then
        (N : ℝ)⁻¹ • maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1) else 0)‖ ≤
      ∑ k ∈ I.erase i, Lik ω b Z i k := by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
    unfold Lik
    split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hN0)]
    · simp
  rw [h1, h2]
  exact (norm_add_le _ _).trans (add_le_add le_rfl h3)


/-- **`eq:force` (3.3b) (R4.3.6; A.S3.6; Q16; D11).** For a fixed prescribed `I`, with parameter
`A`: `∑_i |∑_{k∈I} C_ik|² ≤ C_A ε⁻¹`. -/
theorem force_sq_sum_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ A : ℝ, 1 ≤ A → ∃ N₀ : ℕ, ∃ C_A : ℝ, ∀ N : ℕ, N₀ ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C → ∀ I : Finset (Fin N),
        ParamExceptional A N (sliceMeasure f t)
          {Z | C_A * (shortCutoff N)⁻¹ <
            ∑ i : Fin N, ‖∑ k ∈ I, Cik ω f t Z i k‖ ^ 2} := by
  classical
  intro ω hω A hA
  obtain ⟨N₁, C_o, ho⟩ := force_outer_part_le c' C hc' ω hω (A + 1) (by linarith)
  obtain ⟨N₂, C_i, hi⟩ := force_inner_sq_sum_le c' C hc' ω hω (A + 1) (by linarith)
  refine ⟨max 1 (max N₁ N₂), 2 * C_o ^ 2 + 2 * C_i, ?_⟩
  intro N hN f t hb I
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hoN := ho N (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN) f t hb I
  have hiN := hi N (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN) f t hb I
  have hε := shortCutoff_pos hN1
  have hb0 := outerScale_pos hN1
  have hNbε := force_exponent_inequalities.2.2.2 N hN1
  have hp1 := one_le_pScale hN1
  have hincl : {Z : Config N | (2 * C_o ^ 2 + 2 * C_i) * (shortCutoff N)⁻¹ <
        ∑ i : Fin N, ‖∑ k ∈ I, Cik ω f t Z i k‖ ^ 2} ⊆
      {Z : Config N | ∃ i : Fin N, C_o * outerScale N < ‖outerRow ω f t (outerScale N) I Z i‖} ∪
      {Z : Config N | C_i * (shortCutoff N)⁻¹ <
        ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k) ^ 2} := by
    intro Z hZ
    by_cases h1 : Z ∈ {Z : Config N | ∃ i : Fin N,
        C_o * outerScale N < ‖outerRow ω f t (outerScale N) I Z i‖}
    · exact Or.inl h1
    refine Or.inr ?_
    by_contra h2
    have h2' : ∑ i : Fin N, (∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k) ^ 2 ≤
        C_i * (shortCutoff N)⁻¹ := not_lt.1 h2
    have h1' : ∀ i, ‖outerRow ω f t (outerScale N) I Z i‖ ≤ C_o * outerScale N := by
      intro i
      by_contra hcon
      exact h1 ⟨i, not_le.1 hcon⟩
    have hZ' : (2 * C_o ^ 2 + 2 * C_i) * (shortCutoff N)⁻¹ <
        ∑ i : Fin N, ‖∑ k ∈ I, Cik ω f t Z i k‖ ^ 2 := hZ
    have hpt : ∀ i : Fin N, ‖∑ k ∈ I, Cik ω f t Z i k‖ ^ 2 ≤
        2 * (C_o * outerScale N) ^ 2 +
          2 * (∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k) ^ 2 := by
      intro i
      have h := norm_sum_Cik_le (ω := ω) (f := f) (t := t) (outerScale N) hN1 I Z i
      have hL : 0 ≤ ∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k :=
        Finset.sum_nonneg (fun k _ => Lik_nonneg _ _ _ _ _)
      have hn0 := norm_nonneg (∑ k ∈ I, Cik ω f t Z i k)
      have := h1' i
      nlinarith [norm_nonneg (outerRow ω f t (outerScale N) I Z i), sq_nonneg
        (‖outerRow ω f t (outerScale N) I Z i‖ - ∑ k ∈ I.erase i, Lik ω (outerScale N) Z i k)]
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hpt i)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
    have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
    have e1 : (N : ℝ) * (2 * (C_o * outerScale N) ^ 2) ≤ 2 * C_o ^ 2 * (shortCutoff N)⁻¹ := by
      have : (N : ℝ) * (2 * (C_o * outerScale N) ^ 2) = 2 * C_o ^ 2 * ((N : ℝ) * outerScale N ^ 2) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_left hNbε (by positivity)
    nlinarith
  have hq : Real.exp (-((A + 1) * pScale N)) * 2 ≤ Real.exp (-(A * pScale N)) := by
    have h1 : Real.exp (-((A + 1) * pScale N)) =
        Real.exp (-(A * pScale N)) * Real.exp (-pScale N) := by
      rw [← Real.exp_add]; congr 1; ring
    have h2 : Real.exp (-pScale N) ≤ 1 / 2 := by
      have h3 : (2 : ℝ) ≤ Real.exp (pScale N) := by
        have := Real.add_one_le_exp (pScale N)
        linarith
      rw [Real.exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) h3
    rw [h1]
    have := Real.exp_pos (-(A * pScale N))
    nlinarith
  refine (measure_mono hincl).trans ((measure_union_le _ _).trans ?_)
  refine (add_le_add hoN hiN).trans ?_
  rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
  exact ENNReal.ofReal_le_ofReal (by linarith)

end CoulombCutoff
