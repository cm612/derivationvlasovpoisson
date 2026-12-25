module

public import RieszChaos.ProofsB.IndAPi

@[expose] public section

/-!
# IND-A2: second moment of an off-diagonal pair sum of a centred kernel

For a measurable `q : X → X → ℝ`, square integrable for `μ ⊗ μ`, and centred in each variable,
the pair average `N⁻¹ Σ_{j ≠ k} q(z_j, z_k)` under the product measure `μ^{⊗N}` satisfies
`E[(N⁻¹ Σ_{j≠k} q(z_j,z_k))²] ≤ 2 ∫ q² d(μ⊗μ)`.

Proof: the products `F_p F_{p'}` of two pair terms vanish in expectation unless `p' ∈ {p, swap p}`
(a coordinate occurring in only one factor is integrated out), and each product is bounded in
absolute value by `∫ q²` (AM-GM and the marginal law of each pair).
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- Two-point marginal: the integral of a function of the first two coordinates of a product
measure is the integral against the product of two copies of `μ`. -/
lemma inda_two_integral (μ : Measure X) [IsProbabilityMeasure μ] (G : X × X → ℝ) :
    ∫ x : Fin 2 → X, G (x 0, x 1) ∂(Measure.pi fun _ : Fin 2 => μ) = ∫ p, G p ∂(μ.prod μ) :=
  (measurePreserving_finTwoArrow μ).integral_comp' G

/-- Marginal law of a function of two injectively chosen coordinates. -/
lemma inda_two_marginal {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (g : Fin 2 → Fin N)
    (hg : Function.Injective g) (F : X → X → ℝ) (hF : Measurable (Function.uncurry F)) :
    ∫ W : Fin N → X, F (W (g 0)) (W (g 1)) ∂(Measure.pi fun _ : Fin N => μ) =
      ∫ p, F p.1 p.2 ∂(μ.prod μ) := by
  have hp : Measurable (fun x : Fin 2 → X => ((x 0, x 1) : X × X)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm : Measurable (fun x : Fin 2 → X => F (x 0) (x 1)) := hF.comp hp
  have h1 := inda_integral_marginal μ g hg (fun x : Fin 2 → X => F (x 0) (x 1)) hm
  rw [← inda_two_integral μ (fun p => F p.1 p.2)]
  exact h1

/-- Integrability of a function of two injectively chosen coordinates. -/
lemma inda_two_integrable {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (g : Fin 2 → Fin N)
    (hg : Function.Injective g) (F : X → X → ℝ) (hF : Measurable (Function.uncurry F))
    (hI : Integrable (fun p : X × X => F p.1 p.2) (μ.prod μ)) :
    Integrable (fun W : Fin N → X => F (W (g 0)) (W (g 1)))
      (Measure.pi fun _ : Fin N => μ) := by
  have hmeas : Measurable (fun W : Fin N → X => fun j => W (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  have hmp : MeasurePreserving (fun W : Fin N → X => fun j => W (g j))
      (Measure.pi fun _ : Fin N => μ) (Measure.pi fun _ : Fin 2 => μ) :=
    ⟨hmeas, inda_pi_map_comp_injective μ g hg⟩
  have hp : Measurable (fun x : Fin 2 → X => ((x 0, x 1) : X × X)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hm : Measurable (fun x : Fin 2 → X => F (x 0) (x 1)) := hF.comp hp
  have h2 : Integrable (fun x : Fin 2 → X => F (x 0) (x 1))
      (Measure.pi fun _ : Fin 2 => μ) := by
    have := (measurePreserving_finTwoArrow μ).integrable_comp (g := fun p : X × X => F p.1 p.2)
      hF.aestronglyMeasurable
    exact this.2 hI
  exact (hmp.integrable_comp hm.aestronglyMeasurable).2 h2

/-- The map `a ↦ p`-coordinates of a pair with distinct entries is injective. -/
lemma inda_pair_inj {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    Function.Injective (![a, b] : Fin 2 → Fin N) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

/-- Measurability of `W ↦ q (W x) (W y)`. -/
lemma inda_meas_pair {N : ℕ} {q : X → X → ℝ} (hqm : Measurable (Function.uncurry q)) (x y : Fin N) :
    Measurable (fun W : Fin N → X => q (W x) (W y)) :=
  by
    have hp : Measurable (fun W : Fin N → X => ((W x, W y) : X × X)) :=
      (measurable_pi_apply x).prodMk (measurable_pi_apply y)
    exact hqm.comp hp

/-- Integrability of a product of two pair terms with distinct entries (AM-GM domination). -/
lemma inda_pair_mul_integrable {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ)) {a b a' b' : Fin N}
    (hab : a ≠ b) (hab' : a' ≠ b') :
    Integrable (fun W : Fin N → X => q (W a) (W b) * q (W a') (W b'))
      (Measure.pi fun _ : Fin N => μ) := by
  have hsq : Measurable (Function.uncurry fun x y : X => q x y ^ 2) :=
    (hqm.pow_const 2)
  have h1 : Integrable (fun W : Fin N → X => q (W a) (W b) ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    inda_two_integrable μ ![a, b] (inda_pair_inj hab) (fun x y => q x y ^ 2) hsq hI
  have h2 : Integrable (fun W : Fin N → X => q (W a') (W b') ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    inda_two_integrable μ ![a', b'] (inda_pair_inj hab') (fun x y => q x y ^ 2) hsq hI
  refine Integrable.mono' (((h1.add h2)).const_mul (1 / 2 : ℝ)) ?_ ?_
  · exact ((inda_meas_pair hqm a b).mul (inda_meas_pair hqm a' b')).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun W => ?_)
    show ‖q (W a) (W b) * q (W a') (W b')‖ ≤
      1 / 2 * (q (W a) (W b) ^ 2 + q (W a') (W b') ^ 2)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (q (W a) (W b)), sq_abs (q (W a') (W b')),
      sq_nonneg (|q (W a) (W b)| - |q (W a') (W b')|)]

/-- Centring in the first slot: a product with `q(·, W b)` integrates to zero in the coordinate
`a` when `a` occurs only there. -/
lemma inda_vanish_first {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcL : ∀ y : X, ∫ x, q x y ∂μ = 0) {a b a' b' : Fin N}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha' : a' ≠ a) (hb' : b' ≠ a) :
    ∫ W : Fin N → X, q (W a) (W b) * q (W a') (W b') ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  refine inda_pi_integral_zero μ a ((inda_meas_pair hqm a b).mul (inda_meas_pair hqm a' b'))
    (inda_pair_mul_integrable μ q hqm hI hab hab') ?_
  intro W
  have e1 : ∀ y : X, q (Function.update W a y a) (Function.update W a y b) *
      q (Function.update W a y a') (Function.update W a y b') = q y (W b) * q (W a') (W b') := by
    intro y
    rw [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne ha',
      Function.update_of_ne hb']
  simp_rw [e1]
  rw [integral_mul_const, hcL (W b), zero_mul]

/-- Centring in the second slot. -/
lemma inda_vanish_second {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcR : ∀ x : X, ∫ y, q x y ∂μ = 0) {a b a' b' : Fin N}
    (hab : a ≠ b) (hab' : a' ≠ b') (ha' : a' ≠ b) (hb' : b' ≠ b) :
    ∫ W : Fin N → X, q (W a) (W b) * q (W a') (W b') ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  refine inda_pi_integral_zero μ b ((inda_meas_pair hqm a b).mul (inda_meas_pair hqm a' b'))
    (inda_pair_mul_integrable μ q hqm hI hab hab') ?_
  intro W
  have e1 : ∀ y : X, q (Function.update W b y a) (Function.update W b y b) *
      q (Function.update W b y a') (Function.update W b y b') = q (W a) y * q (W a') (W b') := by
    intro y
    rw [Function.update_self, Function.update_of_ne hab, Function.update_of_ne ha',
      Function.update_of_ne hb']
  simp_rw [e1]
  rw [integral_mul_const, hcR (W a), zero_mul]

/-- Two pair products with distinct pairs have zero expectation unless the pairs coincide
as unordered pairs: a coordinate lying in exactly one of them is integrated out. -/
lemma inda_vanish_pairs {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcL : ∀ y : X, ∫ x, q x y ∂μ = 0) (hcR : ∀ x : X, ∫ y, q x y ∂μ = 0)
    (p p' : Fin N × Fin N) (hp : p.1 ≠ p.2) (hp' : p'.1 ≠ p'.2)
    (hne : p' ≠ p) (hsw : p' ≠ p.swap) :
    ∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  by_contra hcon
  have hcase : ∃ c : Fin N, ((c = p.1 ∨ c = p.2) ∧ ¬(c = p'.1 ∨ c = p'.2)) ∨
      ((c = p'.1 ∨ c = p'.2) ∧ ¬(c = p.1 ∨ c = p.2)) := by
    by_contra hall
    have hB : ∀ c : Fin N, (c = p'.1 ∨ c = p'.2) → (c = p.1 ∨ c = p.2) := fun c hc => by
      by_contra hn; exact hall ⟨c, Or.inr ⟨hc, hn⟩⟩
    rcases hB p'.1 (Or.inl rfl) with e1 | e1 <;> rcases hB p'.2 (Or.inr rfl) with e2 | e2
    · exact hp' (e1.trans e2.symm)
    · exact hne (Prod.ext e1 e2)
    · exact hsw (Prod.ext (by simp [e1]) (by simp [e2]))
    · exact hp' (e1.trans e2.symm)
  obtain ⟨c, hc⟩ := hcase
  rcases hc with ⟨hc1, hc2⟩ | ⟨hc1, hc2⟩
  · rcases hc1 with h | h <;> subst h
    · exact hcon (inda_vanish_first μ q hqm hI hcL hp hp'
        (fun e => hc2 (Or.inl e.symm)) (fun e => hc2 (Or.inr e.symm)))
    · exact hcon (inda_vanish_second μ q hqm hI hcR hp hp'
        (fun e => hc2 (Or.inl e.symm)) (fun e => hc2 (Or.inr e.symm)))
  · rw [show (fun W : Fin N → X => q (W p.1) (W p.2) * q (W p'.1) (W p'.2)) =
        (fun W => q (W p'.1) (W p'.2) * q (W p.1) (W p.2)) from funext fun W => mul_comm _ _] at hcon
    rcases hc1 with h | h <;> subst h
    · exact hcon (inda_vanish_first μ q hqm hI hcL hp' hp
        (fun e => hc2 (Or.inl e.symm)) (fun e => hc2 (Or.inr e.symm)))
    · exact hcon (inda_vanish_second μ q hqm hI hcR hp' hp
        (fun e => hc2 (Or.inl e.symm)) (fun e => hc2 (Or.inr e.symm)))

/-- **IND-A2.** For a kernel `q` centred in each variable and square integrable under `μ ⊗ μ`,
`E[(N⁻¹ Σ_{j≠k} q(z_j,z_k))²] ≤ 2 ∫ q² d(μ⊗μ)` under the product measure `μ^{⊗N}`. -/
theorem inda_A2 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (q : X → X → ℝ)
    (hqm : Measurable (Function.uncurry q))
    (hI : Integrable (fun p : X × X => q p.1 p.2 ^ 2) (μ.prod μ))
    (hcL : ∀ y : X, ∫ x, q x y ∂μ = 0) (hcR : ∀ x : X, ∫ y, q x y ∂μ = 0) :
    ∫ W : Fin N → X,
        ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then q (W j) (W k) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ 2 * ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  classical
  let D : Finset (Fin N × Fin N) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  let Q2 : ℝ := ∫ p : X × X, q p.1 p.2 ^ 2 ∂(μ.prod μ)
  have hQ2 : 0 ≤ Q2 := integral_nonneg (fun p => sq_nonneg _)
  have hmemD : ∀ p : Fin N × Fin N, p ∈ D ↔ p.1 ≠ p.2 := fun p => by simp [D]
  have hF_int : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      Integrable (fun W : Fin N → X => q (W p.1) (W p.2) ^ 2)
        (Measure.pi fun _ : Fin N => μ) := fun p hp =>
    inda_two_integrable μ ![p.1, p.2] (inda_pair_inj hp) (fun x y => q x y ^ 2)
      (hqm.pow_const 2) hI
  have hF_sq : ∀ p : Fin N × Fin N, p.1 ≠ p.2 →
      ∫ W : Fin N → X, q (W p.1) (W p.2) ^ 2 ∂(Measure.pi fun _ : Fin N => μ) = Q2 := fun p hp =>
    inda_two_marginal μ ![p.1, p.2] (inda_pair_inj hp) (fun x y => q x y ^ 2) (hqm.pow_const 2)
  have hprod_int : ∀ p p' : Fin N × Fin N, p.1 ≠ p.2 → p'.1 ≠ p'.2 →
      Integrable (fun W : Fin N → X => q (W p.1) (W p.2) * q (W p'.1) (W p'.2))
        (Measure.pi fun _ : Fin N => μ) := fun p p' hp hp' =>
    inda_pair_mul_integrable μ q hqm hI hp hp'
  have hbd : ∀ p p' : Fin N × Fin N, p.1 ≠ p.2 → p'.1 ≠ p'.2 →
      |∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤ Q2 := by
    intro p p' hp hp'
    have hsum := ((hF_int p hp).add (hF_int p' hp')).const_mul (1 / 2 : ℝ)
    calc _ ≤ ∫ W : Fin N → X, |q (W p.1) (W p.2) * q (W p'.1) (W p'.2)|
          ∂(Measure.pi fun _ : Fin N => μ) := abs_integral_le_integral_abs
      _ ≤ ∫ W : Fin N → X, (1 / 2 : ℝ) * (q (W p.1) (W p.2) ^ 2 + q (W p'.1) (W p'.2) ^ 2)
          ∂(Measure.pi fun _ : Fin N => μ) := by
        refine integral_mono (hprod_int p p' hp hp').abs hsum (fun W => ?_)
        show |q (W p.1) (W p.2) * q (W p'.1) (W p'.2)| ≤ _
        rw [abs_mul]
        nlinarith [sq_abs (q (W p.1) (W p.2)), sq_abs (q (W p'.1) (W p'.2)),
          sq_nonneg (|q (W p.1) (W p.2)| - |q (W p'.1) (W p'.2)|)]
      _ = Q2 := by
        rw [integral_const_mul, integral_add (hF_int p hp) (hF_int p' hp'), hF_sq p hp,
          hF_sq p' hp']
        ring
  have hexp : ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) =
      ∑ p ∈ D, ∑ p' ∈ D, ∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum D (fun p hp => integrable_finsetSum D (fun p' hp' =>
      hprod_int p p' ((hmemD p).1 hp) ((hmemD p').1 hp')))]
    refine Finset.sum_congr rfl (fun p hp => ?_)
    rw [integral_finsetSum D (fun p' hp' => hprod_int p p' ((hmemD p).1 hp) ((hmemD p').1 hp'))]
  have hrow : ∀ p ∈ D, ∑ p' ∈ D,
      |∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤ 2 * Q2 := by
    intro p hp
    have hp0 := (hmemD p).1 hp
    have hle : ∀ p' ∈ D, |∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤
        (if p' ∈ ({p, p.swap} : Finset (Fin N × Fin N)) then Q2 else 0) := by
      intro p' hp'
      have hp'0 := (hmemD p').1 hp'
      split_ifs with h
      · exact hbd p p' hp0 hp'0
      · have h1 : p' ≠ p := fun e => h (by simp [e])
        have h2 : p' ≠ p.swap := fun e => h (by simp [e])
        rw [inda_vanish_pairs μ q hqm hI hcL hcR p p' hp0 hp'0 h1 h2, abs_zero]
    calc _ ≤ ∑ p' ∈ D, (if p' ∈ ({p, p.swap} : Finset (Fin N × Fin N)) then Q2 else 0) :=
          Finset.sum_le_sum hle
      _ = ∑ p' ∈ D ∩ ({p, p.swap} : Finset (Fin N × Fin N)), Q2 := Finset.sum_ite_mem _ _ (fun _ => Q2)
      _ ≤ ∑ p' ∈ ({p, p.swap} : Finset (Fin N × Fin N)), Q2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right (fun _ _ _ => hQ2)
      _ = ({p, p.swap} : Finset (Fin N × Fin N)).card • Q2 := Finset.sum_const _
      _ ≤ 2 * Q2 := by
          rw [nsmul_eq_mul]
          have hc : (({p, p.swap} : Finset (Fin N × Fin N)).card : ℝ) ≤ 2 := by
            exact_mod_cast Finset.card_le_two
          nlinarith
  have hS2 : ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 2 * (2 * Q2) := by
    rw [hexp]
    calc _ ≤ ∑ p ∈ D, ∑ p' ∈ D, |∫ W : Fin N → X, q (W p.1) (W p.2) * q (W p'.1) (W p'.2)
          ∂(Measure.pi fun _ : Fin N => μ)| :=
          Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun p' _ => le_abs_self _))
      _ ≤ ∑ p ∈ D, 2 * Q2 := Finset.sum_le_sum (fun p hp => hrow p hp)
      _ = D.card • (2 * Q2) := Finset.sum_const _
      _ ≤ (N : ℝ) ^ 2 * (2 * Q2) := by
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have hc : D.card ≤ N * N := by
            have := Finset.card_le_univ D
            simpa [Fintype.card_prod] using this
          have : (D.card : ℝ) ≤ (N : ℝ) * N := by exact_mod_cast hc
          nlinarith
  have hpoint : ∀ W : Fin N → X,
      ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then q (W j) (W k) else 0) ^ 2 =
        ((N : ℝ)⁻¹) ^ 2 * (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2 := by
    intro W
    rw [mul_pow]
    congr 2
    simp only [D, Finset.sum_filter, Fintype.sum_prod_type]
  rw [show (fun W : Fin N → X => ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N,
      if j ≠ k then q (W j) (W k) else 0) ^ 2) =
      fun W => ((N : ℝ)⁻¹) ^ 2 * (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2 from funext hpoint]
  rw [integral_const_mul]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp only [Nat.cast_zero, inv_zero, zero_pow two_ne_zero, zero_mul]
    linarith
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc ((N : ℝ)⁻¹) ^ 2 * ∫ W : Fin N → X, (∑ p ∈ D, q (W p.1) (W p.2)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
        ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) ^ 2 * (2 * Q2)) :=
          mul_le_mul_of_nonneg_left hS2 (sq_nonneg _)
      _ = 2 * Q2 := by
          have : (N : ℝ) ≠ 0 := by positivity
          field_simp

end RieszChaos.ProofsB
