module

public import RieszChaos.Proofs.BeMomentsPair

/-!
# Triple second moment for i.i.d. samples

* `be_map_triple`: the law of `(x 0, x 1, x 2)` under the product measure on `Fin 3 → X` is
  `μ ⊗ (μ ⊗ μ)`;
* `be_triple_sum_sq_le`: for a kernel `h` centred in each of its three variables, the sum
  `∑_{i,j,k distinct} h(z_i,z_j,z_k)` has second moment at most `6 N³ ∫ h²`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

/-- Coordinates of a `Fin 3`-tuple as a triple. -/
def fin3Equiv (N : ℕ) : (Fin 3 → Fin N) ≃ Fin N × Fin N × Fin N where
  toFun p := (p 0, p 1, p 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv p := by
    funext a
    fin_cases a <;> rfl
  right_inv t := by simp

theorem be_inj_fin3 {N : ℕ} (p : Fin 3 → Fin N) :
    Function.Injective p ↔ (p 0 ≠ p 1 ∧ p 0 ≠ p 2 ∧ p 1 ≠ p 2) := by
  constructor
  · intro h
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
    · exact absurd (h e) (by decide)
  · rintro ⟨h1, h2, h3⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- The sum over injective triples is the triple sum over distinct indices. -/
theorem be_sum_triples_eq {N : ℕ} (h : X → X → X → ℝ) (ω : Fin N → X) :
    ∑ p : Fin 3 → Fin N, beTuple (fun x : Fin 3 → X => h (x 0) (x 1) (x 2)) p ω
      = ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ i ≠ k ∧ j ≠ k then h (ω i) (ω j) (ω k) else 0 := by
  have hR : (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then h (ω i) (ω j) (ω k) else 0)
      = ∑ t : Fin N × Fin N × Fin N,
          if t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 then h (ω t.1) (ω t.2.1) (ω t.2.2) else 0 := by
    simp only [Fintype.sum_prod_type]
  rw [hR]
  refine Fintype.sum_equiv (fin3Equiv N) _ _ (fun p => ?_)
  unfold beTuple
  have hiff := be_inj_fin3 p
  by_cases h1 : p 0 = p 1
  · have hni : ¬ Function.Injective p := fun hi => (hiff.mp hi).1 h1
    simp [hni, h1, fin3Equiv]
  by_cases h2 : p 0 = p 2
  · have hni : ¬ Function.Injective p := fun hi => (hiff.mp hi).2.1 h2
    simp [hni, h2, fin3Equiv]
  by_cases h3 : p 1 = p 2
  · have hni : ¬ Function.Injective p := fun hi => (hiff.mp hi).2.2 h3
    simp [hni, h3, fin3Equiv]
  have hi : Function.Injective p := hiff.mpr ⟨h1, h2, h3⟩
  simp [hi, h1, h2, h3, fin3Equiv]

/-- The triple `(x 0, x 1, x 2)` of the product sample on `Fin 3 → X` has law `μ ⊗ (μ ⊗ μ)`. -/
theorem be_map_triple {μ : Measure X} [IsProbabilityMeasure μ] :
    Measure.map (fun x : Fin 3 → X => (x 0, x 1, x 2)) (Measure.pi fun _ : Fin 3 => μ)
      = μ.prod (μ.prod μ) := by
  have h1 := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 0
  have h2 := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have hmp := ((MeasurePreserving.id μ).prod h2).comp h1
  have hfun : (fun x : Fin 3 → X => (x 0, x 1, x 2))
      = (Prod.map id (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => X))) ∘
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => X) 0) := by
    funext x
    simp [MeasurableEquiv.piFinTwo_apply, MeasurableEquiv.piFinSuccAbove_apply]
    constructor <;> rfl
  rw [hfun]
  exact hmp.map_eq

theorem be_integral_triple {μ : Measure X} [IsProbabilityMeasure μ] {G : X × X × X → ℝ}
    (hG : Measurable G) :
    ∫ x : Fin 3 → X, G (x 0, x 1, x 2) ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ q, G q ∂(μ.prod (μ.prod μ)) := by
  have hg3 : Measurable (fun x : Fin 3 → X => (x 0, x 1, x 2)) :=
    (measurable_pi_apply (0 : Fin 3)).prodMk
      ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))
  conv_rhs => rw [← be_map_triple (μ := μ)]
  rw [integral_map hg3.aemeasurable hG.aestronglyMeasurable]

/-- **Triple second moment (b).** For a kernel `h` centred in each of its three variables, the
sum over distinct triples `∑_{i,j,k distinct} h(z_i,z_j,z_k)` has second moment at most
`6 N³ ∫ h²` (the integral taken over the triple product law). -/
theorem be_triple_sum_sq_le {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    {h : X → X → X → ℝ}
    (hh : Measurable (fun q : X × X × X => h q.1 q.2.1 q.2.2))
    (hh2 : Integrable (fun q : X × X × X => h q.1 q.2.1 q.2.2 ^ 2) (μ.prod (μ.prod μ)))
    (hc1 : ∀ y z, ∫ x, h x y z ∂μ = 0) (hc2 : ∀ x z, ∫ y, h x y z ∂μ = 0)
    (hc3 : ∀ x y, ∫ z, h x y z ∂μ = 0) :
    ∫ ω, (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then h (ω i) (ω j) (ω k) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 6 * (N : ℝ) ^ 3 * ∫ q, h q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ)) := by
  have hg3 : Measurable (fun x : Fin 3 → X => (x 0, x 1, x 2)) :=
    (measurable_pi_apply (0 : Fin 3)).prodMk
      ((measurable_pi_apply (1 : Fin 3)).prodMk (measurable_pi_apply (2 : Fin 3)))
  have hf : Measurable (fun x : Fin 3 → X => h (x 0) (x 1) (x 2)) := by
    have := hh.comp hg3
    exact this
  have hsq : Measurable (fun q : X × X × X => h q.1 q.2.1 q.2.2 ^ 2) := hh.pow_const 2
  have hf2 : Integrable (fun x : Fin 3 → X => h (x 0) (x 1) (x 2) ^ 2)
      (Measure.pi fun _ : Fin 3 => μ) := by
    have h' : Integrable (fun q : X × X × X => h q.1 q.2.1 q.2.2 ^ 2)
        (Measure.map (fun x : Fin 3 → X => (x 0, x 1, x 2)) (Measure.pi fun _ : Fin 3 => μ)) := by
      rw [be_map_triple (μ := μ)]
      exact hh2
    exact (integrable_map_measure hsq.aestronglyMeasurable hg3.aemeasurable).mp h'
  have hc : ∀ (a : Fin 3) (y : Fin 3 → X),
      ∫ x, (fun x : Fin 3 → X => h (x 0) (x 1) (x 2)) (Function.update y a x) ∂μ = 0 := by
    intro a y
    obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by fin_cases a <;> simp
    · have e : ∀ x, h (Function.update y 0 x 0) (Function.update y 0 x 1) (Function.update y 0 x 2)
          = h x (y 1) (y 2) := by
        intro x
        simp [Function.update_apply]
      simp only [e]
      exact hc1 _ _
    · have e : ∀ x, h (Function.update y 1 x 0) (Function.update y 1 x 1) (Function.update y 1 x 2)
          = h (y 0) x (y 2) := by
        intro x
        simp [Function.update_apply]
      simp only [e]
      exact hc2 _ _
    · have e : ∀ x, h (Function.update y 2 x 0) (Function.update y 2 x 1) (Function.update y 2 x 2)
          = h (y 0) (y 1) x := by
        intro x
        simp [Function.update_apply]
      simp only [e]
      exact hc3 _ _
  have hs : ∀ ω : Fin N → X, (∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then h (ω i) (ω j) (ω k) else 0)
      = ∑ p : Fin 3 → Fin N, beTuple (fun x : Fin 3 → X => h (x 0) (x 1) (x 2)) p ω :=
    fun ω => (be_sum_triples_eq h ω).symm
  simp_rw [hs]
  have hT := be_tuple_sum_sq_le (μ := μ) (N := N) hf hf2 hc
  have hV : ∫ x : Fin 3 → X, h (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
      = ∫ q, h q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ)) :=
    be_integral_triple hsq
  calc _ ≤ ((Nat.factorial 3 : ℕ) : ℝ) * (N : ℝ) ^ 3
          * ∫ x : Fin 3 → X, h (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ) := hT
    _ = 6 * (N : ℝ) ^ 3 * ∫ q, h q.1 q.2.1 q.2.2 ^ 2 ∂(μ.prod (μ.prod μ)) := by
        rw [hV]
        norm_num [Nat.factorial]

end RieszChaos.Proofs
