module

public import RieszChaos.ProofsB.IndA2

@[expose] public section

/-!
# IND-A3: second moment of a sum over distinct triples

For a measurable `m : X → X → X → ℝ`, square integrable under the product measure of three copies of
`μ` (as a function on `Fin 3 → X`), and centred in each of its three variables, the triple average
`N⁻² Σ_{i,j,k distinct} m(z_i,z_j,z_k)` under `μ^{⊗N}` satisfies
`E[(N⁻² Σ_{distinct} m)²] ≤ 6 N⁻¹ ∫ m²`.

Proof: `E[F_t F_{t'}]` vanishes unless the two triples have the same range (a coordinate lying in
exactly one of them is integrated out); for equal ranges `|E[F_t F_{t'}]| ≤ ∫ m²` (AM-GM), and at
most six triples `t'` share the range of a given `t` (they are reorderings of `t`).
-/

open MeasureTheory ProbabilityTheory Set Filter Finset
open scoped ENNReal

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X]

/-- Marginal integrability on an injective family of coordinates. -/
lemma inda_marg_integrable {M N : Type*} [Fintype M] [Fintype N] (μ : Measure X)
    [IsProbabilityMeasure μ] (g : M → N) (hg : Function.Injective g) (G : (M → X) → ℝ)
    (hG : Measurable G) (hI : Integrable G (Measure.pi fun _ : M => μ)) :
    Integrable (fun W : N → X => G (fun j => W (g j))) (Measure.pi fun _ : N => μ) := by
  have hmeas : Measurable (fun W : N → X => fun j => W (g j)) :=
    Measurable.of_eval (fun j => measurable_pi_apply (g j))
  have hmp : MeasurePreserving (fun W : N → X => fun j => W (g j))
      (Measure.pi fun _ : N => μ) (Measure.pi fun _ : M => μ) :=
    ⟨hmeas, inda_pi_map_comp_injective μ g hg⟩
  exact (hmp.integrable_comp hG.aestronglyMeasurable).2 hI

/-- Injectivity of three distinct indices. -/
lemma inda_inj3 {N : ℕ} {a b e : Fin N} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) :
    Function.Injective (![a, b, e] : Fin 3 → Fin N) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

/-- Measurability of `W ↦ m (W a) (W b) (W e)`. -/
lemma inda_tri_meas {N : ℕ} {m : X → X → X → ℝ}
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2))) (a b e : Fin N) :
    Measurable (fun W : Fin N → X => m (W a) (W b) (W e)) := by
  have hp : Measurable (fun W : Fin N → X => (![W a, W b, W e] : Fin 3 → X)) :=
    Measurable.of_eval (fun j => by fin_cases j <;> simp [measurable_pi_apply])
  exact hmeas.comp hp

/-- Integrability of a product of two triple terms with distinct entries (AM-GM domination). -/
lemma inda_tri_mul_integrable {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    {a b e a' b' e' : Fin N} (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e)
    (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e') :
    Integrable (fun W : Fin N → X => m (W a) (W b) (W e) * m (W a') (W b') (W e'))
      (Measure.pi fun _ : Fin N => μ) := by
  have hsq : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) := hmeas.pow_const 2
  have h1 : Integrable (fun W : Fin N → X => m (W a) (W b) (W e) ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    inda_marg_integrable μ ![a, b, e] (inda_inj3 hab hbe hae) _ hsq hI
  have h2 : Integrable (fun W : Fin N → X => m (W a') (W b') (W e') ^ 2)
      (Measure.pi fun _ : Fin N => μ) :=
    inda_marg_integrable μ ![a', b', e'] (inda_inj3 hab' hbe' hae') _ hsq hI
  refine Integrable.mono' (((h1.add h2)).const_mul (1 / 2 : ℝ)) ?_ ?_
  · exact ((inda_tri_meas hmeas a b e).mul (inda_tri_meas hmeas a' b' e')).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun W => ?_)
    show ‖m (W a) (W b) (W e) * m (W a') (W b') (W e')‖ ≤
      1 / 2 * (m (W a) (W b) (W e) ^ 2 + m (W a') (W b') (W e') ^ 2)
    rw [Real.norm_eq_abs, abs_mul]
    nlinarith [sq_abs (m (W a) (W b) (W e)), sq_abs (m (W a') (W b') (W e')),
      sq_nonneg (|m (W a) (W b) (W e)| - |m (W a') (W b') (W e')|)]

/-- Centring in the first slot of a triple product. -/
lemma inda_tri_slot0 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc0 : ∀ y z : X, ∫ x, m x y z ∂μ = 0) {a b e a' b' e' : Fin N}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e')
    (h1 : a' ≠ a) (h2 : b' ≠ a) (h3 : e' ≠ a) :
    ∫ W : Fin N → X, m (W a) (W b) (W e) * m (W a') (W b') (W e')
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  refine inda_pi_integral_zero μ a ((inda_tri_meas hmeas a b e).mul
    (inda_tri_meas hmeas a' b' e'))
    (inda_tri_mul_integrable μ m hmeas hI hab hbe hae hab' hbe' hae') ?_
  intro W
  have e1 : ∀ y : X, m (Function.update W a y a) (Function.update W a y b) (Function.update W a y e) *
      m (Function.update W a y a') (Function.update W a y b') (Function.update W a y e') =
      m y (W b) (W e) * m (W a') (W b') (W e') := by
    intro y
    rw [Function.update_self, Function.update_of_ne hab.symm, Function.update_of_ne hae.symm,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  simp_rw [e1]
  rw [integral_mul_const, hc0 (W b) (W e), zero_mul]

/-- Centring in the second slot of a triple product. -/
lemma inda_tri_slot1 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc1 : ∀ x z : X, ∫ y, m x y z ∂μ = 0) {a b e a' b' e' : Fin N}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e')
    (h1 : a' ≠ b) (h2 : b' ≠ b) (h3 : e' ≠ b) :
    ∫ W : Fin N → X, m (W a) (W b) (W e) * m (W a') (W b') (W e')
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  refine inda_pi_integral_zero μ b ((inda_tri_meas hmeas a b e).mul
    (inda_tri_meas hmeas a' b' e'))
    (inda_tri_mul_integrable μ m hmeas hI hab hbe hae hab' hbe' hae') ?_
  intro W
  have e1 : ∀ y : X, m (Function.update W b y a) (Function.update W b y b) (Function.update W b y e) *
      m (Function.update W b y a') (Function.update W b y b') (Function.update W b y e') =
      m (W a) y (W e) * m (W a') (W b') (W e') := by
    intro y
    rw [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hbe.symm,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  simp_rw [e1]
  rw [integral_mul_const, hc1 (W a) (W e), zero_mul]

/-- Centring in the third slot of a triple product. -/
lemma inda_tri_slot2 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc2 : ∀ x y : X, ∫ z, m x y z ∂μ = 0) {a b e a' b' e' : Fin N}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e')
    (h1 : a' ≠ e) (h2 : b' ≠ e) (h3 : e' ≠ e) :
    ∫ W : Fin N → X, m (W a) (W b) (W e) * m (W a') (W b') (W e')
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  refine inda_pi_integral_zero μ e ((inda_tri_meas hmeas a b e).mul
    (inda_tri_meas hmeas a' b' e'))
    (inda_tri_mul_integrable μ m hmeas hI hab hbe hae hab' hbe' hae') ?_
  intro W
  have e1 : ∀ y : X, m (Function.update W e y a) (Function.update W e y b) (Function.update W e y e) *
      m (Function.update W e y a') (Function.update W e y b') (Function.update W e y e') =
      m (W a) (W b) y * m (W a') (W b') (W e') := by
    intro y
    rw [Function.update_self, Function.update_of_ne hae, Function.update_of_ne hbe,
      Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
  simp_rw [e1]
  rw [integral_mul_const, hc2 (W a) (W b), zero_mul]

/-- A coordinate `c` of the first triple, not in the second, is integrated out. -/
lemma inda_tri_vanish {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc0 : ∀ y z : X, ∫ x, m x y z ∂μ = 0) (hc1 : ∀ x z : X, ∫ y, m x y z ∂μ = 0)
    (hc2 : ∀ x y : X, ∫ z, m x y z ∂μ = 0) {a b e a' b' e' c : Fin N}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e')
    (hc : c = a ∨ c = b ∨ c = e) (hc' : c ≠ a' ∧ c ≠ b' ∧ c ≠ e') :
    ∫ W : Fin N → X, m (W a) (W b) (W e) * m (W a') (W b') (W e')
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  rcases hc with rfl | rfl | rfl
  · exact inda_tri_slot0 μ m hmeas hI hc0 hab hbe hae hab' hbe' hae'
      (fun h => hc'.1 h.symm) (fun h => hc'.2.1 h.symm) (fun h => hc'.2.2 h.symm)
  · exact inda_tri_slot1 μ m hmeas hI hc1 hab hbe hae hab' hbe' hae'
      (fun h => hc'.1 h.symm) (fun h => hc'.2.1 h.symm) (fun h => hc'.2.2 h.symm)
  · exact inda_tri_slot2 μ m hmeas hI hc2 hab hbe hae hab' hbe' hae'
      (fun h => hc'.1 h.symm) (fun h => hc'.2.1 h.symm) (fun h => hc'.2.2 h.symm)


/-- At most six triples `t'` of distinct entries have the same range as a fixed triple `(a,b,e)`. -/
lemma inda_tri_count {N : ℕ} (a b e : Fin N) (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) :
    (univ.filter (fun t : Fin N × Fin N × Fin N => (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧
      ∀ c : Fin N, (c = a ∨ c = b ∨ c = e) ↔ (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2))).card ≤ 6 := by
  classical
  set S := univ.filter (fun t : Fin N × Fin N × Fin N => (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧
      ∀ c : Fin N, (c = a ∨ c = b ∨ c = e) ↔ (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2)) with hS
  let v : Fin 3 → Fin N := ![a, b, e]
  let u : Fin N × Fin N × Fin N → Fin 3 → Fin N := fun t => ![t.1, t.2.1, t.2.2]
  let f : Fin N × Fin N × Fin N → (Fin 3 → Fin 3) := fun t x =>
    if h : ∃ y : Fin 3, v y = u t x then Classical.choose h else 0
  have hmemS : ∀ t, t ∈ S ↔ (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) ∧
      ∀ c : Fin N, (c = a ∨ c = b ∨ c = e) ↔ (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) := fun t => by
    simp [hS]
  have hfv : ∀ t ∈ S, ∀ x, v (f t x) = u t x := by
    intro t ht x
    have hin : u t x = t.1 ∨ u t x = t.2.1 ∨ u t x = t.2.2 := by
      fin_cases x <;> simp [u]
    have hex : ∃ y : Fin 3, v y = u t x := by
      have h2 := ((hmemS t).1 ht).2 (u t x)
      rcases h2.2 hin with h | h | h
      · exact ⟨0, by simp [v, h]⟩
      · exact ⟨1, by simp [v, h]⟩
      · exact ⟨2, by simp [v, h]⟩
    simp only [f]
    rw [dif_pos hex]
    exact Classical.choose_spec hex
  have hinj : ∀ t ∈ S, Function.Injective (u t) := by
    intro t ht
    obtain ⟨⟨h1, h2, h3⟩, _⟩ := (hmemS t).1 ht
    exact inda_inj3 h1 h2 h3
  calc _ ≤ (univ.filter (fun g : Fin 3 → Fin 3 => Function.Injective g)).card := by
        refine Finset.card_le_card_of_injOn f ?_ ?_
        · intro t ht
          have ht' : t ∈ S := by simpa [S] using ht
          simp only [Finset.coe_filter, Set.mem_setOf_eq, Finset.mem_univ, true_and]
          intro x y hxy
          apply hinj t ht'
          rw [← hfv t ht' x, ← hfv t ht' y, hxy]
        · intro t1 ht1 t2 ht2 heq
          have ht1' : t1 ∈ S := by simpa [S] using ht1
          have ht2' : t2 ∈ S := by simpa [S] using ht2
          have hu : u t1 = u t2 := by
            funext x
            rw [← hfv t1 ht1' x, ← hfv t2 ht2' x, heq]
          have h0 := congrFun hu 0
          have h1 := congrFun hu 1
          have h2 := congrFun hu 2
          simp [u] at h0 h1 h2
          exact Prod.ext h0 (Prod.ext h1 h2)
    _ = 6 := by decide


/-- Two triple products with distinct entries have zero expectation unless the two triples have
the same range. -/
lemma inda_tri_zero_of_ne_range {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ]
    (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc0 : ∀ y z : X, ∫ x, m x y z ∂μ = 0) (hc1 : ∀ x z : X, ∫ y, m x y z ∂μ = 0)
    (hc2 : ∀ x y : X, ∫ z, m x y z ∂μ = 0) {a b e a' b' e' : Fin N}
    (hab : a ≠ b) (hbe : b ≠ e) (hae : a ≠ e) (hab' : a' ≠ b') (hbe' : b' ≠ e') (hae' : a' ≠ e')
    (hn : ¬ ∀ c : Fin N, (c = a ∨ c = b ∨ c = e) ↔ (c = a' ∨ c = b' ∨ c = e')) :
    ∫ W : Fin N → X, m (W a) (W b) (W e) * m (W a') (W b') (W e')
      ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
  have hex : ∃ c : Fin N, ((c = a ∨ c = b ∨ c = e) ∧ ¬(c = a' ∨ c = b' ∨ c = e')) ∨
      ((c = a' ∨ c = b' ∨ c = e') ∧ ¬(c = a ∨ c = b ∨ c = e)) := by
    by_contra hall
    apply hn
    intro c
    constructor
    · intro hc
      by_contra hn'
      exact hall ⟨c, Or.inl ⟨hc, hn'⟩⟩
    · intro hc
      by_contra hn'
      exact hall ⟨c, Or.inr ⟨hc, hn'⟩⟩
  obtain ⟨c, hc⟩ := hex
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact inda_tri_vanish μ m hmeas hI hc0 hc1 hc2 hab hbe hae hab' hbe' hae' h1
      ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr (Or.inl h)), fun h => h2 (Or.inr (Or.inr h))⟩
  · rw [show (fun W : Fin N → X => m (W a) (W b) (W e) * m (W a') (W b') (W e')) =
        (fun W => m (W a') (W b') (W e') * m (W a) (W b) (W e)) from funext fun W => mul_comm _ _]
    exact inda_tri_vanish μ m hmeas hI hc0 hc1 hc2 hab' hbe' hae' hab hbe hae h1
      ⟨fun h => h2 (Or.inl h), fun h => h2 (Or.inr (Or.inl h)), fun h => h2 (Or.inr (Or.inr h))⟩

/-- **IND-A3.** For a kernel `m` on triples, centred in each variable and square integrable,
`E[(N⁻² Σ_{i,j,k distinct} m(z_i,z_j,z_k))²] ≤ 6 N⁻¹ ∫ m²` under `μ^{⊗N}`. -/
theorem inda_A3 {N : ℕ} (μ : Measure X) [IsProbabilityMeasure μ] (m : X → X → X → ℝ)
    (hmeas : Measurable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2)))
    (hI : Integrable (fun x : Fin 3 → X => m (x 0) (x 1) (x 2) ^ 2) (Measure.pi fun _ : Fin 3 => μ))
    (hc0 : ∀ y z : X, ∫ x, m x y z ∂μ = 0) (hc1 : ∀ x z : X, ∫ y, m x y z ∂μ = 0)
    (hc2 : ∀ x y : X, ∫ z, m x y z ∂μ = 0) :
    ∫ W : Fin N → X,
        (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤
      6 * (N : ℝ)⁻¹ * ∫ x : Fin 3 → X, m (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ) := by
  classical
  let D : Finset (Fin N × Fin N × Fin N) :=
    univ.filter (fun t => t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2)
  let M2 : ℝ := ∫ x : Fin 3 → X, m (x 0) (x 1) (x 2) ^ 2 ∂(Measure.pi fun _ : Fin 3 => μ)
  have hM2 : 0 ≤ M2 := integral_nonneg (fun x => sq_nonneg _)
  have hmemD : ∀ t : Fin N × Fin N × Fin N, t ∈ D ↔ (t.1 ≠ t.2.1 ∧ t.2.1 ≠ t.2.2 ∧ t.1 ≠ t.2.2) :=
    fun t => by simp [D]
  have hF_sq : ∀ t ∈ D, ∫ W : Fin N → X, m (W t.1) (W t.2.1) (W t.2.2) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) = M2 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
    exact inda_integral_marginal μ ![t.1, t.2.1, t.2.2] (inda_inj3 h1 h2 h3)
      (fun x => m (x 0) (x 1) (x 2) ^ 2) (hmeas.pow_const 2)
  have hprod : ∀ t ∈ D, ∀ t' ∈ D, Integrable
      (fun W : Fin N → X => m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2))
      (Measure.pi fun _ : Fin N => μ) := by
    intro t ht t' ht'
    obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
    obtain ⟨h1', h2', h3'⟩ := (hmemD t').1 ht'
    exact inda_tri_mul_integrable μ m hmeas hI h1 h2 h3 h1' h2' h3'
  have hbd : ∀ t ∈ D, ∀ t' ∈ D,
      |∫ W : Fin N → X, m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤ M2 := by
    intro t ht t' ht'
    have hi1 := (hprod t ht t' ht').abs
    have hi2 : Integrable (fun W : Fin N → X =>
        (1 / 2 : ℝ) * (m (W t.1) (W t.2.1) (W t.2.2) ^ 2 + m (W t'.1) (W t'.2.1) (W t'.2.2) ^ 2))
        (Measure.pi fun _ : Fin N => μ) := by
      obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
      obtain ⟨h1', h2', h3'⟩ := (hmemD t').1 ht'
      have a1 : Integrable (fun W : Fin N → X => m (W t.1) (W t.2.1) (W t.2.2) ^ 2)
          (Measure.pi fun _ : Fin N => μ) :=
        inda_marg_integrable μ ![t.1, t.2.1, t.2.2] (inda_inj3 h1 h2 h3) _ (hmeas.pow_const 2) hI
      have a2 : Integrable (fun W : Fin N → X => m (W t'.1) (W t'.2.1) (W t'.2.2) ^ 2)
          (Measure.pi fun _ : Fin N => μ) :=
        inda_marg_integrable μ ![t'.1, t'.2.1, t'.2.2] (inda_inj3 h1' h2' h3') _
          (hmeas.pow_const 2) hI
      exact (a1.add a2).const_mul _
    calc _ ≤ ∫ W : Fin N → X,
          |m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)|
          ∂(Measure.pi fun _ : Fin N => μ) := abs_integral_le_integral_abs
      _ ≤ ∫ W : Fin N → X, (1 / 2 : ℝ) * (m (W t.1) (W t.2.1) (W t.2.2) ^ 2 +
            m (W t'.1) (W t'.2.1) (W t'.2.2) ^ 2) ∂(Measure.pi fun _ : Fin N => μ) := by
        refine integral_mono hi1 hi2 (fun W => ?_)
        show |m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)| ≤ _
        rw [abs_mul]
        nlinarith [sq_abs (m (W t.1) (W t.2.1) (W t.2.2)), sq_abs (m (W t'.1) (W t'.2.1) (W t'.2.2)),
          sq_nonneg (|m (W t.1) (W t.2.1) (W t.2.2)| - |m (W t'.1) (W t'.2.1) (W t'.2.2)|)]
      _ = M2 := by
        have a1 : Integrable (fun W : Fin N → X => m (W t.1) (W t.2.1) (W t.2.2) ^ 2)
            (Measure.pi fun _ : Fin N => μ) := by
          obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
          exact inda_marg_integrable μ ![t.1, t.2.1, t.2.2] (inda_inj3 h1 h2 h3) _
            (hmeas.pow_const 2) hI
        have a2 : Integrable (fun W : Fin N → X => m (W t'.1) (W t'.2.1) (W t'.2.2) ^ 2)
            (Measure.pi fun _ : Fin N => μ) := by
          obtain ⟨h1', h2', h3'⟩ := (hmemD t').1 ht'
          exact inda_marg_integrable μ ![t'.1, t'.2.1, t'.2.2] (inda_inj3 h1' h2' h3') _
            (hmeas.pow_const 2) hI
        rw [integral_const_mul, integral_add a1 a2, hF_sq t ht, hF_sq t' ht']
        ring
  have hexp : ∫ W : Fin N → X, (∑ t ∈ D, m (W t.1) (W t.2.1) (W t.2.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) =
      ∑ t ∈ D, ∑ t' ∈ D, ∫ W : Fin N → X,
        m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)
          ∂(Measure.pi fun _ : Fin N => μ) := by
    simp_rw [sq, Finset.sum_mul_sum]
    rw [integral_finsetSum D (fun t ht => integrable_finsetSum D (fun t' ht' => hprod t ht t' ht'))]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [integral_finsetSum D (fun t' ht' => hprod t ht t' ht')]
  have hcount : ∀ t ∈ D, (D.filter (fun t' : Fin N × Fin N × Fin N =>
      ∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔ (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2))).card
        ≤ 6 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
    refine le_trans (Finset.card_le_card ?_) (inda_tri_count t.1 t.2.1 t.2.2 h1 h2 h3)
    intro t' ht'
    rw [Finset.mem_filter] at ht'
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, ((hmemD t').1 ht'.1), ht'.2⟩
  have hrow : ∀ t ∈ D, ∑ t' ∈ D,
      |∫ W : Fin N → X, m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)
        ∂(Measure.pi fun _ : Fin N => μ)| ≤ 6 * M2 := by
    intro t ht
    obtain ⟨h1, h2, h3⟩ := (hmemD t).1 ht
    have hle : ∀ t' ∈ D,
        |∫ W : Fin N → X, m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)
          ∂(Measure.pi fun _ : Fin N => μ)| ≤
        (if (∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
            (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2)) then M2 else 0) := by
      intro t' ht'
      obtain ⟨h1', h2', h3'⟩ := (hmemD t').1 ht'
      by_cases hP : ∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
          (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2)
      · rw [if_pos hP]
        exact hbd t ht t' ht'
      · rw [if_neg hP, inda_tri_zero_of_ne_range μ m hmeas hI hc0 hc1 hc2 h1 h2 h3 h1' h2' h3' hP]
        simp
    calc _ ≤ ∑ t' ∈ D, (if (∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
            (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2)) then M2 else 0) := Finset.sum_le_sum hle
      _ = ∑ t' ∈ D.filter (fun t' : Fin N × Fin N × Fin N =>
            ∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
              (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2)), M2 :=
          (Finset.sum_filter _ _).symm
      _ = (D.filter (fun t' : Fin N × Fin N × Fin N =>
            ∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
              (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2))).card • M2 := Finset.sum_const _
      _ ≤ 6 * M2 := by
          rw [nsmul_eq_mul]
          have hc : ((D.filter (fun t' : Fin N × Fin N × Fin N =>
              ∀ c : Fin N, (c = t.1 ∨ c = t.2.1 ∨ c = t.2.2) ↔
                (c = t'.1 ∨ c = t'.2.1 ∨ c = t'.2.2))).card : ℝ) ≤ 6 := by
            exact_mod_cast hcount t ht
          nlinarith
  have hS2 : ∫ W : Fin N → X, (∑ t ∈ D, m (W t.1) (W t.2.1) (W t.2.2)) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) ^ 3 * (6 * M2) := by
    rw [hexp]
    calc _ ≤ ∑ t ∈ D, ∑ t' ∈ D, |∫ W : Fin N → X,
          m (W t.1) (W t.2.1) (W t.2.2) * m (W t'.1) (W t'.2.1) (W t'.2.2)
            ∂(Measure.pi fun _ : Fin N => μ)| :=
          Finset.sum_le_sum (fun t _ => Finset.sum_le_sum (fun t' _ => le_abs_self _))
      _ ≤ ∑ t ∈ D, 6 * M2 := Finset.sum_le_sum (fun t ht => hrow t ht)
      _ = D.card • (6 * M2) := Finset.sum_const _
      _ ≤ (N : ℝ) ^ 3 * (6 * M2) := by
          rw [nsmul_eq_mul]
          apply mul_le_mul_of_nonneg_right _ (by linarith)
          have hc : D.card ≤ N * (N * N) := by
            have := Finset.card_le_univ D
            simpa [Fintype.card_prod, mul_assoc] using this
          have : (D.card : ℝ) ≤ (N : ℝ) * ((N : ℝ) * N) := by exact_mod_cast hc
          nlinarith
  have hpoint : ∀ W : Fin N → X,
      (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0) ^ 2 =
        (((N : ℝ)⁻¹) ^ 2) ^ 2 * (∑ t ∈ D, m (W t.1) (W t.2.1) (W t.2.2)) ^ 2 := by
    intro W
    rw [mul_pow]
    congr 2
    simp only [D, Finset.sum_filter, Fintype.sum_prod_type]
  rw [show (fun W : Fin N → X => (((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
          if i ≠ j ∧ j ≠ k ∧ i ≠ k then m (W i) (W j) (W k) else 0) ^ 2) =
      fun W => (((N : ℝ)⁻¹) ^ 2) ^ 2 * (∑ t ∈ D, m (W t.1) (W t.2.1) (W t.2.2)) ^ 2
      from funext hpoint]
  rw [integral_const_mul]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    calc (((N : ℝ)⁻¹) ^ 2) ^ 2 * ∫ W : Fin N → X, (∑ t ∈ D, m (W t.1) (W t.2.1) (W t.2.2)) ^ 2
          ∂(Measure.pi fun _ : Fin N => μ)
        ≤ (((N : ℝ)⁻¹) ^ 2) ^ 2 * ((N : ℝ) ^ 3 * (6 * M2)) :=
          mul_le_mul_of_nonneg_left hS2 (by positivity)
      _ = 6 * (N : ℝ)⁻¹ * M2 := by
          have : (N : ℝ) ≠ 0 := by positivity
          field_simp

end RieszChaos.ProofsB
