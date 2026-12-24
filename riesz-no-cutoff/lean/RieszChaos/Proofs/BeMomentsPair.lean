module

public import RieszChaos.Proofs.BeMoments

/-!
# Pair statistics for i.i.d. samples

Conversions between the `Fin 2`-tuple statistics of `RieszChaos.Proofs.BeMoments` and the
double sums `∑ i, ∑ j, if i ≠ j then ... else 0` over the sample, together with:

* `be_integral_pi2`, `be_map_pair`, `be_integral_pair`, `be_integrable_pair`: the law of a pair
  `(ω i, ω j)`, `i ≠ j`, is `μ ⊗ μ`;
* `be_card_pair`: counting identity used for the overlap bounds.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X]

theorem be_inj_fin2 {N : ℕ} (p : Fin 2 → Fin N) : Function.Injective p ↔ p 0 ≠ p 1 := by
  constructor
  · intro h h01
    have : (0 : Fin 2) = 1 := h h01
    exact absurd this (by decide)
  · intro h a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Integral over the two-coordinate product sample. -/
theorem be_integral_pi2 {μ : Measure X} [IsProbabilityMeasure μ] (G : X × X → ℝ) :
    ∫ x : Fin 2 → X, G (x 0, x 1) ∂(Measure.pi fun _ : Fin 2 => μ)
      = ∫ q, G q ∂(μ.prod μ) := by
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  have h := hmp.integral_comp' (fun q : X × X => G q)
  simpa [MeasurableEquiv.piFinTwo_apply] using h

/-- The law of `(ω i, ω j)` for distinct `i`, `j` is the product `μ ⊗ μ`. -/
theorem be_map_pair {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) :
    Measure.map (fun ω : Fin N → X => (ω i, ω j)) (Measure.pi fun _ : Fin N => μ)
      = μ.prod μ := by
  have hinj : Function.Injective (![i, j] : Fin 2 → Fin N) := by
    rw [be_inj_fin2]
    simpa using hij
  have h1 := be_map_tuple (μ := μ) hinj
  have h2 := (measurePreserving_piFinTwo (fun _ : Fin 2 => μ)).map_eq
  have hm : Measurable (fun ω : Fin N → X => fun a : Fin 2 => ω (![i, j] a)) :=
    measurable_pi_iff.mpr fun a => measurable_pi_apply _
  have hcomp : (fun ω : Fin N → X => (ω i, ω j))
      = (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => X)) ∘
        (fun ω : Fin N → X => fun a : Fin 2 => ω (![i, j] a)) := by
    funext ω
    simp [MeasurableEquiv.piFinTwo_apply]
  rw [hcomp, ← Measure.map_map (MeasurableEquiv.measurable _) hm, h1, h2]

theorem be_integral_pair {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {G : X × X → ℝ} (hG : Measurable G) :
    ∫ ω, G (ω i, ω j) ∂(Measure.pi fun _ : Fin N => μ) = ∫ q, G q ∂(μ.prod μ) := by
  have hmeas : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  rw [← be_map_pair (μ := μ) hij, integral_map hmeas.aemeasurable hG.aestronglyMeasurable]

theorem be_integrable_pair {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) {G : X × X → ℝ} (hG : Measurable G) (hI : Integrable G (μ.prod μ)) :
    Integrable (fun ω : Fin N → X => G (ω i, ω j)) (Measure.pi fun _ : Fin N => μ) := by
  have hmeas : Measurable (fun ω : Fin N → X => (ω i, ω j)) :=
    (measurable_pi_apply i).prodMk (measurable_pi_apply j)
  have h := (integrable_map_measure hG.aestronglyMeasurable hmeas.aemeasurable
    (μ := Measure.pi fun _ : Fin N => μ) (f := fun ω : Fin N → X => (ω i, ω j)))
  rw [be_map_pair (μ := μ) hij] at h
  exact h.mp hI

/-- Integrability of a function of two coordinates of the two-point sample. -/
theorem be_integrable_pi2 {μ : Measure X} [IsProbabilityMeasure μ] {G : X × X → ℝ}
    (hI : Integrable G (μ.prod μ)) :
    Integrable (fun x : Fin 2 → X => G (x 0, x 1)) (Measure.pi fun _ : Fin 2 => μ) := by
  have hmp := measurePreserving_piFinTwo (fun _ : Fin 2 => μ)
  refine ((hmp.integrable_comp_emb (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => X)).measurableEmbedding).mpr hI).congr ?_
  exact Filter.Eventually.of_forall fun x => by simp [MeasurableEquiv.piFinTwo_apply]

/-- Pair sums: the double sum over distinct indices is the `Fin 2`-tuple statistic. -/
theorem be_sum_pairs_eq {N : ℕ} (F : X → X → ℝ) (ω : Fin N → X) :
    ∑ p : Fin 2 → Fin N, beTuple (fun x : Fin 2 → X => F (x 0) (x 1)) p ω
      = ∑ i : Fin N, ∑ j : Fin N, if i ≠ j then F (ω i) (ω j) else 0 := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (finTwoArrowEquiv (Fin N)) _ _ (fun p => ?_)
  unfold beTuple
  have hiff := be_inj_fin2 p
  by_cases h : p 0 = p 1
  · have hni : ¬ Function.Injective p := fun hi => (hiff.mp hi) h
    simp [hni, h, finTwoArrowEquiv]
  · have hi : Function.Injective p := hiff.mpr h
    simp [hi, h, finTwoArrowEquiv]

/-- Counting identity: for fixed `b` and value `c`, `q ↦ [q b = c]` sums to `N`. -/
theorem be_card_pair {N : ℕ} (b : Fin 2) (c : Fin N) :
    ∑ q : Fin 2 → Fin N, (if q b = c then (1 : ℝ) else 0) = N := by
  have hinner : ∀ x : Fin N, (∑ _y : Fin N, (if x = c then (1 : ℝ) else 0))
      = if x = c then (N : ℝ) else 0 := by
    intro x
    split_ifs <;> simp
  obtain h | h : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  · subst h
    rw [show (∑ q : Fin 2 → Fin N, (if q 0 = c then (1 : ℝ) else 0))
        = ∑ x : Fin N × Fin N, (if x.1 = c then (1 : ℝ) else 0) from
          Fintype.sum_equiv (finTwoArrowEquiv (Fin N)) _ _ (fun q => rfl),
      Fintype.sum_prod_type]
    simp only [hinner]
    rw [Finset.sum_ite_eq']
    simp
  · subst h
    rw [show (∑ q : Fin 2 → Fin N, (if q 1 = c then (1 : ℝ) else 0))
        = ∑ x : Fin N × Fin N, (if x.2 = c then (1 : ℝ) else 0) from
          Fintype.sum_equiv (finTwoArrowEquiv (Fin N)) _ _ (fun q => rfl),
      Fintype.sum_prod_type, Finset.sum_comm]
    simp only [hinner]
    rw [Finset.sum_ite_eq']
    simp

/-- Disjoint sub-tuples of an i.i.d. sample are independent: the expectation of a product of a
function of one sub-tuple and a function of the other factorises. -/
theorem be_integral_mul_disjoint {μ : Measure X} [IsProbabilityMeasure μ] {N n m : ℕ}
    {p : Fin n → Fin N} {q : Fin m → Fin N} (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ a b, p a ≠ q b)
    {F : (Fin n → X) → ℝ} {G : (Fin m → X) → ℝ} (hF : Measurable F) (hG : Measurable G) :
    ∫ ω, F (fun a => ω (p a)) * G (fun b => ω (q b)) ∂(Measure.pi fun _ : Fin N => μ)
      = (∫ x, F x ∂(Measure.pi fun _ : Fin n => μ)) * ∫ x, G x ∂(Measure.pi fun _ : Fin m => μ) := by
  set S : Finset (Fin N) := Finset.univ.image p with hS
  set T : Finset (Fin N) := Finset.univ.image q with hT
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro x hxS hxT
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hxS
    obtain ⟨b, -, hb⟩ := Finset.mem_image.mp hxT
    exact hpq a b hb.symm
  have hind : iIndepFun (fun (i : Fin N) (ω : Fin N → X) => ω i)
      (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (fun _ => measurable_id.aemeasurable)
  have hI := hind.indepFun_finset S T hST (fun i => measurable_pi_apply i)
  let φ : (S → X) → ℝ := fun v =>
    F (fun a => v ⟨p a, Finset.mem_image_of_mem p (Finset.mem_univ a)⟩)
  let ψ : (T → X) → ℝ := fun v =>
    G (fun b => v ⟨q b, Finset.mem_image_of_mem q (Finset.mem_univ b)⟩)
  have hφ : Measurable φ := hF.comp (measurable_pi_iff.mpr fun a => measurable_pi_apply _)
  have hψ : Measurable ψ := hG.comp (measurable_pi_iff.mpr fun b => measurable_pi_apply _)
  have hIφ := hI.comp hφ hψ
  have hX : Measurable (φ ∘ fun ω : Fin N → X => fun (s : S) => ω s) :=
    hφ.comp (measurable_pi_iff.mpr fun s => measurable_pi_apply _)
  have hY : Measurable (ψ ∘ fun ω : Fin N → X => fun (t : T) => ω t) :=
    hψ.comp (measurable_pi_iff.mpr fun t => measurable_pi_apply _)
  have key := hIφ.integral_mul_eq_mul_integral hX.aestronglyMeasurable hY.aestronglyMeasurable
  have e1 : ∫ ω, (φ ∘ fun ω : Fin N → X => fun (s : S) => ω s) ω
      ∂(Measure.pi fun _ : Fin N => μ) = ∫ x, F x ∂(Measure.pi fun _ : Fin n => μ) :=
    be_integral_tuple hp F hF
  have e2 : ∫ ω, (ψ ∘ fun ω : Fin N → X => fun (t : T) => ω t) ω
      ∂(Measure.pi fun _ : Fin N => μ) = ∫ x, G x ∂(Measure.pi fun _ : Fin m => μ) :=
    be_integral_tuple hq G hG
  calc ∫ ω, F (fun a => ω (p a)) * G (fun b => ω (q b)) ∂(Measure.pi fun _ : Fin N => μ)
      = ∫ ω, (φ ∘ fun ω : Fin N → X => fun (s : S) => ω s) ω
          * (ψ ∘ fun ω : Fin N → X => fun (t : T) => ω t) ω
          ∂(Measure.pi fun _ : Fin N => μ) := rfl
    _ = _ := key
    _ = _ := by rw [e1, e2]

/-- Integrability of the square of the centred pair kernel `m - M`. -/
theorem be_integral_centred_pair {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {m : X → X → ℝ}
    (hm : Measurable (fun p : X × X => m p.1 p.2))
    (hm2 : Integrable (fun p : X × X => m p.1 p.2 ^ 2) (μ.prod μ)) :
    Integrable (fun p : X × X => m p.1 p.2) (μ.prod μ) := by
  refine Integrable.mono' (((integrable_const (1 : ℝ)).add hm2).div_const 2)
    hm.aestronglyMeasurable (Filter.Eventually.of_forall fun q => ?_)
  rw [Real.norm_eq_abs]
  simp only [Pi.add_apply]
  nlinarith [sq_nonneg (|m q.1 q.2| - 1), sq_abs (m q.1 q.2)]

/-- Expansion of the second moment of a sum of tuple statistics. -/
theorem be_sq_sum_expand {μ : Measure X} [IsProbabilityMeasure μ] {N n : ℕ}
    {f : (Fin n → X) → ℝ} (hf : Measurable f)
    (hf2 : Integrable (fun x => f x ^ 2) (Measure.pi fun _ : Fin n => μ)) :
    ∫ ω, (∑ p : Fin n → Fin N, beTuple f p ω) ^ 2 ∂(Measure.pi fun _ : Fin N => μ)
      = ∑ p : Fin n → Fin N, ∑ q : Fin n → Fin N,
          ∫ ω, beTuple f p ω * beTuple f q ω ∂(Measure.pi fun _ : Fin N => μ) := by
  have hexp : ∀ ω, (∑ p : Fin n → Fin N, beTuple f p ω) ^ 2
      = ∑ p : Fin n → Fin N, ∑ q : Fin n → Fin N, beTuple f p ω * beTuple f q ω := by
    intro ω
    rw [sq, Finset.sum_mul_sum]
  simp_rw [hexp]
  rw [integral_finsetSum _ (fun p _ => integrable_finsetSum _ (fun q _ =>
    be_integrable_mul_tuple hf hf2 p q))]
  refine Finset.sum_congr rfl fun p _ => ?_
  exact integral_finsetSum _ (fun q _ => be_integrable_mul_tuple hf hf2 p q)

/-- Overlap weight of two pairs of indices: the number of coincidences `p a = q b`. -/
noncomputable def bePairOverlap {N : ℕ} (p q : Fin 2 → Fin N) : ℝ :=
  (if p 0 = q 0 then 1 else 0) + (if p 0 = q 1 then 1 else 0)
    + (if p 1 = q 0 then 1 else 0) + (if p 1 = q 1 then 1 else 0)

theorem be_ite_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

theorem bePairOverlap_nonneg {N : ℕ} (p q : Fin 2 → Fin N) : 0 ≤ bePairOverlap p q := by
  unfold bePairOverlap
  have n1 := be_ite_nonneg (p 0 = q 0)
  have n2 := be_ite_nonneg (p 0 = q 1)
  have n3 := be_ite_nonneg (p 1 = q 0)
  have n4 := be_ite_nonneg (p 1 = q 1)
  linarith

theorem bePairOverlap_ge_one {N : ℕ} {p q : Fin 2 → Fin N} (h : ∃ a b, p a = q b) :
    1 ≤ bePairOverlap p q := by
  obtain ⟨a, b, hab⟩ := h
  have hx : a = 0 ∨ a = 1 := by fin_cases a <;> simp
  have hy : b = 0 ∨ b = 1 := by fin_cases b <;> simp
  have n1 := be_ite_nonneg (p 0 = q 0)
  have n2 := be_ite_nonneg (p 0 = q 1)
  have n3 := be_ite_nonneg (p 1 = q 0)
  have n4 := be_ite_nonneg (p 1 = q 1)
  unfold bePairOverlap
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · rw [if_pos hab]; linarith
  · rw [if_pos hab]; linarith
  · rw [if_pos hab]; linarith
  · rw [if_pos hab]; linarith

theorem be_card_pair' {N : ℕ} (b : Fin 2) (c : Fin N) :
    ∑ q : Fin 2 → Fin N, (if c = q b then (1 : ℝ) else 0) = N := by
  rw [← be_card_pair b c]
  exact Finset.sum_congr rfl fun q _ => by
    by_cases h : c = q b <;> simp [h, eq_comm]

theorem bePairOverlap_row {N : ℕ} (p : Fin 2 → Fin N) :
    ∑ q : Fin 2 → Fin N, bePairOverlap p q = 4 * (N : ℝ) := by
  unfold bePairOverlap
  simp only [Finset.sum_add_distrib]
  rw [be_card_pair' 0 (p 0), be_card_pair' 1 (p 0), be_card_pair' 0 (p 1), be_card_pair' 1 (p 1)]
  ring

/-- **Pair second moment (a).** For a measurable kernel `m` with `∫∫ m² < ∞`, the mean-centred
pair sum `∑_{i≠j} (m(z_i,z_j) - M)` has second moment at most `4 N³ ∫∫ m²`. -/
theorem be_pair_mean_sq_le {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {m : X → X → ℝ}
    (hm : Measurable (fun p : X × X => m p.1 p.2))
    (hm2 : Integrable (fun p : X × X => m p.1 p.2 ^ 2) (μ.prod μ)) :
    ∫ ω, (∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then m (ω i) (ω j) - ∫ x, ∫ y, m x y ∂μ ∂μ else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 4 * (N : ℝ) ^ 3 * ∫ x, ∫ y, m x y ^ 2 ∂μ ∂μ := by
  have hmI := be_integral_centred_pair (μ := μ) (N := N) hm hm2
  have hMiter : ∫ x, ∫ y, m x y ∂μ ∂μ = ∫ q, m q.1 q.2 ∂(μ.prod μ) :=
    (integral_prod (fun q : X × X => m q.1 q.2) hmI).symm
  have hsq_iter : ∫ x, ∫ y, m x y ^ 2 ∂μ ∂μ = ∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ) :=
    (integral_prod (fun q : X × X => m q.1 q.2 ^ 2) hm2).symm
  rw [hMiter, hsq_iter]
  set M : ℝ := ∫ q, m q.1 q.2 ∂(μ.prod μ) with hM
  set g : X × X → ℝ := fun q => m q.1 q.2 - M with hg
  have hgm : Measurable g := hm.sub_const M
  have hg0 : ∫ q, g q ∂(μ.prod μ) = 0 := by
    simp only [hg]
    rw [integral_sub hmI (integrable_const M), integral_const, ← hM]
    simp
  have hg2I : Integrable (fun q => g q ^ 2) (μ.prod μ) := by
    have h := (hm2.sub (hmI.const_mul (2 * M))).add (integrable_const (M ^ 2))
    refine h.congr (Filter.Eventually.of_forall fun q => ?_)
    simp only [hg, Pi.add_apply, Pi.sub_apply]
    ring
  set f2 : (Fin 2 → X) → ℝ := fun x => g (x 0, x 1) with hf2
  have hf2m : Measurable f2 := hgm.comp ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))
  have hf2I : Integrable (fun x => f2 x ^ 2) (Measure.pi fun _ : Fin 2 => μ) :=
    be_integrable_pi2 hg2I
  have hf2int0 : ∫ x : Fin 2 → X, f2 x ∂(Measure.pi fun _ : Fin 2 => μ) = 0 :=
    (be_integral_pi2 g).trans hg0
  have hsum : ∀ ω : Fin N → X, (∑ i : Fin N, ∑ j : Fin N,
      if i ≠ j then m (ω i) (ω j) - M else 0) = ∑ p : Fin 2 → Fin N, beTuple f2 p ω := by
    intro ω
    have h := be_sum_pairs_eq (fun x y => m x y - M) ω
    exact h.symm
  simp_rw [hsum]
  rw [be_sq_sum_expand hf2m hf2I]
  set W : ℝ := ∫ q, g q ^ 2 ∂(μ.prod μ) with hW
  have hW0 : 0 ≤ W := integral_nonneg fun q => sq_nonneg _
  have hWle : W ≤ ∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ) := by
    have e1 : ∀ q, g q ^ 2 = (m q.1 q.2 ^ 2 - 2 * M * m q.1 q.2) + M ^ 2 := fun q => by
      simp only [hg]; ring
    have hI1 : Integrable (fun q => m q.1 q.2 ^ 2 - 2 * M * m q.1 q.2) (μ.prod μ) :=
      hm2.sub (hmI.const_mul (2 * M))
    have hWeq : W = (∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ)) - 2 * M * M + M ^ 2 := by
      rw [hW]
      simp_rw [e1]
      rw [integral_add hI1 (integrable_const _), integral_sub hm2 (hmI.const_mul _),
        integral_const_mul, integral_const]
      simp [← hM]
    nlinarith [sq_nonneg M]
  have hV : ∫ x : Fin 2 → X, f2 x ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ) = W :=
    be_integral_pi2 (fun q => g q ^ 2)
  have hterm : ∀ p q : Fin 2 → Fin N,
      ∫ ω, beTuple f2 p ω * beTuple f2 q ω ∂(Measure.pi fun _ : Fin N => μ)
        ≤ W * bePairOverlap p q := by
    intro p q
    by_cases hp : Function.Injective p
    · by_cases hq : Function.Injective q
      · by_cases hov : ∃ a b, p a = q b
        · have h1 := bePairOverlap_ge_one hov
          have hb := be_abs_integral_tuple_mul_le (μ := μ) hf2m hf2I hp hq
          rw [hV] at hb
          calc _ ≤ |∫ ω, beTuple f2 p ω * beTuple f2 q ω ∂(Measure.pi fun _ : Fin N => μ)| :=
                le_abs_self _
            _ ≤ W := hb
            _ = W * 1 := (mul_one W).symm
            _ ≤ W * bePairOverlap p q := mul_le_mul_of_nonneg_left h1 hW0
        · push Not at hov
          have h0 : ∫ ω, beTuple f2 p ω * beTuple f2 q ω ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
            have hfun : (fun ω => beTuple f2 p ω * beTuple f2 q ω)
                = fun ω => f2 (fun a => ω (p a)) * f2 (fun b => ω (q b)) := by
              funext ω
              simp only [beTuple, if_pos hp, if_pos hq]
            rw [hfun, be_integral_mul_disjoint hp hq (fun a b h => hov a b h) hf2m hf2m,
              hf2int0, zero_mul]
          rw [h0]
          exact mul_nonneg hW0 (bePairOverlap_nonneg p q)
      · have hfun : (fun ω => beTuple f2 p ω * beTuple f2 q ω) = fun _ => 0 := by
          funext ω
          simp [beTuple, hq]
        rw [hfun, integral_zero]
        exact mul_nonneg hW0 (bePairOverlap_nonneg p q)
    · have hfun : (fun ω => beTuple f2 p ω * beTuple f2 q ω) = fun _ => 0 := by
        funext ω
        simp [beTuple, hp]
      rw [hfun, integral_zero]
      exact mul_nonneg hW0 (bePairOverlap_nonneg p q)
  calc ∑ p : Fin 2 → Fin N, ∑ q : Fin 2 → Fin N,
          ∫ ω, beTuple f2 p ω * beTuple f2 q ω ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ∑ p : Fin 2 → Fin N, ∑ q : Fin 2 → Fin N, W * bePairOverlap p q :=
        Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun q _ => hterm p q
    _ = ∑ _p : Fin 2 → Fin N, W * (4 * (N : ℝ)) :=
        Finset.sum_congr rfl fun p _ => by rw [← Finset.mul_sum, bePairOverlap_row]
    _ = (N : ℝ) ^ 2 * (W * (4 * (N : ℝ))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast
        ring
    _ = 4 * (N : ℝ) ^ 3 * W := by ring
    _ ≤ 4 * (N : ℝ) ^ 3 * ∫ q, m q.1 q.2 ^ 2 ∂(μ.prod μ) :=
        mul_le_mul_of_nonneg_left hWle (by positivity)

/-- **Centred pair second moment (c).** For a kernel `H` centred in both variables, the sum
`∑_{j≠k} H(z_j,z_k)` has second moment at most `2 N² ∫∫ H²`. -/
theorem be_pair_centred_sq_le {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    {H : X → X → ℝ} (hH : Measurable (fun p : X × X => H p.1 p.2))
    (hH2 : Integrable (fun p : X × X => H p.1 p.2 ^ 2) (μ.prod μ))
    (hc1 : ∀ y, ∫ x, H x y ∂μ = 0) (hc2 : ∀ x, ∫ y, H x y ∂μ = 0) :
    ∫ ω, (∑ j : Fin N, ∑ k : Fin N, if j ≠ k then H (ω j) (ω k) else 0) ^ 2
      ∂(Measure.pi fun _ : Fin N => μ)
      ≤ 2 * (N : ℝ) ^ 2 * ∫ x, ∫ y, H x y ^ 2 ∂μ ∂μ := by
  have hsum : ∀ ω : Fin N → X, (∑ j : Fin N, ∑ k : Fin N, if j ≠ k then H (ω j) (ω k) else 0)
      = ∑ p : Fin 2 → Fin N, beTuple (fun x : Fin 2 → X => H (x 0) (x 1)) p ω :=
    fun ω => (be_sum_pairs_eq H ω).symm
  simp_rw [hsum]
  have hg : Measurable (fun x : Fin 2 → X => (x 0, x 1)) :=
    (measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2))
  have hf : Measurable (fun x : Fin 2 → X => H (x 0) (x 1)) := by
    have := hH.comp hg
    exact this
  have hf2 : Integrable (fun x : Fin 2 → X => H (x 0) (x 1) ^ 2)
      (Measure.pi fun _ : Fin 2 => μ) :=
    be_integrable_pi2 hH2
  have hc : ∀ (a : Fin 2) (y : Fin 2 → X),
      ∫ x, (fun x : Fin 2 → X => H (x 0) (x 1)) (Function.update y a x) ∂μ = 0 := by
    intro a y
    fin_cases a
    · have e : ∀ x, H (Function.update y 0 x 0) (Function.update y 0 x 1) = H x (y 1) := by
        intro x
        simp [Function.update_apply]
      simp only [e]
      exact hc1 (y 1)
    · have e : ∀ x, H (Function.update y 1 x 0) (Function.update y 1 x 1) = H (y 0) x := by
        intro x
        simp [Function.update_apply]
      simp only [e]
      exact hc2 (y 0)
  have hT := be_tuple_sum_sq_le (μ := μ) (N := N) hf hf2 hc
  have hV : ∫ x : Fin 2 → X, H (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ)
      = ∫ x, ∫ y, H x y ^ 2 ∂μ ∂μ := by
    rw [be_integral_pi2 (fun q => H q.1 q.2 ^ 2), integral_prod (fun q : X × X => H q.1 q.2 ^ 2) hH2]
  calc _ ≤ ((Nat.factorial 2 : ℕ) : ℝ) * (N : ℝ) ^ 2
          * ∫ x : Fin 2 → X, H (x 0) (x 1) ^ 2 ∂(Measure.pi fun _ : Fin 2 => μ) := hT
    _ = 2 * (N : ℝ) ^ 2 * ∫ x, ∫ y, H x y ^ 2 ∂μ ∂μ := by
        rw [hV, Nat.factorial_two]
        push_cast
        ring

end RieszChaos.Proofs
