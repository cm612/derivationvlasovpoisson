module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import VPFPChaos.Infra.Matching.Partition

/-!
# Expectation of the matching partition function over independent marks

Marks `ω v` (`v` in a finite index type `V`) are independent with laws `μ v`. Row vertices
`p i` and column vertices `q j` are distinct coordinates (`p` and `q` injective with disjoint
ranges). The weights `w_{ij} = W(ω (p i), ω (q j))` give the matching partition function
`Z(1) = ∑_{m matching} ∏_{e ∈ m} w_e`. Vertex-disjoint edges use disjoint sets of marks, so the
expectation of a matching product factorises. Dropping the non-matchings from the full product
`∏_e (1 + a_e)` gives `E Z(1) ≤ exp (∑_e a_e)` with `a_e = E w_e`.
-/

@[expose] public section

namespace VPFPChaos

open MeasureTheory ProbabilityTheory Finset

section Mean

variable {γ : Type*} [MeasurableSpace γ]

/-- Extend a configuration on the finite set `S` by the default value `x0` outside `S`. -/
noncomputable def extR {V : Type*} [DecidableEq V] (S : Finset V) (x0 : γ) (t : S → γ) (v : V) : γ :=
  if h : v ∈ S then t ⟨v, h⟩ else x0

omit [MeasurableSpace γ] in
/-- The extension `extR` agrees with the original configuration on `S`. -/
lemma extR_restrict {V : Type*} [DecidableEq V] (S : Finset V) (x0 : γ) (ω : V → γ) {v : V}
    (hv : v ∈ S) : extR S x0 (fun i : S => ω i) v = ω v := by
  simp only [extR, dif_pos hv]

/-- Measurability of the extension `extR` in its configuration. -/
lemma measurable_extR {V : Type*} [DecidableEq V] (S : Finset V) (x0 : γ) (v : V) :
    Measurable (fun t : S → γ => extR S x0 t v) := by
  by_cases h : v ∈ S
  · simp only [extR, dif_pos h]; exact measurable_pi_apply _
  · simp only [extR, dif_neg h]; exact measurable_const

/-- Restrictions of a product measure to two disjoint finite sets are independent, so the
expectation of a product of functions of the two restrictions factorises. -/
lemma integral_mul_restrict {V : Type*} [Fintype V] [DecidableEq V] {μ : V → Measure γ}
    [∀ v, IsProbabilityMeasure (μ v)]
    {S T : Finset V} (hST : Disjoint S T) {Φ : (S → γ) → ℝ} {Ψ : (T → γ) → ℝ}
    (hΦ : Measurable Φ) (hΨ : Measurable Ψ) :
    ∫ ω, Φ (fun i : S => ω i) * Ψ (fun i : T => ω i) ∂(Measure.pi μ)
      = (∫ ω, Φ (fun i : S => ω i) ∂(Measure.pi μ)) * ∫ ω, Ψ (fun i : T => ω i) ∂(Measure.pi μ) := by
  have hfam := iIndepFun_pi (μ := μ) (X := fun _ : V => (id : γ → γ))
    (fun _ => measurable_id.aemeasurable)
  have hind := hfam.indepFun_finset S T hST (fun i => measurable_id.comp (measurable_pi_apply i))
  have hc := hind.comp hΦ hΨ
  have hX : AEStronglyMeasurable (fun ω : V → γ => Φ (fun i : S => ω i)) (Measure.pi μ) :=
    (hΦ.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (i : V))).aestronglyMeasurable
  have hY : AEStronglyMeasurable (fun ω : V → γ => Ψ (fun i : T => ω i)) (Measure.pi μ) :=
    (hΨ.comp (measurable_pi_iff.2 fun i => measurable_pi_apply (i : V))).aestronglyMeasurable
  exact hc.integral_mul_eq_mul_integral hX hY

section Matchings

variable {V ι κ : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- The marks touched by the edges of `m`: row vertices `p i` and column vertices `q j`. -/
def edgeSet (p : ι → V) (q : κ → V) (m : Finset (ι × κ)) : Finset V :=
  m.image (fun e => p e.1) ∪ m.image (fun e => q e.2)

/-- A subset of a matching is a matching. -/
lemma isMatching_mono' {s t : Finset (ι × κ)} (hs : IsMatching s) (hst : t ⊆ s) :
    IsMatching t :=
  fun g hg h hh hne => hs g (hst hg) h (hst hh) hne

/-- The row vertex of an edge of `m` lies in `edgeSet p q m`. -/
lemma p_mem_edgeSet (p : ι → V) (q : κ → V) {m : Finset (ι × κ)} {e : ι × κ} (he : e ∈ m) :
    p e.1 ∈ edgeSet p q m :=
  Finset.mem_union_left _ (Finset.mem_image_of_mem _ he)

/-- The column vertex of an edge of `m` lies in `edgeSet p q m`. -/
lemma q_mem_edgeSet (p : ι → V) (q : κ → V) {m : Finset (ι × κ)} {e : ι × κ} (he : e ∈ m) :
    q e.2 ∈ edgeSet p q m :=
  Finset.mem_union_right _ (Finset.mem_image_of_mem _ he)

/-- Edges of a matching avoiding both ends of `e` touch marks disjoint from those of `e`. -/
lemma disjoint_edge {p : ι → V} {q : κ → V} (hp : Function.Injective p)
    (hq : Function.Injective q) (hpq : ∀ i j, p i ≠ q j) {m : Finset (ι × κ)} {e : ι × κ}
    (hfree : FreeAt e.1 e.2 m) :
    Disjoint (edgeSet p q m) ({p e.1, q e.2} : Finset V) := by
  rw [Finset.disjoint_left]
  intro v hv hv'
  unfold edgeSet at hv
  rcases Finset.mem_union.1 hv with h | h
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with h1 | h1
    · exact (hfree f hf).1 (hp h1)
    · exact hpq f.1 e.2 h1
  · obtain ⟨f, hf, rfl⟩ := Finset.mem_image.1 h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
    rcases hv' with h1 | h1
    · exact hpq e.1 f.2 h1.symm
    · exact (hfree f hf).2 (hq h1)

/-- The expectation of a product over a matching of weights `W(ω (p i), ω (q j))` factorises
into the product of the expectations, for independent marks. -/
lemma integral_prod_matching (μ : V → Measure γ) [∀ v, IsProbabilityMeasure (μ v)]
    (x0 : γ) (W : γ → γ → ℝ) (hWm : Measurable (fun z : γ × γ => W z.1 z.2))
    {p : ι → V} {q : κ → V} (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (m : Finset (ι × κ)) :
    IsMatching m → ∫ ω, ∏ e ∈ m, W (ω (p e.1)) (ω (q e.2)) ∂(Measure.pi μ)
      = ∏ e ∈ m, ∫ ω, W (ω (p e.1)) (ω (q e.2)) ∂(Measure.pi μ) := by
  induction m using Finset.induction_on with
  | empty => intro _; simp
  | insert e m he ih =>
    intro hm'
    have hm : IsMatching m := isMatching_mono' hm' (Finset.subset_insert _ _)
    have hfree : FreeAt e.1 e.2 m := by
      intro f hf
      have hne : e ≠ f := fun h => he (h ▸ hf)
      have h := hm' e (Finset.mem_insert_self _ _) f (Finset.mem_insert_of_mem hf) hne
      exact ⟨h.1.symm, h.2.symm⟩
    let Φ : (edgeSet p q m → γ) → ℝ := fun t =>
      ∏ f ∈ m, W (extR (edgeSet p q m) x0 t (p f.1)) (extR (edgeSet p q m) x0 t (q f.2))
    let Ψ : (({p e.1, q e.2} : Finset V) → γ) → ℝ := fun t =>
      W (extR _ x0 t (p e.1)) (extR _ x0 t (q e.2))
    have hmeas : ∀ (S : Finset V) (a b : V), Measurable (fun t : S → γ =>
        W (extR S x0 t a) (extR S x0 t b)) := by
      intro S a b
      have h1 : Measurable (fun t : S → γ => (extR S x0 t a, extR S x0 t b)) :=
        (measurable_extR S x0 a).prodMk (measurable_extR S x0 b)
      exact hWm.comp h1
    have hΦm : Measurable Φ :=
      Finset.measurable_prod m (fun f _ => hmeas _ _ _)
    have hΨm : Measurable Ψ := hmeas _ _ _
    have hΦeq : ∀ ω : V → γ, ∏ f ∈ m, W (ω (p f.1)) (ω (q f.2))
        = Φ (fun i : edgeSet p q m => ω i) := by
      intro ω
      refine Finset.prod_congr rfl fun f hf => ?_
      rw [extR_restrict _ x0 ω (p_mem_edgeSet p q hf), extR_restrict _ x0 ω (q_mem_edgeSet p q hf)]
    have hΨeq : ∀ ω : V → γ, W (ω (p e.1)) (ω (q e.2))
        = Ψ (fun i : ({p e.1, q e.2} : Finset V) => ω i) := by
      intro ω
      simp only [Ψ]
      rw [extR_restrict _ x0 ω (Finset.mem_insert_self _ _),
        extR_restrict _ x0 ω (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
    have hcongr : (fun ω : V → γ =>
        W (ω (p e.1)) (ω (q e.2)) * ∏ f ∈ m, W (ω (p f.1)) (ω (q f.2)))
        = fun ω => Ψ (fun i : ({p e.1, q e.2} : Finset V) => ω i)
            * Φ (fun i : edgeSet p q m => ω i) := by
      funext ω
      rw [← hΨeq ω, ← hΦeq ω]
    simp only [Finset.prod_insert he]
    rw [hcongr,
      integral_mul_restrict (μ := μ) (Φ := Ψ) (Ψ := Φ) (disjoint_edge hp hq hpq hfree).symm
        hΨm hΦm]
    have hA : ∫ ω, Ψ (fun i : ({p e.1, q e.2} : Finset V) => ω i)
        ∂(Measure.pi μ) = ∫ ω, W (ω (p e.1)) (ω (q e.2)) ∂(Measure.pi μ) := by
      congr 1; funext ω; exact (hΨeq ω).symm
    have hB : ∫ ω, Φ (fun i : edgeSet p q m => ω i) ∂(Measure.pi μ)
        = ∫ ω, ∏ f ∈ m, W (ω (p f.1)) (ω (q f.2)) ∂(Measure.pi μ) := by
      congr 1; funext ω; exact (hΦeq ω).symm
    rw [hA, hB, ih hm]

/-- Integrability of a product over a matching of bounded nonnegative weights. -/
lemma integrable_prod_matching (μ : V → Measure γ) [∀ v, IsProbabilityMeasure (μ v)]
    (W : γ → γ → ℝ) (hWm : Measurable (fun z : γ × γ => W z.1 z.2))
    {p : ι → V} {q : κ → V} (hW0 : ∀ a b, 0 ≤ W a b) {C : ℝ} (hWC : ∀ a b, W a b ≤ C)
    (m : Finset (ι × κ)) :
    Integrable (fun ω : V → γ => ∏ e ∈ m, W (ω (p e.1)) (ω (q e.2))) (Measure.pi μ) := by
  have hmeas : ∀ e : ι × κ, Measurable (fun ω : V → γ => W (ω (p e.1)) (ω (q e.2))) := by
    intro e
    have h1 : Measurable (fun ω : V → γ => (ω (p e.1), ω (q e.2))) :=
      (measurable_pi_apply (p e.1)).prodMk (measurable_pi_apply (q e.2))
    exact hWm.comp h1
  refine Integrable.of_bound (Finset.measurable_prod m (fun e _ => hmeas e)).aestronglyMeasurable
    (C ^ m.card) (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun e _ => hW0 _ _)]
  calc ∏ e ∈ m, W (ω (p e.1)) (ω (q e.2))
      ≤ ∏ _e ∈ m, C := Finset.prod_le_prod₀ (fun e _ => hW0 _ _) (fun e _ => hWC _ _)
    _ = C ^ m.card := Finset.prod_const C

/-- Integrability of `Z(1)` as a function of the marks, for bounded nonnegative weights. -/
lemma integrable_Zfun_mark (μ : V → Measure γ) [∀ v, IsProbabilityMeasure (μ v)]
    (W : γ → γ → ℝ) (hWm : Measurable (fun z : γ × γ => W z.1 z.2))
    {p : ι → V} {q : κ → V} (hW0 : ∀ a b, 0 ≤ W a b) {C : ℝ} (hWC : ∀ a b, W a b ≤ C) :
    Integrable (fun ω : V → γ => Zfun (fun i j => W (ω (p i)) (ω (q j))) 1) (Measure.pi μ) := by
  have hZ : (fun ω : V → γ => Zfun (fun i j => W (ω (p i)) (ω (q j))) 1)
      = fun ω => ∑ m ∈ matchings, ∏ e ∈ m, W (ω (p e.1)) (ω (q e.2)) := by
    funext ω
    simp only [Zfun, one_mul]
  rw [hZ]
  exact integrable_finsetSum _ (fun m _ => integrable_prod_matching μ W hWm hW0 hWC m)

omit [DecidableEq ι] [DecidableEq κ] in
/-- Monotonicity of the matching partition function at `s = 1` in the weights. -/
lemma Zfun_one_mono {w w' : ι → κ → ℝ} (hw : ∀ i j, 0 ≤ w i j) (hww : ∀ i j, w i j ≤ w' i j) :
    Zfun w 1 ≤ Zfun w' 1 := by
  unfold Zfun
  refine Finset.sum_le_sum fun m _ => Finset.prod_le_prod₀ (fun e _ => ?_) (fun e _ => ?_)
  · rw [one_mul]; exact hw _ _
  · rw [one_mul, one_mul]; exact hww _ _

/-- Expectation bound for the matching partition function: for nonnegative weights
`W(a, b)` bounded by `C`, the expectation of `Z(1)` is at most
`exp (∑_{i,j} E W(ω (p i), ω (q j)))`. -/
theorem integral_Zfun_le_exp (μ : V → Measure γ) [∀ v, IsProbabilityMeasure (μ v)]
    (x0 : γ) (W : γ → γ → ℝ) (hWm : Measurable (fun z : γ × γ => W z.1 z.2))
    {p : ι → V} {q : κ → V} (hp : Function.Injective p) (hq : Function.Injective q)
    (hpq : ∀ i j, p i ≠ q j) (hW0 : ∀ a b, 0 ≤ W a b) {C : ℝ} (hWC : ∀ a b, W a b ≤ C) :
    ∫ ω, Zfun (fun i j => W (ω (p i)) (ω (q j))) 1 ∂(Measure.pi μ)
      ≤ Real.exp (∑ i, ∑ j, ∫ ω, W (ω (p i)) (ω (q j)) ∂(Measure.pi μ)) := by
  set a : ι × κ → ℝ := fun e => ∫ ω, W (ω (p e.1)) (ω (q e.2)) ∂(Measure.pi μ) with ha
  have ha0 : ∀ e, 0 ≤ a e := fun e => integral_nonneg fun ω => hW0 _ _
  have hZ : (fun ω : V → γ =>
      Zfun (fun i j => W (ω (p i)) (ω (q j))) 1)
      = fun ω => ∑ m ∈ matchings, ∏ e ∈ m, W (ω (p e.1)) (ω (q e.2)) := by
    funext ω
    simp only [Zfun, one_mul]
  rw [hZ, integral_finsetSum _ (fun m _ => integrable_prod_matching μ W hWm hW0 hWC m)]
  rw [Finset.sum_congr rfl (fun m hm => integral_prod_matching μ x0 W hWm hp hq hpq m
    (mem_matchings.1 hm))]
  calc ∑ m ∈ matchings, ∏ e ∈ m, a e
      ≤ ∑ m ∈ (Finset.univ : Finset (ι × κ)).powerset, ∏ e ∈ m, a e :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun m _ => Finset.mem_powerset.2 (Finset.subset_univ m))
          (fun m _ _ => Finset.prod_nonneg fun e _ => ha0 e)
    _ = ∏ e, (1 + a e) := (Finset.prod_one_add _).symm
    _ ≤ Real.exp (∑ e, a e) := Real.prod_one_add_le_exp_sum _ (fun e => ha0 e)
    _ = Real.exp (∑ i, ∑ j, ∫ ω, W (ω (p i)) (ω (q j)) ∂(Measure.pi μ)) := by
        rw [Fintype.sum_prod_type]

end Matchings

end Mean

end VPFPChaos
