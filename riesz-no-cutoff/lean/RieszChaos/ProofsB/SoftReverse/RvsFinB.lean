module

public import RieszChaos.ProofsB.SoftReverse.RvsFinA
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

attribute [local instance] Classical.propDecidable

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Cell functions: `p ↦ G (c p.1) (c p.2)` is measurable. -/
lemma rvsCell_fn_meas {X : Type} [Finite X] {c : Ω → X} (hc : ∀ x, MeasurableSet (c ⁻¹' {x}))
    (G : X → X → ℝ) : Measurable (fun p : Ω × Ω => G (c p.1) (c p.2)) := by
  intro B _
  have : (fun p : Ω × Ω => G (c p.1) (c p.2)) ⁻¹' B =
      ⋃ q ∈ {q : X × X | G q.1 q.2 ∈ B}, (c ⁻¹' {q.1}) ×ˢ (c ⁻¹' {q.2}) := by
    ext p
    simp only [mem_preimage, mem_iUnion, mem_setOf_eq, mem_prod, mem_singleton_iff, exists_prop]
    constructor
    · intro hp; exact ⟨(c p.1, c p.2), hp, rfl, rfl⟩
    · rintro ⟨q, hq, h1, h2⟩
      have : q = (c p.1, c p.2) := Prod.ext h1.symm h2.symm
      rw [this] at hq; exact hq
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable (fun q _ => (hc _).prod (hc _))

/-- Bounded measurable functions. -/
def RvsBdd (F : Ω × Ω → ℝ) : Prop := Measurable F ∧ ∃ B : ℝ, ∀ p, |F p| ≤ B

/-- Approximation of `F` by a cell function of the partition `c : Ω → X`. -/
def RvsApprP (μ : Measure Ω) (X : Type) (c : Ω → X) (F : Ω × Ω → ℝ) (δ : ℝ) : Prop :=
  ∃ G : X → X → ℝ, ∫ p, (F p - G (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ) ≤ δ

/-- Approximability: for each `δ > 0` some finite measurable partition and cell function
approximate `F` to within `δ` in the squared `μ ⊗ μ` norm. -/
def RvsAppr (μ : Measure Ω) (F : Ω × Ω → ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ (X : Type) (_ : Finite X) (c : Ω → X),
    (∀ x, MeasurableSet (c ⁻¹' {x})) ∧ RvsApprP μ X c F δ

/-- Cell functions are bounded (finitely many values). -/
lemma rvsCell_bdd {X : Type} [Finite X] (c : Ω → X) (G : X → X → ℝ) :
    ∃ B : ℝ, ∀ p : Ω × Ω, |G (c p.1) (c p.2)| ≤ B := by
  obtain ⟨B, hB⟩ := (Set.finite_range (fun q : X × X => |G q.1 q.2|)).bddAbove
  exact ⟨B, fun p => hB (Set.mem_range_self (c p.1, c p.2))⟩

lemma rvsCell_int {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω × Ω → ℝ} {Φ : Ω × Ω → ℝ}
    (hF : RvsBdd F) (hΦ : Measurable Φ) (hΦb : ∃ B : ℝ, ∀ p, |Φ p| ≤ B) :
    Integrable (fun p => (F p - Φ p) ^ 2) (μ.prod μ) := by
  obtain ⟨hFm, B₁, hB₁⟩ := hF
  obtain ⟨B₂, hB₂⟩ := hΦb
  refine Integrable.of_bound (C := (B₁ + B₂) ^ 2) ?_ ?_
  · exact ((hFm.sub hΦ).pow_const 2).aestronglyMeasurable
  · refine ae_of_all _ fun p => ?_
    have h1 := hB₁ p
    have h2 := hB₂ p
    have hx : |F p - Φ p| ≤ B₁ + B₂ := (abs_sub _ _).trans (add_le_add h1 h2)
    have h0 : 0 ≤ B₁ + B₂ := (abs_nonneg _).trans hx
    have hx' := abs_le.mp hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [hx'.1, hx'.2]

lemma rvsCell_set_meas {X : Type} [Finite X] {c : Ω → X} (hc : ∀ x, MeasurableSet (c ⁻¹' {x}))
    (T : Set (X × X)) : MeasurableSet {p : Ω × Ω | (c p.1, c p.2) ∈ T} := by
  have : {p : Ω × Ω | (c p.1, c p.2) ∈ T} =
      ⋃ q ∈ T, (c ⁻¹' {q.1}) ×ˢ (c ⁻¹' {q.2}) := by
    ext p
    simp only [mem_setOf_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff, exists_prop]
    constructor
    · intro hp; exact ⟨(c p.1, c p.2), hp, rfl, rfl⟩
    · rintro ⟨q, hq, h1, h2⟩
      have : q = (c p.1, c p.2) := Prod.ext h1.symm h2.symm
      rw [this] at hq; exact hq
  rw [this]
  exact MeasurableSet.biUnion (Set.toFinite _).countable (fun q _ => (hc _).prod (hc _))

lemma rvsJoint_meas {X Y : Type} [Finite X] [Finite Y] {c : Ω → X} {d : Ω → Y}
    (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) (hd : ∀ y, MeasurableSet (d ⁻¹' {y})) (x : X × Y) :
    MeasurableSet ((fun z => (c z, d z)) ⁻¹' {x}) := by
  have : (fun z => (c z, d z)) ⁻¹' {x} = c ⁻¹' {x.1} ∩ d ⁻¹' {x.2} := by
    ext z; simp [Prod.ext_iff]
  rw [this]
  exact (hc _).inter (hd _)

lemma rvsApprP_mono {μ : Measure Ω} {X : Type} {c : Ω → X} {F : Ω × Ω → ℝ} {δ δ' : ℝ}
    (h : RvsApprP μ X c F δ) (hle : δ ≤ δ') : RvsApprP μ X c F δ' := by
  obtain ⟨G, hG⟩ := h
  exact ⟨G, hG.trans hle⟩

lemma rvsApprP_refine_right {μ : Measure Ω} {X Y : Type} {c : Ω → X} {d : Ω → Y}
    {F : Ω × Ω → ℝ} {δ : ℝ} (h : RvsApprP μ X c F δ) :
    RvsApprP μ (X × Y) (fun z => (c z, d z)) F δ := by
  obtain ⟨G, hG⟩ := h
  exact ⟨fun x y => G x.1 y.1, hG⟩

lemma rvsApprP_refine_left {μ : Measure Ω} {X Y : Type} {c : Ω → X} {d : Ω → Y}
    {F : Ω × Ω → ℝ} {δ : ℝ} (h : RvsApprP μ Y d F δ) :
    RvsApprP μ (X × Y) (fun z => (c z, d z)) F δ := by
  obtain ⟨G, hG⟩ := h
  exact ⟨fun x y => G x.2 y.2, hG⟩

lemma rvsApprP_add {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Type} [Finite X]
    {c : Ω → X} (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F F' : Ω × Ω → ℝ}
    (hF : RvsBdd F) (hF' : RvsBdd F') {δ δ' : ℝ}
    (h1 : RvsApprP μ X c F δ) (h2 : RvsApprP μ X c F' δ') :
    RvsApprP μ X c (fun p => F p + F' p) (2 * δ + 2 * δ') := by
  obtain ⟨G, hG⟩ := h1
  obtain ⟨G', hG'⟩ := h2
  refine ⟨fun x y => G x y + G' x y, ?_⟩
  have hΦ := rvsCell_fn_meas hc G
  have hΦ' := rvsCell_fn_meas hc G'
  have I1 := rvsCell_int (μ := μ) hF hΦ (rvsCell_bdd c G)
  have I2 := rvsCell_int (μ := μ) hF' hΦ' (rvsCell_bdd c G')
  have hpt : ∀ p : Ω × Ω, (F p + F' p - (G (c p.1) (c p.2) + G' (c p.1) (c p.2))) ^ 2 ≤
      2 * (F p - G (c p.1) (c p.2)) ^ 2 + 2 * (F' p - G' (c p.1) (c p.2)) ^ 2 := by
    intro p
    nlinarith [sq_nonneg ((F p - G (c p.1) (c p.2)) - (F' p - G' (c p.1) (c p.2)))]
  have hmeasL : Measurable (fun p : Ω × Ω =>
      (F p + F' p - (G (c p.1) (c p.2) + G' (c p.1) (c p.2))) ^ 2) :=
    ((hF.1.add hF'.1).sub (hΦ.add hΦ')).pow_const 2
  have hR : Integrable (fun p : Ω × Ω => 2 * (F p - G (c p.1) (c p.2)) ^ 2 +
      2 * (F' p - G' (c p.1) (c p.2)) ^ 2) (μ.prod μ) :=
    (I1.const_mul 2).add (I2.const_mul 2)
  have hint : Integrable (fun p : Ω × Ω =>
      (F p + F' p - (G (c p.1) (c p.2) + G' (c p.1) (c p.2))) ^ 2) (μ.prod μ) := by
    refine Integrable.mono' hR hmeasL.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt p
  calc ∫ p, (F p + F' p - (G (c p.1) (c p.2) + G' (c p.1) (c p.2))) ^ 2 ∂(μ.prod μ)
      ≤ ∫ p, (2 * (F p - G (c p.1) (c p.2)) ^ 2 + 2 * (F' p - G' (c p.1) (c p.2)) ^ 2)
          ∂(μ.prod μ) := integral_mono hint hR (fun p => hpt p)
    _ = 2 * ∫ p, (F p - G (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ) +
          2 * ∫ p, (F' p - G' (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ) := by
        rw [integral_add (I1.const_mul 2) (I2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * δ + 2 * δ' := by linarith

lemma rvsApprP_smul {μ : Measure Ω} {X : Type} {c : Ω → X} {F : Ω × Ω → ℝ} {δ : ℝ}
    (h : RvsApprP μ X c F δ) (a : ℝ) : RvsApprP μ X c (fun p => a * F p) (a ^ 2 * δ) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨fun x y => a * G x y, ?_⟩
  show ∫ p, (a * F p - a * G (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ) ≤ a ^ 2 * δ
  have : ∀ p : Ω × Ω, (a * F p - a * G (c p.1) (c p.2)) ^ 2 =
      a ^ 2 * (F p - G (c p.1) (c p.2)) ^ 2 := fun p => by ring
  simp_rw [this]
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hG (sq_nonneg a)

lemma rvsApprP_comb {μ : Measure Ω} [IsProbabilityMeasure μ] {X : Type} [Finite X]
    {c : Ω → X} (hc : ∀ x, MeasurableSet (c ⁻¹' {x})) {F Φ : Ω × Ω → ℝ}
    (hF : RvsBdd F) (hΦ : RvsBdd Φ) {η δ : ℝ}
    (hη : ∫ p, (F p - Φ p) ^ 2 ∂(μ.prod μ) ≤ η) (h : RvsApprP μ X c Φ δ) :
    RvsApprP μ X c F (2 * η + 2 * δ) := by
  obtain ⟨G, hG⟩ := h
  refine ⟨G, ?_⟩
  have I1 := rvsCell_int (μ := μ) hF hΦ.1 hΦ.2
  have I2 := rvsCell_int (μ := μ) hΦ (rvsCell_fn_meas hc G) (rvsCell_bdd c G)
  have hpt : ∀ p : Ω × Ω, (F p - G (c p.1) (c p.2)) ^ 2 ≤
      2 * (F p - Φ p) ^ 2 + 2 * (Φ p - G (c p.1) (c p.2)) ^ 2 := by
    intro p
    nlinarith [sq_nonneg ((F p - Φ p) - (Φ p - G (c p.1) (c p.2)))]
  have hmeasL : Measurable (fun p : Ω × Ω => (F p - G (c p.1) (c p.2)) ^ 2) :=
    (hF.1.sub (rvsCell_fn_meas hc G)).pow_const 2
  have hR : Integrable (fun p : Ω × Ω => 2 * (F p - Φ p) ^ 2 +
      2 * (Φ p - G (c p.1) (c p.2)) ^ 2) (μ.prod μ) :=
    (I1.const_mul 2).add (I2.const_mul 2)
  have hint : Integrable (fun p : Ω × Ω => (F p - G (c p.1) (c p.2)) ^ 2) (μ.prod μ) := by
    refine Integrable.mono' hR hmeasL.aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hpt p
  calc ∫ p, (F p - G (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ)
      ≤ ∫ p, (2 * (F p - Φ p) ^ 2 + 2 * (Φ p - G (c p.1) (c p.2)) ^ 2) ∂(μ.prod μ) :=
        integral_mono hint hR (fun p => hpt p)
    _ = 2 * ∫ p, (F p - Φ p) ^ 2 ∂(μ.prod μ) +
          2 * ∫ p, (Φ p - G (c p.1) (c p.2)) ^ 2 ∂(μ.prod μ) := by
        rw [integral_add (I1.const_mul 2) (I2.const_mul 2), integral_const_mul, integral_const_mul]
    _ ≤ 2 * η + 2 * δ := by linarith

lemma rvsAppr_indicator {μ : Measure Ω} [IsProbabilityMeasure μ] {E : Set (Ω × Ω)}
    (hE : MeasurableSet E) : RvsAppr μ (E.indicator (fun _ => (1 : ℝ))) := by
  intro δ hδ
  obtain ⟨t, ht, hlt⟩ := rvsCell_approx_set μ hE (ENNReal.ofReal_pos.2 hδ)
  obtain ⟨X, hX, c, hc, T, rfl⟩ := ht
  refine ⟨X, hX, c, hc, ?_⟩
  refine ⟨fun x y => T.indicator (fun _ => (1 : ℝ)) (x, y), ?_⟩
  have hfun : ∀ p : Ω × Ω, (E.indicator (fun _ => (1 : ℝ)) p -
      (T.indicator (fun _ => (1 : ℝ))) (c p.1, c p.2)) ^ 2 =
      (symmDiff {p : Ω × Ω | (c p.1, c p.2) ∈ T} E).indicator (fun _ => (1 : ℝ)) p := by
    intro p
    by_cases h1 : p ∈ E <;> by_cases h2 : (c p.1, c p.2) ∈ T <;>
      simp [Set.indicator, h1, h2, mem_symmDiff]
  have hmeasS : MeasurableSet (symmDiff {p : Ω × Ω | (c p.1, c p.2) ∈ T} E) :=
    (rvsCell_set_meas hc T).symmDiff hE
  show ∫ p, (E.indicator (fun _ => (1 : ℝ)) p -
      (T.indicator (fun _ => (1 : ℝ))) (c p.1, c p.2)) ^ 2 ∂(μ.prod μ) ≤ δ
  simp_rw [hfun]
  rw [integral_indicator_const (1 : ℝ) hmeasS, smul_eq_mul, mul_one, measureReal_def]
  exact ENNReal.toReal_le_of_le_ofReal hδ.le hlt.le

lemma rvsAppr_smul {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω × Ω → ℝ}
    (hF : RvsAppr μ F) (a : ℝ) : RvsAppr μ (fun p => a * F p) := by
  intro δ hδ
  obtain ⟨X, hX, c, hc, h⟩ := hF (δ / (a ^ 2 + 1)) (div_pos hδ (by positivity))
  refine ⟨X, hX, c, hc, rvsApprP_mono (rvsApprP_smul h a) ?_⟩
  rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
  nlinarith [sq_nonneg a]

lemma rvsAppr_add {μ : Measure Ω} [IsProbabilityMeasure μ] {F F' : Ω × Ω → ℝ}
    (hF : RvsBdd F) (hF' : RvsBdd F') (h : RvsAppr μ F) (h' : RvsAppr μ F') :
    RvsAppr μ (fun p => F p + F' p) := by
  intro δ hδ
  obtain ⟨X, hX, c, hc, h1⟩ := h (δ / 4) (by linarith)
  obtain ⟨Y, hY, d, hd, h2⟩ := h' (δ / 4) (by linarith)
  refine ⟨X × Y, inferInstance, fun z => (c z, d z), rvsJoint_meas hc hd, ?_⟩
  have := rvsApprP_add (rvsJoint_meas hc hd) hF hF'
    (rvsApprP_refine_right (d := d) h1) (rvsApprP_refine_left (c := c) h2)
  exact rvsApprP_mono this (by linarith)

lemma rvsBdd_indicator_smul {s : Set (Ω × Ω)} (hs : MeasurableSet s) (a : ℝ) :
    RvsBdd (fun p => a * s.indicator (fun _ => (1 : ℝ)) p) := by
  refine ⟨measurable_const.mul (measurable_const.indicator hs), |a|, fun p => ?_⟩
  by_cases hp : p ∈ s <;> simp [hp]

lemma rvsAppr_simple {μ : Measure Ω} [IsProbabilityMeasure μ] (f : SimpleFunc (Ω × Ω) ℝ) :
    RvsBdd ⇑f ∧ RvsAppr μ ⇑f := by
  refine SimpleFunc.induction (motive := fun f : SimpleFunc (Ω × Ω) ℝ =>
    RvsBdd ⇑f ∧ RvsAppr μ ⇑f) ?_ ?_ f
  · intro a s hs
    have hfun : ⇑(SimpleFunc.piecewise s hs (SimpleFunc.const _ a) (SimpleFunc.const _ 0)) =
        fun p => a * s.indicator (fun _ => (1 : ℝ)) p := by
      funext p
      by_cases hp : p ∈ s <;> simp [SimpleFunc.coe_piecewise, Set.piecewise, Set.indicator, hp]
    rw [hfun]
    exact ⟨rvsBdd_indicator_smul hs a, rvsAppr_smul (rvsAppr_indicator hs) a⟩
  · intro f g _ hf hg
    rw [SimpleFunc.coe_add]
    refine ⟨⟨hf.1.1.add hg.1.1, ?_⟩, rvsAppr_add hf.1 hg.1 hf.2 hg.2⟩
    obtain ⟨B₁, hB₁⟩ := hf.1.2
    obtain ⟨B₂, hB₂⟩ := hg.1.2
    exact ⟨B₁ + B₂, fun p => (abs_add_le _ _).trans (add_le_add (hB₁ p) (hB₂ p))⟩

lemma rvsAppr_of_lim {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω × Ω → ℝ}
    (φ : ℕ → SimpleFunc (Ω × Ω) ℝ) (hlim : Tendsto (fun n => ∫ p, (F p - φ n p) ^ 2 ∂(μ.prod μ))
      atTop (𝓝 0)) (hF : RvsBdd F) : RvsAppr μ F := by
  intro δ hδ
  have hpos : (0 : ℝ) < δ / 4 := by linarith
  obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds hpos)).exists
  obtain ⟨X, hX, c, hc, h⟩ := (rvsAppr_simple (μ := μ) (φ n)).2 (δ / 4) (by linarith)
  refine ⟨X, hX, c, hc, ?_⟩
  have := rvsApprP_comb hc hF (rvsAppr_simple (μ := μ) (φ n)).1 hn.le h
  exact rvsApprP_mono this (by linarith)

/-- **Density**: every bounded measurable function on `Ω × Ω` is approximable by cell
functions. -/
lemma rvsAppr_of_bdd {μ : Measure Ω} [IsProbabilityMeasure μ] {F : Ω × Ω → ℝ}
    (hF : RvsBdd F) : RvsAppr μ F := by
  obtain ⟨hFm, B, hB⟩ := hF
  have hA : 0 ≤ |B| := abs_nonneg B
  have hBA : B ≤ |B| := le_abs_self B
  have h0 : (0 : ℝ) ∈ Set.Icc (-|B|) |B| := ⟨by linarith, hA⟩
  have hFs : ∀ p, F p ∈ Set.Icc (-|B|) |B| := fun p => abs_le.mp ((hB p).trans hBA)
  let φ : ℕ → SimpleFunc (Ω × Ω) ℝ := fun n => SimpleFunc.approxOn F hFm _ 0 h0 n
  have hφs : ∀ n p, φ n p ∈ Set.Icc (-|B|) |B| := fun n p => SimpleFunc.approxOn_mem hFm h0 n p
  have hφlim : ∀ p, Tendsto (fun n => φ n p) atTop (𝓝 (F p)) := fun p =>
    SimpleFunc.tendsto_approxOn hFm h0 (subset_closure (hFs p))
  have hlim : Tendsto (fun n => ∫ p, (F p - φ n p) ^ 2 ∂(μ.prod μ)) atTop (𝓝 0) := by
    have h := MeasureTheory.tendsto_integral_of_dominated_convergence (μ := μ.prod μ)
      (fun _ : Ω × Ω => (2 * |B|) ^ 2) (F := fun n p => (F p - φ n p) ^ 2)
      (f := fun _ => (0 : ℝ))
      (fun n => ((hFm.sub (φ n).measurable).pow_const 2).aestronglyMeasurable)
      (integrable_const _) (fun n => ae_of_all _ fun p => ?_) (ae_of_all _ fun p => ?_)
    · simpa using h
    · rw [Real.norm_of_nonneg (sq_nonneg _)]
      obtain ⟨h1a, h1b⟩ := hFs p
      obtain ⟨h2a, h2b⟩ := hφs n p
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * |B| - (F p - φ n p))
        (by linarith : (0 : ℝ) ≤ 2 * |B| + (F p - φ n p))]
    · simpa using ((tendsto_const_nhds (x := F p)).sub (hφlim p)).pow 2
  exact rvsAppr_of_lim φ hlim ⟨hFm, B, hB⟩

end RieszChaos.ProofsB
