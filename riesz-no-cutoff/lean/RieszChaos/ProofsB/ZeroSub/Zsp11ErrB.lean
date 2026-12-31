module

public import RieszChaos.ProofsB.ZeroSub.Zsp11ErrA
public import RieszChaos.ProofsB.ZeroSub.Zsp11Marg

/-! # zsp_11_err, part B: generic Tonelli bounds and index-sum integrability

* `zsp11e_tb`: `∫⁻ f(z) g(z,z') d(μ⊗μ) ≤ (∫⁻ f) R` when `∫⁻ g(z,·) dμ ≤ R` for every `z`.
* `zsp11e_hh`: the two-factor decomposition of the indicator-split weight, bounded by `zsp11e_tb`.
* `zsp11e_pair_int`, `zsp11e_triple_int`: the index sums of `zsp11_pair_L1`, `zsp11_triple_L1`
  are integrable. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- Tonelli bound with one factor depending on the first variable only. -/
theorem zsp11e_tb {μ : Measure Phase} [IsProbabilityMeasure μ] {f : Phase → ℝ≥0∞}
    (hf : Measurable f) {g : Phase → Phase → ℝ≥0∞}
    (hg : Measurable (fun p : Phase × Phase => g p.1 p.2)) {R : ℝ≥0∞}
    (hR : ∀ z, ∫⁻ z', g z z' ∂μ ≤ R) :
    ∫⁻ p, f p.1 * g p.1 p.2 ∂(μ.prod μ) ≤ (∫⁻ z, f z ∂μ) * R := by
  rw [lintegral_prod (fun p : Phase × Phase => f p.1 * g p.1 p.2)
    ((hf.comp measurable_fst).mul hg).aemeasurable]
  calc (∫⁻ z, ∫⁻ z', f z * g z z' ∂μ ∂μ)
      = ∫⁻ z, f z * ∫⁻ z', g z z' ∂μ ∂μ := by
        refine lintegral_congr fun z => ?_
        exact lintegral_const_mul _ (hg.comp measurable_prodMk_left)
    _ ≤ ∫⁻ z, f z * R ∂μ := lintegral_mono fun z => mul_le_mul' le_rfl (hR z)
    _ = (∫⁻ z, f z ∂μ) * R := lintegral_mul_const _ hf

/-- Two-factor decomposition: `(v₁ z u₂ z' + u₁ z v₂ z' + ε u₁ z u₂ z') κ(z,z')` integrates to at
most `B₁ Ra + A₁ Rb + ε A₁ Ra`, where `A₁ ≥ ∫ u₁`, `B₁ ≥ ∫ v₁`, `Ra ≥ ∫ u₂ κ(z,·)`,
`Rb ≥ ∫ v₂ κ(z,·)`. -/
theorem zsp11e_hh {μ : Measure Phase} [IsProbabilityMeasure μ]
    {u1 v1 u2 v2 : Phase → ℝ≥0∞} (hu1 : Measurable u1) (hv1 : Measurable v1)
    (hu2 : Measurable u2) (hv2 : Measurable v2)
    {κ : Phase → Phase → ℝ≥0∞} (hκ : Measurable (fun p : Phase × Phase => κ p.1 p.2))
    {ε Ra Rb A1 B1 : ℝ≥0∞}
    (hRa : ∀ z, ∫⁻ z', u2 z' * κ z z' ∂μ ≤ Ra)
    (hRb : ∀ z, ∫⁻ z', v2 z' * κ z z' ∂μ ≤ Rb)
    (hA1 : ∫⁻ z, u1 z ∂μ ≤ A1) (hB1 : ∫⁻ z, v1 z ∂μ ≤ B1) :
    ∫⁻ p, (v1 p.1 * u2 p.2 + u1 p.1 * v2 p.2 + ε * (u1 p.1 * u2 p.2)) * κ p.1 p.2
        ∂(μ.prod μ)
      ≤ B1 * Ra + A1 * Rb + ε * A1 * Ra := by
  have hg2 : Measurable (fun p : Phase × Phase => u2 p.2 * κ p.1 p.2) :=
    (hu2.comp measurable_snd).mul hκ
  have hg2' : Measurable (fun p : Phase × Phase => v2 p.2 * κ p.1 p.2) :=
    (hv2.comp measurable_snd).mul hκ
  have hA : Measurable (fun p : Phase × Phase => v1 p.1 * (u2 p.2 * κ p.1 p.2)) :=
    (hv1.comp measurable_fst).mul hg2
  have hB : Measurable (fun p : Phase × Phase => u1 p.1 * (v2 p.2 * κ p.1 p.2)) :=
    (hu1.comp measurable_fst).mul hg2'
  have hC : Measurable (fun p : Phase × Phase => (ε * u1 p.1) * (u2 p.2 * κ p.1 p.2)) :=
    ((measurable_const.mul (hu1.comp measurable_fst))).mul hg2
  have e : ∫⁻ p, (v1 p.1 * u2 p.2 + u1 p.1 * v2 p.2 + ε * (u1 p.1 * u2 p.2)) * κ p.1 p.2
        ∂(μ.prod μ)
      = ∫⁻ p, (v1 p.1 * (u2 p.2 * κ p.1 p.2) + u1 p.1 * (v2 p.2 * κ p.1 p.2)
          + (ε * u1 p.1) * (u2 p.2 * κ p.1 p.2)) ∂(μ.prod μ) :=
    lintegral_congr fun p => by ring
  rw [e, lintegral_add_right _ hC, lintegral_add_left hA]
  have t1 : ∫⁻ p, v1 p.1 * (u2 p.2 * κ p.1 p.2) ∂(μ.prod μ) ≤ B1 * Ra :=
    (zsp11e_tb hv1 hg2 hRa).trans (mul_le_mul' hB1 le_rfl)
  have t2 : ∫⁻ p, u1 p.1 * (v2 p.2 * κ p.1 p.2) ∂(μ.prod μ) ≤ A1 * Rb :=
    (zsp11e_tb hu1 hg2' hRb).trans (mul_le_mul' hA1 le_rfl)
  have hεu : Measurable (fun z => ε * u1 z) := measurable_const.mul hu1
  have t3 : ∫⁻ p, (ε * u1 p.1) * (u2 p.2 * κ p.1 p.2) ∂(μ.prod μ) ≤ ε * A1 * Ra := by
    refine (zsp11e_tb hεu hg2 hRa).trans ?_
    rw [lintegral_const_mul ε hu1]
    calc (ε * ∫⁻ z, u1 z ∂μ) * Ra = ε * ((∫⁻ z, u1 z ∂μ) * Ra) := by ring
      _ ≤ ε * (A1 * Ra) := mul_le_mul' le_rfl (mul_le_mul' hA1 le_rfl)
      _ = ε * A1 * Ra := by ring
  exact add_le_add (add_le_add t1 t2) t3

/-- The pair index sum of an integrable kernel is integrable. -/
theorem zsp11e_pair_int {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (m : Phase → Phase → ℝ) (hm : Measurable (fun p : Phase × Phase => m p.1 p.2))
    (hmI : Integrable (fun p : Phase × Phase => m p.1 p.2) (μ.prod μ)) :
    Integrable (fun ω : Fin N → Phase => ∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then m (ω i) (ω j) else 0) (Measure.pi fun _ : Fin N => μ) := by
  set π := Measure.pi fun _ : Fin N => μ with hπ
  have hone : ∀ i j : Fin N, i ≠ j → Integrable (fun ω : Fin N → Phase => m (ω i) (ω j)) π := by
    intro i j hij
    have hfm : Measurable (fun ω : Fin N → Phase => (ω i, ω j)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    have hmap := RieszChaos.Proofs.be_map_pair (μ := μ) (N := N) hij
    have hint : Integrable (fun p : Phase × Phase => m p.1 p.2)
        (Measure.map (fun ω : Fin N → Phase => (ω i, ω j)) π) := by
      rw [hmap]; exact hmI
    exact (integrable_map_measure hm.aestronglyMeasurable hfm.aemeasurable).1 hint
  have hterm : ∀ i j : Fin N, Integrable (fun ω : Fin N → Phase =>
      if i ≠ j then m (ω i) (ω j) else 0) π := by
    intro i j
    by_cases hij : i ≠ j
    · simp only [if_pos hij]; exact hone i j hij
    · simp only [if_neg hij]; exact integrable_zero _ _ _
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hterm i j

/-- The triple index sum of an integrable kernel is integrable. -/
theorem zsp11e_triple_int {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ}
    (g : Phase → Phase × Phase → ℝ) (hg : Measurable (fun q : Phase × (Phase × Phase) => g q.1 q.2))
    (hgI : Integrable (fun q : Phase × (Phase × Phase) => g q.1 q.2)
      (μ.prod (μ.prod μ))) :
    Integrable (fun ω : Fin N → Phase => ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ i ≠ k ∧ j ≠ k then g (ω i) (ω j, ω k) else 0))
      (Measure.pi fun _ : Fin N => μ) := by
  set π := Measure.pi fun _ : Fin N => μ with hπ
  have hone : ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k →
      Integrable (fun ω : Fin N → Phase => g (ω i) (ω j, ω k)) π := by
    intro i j k hij hik hjk
    have hfm : Measurable (fun ω : Fin N → Phase => (ω i, (ω j, ω k))) :=
      (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk (measurable_pi_apply k))
    have hmap := zsp11_map_triple (μ := μ) (N := N) hij hik hjk
    have hint : Integrable (fun q : Phase × (Phase × Phase) => g q.1 q.2)
        (Measure.map (fun ω : Fin N → Phase => (ω i, (ω j, ω k))) π) := by
      rw [hmap]; exact hgI
    exact (integrable_map_measure hg.aestronglyMeasurable hfm.aemeasurable).1 hint
  have hterm : ∀ i j k : Fin N, Integrable (fun ω : Fin N → Phase =>
      if i ≠ j ∧ i ≠ k ∧ j ≠ k then g (ω i) (ω j, ω k) else 0) π := by
    intro i j k
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp only [if_pos h]; exact hone i j k h.1 h.2.1 h.2.2
    · simp only [if_neg h]; exact integrable_zero _ _ _
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    integrable_finsetSum _ fun k _ => hterm i j k

end RieszChaos.ProofsB
