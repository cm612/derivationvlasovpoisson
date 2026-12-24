module

public import ChaosF.Section2.Proofs.ExtMean
public import RepulsiveChaos.Infra.Product.P5

/-! # Part F, Section 2: conditional exponential tail for the coloured mean-field sum (step S3, file ExtCond)

Helper prefix `xb_`.  Chernoff bound for a sum of i.i.d. bounded nonnegative variables over a finite
index type (the marks of one colour class), and the splitting of the product law into the colour
class and its complement (Fubini). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

open CoulombCutoff

/-- Bounded exponential of a bounded function, integrable. -/
lemma xb_int_exp {μ : Measure Phase} [IsProbabilityMeasure μ] {X : Phase → ℝ}
    (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x) {M : ℝ} (hXM : ∀ x, X x ≤ M) (hM : 0 < M) :
    Integrable (fun x => Real.exp (X x / M)) μ := by
  refine xm_int_of_bdd (C := Real.exp 1) ?_ (fun x => ?_)
  · exact (Real.continuous_exp.measurable.comp (hXm.div_const M))
  · rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((div_le_one hM).mpr (hXM x))

/-- Chernoff bound: for `0 ≤ X ≤ M` with `∫ X ≤ m`, the sum over an i.i.d. family indexed by a
finite type exceeds `L` with probability at most `exp(2 |ι| m / M - L / M)`. -/
theorem xb_tail {ι : Type*} [Fintype ι] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {X : Phase → ℝ} (hXm : Measurable X) {M m : ℝ} (hM : 0 < M) (hX0 : ∀ x, 0 ≤ X x)
    (hXM : ∀ x, X x ≤ M) (hmean : ∫ x, X x ∂μ ≤ m) (L : ℝ) :
    Measure.pi (fun _ : ι => μ) {v : ι → Phase | L ≤ ∑ i, X (v i)} ≤
      ENNReal.ofReal (Real.exp (2 * (Fintype.card ι : ℝ) * m / M - L / M)) := by
  set P := Measure.pi (fun _ : ι => μ) with hP
  let F : (ι → Phase) → ℝ := fun v => ∏ i, Real.exp (X (v i) / M)
  have hF0 : ∀ v, 0 ≤ F v := fun v => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hFint : Integrable F P := by
    have := Integrable.fintype_prod (fun _ : ι => xb_int_exp (μ := μ) hXm hX0 hXM hM)
    exact this
  have hXi : Integrable X μ := xm_int_of_bdd hXm (C := M) (fun x => by
    rw [abs_of_nonneg (hX0 x)]; exact hXM x)
  have hone : ∀ x, Real.exp (X x / M) ≤ 1 + 2 * (X x / M) := fun x => by
    have h0 : 0 ≤ X x / M := div_nonneg (hX0 x) hM.le
    have h1 : X x / M ≤ 1 := (div_le_one hM).mpr (hXM x)
    exact RepulsiveChaos.exp_le_positive_poly h0 h1
  have hmeanexp : ∫ x, Real.exp (X x / M) ∂μ ≤ Real.exp (2 * m / M) := by
    have hint : Integrable (fun x => Real.exp (X x / M)) μ := xb_int_exp hXm hX0 hXM hM
    have h1 : ∫ x, Real.exp (X x / M) ∂μ ≤ ∫ x, (1 + 2 * (X x / M)) ∂μ :=
      integral_mono hint ((integrable_const _).add ((hXi.div_const M).const_mul 2))
        (fun x => hone x)
    have h2 : ∫ x, (1 + 2 * (X x / M)) ∂μ = 1 + 2 * (∫ x, X x ∂μ) / M := by
      rw [integral_add (integrable_const _) ((hXi.div_const M).const_mul 2),
        integral_const_mul, integral_div]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      ring
    have h3 : 1 + 2 * (∫ x, X x ∂μ) / M ≤ 1 + 2 * m / M := by
      have : 2 * (∫ x, X x ∂μ) / M ≤ 2 * m / M :=
        div_le_div_of_nonneg_right (by linarith) hM.le
      linarith
    have h4 := Real.add_one_le_exp (2 * m / M)
    linarith [h1, h2, h3, h4]
  have hFmean : ∫ v, F v ∂P ≤ Real.exp (2 * (Fintype.card ι : ℝ) * m / M) := by
    change (∫ v, ∏ i, Real.exp (X (v i) / M) ∂P) ≤ _
    rw [integral_fintype_prod_eq_prod (fun _ : ι => fun x => Real.exp (X x / M))]
    have hprod : ∏ _i : ι, ∫ x, Real.exp (X x / M) ∂μ ≤ ∏ _i : ι, Real.exp (2 * m / M) :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun x => (Real.exp_pos _).le)
        (fun _ _ => hmeanexp)
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hsub : {v : ι → Phase | L ≤ ∑ i, X (v i)} ⊆
      {v : ι → Phase | Real.exp (L / M) ≤ F v} := by
    intro v hv
    have h1 : L / M ≤ ∑ i, X (v i) / M := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hv hM.le
    show Real.exp (L / M) ≤ F v
    calc Real.exp (L / M) ≤ Real.exp (∑ i, X (v i) / M) := Real.exp_le_exp.mpr h1
      _ = F v := by simp only [F, Real.exp_sum]
  have hM' := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF0) hFint
    (Real.exp (L / M))
  have hpos : 0 < Real.exp (L / M) := Real.exp_pos _
  have hM2 : Real.exp (L / M) * P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} ≤
      Real.exp (2 * (Fintype.card ι : ℝ) * m / M) := hM'.trans hFmean
  rw [← ofReal_measureReal (μ := P)]
  apply ENNReal.ofReal_le_ofReal
  have hReal : P.real {v : ι → Phase | L ≤ ∑ i, X (v i)} ≤
      P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} := measureReal_mono hsub
  calc P.real {v : ι → Phase | L ≤ ∑ i, X (v i)}
      ≤ P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} := hReal
    _ ≤ Real.exp (2 * (Fintype.card ι : ℝ) * m / M) / Real.exp (L / M) := by
        rw [le_div_iff₀ hpos]; linarith [hM2]
    _ = _ := by rw [← Real.exp_sub]

/-- Conditional tail (Fubini over the colour classes): given the marks in the complement `J` of
`I`, the marks in `I` are i.i.d., and the good event depends on the marks in `I` through the
`J`-sums. -/
theorem xb_cond {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {U : Phase → Phase → ℝ}
    (hU : Measurable (Function.uncurry U)) (I J : Finset (Fin N)) (hIJ : ∀ k ∈ J, k ∉ I)
    (GA : Set (Fin N → Phase)) (hGAm : MeasurableSet GA)
    {M m0 L : ℝ} (hM : 0 < M)
    (hmean : ∀ Z ∈ GA, ∫ z, min ((∑ k ∈ J, U z (Z k)) ^ 2) M ∂μ ≤ m0) :
    Measure.pi (fun _ : Fin N => μ)
        {Z : Fin N → Phase | Z ∈ GA ∧ L ≤ ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) M} ≤
      ENNReal.ofReal (Real.exp (2 * (I.card : ℝ) * m0 / M - L / M)) := by
  classical
  set e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (fun j => j ∈ I)
    with he
  set E : Set (Fin N → Phase) := {Z : Fin N → Phase | Z ∈ GA ∧
    L ≤ ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) M} with hE
  have hpair : ∀ i k : Fin N, Measurable (fun Z : Fin N → Phase => U (Z i) (Z k)) := by
    intro i k
    have hp : Measurable (fun Z : Fin N → Phase => (Z i, Z k)) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply k)
    exact hU.comp hp
  have hcol : ∀ c : Phase, Measurable (fun z : Phase => U z c) := by
    intro c
    have hp : Measurable (fun z : Phase => (z, c)) :=
      measurable_id.prodMk measurable_const
    exact hU.comp hp
  have hsumM : Measurable (fun Z : Fin N → Phase =>
      ∑ i ∈ I, min ((∑ k ∈ J, U (Z i) (Z k)) ^ 2) M) := by
    refine Finset.measurable_sum _ fun i _ => ?_
    exact Measurable.min ((Finset.measurable_sum _ fun k _ => hpair i k).pow_const 2)
      measurable_const
  have hEm : MeasurableSet E := hGAm.inter (measurableSet_le measurable_const hsumM)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j ∈ I)
  have hE' : MeasurableSet (e.symm ⁻¹' E) := hEm.preimage e.symm.measurable
  have hpre : E = e ⁻¹' (e.symm ⁻¹' E) := by
    ext Z; simp
  have hI : ∀ (x : {j // j ∈ I} → Phase) (y : {j // ¬ j ∈ I} → Phase) (i : {j // j ∈ I}),
      e.symm (x, y) i.1 = x i := by
    intro x y i
    simp [e, i.2]
  have hJ : ∀ (x x0 : {j // j ∈ I} → Phase) (y : {j // ¬ j ∈ I} → Phase) (k : Fin N),
      k ∈ J → e.symm (x, y) k = e.symm (x0, y) k := by
    intro x x0 y k hk
    simp [e, hIJ k hk]
  have hslice : ∀ y : {j // ¬ j ∈ I} → Phase,
      (Measure.pi fun _ : {j // j ∈ I} => μ) ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' E)) ≤
        ENNReal.ofReal (Real.exp (2 * (I.card : ℝ) * m0 / M - L / M)) := by
    intro y
    by_cases h : ∃ x : {j // j ∈ I} → Phase, e.symm (x, y) ∈ GA
    · obtain ⟨x0, hx0⟩ := h
      have hmZ0 := hmean _ hx0
      have hXm : Measurable (fun z : Phase => min ((∑ k ∈ J, U z (e.symm (x0, y) k)) ^ 2) M) :=
        Measurable.min ((Finset.measurable_sum _ fun k _ => hcol _).pow_const 2) measurable_const
      have hX0 : ∀ z : Phase, 0 ≤ min ((∑ k ∈ J, U z (e.symm (x0, y) k)) ^ 2) M := by
        intro z
        exact le_min (sq_nonneg _) hM.le
      have hXM : ∀ z : Phase, min ((∑ k ∈ J, U z (e.symm (x0, y) k)) ^ 2) M ≤ M :=
        fun z => min_le_right _ _
      have hsub : ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' E)) ⊆
          {v : {j // j ∈ I} → Phase | L ≤ ∑ i : {j // j ∈ I},
            min ((∑ k ∈ J, U (v i) (e.symm (x0, y) k)) ^ 2) M} := by
        intro x hx
        obtain ⟨_, hL⟩ := hx
        show L ≤ ∑ i : {j // j ∈ I}, min ((∑ k ∈ J, U (x i) (e.symm (x0, y) k)) ^ 2) M
        have hsumJ : ∀ i : {j // j ∈ I},
            ∑ k ∈ J, U (e.symm (x, y) i.1) (e.symm (x, y) k)
              = ∑ k ∈ J, U (x i) (e.symm (x0, y) k) := by
          intro i
          rw [hI x y i]
          exact Finset.sum_congr rfl fun k hk => by rw [hJ x x0 y k hk]
        rw [← Finset.sum_coe_sort I] at hL
        refine le_trans hL (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
        rw [hsumJ i]
      have hbound := xb_tail (μ := μ) (ι := {j // j ∈ I}) hXm hM hX0 hXM hmZ0 L
      refine (measure_mono hsub).trans (hbound.trans_eq ?_)
      rw [Fintype.card_coe]
    · have hempty : ((fun x => (x, y)) ⁻¹' (e.symm ⁻¹' E)) = ∅ := by
        ext x
        simp only [mem_preimage, mem_empty_iff_false, iff_false, hE, mem_setOf_eq]
        intro hmem
        exact h ⟨x, hmem.1⟩
      rw [hempty, measure_empty]
      exact zero_le
  rw [hpre, hmp.measure_preimage hE'.nullMeasurableSet, Measure.prod_apply_symm hE']
  apply le_of_le_of_eq (lintegral_mono ?_ :
    _ ≤ ∫⁻ _y, ENNReal.ofReal (Real.exp (2 * (I.card : ℝ) * m0 / M - L / M))
      ∂(Measure.pi fun _ : {j // ¬ j ∈ I} => μ))
  · simp
  · intro y
    dsimp only
    convert hslice y using 2
    congr 1
    exact Subsingleton.elim _ _

end ChaosF.Proofs
