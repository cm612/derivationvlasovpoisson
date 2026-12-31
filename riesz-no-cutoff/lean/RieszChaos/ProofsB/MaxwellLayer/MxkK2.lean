module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxkA

/-! # First moment of the pair average of a centred kernel (K2): `∫ |B_N(Q̂)| ≤ 4 N ∫∫ |P|` -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The `L¹` norm of the centred kernel is at most four times that of `P`. -/
lemma mxk_sep_abs_integral_le {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ) (hcol : ∀ z', Integrable (fun w => P w z') μ) :
    ∫ p : Phase × Phase, |separatelyCentredKernel μ P p.1 p.2| ∂(μ.prod μ) ≤
      4 * ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) := by
  set L := ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) with hL
  have hPabs : Integrable (fun p : Phase × Phase => |P p.1 p.2|) (μ.prod μ) := hP.abs
  have hLrow : ∫ z, |mxkRow μ P z| ∂μ ≤ L := by
    have hA : Integrable (fun z => ∫ w, |P z w| ∂μ) μ := hPabs.integral_prod_left
    have hR : Integrable (fun z => |mxkRow μ P z|) μ := (mxk_row_integrable hP).abs
    calc ∫ z, |mxkRow μ P z| ∂μ ≤ ∫ z, ∫ w, |P z w| ∂μ ∂μ := by
          refine integral_mono hR hA fun z => ?_
          have h := norm_integral_le_integral_norm (μ := μ) (fun w => P z w)
          simp only [Real.norm_eq_abs] at h
          exact h
      _ = L := (integral_prod _ hPabs).symm
  have hLcol : ∫ z', |mxkCol μ P z'| ∂μ ≤ L := by
    have hA : Integrable (fun z' => ∫ w, |P w z'| ∂μ) μ := hPabs.integral_prod_right
    have hR : Integrable (fun z' => |mxkCol μ P z'|) μ := (mxk_col_integrable hP).abs
    calc ∫ z', |mxkCol μ P z'| ∂μ ≤ ∫ z', ∫ w, |P w z'| ∂μ ∂μ := by
          refine integral_mono hR hA fun z' => ?_
          have h := norm_integral_le_integral_norm (μ := μ) (fun w => P w z')
          simp only [Real.norm_eq_abs] at h
          exact h
      _ = ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) := by
          rw [integral_prod_symm _ hPabs]
      _ = L := rfl
  have hmean : |mxkMean μ P| ≤ L := by
    have h1 : |mxkMean μ P| ≤ ∫ z, |mxkRow μ P z| ∂μ := by
      have h := norm_integral_le_integral_norm (μ := μ) (mxkRow μ P)
      simp only [Real.norm_eq_abs] at h
      exact h
    linarith
  -- pointwise bound on the centred kernel
  have hpt : ∀ p : Phase × Phase, |separatelyCentredKernel μ P p.1 p.2| ≤
      |P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2| + |mxkMean μ P| := by
    intro p
    rw [mxk_sep_eq]
    have := abs_sub (P p.1 p.2 - mxkRow μ P p.1 - mxkCol μ P p.2) (-mxkMean μ P)
    calc |P p.1 p.2 - mxkRow μ P p.1 - mxkCol μ P p.2 + mxkMean μ P|
        ≤ |P p.1 p.2 - mxkRow μ P p.1 - mxkCol μ P p.2| + |mxkMean μ P| := abs_add_le _ _
      _ ≤ (|P p.1 p.2 - mxkRow μ P p.1| + |mxkCol μ P p.2|) + |mxkMean μ P| := by
          gcongr
          exact abs_sub _ _
      _ ≤ ((|P p.1 p.2| + |mxkRow μ P p.1|) + |mxkCol μ P p.2|) + |mxkMean μ P| := by
          gcongr
          exact abs_sub _ _
      _ = |P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2| + |mxkMean μ P| := by ring
  have hint_row : Integrable (fun p : Phase × Phase => |mxkRow μ P p.1|) (μ.prod μ) :=
    ((mxk_row_integrable hP).abs).comp_fst μ
  have hint_col : Integrable (fun p : Phase × Phase => |mxkCol μ P p.2|) (μ.prod μ) :=
    ((mxk_col_integrable hP).abs).comp_snd μ
  have hint_mean : Integrable (fun _ : Phase × Phase => |mxkMean μ P|) (μ.prod μ) :=
    integrable_const _
  have hfst : ∫ p : Phase × Phase, |mxkRow μ P p.1| ∂(μ.prod μ) = ∫ z, |mxkRow μ P z| ∂μ := by
    rw [integral_prod _ hint_row]
    simp
  have hsnd : ∫ p : Phase × Phase, |mxkCol μ P p.2| ∂(μ.prod μ) = ∫ z', |mxkCol μ P z'| ∂μ := by
    rw [integral_prod_symm _ hint_col]
    simp
  have hI1 : Integrable (fun p : Phase × Phase => |P p.1 p.2| + |mxkRow μ P p.1|) (μ.prod μ) :=
    hPabs.add hint_row
  have hI2 : Integrable (fun p : Phase × Phase =>
      |P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2|) (μ.prod μ) := hI1.add hint_col
  have hI3 : Integrable (fun p : Phase × Phase =>
      |P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2| + |mxkMean μ P|) (μ.prod μ) :=
    hI2.add hint_mean
  calc ∫ p : Phase × Phase, |separatelyCentredKernel μ P p.1 p.2| ∂(μ.prod μ)
      ≤ ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2| +
          |mxkMean μ P|) ∂(μ.prod μ) := by
        refine integral_mono ?_ hI3 hpt
        exact (mxk_sep_integrable hP).abs
    _ = L + ∫ z, |mxkRow μ P z| ∂μ + ∫ z', |mxkCol μ P z'| ∂μ + |mxkMean μ P| := by
        have s3 : ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2| +
            |mxkMean μ P|) ∂(μ.prod μ) = ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1| +
            |mxkCol μ P p.2|) ∂(μ.prod μ) + ∫ _ : Phase × Phase, |mxkMean μ P| ∂(μ.prod μ) :=
          integral_add hI2 hint_mean
        have s2 : ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1| + |mxkCol μ P p.2|)
            ∂(μ.prod μ) = ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1|) ∂(μ.prod μ) +
            ∫ p : Phase × Phase, |mxkCol μ P p.2| ∂(μ.prod μ) := integral_add hI1 hint_col
        have s1 : ∫ p : Phase × Phase, (|P p.1 p.2| + |mxkRow μ P p.1|) ∂(μ.prod μ) =
            ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) +
            ∫ p : Phase × Phase, |mxkRow μ P p.1| ∂(μ.prod μ) := integral_add hPabs hint_row
        rw [s3, s2, s1, hfst, hsnd, integral_const]
        simp [← hL]
    _ ≤ 4 * L := by
        have : ∫ z, |mxkRow μ P z| ∂μ ≤ L := hLrow
        have : ∫ z', |mxkCol μ P z'| ∂μ ≤ L := hLcol
        linarith

/-- **K2 (first moment).** The pair average of the separate centring of a `L¹` kernel with `L¹`
sections is integrable, and its `L¹` norm is at most `4 N ∫∫ |P|`. -/
theorem mxk_first {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hP : Integrable (Function.uncurry P) (μ.prod μ))
    (hrow : ∀ z, Integrable (fun w => P z w) μ) (hcol : ∀ z', Integrable (fun w => P w z') μ) :
    Integrable (fun Z : Config N => pairKernelAverage (separatelyCentredKernel μ P) Z)
        (Measure.pi fun _ : Fin N => μ) ∧
      ∫ Z : Config N, |pairKernelAverage (separatelyCentredKernel μ P) Z|
        ∂(Measure.pi fun _ : Fin N => μ) ≤
          4 * (N : ℝ) * ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  set Q := separatelyCentredKernel μ P with hQdef
  set L := ∫ p : Phase × Phase, |P p.1 p.2| ∂(μ.prod μ) with hL
  have hL0 : 0 ≤ L := integral_nonneg fun p => abs_nonneg _
  have hQm : Measurable (Function.uncurry Q) := mxk_sep_measurable hPm
  have hQint : Integrable (fun p : Phase × Phase => Q p.1 p.2) (μ.prod μ) :=
    mxk_sep_integrable hP
  let pairs : Finset (Fin (m + 1) × Fin (m + 1)) :=
    {p ∈ Finset.univ ×ˢ Finset.univ | p.1 < p.2}
  have hpairs_sum : ∀ Z : Config (m + 1),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
          if i < j then Q (Z i) (Z j) else 0) =
        ∑ p ∈ pairs, Q (Z p.1) (Z p.2) := by
    intro Z
    dsimp only [pairs]
    rw [Finset.sum_filter]
    rw [Finset.sum_product]
  have hB : ∀ Z : Config (m + 1), pairKernelAverage Q Z =
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, Q (Z p.1) (Z p.2) := by
    intro Z
    rw [pairKernelAverage, hpairs_sum Z]
  have hpm : ∀ a b : Fin (m + 1), Measurable (fun Z : Config (m + 1) => Q (Z a) (Z b)) :=
    fun a b => (hQm.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) :
      Measurable (fun Z : Config (m + 1) => Function.uncurry Q (Z a, Z b)))
  have hsingle : ∀ p ∈ pairs, Integrable (fun Z : Config (m + 1) => |Q (Z p.1) (Z p.2)|)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    intro p hp
    have hne : p.1 ≠ p.2 := by
      have : p.1 < p.2 := by simpa [pairs] using hp
      exact this.ne
    exact ((mxk_pair_mp hne).integrable_comp hQint.abs.aestronglyMeasurable).mpr hQint.abs
  have hGint : Integrable (fun Z : Config (m + 1) =>
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, |Q (Z p.1) (Z p.2)|)
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    (integrable_finsetSum pairs hsingle).const_mul _
  have hBmeas : AEStronglyMeasurable (fun Z : Config (m + 1) => pairKernelAverage Q Z)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    have e : (fun Z : Config (m + 1) => pairKernelAverage Q Z) = fun Z =>
        ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, Q (Z p.1) (Z p.2) := funext hB
    rw [e]
    exact ((Finset.measurable_sum pairs fun p _ => hpm p.1 p.2).const_mul _).aestronglyMeasurable
  have hbound : ∀ Z : Config (m + 1), ‖pairKernelAverage Q Z‖ ≤
      ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, |Q (Z p.1) (Z p.2)| := by
    intro Z
    rw [hB Z, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
    gcongr
    exact Finset.abs_sum_le_sum_abs _ _
  have hBint : Integrable (fun Z : Config (m + 1) => pairKernelAverage Q Z)
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    Integrable.mono' hGint hBmeas (Filter.Eventually.of_forall hbound)
  refine ⟨hBint, ?_⟩
  have hterm : ∀ p ∈ pairs, ∫ Z : Config (m + 1), |Q (Z p.1) (Z p.2)|
      ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤ 4 * L := by
    intro p hp
    have hne : p.1 ≠ p.2 := by
      have : p.1 < p.2 := by simpa [pairs] using hp
      exact this.ne
    rw [mxk_pair_integral hne (h := fun p : Phase × Phase => |Q p.1 p.2|)
      hQint.abs.aestronglyMeasurable]
    exact mxk_sep_abs_integral_le hPm hP hrow hcol
  have hcard : (pairs.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have h := Finset.card_filter_le (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))
      (fun p => p.1 < p.2)
    have h2 : pairs.card ≤ (m + 1) * (m + 1) := by
      simpa [pairs, Finset.card_product] using h
    have h3 : ((pairs.card : ℕ) : ℝ) ≤ ((m + 1) * (m + 1) : ℕ) := by exact_mod_cast h2
    push_cast at h3 ⊢
    nlinarith [h3]
  have hNpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc ∫ Z : Config (m + 1), |pairKernelAverage Q Z| ∂(Measure.pi fun _ : Fin (m + 1) => μ)
      ≤ ∫ Z : Config (m + 1), ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, |Q (Z p.1) (Z p.2)|
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
        refine integral_mono ?_ hGint fun Z => ?_
        · exact hBint.abs
        · rw [← Real.norm_eq_abs]
          exact hbound Z
    _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, ∫ Z : Config (m + 1), |Q (Z p.1) (Z p.2)|
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) := by
        rw [integral_const_mul, integral_finsetSum pairs hsingle]
    _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * ∑ p ∈ pairs, 4 * L := by
        gcongr with p hp
        exact hterm p hp
    _ = ((m + 1 : ℕ) : ℝ)⁻¹ * ((pairs.card : ℝ) * (4 * L)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((m + 1 : ℕ) : ℝ)⁻¹ * (((m + 1 : ℕ) : ℝ) ^ 2 * (4 * L)) := by
        gcongr
    _ = 4 * ((m + 1 : ℕ) : ℝ) * L := by
        field_simp

end RieszChaos.ProofsB.Mxw
