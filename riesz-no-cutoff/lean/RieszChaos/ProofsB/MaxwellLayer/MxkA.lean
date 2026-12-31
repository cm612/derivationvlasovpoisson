module

public import RieszChaos.ProofsB.MaxwellLayer.MxwDefs
public import RieszChaos.ProofsB.MaxwellLayer.MxkP
public import RieszChaos.ProofsB.MaxwellLayer.MxkK1

/-! # Second moment of the pair average of a square integrable centred kernel (K1) -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

section PairL2

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Q : Phase → Phase → ℝ}

lemma mxk_pair_sq_int (hQm : Measurable (Function.uncurry Q))
    (hQ2 : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ))
    {m : ℕ} {r s : Fin (m + 1)} (hrs : r ≠ s) :
    Integrable (fun Z : Config (m + 1) => Q (Z r) (Z s) ^ 2)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
  have hgm : AEStronglyMeasurable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ) :=
    (hQm.pow_const 2).aestronglyMeasurable
  exact ((mxk_pair_mp hrs).integrable_comp hgm).mpr hQ2

lemma mxk_pair_mul_int (hQm : Measurable (Function.uncurry Q))
    (hQ2 : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ))
    {m : ℕ} {r s u v : Fin (m + 1)} (hrs : r ≠ s) (huv : u ≠ v) :
    Integrable (fun Z : Config (m + 1) => Q (Z r) (Z s) * Q (Z u) (Z v))
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
  have hm : ∀ a b : Fin (m + 1), Measurable (fun Z : Config (m + 1) => Q (Z a) (Z b)) :=
    fun a b => (hQm.comp ((measurable_pi_apply a).prodMk (measurable_pi_apply b)) :
      Measurable (fun Z : Config (m + 1) => Function.uncurry Q (Z a, Z b)))
  exact mxk_mul_int_gen (mxk_pair_sq_int hQm hQ2 hrs) (mxk_pair_sq_int hQm hQ2 huv)
    (hm r s).aestronglyMeasurable (hm u v).aestronglyMeasurable

/-- Centring in the first variable kills the product of two pair terms with a free index. -/
lemma mxk_pair_mul_zero_first {m : ℕ} {r s u v : Fin (m + 1)}
    (hF : Integrable (fun Z : Config (m + 1) => Q (Z r) (Z s) * Q (Z u) (Z v))
      (Measure.pi fun _ : Fin (m + 1) => μ))
    (hrs : r ≠ s) (hru : r ≠ u) (hrv : r ≠ v)
    (hcentre : ∀ c : Phase, ∫ x : Phase, Q x c ∂μ = 0) :
    ∫ Z : Config (m + 1), Q (Z r) (Z s) * Q (Z u) (Z v)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (show u ≠ r from Ne.symm hru)
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq (show v ≠ r from Ne.symm hrv)
  let g : Phase × (Fin m → Phase) → ℝ :=
    fun p => Q p.1 (p.2 s') * Q (p.2 u') (p.2 v')
  have hcomp : (fun Z : Config (m + 1) => Q (Z r) (Z s) * Q (Z u) (Z v)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs', hu', hv']
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hinner : ∀ rest : Fin m → Phase, ∫ x : Phase, g (x, rest) ∂μ = 0 := by
    intro rest
    simp only [g]
    rw [integral_mul_const, hcentre (rest s'), zero_mul]
  simp_rw [hinner]
  simp

/-- Centring in the second variable kills the product of two pair terms with a free index. -/
lemma mxk_pair_mul_zero_second {m : ℕ} {r s u v : Fin (m + 1)}
    (hF : Integrable (fun Z : Config (m + 1) => Q (Z s) (Z r) * Q (Z u) (Z v))
      (Measure.pi fun _ : Fin (m + 1) => μ))
    (hrs : r ≠ s) (hru : r ≠ u) (hrv : r ≠ v)
    (hcentre : ∀ c : Phase, ∫ x : Phase, Q c x ∂μ = 0) :
    ∫ Z : Config (m + 1), Q (Z s) (Z r) * Q (Z u) (Z v)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = 0 := by
  let α : Fin (m + 1) → Type := fun _ => Phase
  let e := MeasurableEquiv.piFinSuccAbove α r
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => μ) r
  obtain ⟨s', hs'⟩ := Fin.exists_succAbove_eq (show s ≠ r from Ne.symm hrs)
  obtain ⟨u', hu'⟩ := Fin.exists_succAbove_eq (show u ≠ r from Ne.symm hru)
  obtain ⟨v', hv'⟩ := Fin.exists_succAbove_eq (show v ≠ r from Ne.symm hrv)
  let g : Phase × (Fin m → Phase) → ℝ :=
    fun p => Q (p.2 s') p.1 * Q (p.2 u') (p.2 v')
  have hcomp : (fun Z : Config (m + 1) => Q (Z s) (Z r) * Q (Z u) (Z v)) = fun Z => g (e Z) := by
    funext Z
    simp [g, e, Fin.removeNth_apply, hs', hu', hv']
  have hg_int : Integrable g (μ.prod (Measure.pi fun _ : Fin m => μ)) := by
    apply (hmp.integrable_comp_emb e.measurableEmbedding).mp
    simpa [Function.comp_def, hcomp, e] using hF
  rw [hcomp, hmp.integral_comp' g, integral_prod_symm g hg_int]
  have hinner : ∀ rest : Fin m → Phase, ∫ x : Phase, g (x, rest) ∂μ = 0 := by
    intro rest
    simp only [g]
    rw [integral_mul_const, hcentre (rest s'), zero_mul]
  simp_rw [hinner]
  simp

/-- The integral of the product of two pair terms of a centred kernel. -/
lemma mxk_pair_mul_eval {m : ℕ} (hQm : Measurable (Function.uncurry Q))
    (hQ2 : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ))
    {i j k l : Fin (m + 1)} (hij : i < j) (hkl : k < l)
    (hcS : ∀ c : Phase, ∫ x : Phase, Q c x ∂μ = 0)
    (hcF : ∀ c : Phase, ∫ x : Phase, Q x c ∂μ = 0) :
    ∫ Z : Config (m + 1), Q (Z i) (Z j) * Q (Z k) (Z l) ∂(Measure.pi fun _ : Fin (m + 1) => μ) =
      if i = k ∧ j = l then ∫ p : Phase × Phase, Q p.1 p.2 ^ 2 ∂(μ.prod μ) else 0 := by
  by_cases hpair : i = k ∧ j = l
  · rcases hpair with ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr (fun h => absurd h (not_not.mpr ⟨rfl, rfl⟩))]
    have e : (fun Z : Config (m + 1) => Q (Z i) (Z j) * Q (Z i) (Z j)) =
        fun Z => (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (Z i, Z j) := funext fun Z => by ring
    rw [e]
    exact mxk_pair_integral (ne_of_lt hij)
      (hQm.pow_const 2).aestronglyMeasurable
  · rw [if_neg hpair]
    by_cases hik : i = k
    · subst hik
      have hjl : j ≠ l := fun h => hpair ⟨rfl, h⟩
      exact mxk_pair_mul_zero_second
        (mxk_pair_mul_int hQm hQ2 hij.ne hkl.ne) hij.ne' hij.ne' hjl hcS
    · by_cases hil : i = l
      · subst hil
        have hkj : k < j := lt_trans hkl hij
        exact mxk_pair_mul_zero_second
          (mxk_pair_mul_int hQm hQ2 hij.ne hkl.ne) hij.ne' hkj.ne' hij.ne' hcS
      · exact mxk_pair_mul_zero_first
          (mxk_pair_mul_int hQm hQ2 hij.ne hkl.ne) hij.ne hik hil hcF

/-- For a square integrable kernel `Q` with centred sections, the pair average is square integrable
and its second moment is at most `∫∫ Q²` (the constant is `1`). -/
theorem mxk_pairAvg_L2 {N : ℕ} (hN : 1 ≤ N) (hQm : Measurable (Function.uncurry Q))
    (hQ2 : Integrable (fun p : Phase × Phase => Q p.1 p.2 ^ 2) (μ.prod μ))
    (hcS : ∀ c : Phase, ∫ x : Phase, Q c x ∂μ = 0)
    (hcF : ∀ c : Phase, ∫ x : Phase, Q x c ∂μ = 0) :
    Integrable (fun Z : Config N => pairKernelAverage Q Z ^ 2)
        (Measure.pi fun _ : Fin N => μ) ∧
      ∫ Z : Config N, pairKernelAverage Q Z ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤
        ∫ p : Phase × Phase, Q p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : N ≠ 0)
  set H := ∫ p : Phase × Phase, Q p.1 p.2 ^ 2 ∂(μ.prod μ) with hH
  have hH0 : 0 ≤ H := integral_nonneg fun p => sq_nonneg _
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
  have hsq : ∀ Z : Config (m + 1), (pairKernelAverage Q Z) ^ 2 =
      ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
        ∑ p ∈ pairs, ∑ q ∈ pairs, Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2) := by
    intro Z
    rw [hB Z, mul_pow, ← Finset.sum_mul_sum, inv_pow]
    congr 1
    ring
  have hint : ∀ p ∈ pairs, ∀ q ∈ pairs,
      Integrable (fun Z : Config (m + 1) => Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2))
        (Measure.pi fun _ : Fin (m + 1) => μ) := by
    intro p hp q hq
    have hp' : p.1 < p.2 := by simpa [pairs] using hp
    have hq' : q.1 < q.2 := by simpa [pairs] using hq
    exact mxk_pair_mul_int hQm hQ2 hp'.ne hq'.ne
  have hterm : ∀ p ∈ pairs, ∀ q ∈ pairs,
      ∫ Z : Config (m + 1), Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2)
          ∂(Measure.pi fun _ : Fin (m + 1) => μ) = if q = p then H else 0 := by
    intro p hp q hq
    have hp' : p.1 < p.2 := by simpa [pairs] using hp
    have hq' : q.1 < q.2 := by simpa [pairs] using hq
    rw [mxk_pair_mul_eval hQm hQ2 hp' hq' hcS hcF]
    by_cases hpq : q = p
    · subst hpq
      simp [hH]
    · have hne : ¬ (p.1 = q.1 ∧ p.2 = q.2) := by
        rintro ⟨h1, h2⟩
        exact hpq (Prod.ext h1.symm h2.symm)
      rw [if_neg hne, if_neg hpq]
  have hsumInt : Integrable (fun Z : Config (m + 1) =>
      ∑ p ∈ pairs, ∑ q ∈ pairs, Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2))
      (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_finsetSum pairs fun p hp => integrable_finsetSum pairs fun q hq => hint p hp q hq
  have hBsq : Integrable (fun Z : Config (m + 1) => pairKernelAverage Q Z ^ 2)
      (Measure.pi fun _ : Fin (m + 1) => μ) := by
    have e : (fun Z : Config (m + 1) => pairKernelAverage Q Z ^ 2) = fun Z =>
        ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
          ∑ p ∈ pairs, ∑ q ∈ pairs, Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2) := funext hsq
    rw [e]
    exact hsumInt.const_mul _
  refine ⟨hBsq, ?_⟩
  have e : (fun Z : Config (m + 1) => pairKernelAverage Q Z ^ 2) = fun Z =>
      ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
        ∑ p ∈ pairs, ∑ q ∈ pairs, Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2) := funext hsq
  rw [e, integral_const_mul, integral_finsetSum pairs
    (fun p hp => integrable_finsetSum pairs fun q hq => hint p hp q hq)]
  have hstep : ∑ p ∈ pairs, ∫ Z : Config (m + 1),
      ∑ q ∈ pairs, Q (Z p.1) (Z p.2) * Q (Z q.1) (Z q.2)
        ∂(Measure.pi fun _ : Fin (m + 1) => μ) = ∑ p ∈ pairs, H := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [integral_finsetSum pairs fun q hq => hint p hp q hq]
    rw [Finset.sum_congr rfl fun q hq => hterm p hp q hq, Finset.sum_ite_eq']
    simp [hp]
  rw [hstep, Finset.sum_const, nsmul_eq_mul]
  have hcard : (pairs.card : ℝ) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have h := Finset.card_filter_le (Finset.univ ×ˢ Finset.univ : Finset (Fin (m + 1) × Fin (m + 1)))
      (fun p => p.1 < p.2)
    have h2 : pairs.card ≤ (m + 1) * (m + 1) := by
      simpa [pairs, Finset.card_product] using h
    have h3 : ((pairs.card : ℕ) : ℝ) ≤ ((m + 1) * (m + 1) : ℕ) := by exact_mod_cast h2
    push_cast at h3 ⊢
    nlinarith [h3]
  have hpos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
  have hc : ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * (pairs.card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hpos, mul_one]
    exact hcard
  calc ((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) * ((pairs.card : ℝ) * H) = (((((m + 1 : ℕ) : ℝ) ^ 2)⁻¹) *
        (pairs.card : ℝ)) * H := by ring
    _ ≤ 1 * H := mul_le_mul_of_nonneg_right hc hH0
    _ = H := one_mul H

end PairL2

lemma mxk_abs_le_sq (x : ℝ) : |x| ≤ (x ^ 2 + 1) / 2 := by
  nlinarith [sq_nonneg (|x| - 1), sq_abs x]

/-- Integrability of a square integrable kernel on a product probability measure. -/
lemma mxk_L1_of_L2 {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ)) :
    Integrable (Function.uncurry P) (μ.prod μ) := by
  refine Integrable.mono' ((hP2.add (integrable_const (1 : ℝ))).div_const 2)
    hPm.aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun p => ?_
  rw [Real.norm_eq_abs]
  exact mxk_abs_le_sq _

/-- Sections of a square integrable kernel are integrable. -/
lemma mxk_section_L1 {μ : Measure Phase} [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ}
    (hPm : Measurable (Function.uncurry P))
    (hsec2 : ∀ z : Phase, Integrable (fun w => P z w ^ 2) μ) (z : Phase) :
    Integrable (fun w => P z w) μ := by
  refine Integrable.mono' (((hsec2 z).add (integrable_const (1 : ℝ))).div_const 2)
    (hPm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun w => ?_
  rw [Real.norm_eq_abs]
  exact mxk_abs_le_sq _

/-- **K1 (second moment).** For a measurable, pointwise symmetric kernel `P` with square
integrable sections and `∫∫ P² < ∞`, the second moment of the pair average of its separate
centring is at most `∫∫ P²`, uniformly in `N ≥ 1`. -/
theorem mxk_second {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hPs : IsPointwiseSymmetricKernel P)
    (hsec2 : ∀ z : Phase, Integrable (fun w => P z w ^ 2) μ)
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ)) :
    ∫ Z : Config N, (pairKernelAverage (separatelyCentredKernel μ P) Z) ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤ ∫ p : Phase × Phase, P p.1 p.2 ^ 2 ∂(μ.prod μ) := by
  have hP : Integrable (Function.uncurry P) (μ.prod μ) := mxk_L1_of_L2 hPm hP2
  have hrow : ∀ z : Phase, Integrable (fun w => P z w) μ := mxk_section_L1 hPm hsec2
  have hcol : ∀ z' : Phase, Integrable (fun w => P w z') μ := fun z' => by
    have e : (fun w => P w z') = fun w => P z' w := funext fun w => hPs w z'
    rw [e]
    exact hrow z'
  have hcol2 : ∀ z' : Phase, Integrable (fun w => P w z' ^ 2) μ := fun z' => by
    have e : (fun w => P w z' ^ 2) = fun w => P z' w ^ 2 := funext fun w => by rw [hPs w z']
    rw [e]
    exact hsec2 z'
  have hQm : Measurable (Function.uncurry (separatelyCentredKernel μ P)) :=
    mxk_sep_measurable hPm
  have hQ2 := mxk_sep_sq_integrable hPm hP2 hrow hsec2 hcol hcol2
  have hcS : ∀ c : Phase, ∫ x : Phase, separatelyCentredKernel μ P c x ∂μ = 0 :=
    fun c => mxk_sep_row_zero hP hrow c
  have hcF : ∀ c : Phase, ∫ x : Phase, separatelyCentredKernel μ P x c ∂μ = 0 :=
    fun c => mxk_sep_col_zero hP hcol c
  have h := (mxk_pairAvg_L2 hN hQm hQ2 hcS hcF).2
  exact h.trans (mxk_sep_sq_le hPm hP hP2 hrow hsec2 hcol hcol2)

/-- Companion of `mxk_second`: the square of the pair average of the separate centring is
integrable under the product law. -/
theorem mxk_second_integrable {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 1 ≤ N)
    {P : Phase → Phase → ℝ} (hPm : Measurable (Function.uncurry P))
    (hsec2 : ∀ z : Phase, Integrable (fun w => P z w ^ 2) μ)
    (hPs : IsPointwiseSymmetricKernel P)
    (hP2 : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ)) :
    Integrable (fun Z : Config N => (pairKernelAverage (separatelyCentredKernel μ P) Z) ^ 2)
      (Measure.pi fun _ : Fin N => μ) := by
  have hP : Integrable (Function.uncurry P) (μ.prod μ) := mxk_L1_of_L2 hPm hP2
  have hrow : ∀ z : Phase, Integrable (fun w => P z w) μ := mxk_section_L1 hPm hsec2
  have hcol : ∀ z' : Phase, Integrable (fun w => P w z') μ := fun z' => by
    have e : (fun w => P w z') = fun w => P z' w := funext fun w => hPs w z'
    rw [e]
    exact hrow z'
  have hcol2 : ∀ z' : Phase, Integrable (fun w => P w z' ^ 2) μ := fun z' => by
    have e : (fun w => P w z' ^ 2) = fun w => P z' w ^ 2 := funext fun w => by rw [hPs w z']
    rw [e]
    exact hsec2 z'
  have hQm : Measurable (Function.uncurry (separatelyCentredKernel μ P)) :=
    mxk_sep_measurable hPm
  have hQ2 := mxk_sep_sq_integrable hPm hP2 hrow hsec2 hcol hcol2
  have hcS : ∀ c : Phase, ∫ x : Phase, separatelyCentredKernel μ P c x ∂μ = 0 :=
    fun c => mxk_sep_row_zero hP hrow c
  have hcF : ∀ c : Phase, ∫ x : Phase, separatelyCentredKernel μ P x c ∂μ = 0 :=
    fun c => mxk_sep_col_zero hP hcol c
  exact (mxk_pairAvg_L2 hN hQm hQ2 hcS hcF).1

end RieszChaos.ProofsB.Mxw
