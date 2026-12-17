module

public import CoulombCutoff.Short.S3Product.Exponents
public import CoulombCutoff.Short.S3Product.ForceOuter
public import Mathlib.Probability.Independence.Integration

/-!
# The force error, inner part: expectations

Realises the expectation estimates for the inner part of `eq:force` (3.3b) (rev4 L485-488, R4.3.6,
node A.S3.5): with `L_ik := N⁻¹ |K_ε(x_i - x_k)| 1_{|x_i - x_k| ≤ b}`, in
`∑_i (∑_k L_ik)²` the terms with distinct partners have total expectation `O(N b²)` and those with
the same partner `O(1/ε)`.
Lean form: expectations (Bochner integrals) under `(f_t dz)^{⊗N}` of the two sums over ordered
distinct labels, with a constant depending only on `c', C` (and `ω`); `N ≥ 3`.

Route (Lean): conditioning on the centre `z_i` (`lintegral_pi_centre`), independence of the two
partners (`iIndepFun_pi`), and the radial integrals `∫_{|w| ≤ b} |K_ε| ≲ b`,
`∫ |K_ε|² ≲ ε⁻¹` of ForceRows (`lintegral_kernel_ball_le`, `lintegral_kernel_sq_le`). The lower
integrals are converted to the Bochner integrals of the statement by `integral_le_of_lintegral_le`.

Main declarations: `Lik`, `force_inner_expectation_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory Set Metric


/-- `L_ik := N⁻¹ |K_ε(x_i - x_k)| 1_{|x_i - x_k| ≤ b}` (rev4 L485; A.S3.5). -/
noncomputable def Lik (ω : ℝ) (b : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) : ℝ :=
  if ‖(Z i).1 - (Z k).1‖ ≤ b then
    (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) ((Z i).1 - (Z k).1)‖ else 0

/-- `L_ik` as a function of the two points. -/
noncomputable def ellPair (ω b : ℝ) (N : ℕ) (z z' : Phase) : ℝ :=
  if ‖z.1 - z'.1‖ ≤ b then (N : ℝ)⁻¹ * ‖maxCutoffKernel ω (shortCutoff N) (z.1 - z'.1)‖ else 0

lemma Lik_eq_ellPair (ω b : ℝ) {N : ℕ} (Z : Config N) (i k : Fin N) :
    Lik ω b Z i k = ellPair ω b N (Z i) (Z k) := rfl

lemma ellPair_nonneg (ω b : ℝ) (N : ℕ) (z z' : Phase) : 0 ≤ ellPair ω b N z z' := by
  unfold ellPair; split_ifs <;> positivity

lemma measurable_ellPair (ω b : ℝ) {N : ℕ} (hN : 1 ≤ N) :
    Measurable (Function.uncurry (ellPair ω b N)) := by
  have hε := shortCutoff_pos hN
  have hk : Measurable (fun q : Phase × Phase => q.1.1 - q.2.1) :=
    (measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)
  exact Measurable.ite (measurableSet_le (measurable_norm.comp hk) measurable_const)
    (measurable_const.mul (((continuous_maxCutoffKernel ω hε).measurable.comp hk).norm))
    measurable_const

/-- First moment of `ℓ(z, ·)`. -/
lemma lintegral_ellPair_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b)
    (z : Phase) :
    ∫⁻ w, ENNReal.ofReal (ellPair ω b N z w) ∂sliceMeasure f t ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * (decayMass c' C * ENNReal.ofReal (polarConst * b)) := by
  have hε := shortCutoff_pos hN
  have e : ∀ w : Phase, ENNReal.ofReal (ellPair ω b N z w) = ENNReal.ofReal ((N : ℝ)⁻¹) *
      ENNReal.ofReal (if ‖z.1 - w.1‖ ≤ b then ‖maxCutoffKernel ω (shortCutoff N) (z.1 - w.1)‖
        else 0) := by
    intro w
    unfold ellPair
    split_ifs
    · exact ENNReal.ofReal_mul (by positivity)
    · simp
  simp_rw [e]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  gcongr
  exact lintegral_kernel_ball_le hω h hε hb z.1

/-- Second moment of `ℓ(z, ·)`. -/
lemma lintegral_ellPair_sq_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) (b : ℝ) (z : Phase) :
    ∫⁻ w, ENNReal.ofReal (ellPair ω b N z w ^ 2) ∂sliceMeasure f t ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
        (decayMass c' C * ENNReal.ofReal (2 * polarConst / shortCutoff N)) := by
  have hε := shortCutoff_pos hN
  have hle : ∀ w : Phase, ENNReal.ofReal (ellPair ω b N z w ^ 2) ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
        ENNReal.ofReal (‖maxCutoffKernel ω (shortCutoff N) (z.1 - w.1)‖ ^ 2) := by
    intro w
    rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold ellPair
    split_ifs
    · rw [mul_pow]
    · simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
  calc _ ≤ ∫⁻ w, ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
        ENNReal.ofReal (‖maxCutoffKernel ω (shortCutoff N) (z.1 - w.1)‖ ^ 2) ∂sliceMeasure f t :=
        lintegral_mono hle
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ _ := by
        gcongr
        exact lintegral_kernel_sq_le hω h hε z.1


/-- Expectation of `L_ik L_ik'` for distinct `i, k, k'` (lower integral). -/
lemma lintegral_triple_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) {b : ℝ} (hb : 0 < b)
    {i k k' : Fin N} (hik : k ≠ i) (hik' : k' ≠ i) (hkk' : k ≠ k') :
    ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k) * ENNReal.ofReal (Lik ω b Z i k')
      ∂productLaw f t N ≤
      (ENNReal.ofReal ((N : ℝ)⁻¹) * (decayMass c' C * ENNReal.ofReal (polarConst * b))) ^ 2 := by
  have := h.isProbabilityMeasure
  set μ := sliceMeasure f t with hμ
  set Q := ENNReal.ofReal ((N : ℝ)⁻¹) * (decayMass c' C * ENNReal.ofReal (polarConst * b)) with hQ
  have hem := measurable_ellPair ω b hN
  set g : Phase → (Fin N → Phase) → ENNReal := fun z Z =>
    ENNReal.ofReal (ellPair ω b N z (Z k)) * ENNReal.ofReal (ellPair ω b N z (Z k')) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable (fun q : Phase × (Fin N → Phase) => ellPair ω b N q.1 (q.2 k)) :=
      (hem.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun q : Phase × (Fin N → Phase) =>
          (q.1, q.2 k)))
    have h2 : Measurable (fun q : Phase × (Fin N → Phase) => ellPair ω b N q.1 (q.2 k')) :=
      (hem.comp (measurable_fst.prodMk ((measurable_pi_apply k').comp measurable_snd)) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun q : Phase × (Fin N → Phase) =>
          (q.1, q.2 k')))
    exact h1.ennreal_ofReal.mul h2.ennreal_ofReal
  have hmain : ∫⁻ Z, g (Z i) Z ∂Measure.pi (fun _ : Fin N => μ) ≤ Q ^ 2 := by
    rw [lintegral_pi_centre μ i g hgm]
    calc ∫⁻ z, ∫⁻ Z, g z (Function.update Z i z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
        ≤ ∫⁻ _z, Q ^ 2 ∂μ := by
          refine lintegral_mono (fun z => ?_)
          have e : ∀ Z : Fin N → Phase, g z (Function.update Z i z) =
              ENNReal.ofReal (ellPair ω b N z (Z k)) * ENNReal.ofReal (ellPair ω b N z (Z k')) := by
            intro Z
            simp only [hg, Function.update_of_ne hik, Function.update_of_ne hik']
          simp_rw [e]
          have hG : Measurable (fun w : Phase => ENNReal.ofReal (ellPair ω b N z w)) :=
            ((hem.comp (measurable_const.prodMk measurable_id) :
              Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun w : Phase => (z, w)))).ennreal_ofReal
          have hind := (iIndepFun_pi (μ := fun _ : Fin N => μ)
            (X := fun _ => fun w : Phase => ENNReal.ofReal (ellPair ω b N z w))
            (fun _ => hG.aemeasurable)).indepFun hkk'
          have hprod := lintegral_mul_eq_lintegral_mul_lintegral_of_indepFun''
            ((hG.comp (measurable_pi_apply k)).aemeasurable)
            ((hG.comp (measurable_pi_apply k')).aemeasurable) hind
          refine (le_of_eq hprod).trans ?_
          have e1 := lintegral_pi_eval μ k _ hG
          have e2 := lintegral_pi_eval μ k' _ hG
          refine le_trans (le_of_eq (congrArg₂ (· * ·) e1 e2)) ?_
          rw [sq]
          exact mul_le_mul' (lintegral_ellPair_le hω h hN hb z) (lintegral_ellPair_le hω h hN hb z)
      _ = Q ^ 2 := by simp
  exact hmain


/-- Expectation of `L_ik²` for `i ≠ k` (lower integral). -/
lemma lintegral_pair_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (h : SlicedBounds ω f t c' C) {N : ℕ} (hN : 1 ≤ N) (b : ℝ)
    {i k : Fin N} (hik : k ≠ i) :
    ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k ^ 2) ∂productLaw f t N ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
        (decayMass c' C * ENNReal.ofReal (2 * polarConst / shortCutoff N)) := by
  have := h.isProbabilityMeasure
  set μ := sliceMeasure f t with hμ
  have hem := measurable_ellPair ω b hN
  set g : Phase → (Fin N → Phase) → ENNReal := fun z Z =>
    ENNReal.ofReal (ellPair ω b N z (Z k) ^ 2) with hg
  have hgm : Measurable (Function.uncurry g) := by
    have h1 : Measurable (fun q : Phase × (Fin N → Phase) => ellPair ω b N q.1 (q.2 k)) :=
      (hem.comp (measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)) :
        Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun q : Phase × (Fin N → Phase) =>
          (q.1, q.2 k)))
    exact (h1.pow_const 2).ennreal_ofReal
  have hmain : ∫⁻ Z, g (Z i) Z ∂Measure.pi (fun _ : Fin N => μ) ≤
      ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
        (decayMass c' C * ENNReal.ofReal (2 * polarConst / shortCutoff N)) := by
    rw [lintegral_pi_centre μ i g hgm]
    calc ∫⁻ z, ∫⁻ Z, g z (Function.update Z i z) ∂Measure.pi (fun _ : Fin N => μ) ∂μ
        ≤ ∫⁻ _z, ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
          (decayMass c' C * ENNReal.ofReal (2 * polarConst / shortCutoff N)) ∂μ := by
          refine lintegral_mono (fun z => ?_)
          have e : ∀ Z : Fin N → Phase, g z (Function.update Z i z) =
              ENNReal.ofReal (ellPair ω b N z (Z k) ^ 2) := by
            intro Z
            simp only [hg, Function.update_of_ne hik]
          simp_rw [e]
          have hG : Measurable (fun w : Phase => ENNReal.ofReal (ellPair ω b N z w ^ 2)) :=
            (((hem.comp (measurable_const.prodMk measurable_id) :
              Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun w : Phase => (z, w)))).pow_const
                2).ennreal_ofReal
          have e1 := lintegral_pi_eval μ k _ hG
          refine le_trans (le_of_eq e1) ?_
          exact lintegral_ellPair_sq_le hω h hN b z
      _ = _ := by simp
  exact hmain

lemma decayMass_eq {c' : ℝ} (hc' : 0 < c') (C : ℝ) :
    decayMass c' C = ENNReal.ofReal (decayMass c' C).toReal :=
  (ENNReal.ofReal_toReal (decayMass_lt_top hc' C).ne).symm

/-- Expectation of the triple sum (lower integral): `≤ V² N b²`. -/
lemma lintegral_triple_sum_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (hb : SlicedBounds ω f t c' C) {N : ℕ} (hN1 : 1 ≤ N) {b : ℝ}
    (hb0 : 0 < b) :
    ∫⁻ Z, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).erase k, Lik ω b Z i k * Lik ω b Z i k') ∂productLaw f t N
        ≤ ENNReal.ofReal ((N : ℝ) ^ 3 * ((N : ℝ)⁻¹ * (radialConst c' C * b)) ^ 2) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have hRe := decayMass_eq hc' C
  set Rr := (decayMass c' C).toReal with hRr
  set V := Rr * polarConst with hV
  have hVr : radialConst c' C = V := rfl
  have hRr0 : 0 ≤ Rr := ENNReal.toReal_nonneg
  have hV0 : 0 ≤ V := mul_nonneg hRr0 polarConst_nonneg
  have hLm : ∀ i k : Fin N, Measurable (fun Z : Config N => Lik ω b Z i k) := by
    intro i k
    simp only [Lik_eq_ellPair]
    exact ((measurable_ellPair ω b hN1).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Config N => (Z i, Z k)))
  have hL0 : ∀ (Z : Config N) i k, 0 ≤ Lik ω b Z i k := fun Z i k => ellPair_nonneg ω b N _ _
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  set Q : ENNReal := ENNReal.ofReal ((N : ℝ)⁻¹) *
    (decayMass c' C * ENNReal.ofReal (polarConst * b)) with hQ
  have hQe : Q = ENNReal.ofReal ((N : ℝ)⁻¹ * (V * b)) := by
    rw [hQ, hRe, ← ENNReal.ofReal_mul hRr0, ← ENNReal.ofReal_mul hNinv]
    congr 1; rw [hV]; ring
  rw [hVr]
  have hnn : ∀ (Z : Config N) (i k k' : Fin N), 0 ≤ Lik ω b Z i k * Lik ω b Z i k' :=
    fun Z i k k' => mul_nonneg (hL0 _ _ _) (hL0 _ _ _)
  have hmeasT : ∀ i k k' : Fin N, Measurable (fun Z : Config N =>
      ENNReal.ofReal (Lik ω b Z i k * Lik ω b Z i k')) := fun i k k' =>
    ((hLm i k).mul (hLm i k')).ennreal_ofReal
  have e1 : ∀ Z : Config N, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      ∑ k' ∈ (Finset.univ.erase i).erase k, Lik ω b Z i k * Lik ω b Z i k') =
      ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
        ENNReal.ofReal (Lik ω b Z i k * Lik ω b Z i k') := by
    intro Z
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun k _ =>
      Finset.sum_nonneg (fun k' _ => hnn Z i k k')))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => Finset.sum_nonneg (fun k' _ => hnn Z i k k'))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun k' _ => hnn Z i k k')]
  simp_rw [e1]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun k _ =>
    Finset.measurable_sum _ (fun k' _ => hmeasT i k k')))]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)) :
    _ ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
      ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k * Lik ω b Z i k') ∂productLaw f t N) ?_
  · rw [lintegral_finsetSum _ (fun k _ => Finset.measurable_sum _ (fun k' _ => hmeasT i k k'))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [lintegral_finsetSum _ (fun k' _ => hmeasT i k k')]
  have hcardN : ∀ s : Finset (Fin N), s.card ≤ N := fun s =>
    (Finset.card_le_univ _).trans (by simp)
  have hpt : ∀ i : Fin N, ∀ k ∈ Finset.univ.erase i, ∀ k' ∈ (Finset.univ.erase i).erase k,
      ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k * Lik ω b Z i k') ∂productLaw f t N ≤ Q ^ 2 := by
    intro i k hk k' hk'
    have hki : k ≠ i := Finset.ne_of_mem_erase hk
    have hk'i : k' ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk')
    have hkk' : k' ≠ k := Finset.ne_of_mem_erase hk'
    have := lintegral_triple_le hω hb hN1 hb0 hki hk'i hkk'.symm
    simp_rw [ENNReal.ofReal_mul (hL0 _ _ _)]
    exact this
  have step : ∀ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
      ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k * Lik ω b Z i k') ∂productLaw f t N ≤
      N • (N • Q ^ 2) := by
    intro i
    refine (Finset.sum_le_card_nsmul _ _ (N • Q ^ 2) (fun k hk => ?_)).trans
      (nsmul_le_nsmul_left zero_le (hcardN _))
    exact (Finset.sum_le_card_nsmul _ _ (Q ^ 2) (fun k' hk' => hpt i k hk k' hk')).trans
      (nsmul_le_nsmul_left zero_le (hcardN _))
  refine (Finset.sum_le_card_nsmul _ _ (N • (N • Q ^ 2)) (fun i _ => step i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  apply le_of_eq
  have hNe : (N : ENNReal) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
  simp only [nsmul_eq_mul]
  rw [hQe, hNe, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul hN0.le,
    ← ENNReal.ofReal_mul hN0.le, ← ENNReal.ofReal_mul hN0.le]
  congr 1; ring

/-- Expectation of the diagonal sum (lower integral): `≤ 2 V ε⁻¹`. -/
lemma lintegral_pair_sum_le {ω : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) {f : ℝ → Phase → ℝ}
    {t c' C : ℝ} (hc' : 0 < c') (hb : SlicedBounds ω f t c' C) {N : ℕ} (hN1 : 1 ≤ N) {b : ℝ}
    (hb0 : 0 < b) :
    ∫⁻ Z, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, Lik ω b Z i k ^ 2)
        ∂productLaw f t N ≤ ENNReal.ofReal (2 * radialConst c' C * (shortCutoff N)⁻¹) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have hRe := decayMass_eq hc' C
  set Rr := (decayMass c' C).toReal with hRr
  set V := Rr * polarConst with hV
  have hVr : radialConst c' C = V := rfl
  have hRr0 : 0 ≤ Rr := ENNReal.toReal_nonneg
  have hV0 : 0 ≤ V := mul_nonneg hRr0 polarConst_nonneg
  have hLm : ∀ i k : Fin N, Measurable (fun Z : Config N => Lik ω b Z i k) := by
    intro i k
    simp only [Lik_eq_ellPair]
    exact ((measurable_ellPair ω b hN1).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Config N => (Z i, Z k)))
  have hL0 : ∀ (Z : Config N) i k, 0 ≤ Lik ω b Z i k := fun Z i k => ellPair_nonneg ω b N _ _
  have hNinv : 0 ≤ (N : ℝ)⁻¹ := inv_nonneg.2 hN0.le
  set P2 : ENNReal := ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2) *
    (decayMass c' C * ENNReal.ofReal (2 * polarConst / shortCutoff N)) with hP2
  have hP2e : P2 = ENNReal.ofReal (((N : ℝ)⁻¹) ^ 2 * (2 * V * (shortCutoff N)⁻¹)) := by
    rw [hP2, hRe, ← ENNReal.ofReal_mul hRr0, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; rw [hV]; ring
  have hcardN : ∀ s : Finset (Fin N), s.card ≤ N := fun s =>
    (Finset.card_le_univ _).trans (by simp)
  rw [hVr]
  have e1 : ∀ Z : Config N, ENNReal.ofReal (∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      Lik ω b Z i k ^ 2) = ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ENNReal.ofReal (Lik ω b Z i k ^ 2) := by
    intro Z
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => sq_nonneg _)]
  simp_rw [e1]
  rw [lintegral_finsetSum _ (fun i _ => Finset.measurable_sum _ (fun k _ =>
    ((hLm i k).pow_const 2).ennreal_ofReal))]
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun i _ => ?_)) :
    _ ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k ^ 2) ∂productLaw f t N) ?_
  · rw [lintegral_finsetSum _ (fun k _ => ((hLm i k).pow_const 2).ennreal_ofReal)]
  have step : ∀ i : Fin N, ∑ k ∈ Finset.univ.erase i,
      ∫⁻ Z, ENNReal.ofReal (Lik ω b Z i k ^ 2) ∂productLaw f t N ≤ N • P2 := by
    intro i
    exact (Finset.sum_le_card_nsmul _ _ P2 (fun k hk =>
      lintegral_pair_le hω hb hN1 b (Finset.ne_of_mem_erase hk))).trans
      (nsmul_le_nsmul_left zero_le (hcardN _))
  refine (Finset.sum_le_card_nsmul _ _ (N • P2) (fun i _ => step i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin]
  apply le_of_eq
  have hNe : (N : ENNReal) = ENNReal.ofReal (N : ℝ) := (ENNReal.ofReal_natCast N).symm
  simp only [nsmul_eq_mul]
  rw [hP2e, hNe, ← ENNReal.ofReal_mul hN0.le, ← ENNReal.ofReal_mul hN0.le]
  congr 1; field_simp

/-- **Inner expectations (R4.3.6; A.S3.5).** Distinct partners: `E ∑_{i,k≠k'} L_ik L_ik' ≲ N b²`;
same partner: `E ∑_{i,k} L_ik² ≲ ε⁻¹`; for `b = N^{-1/4}`. -/
theorem force_inner_expectation_le (c' C : ℝ) (hc' : 0 < c') :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∃ C₁ : ℝ, ∀ N : ℕ, 3 ≤ N →
      ∀ (f : ℝ → Phase → ℝ) (t : ℝ), SlicedBounds ω f t c' C →
        (∫ Z, ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i, ∑ k' ∈ (Finset.univ.erase i).erase k,
            Lik ω (outerScale N) Z i k * Lik ω (outerScale N) Z i k'
          ∂productLaw f t N) ≤ C₁ * N * outerScale N ^ 2 ∧
        (∫ Z, ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
            Lik ω (outerScale N) Z i k ^ 2 ∂productLaw f t N) ≤
          C₁ * (shortCutoff N)⁻¹ := by
  intro ω hω
  set V := radialConst c' C with hV
  have hV0 : 0 ≤ V := radialConst_nonneg c' C
  refine ⟨V ^ 2 + 2 * V, ?_⟩
  intro N hN f t hb
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hε := shortCutoff_pos hN1
  have hb0 := outerScale_pos hN1
  set b := outerScale N with hbdef
  have hLm : ∀ i k : Fin N, Measurable (fun Z : Config N => Lik ω b Z i k) := by
    intro i k
    simp only [Lik_eq_ellPair]
    exact ((measurable_ellPair ω b hN1).comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k)) :
      Measurable ((Function.uncurry (ellPair ω b N)) ∘ fun Z : Config N => (Z i, Z k)))
  have hL0 : ∀ (Z : Config N) i k, 0 ≤ Lik ω b Z i k := fun Z i k => ellPair_nonneg ω b N _ _
  refine ⟨?_, ?_⟩
  · have hterm : ∀ Z : Config N, 0 ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).erase k, Lik ω b Z i k * Lik ω b Z i k' := fun Z =>
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => Finset.sum_nonneg
        (fun k' _ => mul_nonneg (hL0 _ _ _) (hL0 _ _ _))))
    have hFm : Measurable (fun Z : Config N => ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        ∑ k' ∈ (Finset.univ.erase i).erase k, Lik ω b Z i k * Lik ω b Z i k') :=
      Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun k _ =>
        Finset.measurable_sum _ (fun k' _ => (hLm i k).mul (hLm i k'))))
    have := integral_le_of_lintegral_le (P := productLaw f t N) hterm hFm.aestronglyMeasurable
      ENNReal.ofReal_ne_top (lintegral_triple_sum_le hω hc' hb hN1 hb0)
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans ?_
    have e : (N : ℝ) ^ 3 * ((N : ℝ)⁻¹ * (V * b)) ^ 2 = V ^ 2 * N * b ^ 2 := by
      field_simp
    rw [e]
    have : 0 ≤ (N : ℝ) * b ^ 2 := by positivity
    nlinarith [mul_nonneg hV0 this]
  · have hterm : ∀ Z : Config N, 0 ≤ ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        Lik ω b Z i k ^ 2 := fun Z =>
      Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun k _ => sq_nonneg _))
    have hFm : Measurable (fun Z : Config N => ∑ i : Fin N, ∑ k ∈ Finset.univ.erase i,
        Lik ω b Z i k ^ 2) :=
      Finset.measurable_sum _ (fun i _ => Finset.measurable_sum _ (fun k _ =>
        (hLm i k).pow_const 2))
    have := integral_le_of_lintegral_le (P := productLaw f t N) hterm hFm.aestronglyMeasurable
      ENNReal.ofReal_ne_top (lintegral_pair_sum_le hω hc' hb hN1 hb0)
    rw [ENNReal.toReal_ofReal (by positivity)] at this
    refine this.trans ?_
    have : 0 ≤ V ^ 2 * (shortCutoff N)⁻¹ := by positivity
    nlinarith

end CoulombCutoff
