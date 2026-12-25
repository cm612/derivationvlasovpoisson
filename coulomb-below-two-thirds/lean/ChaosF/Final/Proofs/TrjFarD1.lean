module

public import ChaosF.Final.Proofs.TrjFarD0
public import CoulombCutoff.Infra.Probability.Bernstein

/-! # Part F, far force at a fixed time, proofs of `trf_gram_facts` and `trf_L2` (prefix `trf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset ProbabilityTheory
open scoped ENNReal

variable {N : ℕ}

theorem trf_int_bdd {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {ν : Measure X}
    [IsProbabilityMeasure ν] {f : X → E} (hf : Measurable f) {C : ℝ} (hC : ∀ x, ‖f x‖ ≤ C) :
    Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hC)

theorem trf_meas_phi {Φ : Phase → Phase → Pos} (hΦ : Measurable (Function.uncurry Φ)) (a : Phase) :
    Measurable (fun z => Φ z a) :=
  hΦ.comp (measurable_id.prodMk measurable_const)

theorem trf_meas_inner {Φ : Phase → Phase → Pos} (hΦ : Measurable (Function.uncurry Φ)) (a b : Phase) :
    Measurable (fun z => inner ℝ (Φ z a) (Φ z b)) :=
  (trf_meas_phi hΦ a).inner (trf_meas_phi hΦ b)

theorem trf_inner_bd {Φ : Phase → Phase → Pos} {β : ℝ} (hcap : ∀ z z', ‖Φ z z'‖ ≤ β) (a b z : Phase) :
    ‖inner ℝ (Φ z a) (Φ z b)‖ ≤ β * β :=
  (norm_inner_le_norm _ _).trans
    (mul_le_mul (hcap z a) (hcap z b) (norm_nonneg _) ((norm_nonneg _).trans (hcap z a)))

theorem trf_int_inner {μ : Measure Phase} [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hΦ : TrfKer μ Φ β v B M) (a b : Phase) :
    Integrable (fun z => inner ℝ (Φ z a) (Φ z b)) μ :=
  trf_int_bdd (trf_meas_inner hΦ.meas a b) (fun z => trf_inner_bd hΦ.cap a b z)

/-- The Gram kernel is symmetric. -/
theorem trf_G_symm {μ : Measure Phase} {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hΦ : TrfKer μ Φ β v B M) (z z' : Phase) : trfG2 μ Φ z z' = trfG2 μ Φ z' z := by
  unfold trfG2
  exact integral_congr_ae (ae_of_all _ fun w => real_inner_comm _ _)

/-- Symmetric double sums over a finset: diagonal plus twice the ordered sum. -/
theorem trf_sym_split {ι : Type*} [LinearOrder ι] (J : Finset ι) (f : ι → ι → ℝ)
    (hf : ∀ i j, f i j = f j i) :
    ∑ i ∈ J, ∑ j ∈ J, f i j = ∑ i ∈ J, f i i + 2 * ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), f i j := by
  have hpt : ∀ i ∈ J, ∀ j ∈ J, f i j = (if i = j then f i j else 0) + (if i < j then f i j else 0) +
      (if j < i then f j i else 0) := by
    intro i _ j _
    rcases lt_trichotomy i j with h | h | h
    · simp [h, h.ne, not_lt.2 h.le]
    · subst h; simp
    · simp [h, h.ne', not_lt.2 h.le, hf i j]
  have hA : ∑ i ∈ J, ∑ j ∈ J, f i j = ∑ i ∈ J, ∑ j ∈ J, ((if i = j then f i j else 0) +
      (if i < j then f i j else 0) + (if j < i then f j i else 0)) :=
    sum_congr rfl fun i hi => sum_congr rfl fun j hj => hpt i hi j hj
  have hC : ∑ i ∈ J, ∑ j ∈ J, (if j < i then f j i else 0) =
      ∑ i ∈ J, ∑ j ∈ J, (if i < j then f i j else 0) := by
    rw [sum_comm]
  have hD : ∑ i ∈ J, ∑ j ∈ J, (if i = j then f i j else 0) = ∑ i ∈ J, f i i := by
    refine sum_congr rfl fun i hi => ?_
    simp [hi]
  have hE : ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), f i j =
      ∑ i ∈ J, ∑ j ∈ J, (if i < j then f i j else 0) :=
    sum_congr rfl fun i _ => sum_filter _ _
  rw [hA]
  simp only [sum_add_distrib]
  rw [hC, hD, hE]
  ring

/-- The diagonal of the Gram kernel is at most `v`. -/
theorem trf_G_diag {μ : Measure Phase} [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hΦ : TrfKer μ Φ β v B M) (z' : Phase) : trfG2 μ Φ z' z' ≤ v := by
  unfold trfG2
  simp only [real_inner_self_eq_norm_sq]
  exact hΦ.col z'

theorem trf_gram_facts (μ : Measure Phase) [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hΦ : TrfKer μ Φ β v B M) :
    Measurable (Function.uncurry (trfG2 μ Φ)) ∧ (∀ z z', trfG2 μ Φ z z' = trfG2 μ Φ z' z) ∧
      ∀ z, ∫ z', trfG2 μ Φ z z' ∂μ = 0 := by
  refine ⟨?_, fun z z' => trf_G_symm hΦ z z', ?_⟩
  · have hF : Measurable (fun q : (Phase × Phase) × Phase => inner ℝ (Φ q.2 q.1.1) (Φ q.2 q.1.2)) := by
      have h1 : Measurable (fun q : (Phase × Phase) × Phase => Φ q.2 q.1.1) :=
        hΦ.meas.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))
      have h2 : Measurable (fun q : (Phase × Phase) × Phase => Φ q.2 q.1.2) :=
        hΦ.meas.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst))
      exact h1.inner h2
    exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  · intro z
    unfold trfG2
    have hm : Measurable (Function.uncurry fun (z' w : Phase) => inner ℝ (Φ w z) (Φ w z')) := by
      have h1 : Measurable (fun p : Phase × Phase => Φ p.2 z) :=
        hΦ.meas.comp (measurable_snd.prodMk measurable_const)
      have h2 : Measurable (fun p : Phase × Phase => Φ p.2 p.1) :=
        hΦ.meas.comp (measurable_snd.prodMk measurable_fst)
      exact h1.inner h2
    have hprod : Integrable (Function.uncurry fun (z' w : Phase) => inner ℝ (Φ w z) (Φ w z'))
        (μ.prod μ) :=
      trf_int_bdd hm (fun p => trf_inner_bd hΦ.cap z p.1 p.2)
    have hw : ∀ w, ∫ z', inner ℝ (Φ w z) (Φ w z') ∂μ = 0 := by
      intro w
      have hmw : Measurable (fun z' => Φ w z') := hΦ.meas.comp (measurable_const.prodMk measurable_id)
      have hi : Integrable (fun z' => Φ w z') μ := trf_int_bdd hmw (fun z' => hΦ.cap w z')
      rw [integral_inner hi (Φ w z), hΦ.cen w, inner_zero_right]
    rw [integral_integral_swap hprod]
    simp only [hw, integral_zero]

theorem trf_L2 (μ : Measure Phase) [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hΦ : TrfKer μ Φ β v B M) (J : Finset (Fin N)) (Z : Fin N → Phase) :
    ∫ z, ‖trfW Φ J Z z‖ ^ 2 ∂μ ≤ N * v + 2 * |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)| := by
  have hv : 0 ≤ v := le_trans (integral_nonneg fun z => by positivity) (hΦ.row 0)
  have hexp : ∀ z, ‖trfW Φ J Z z‖ ^ 2 = ∑ i ∈ J, ∑ j ∈ J, inner ℝ (Φ z (Z i)) (Φ z (Z j)) := by
    intro z
    rw [← real_inner_self_eq_norm_sq]
    unfold trfW
    simp only [sum_inner, inner_sum]
    exact sum_comm
  have hint : ∫ z, ‖trfW Φ J Z z‖ ^ 2 ∂μ = ∑ i ∈ J, ∑ j ∈ J, trfG2 μ Φ (Z i) (Z j) := by
    simp only [hexp]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => trf_int_inner hΦ _ _))]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => trf_int_inner hΦ _ _)]
    rfl
  have hsplit := trf_sym_split J (fun i j => trfG2 μ Φ (Z i) (Z j)) (fun i j => trf_G_symm hΦ _ _)
  have hdiag : ∑ i ∈ J, trfG2 μ Φ (Z i) (Z i) ≤ N * v := by
    calc ∑ i ∈ J, trfG2 μ Φ (Z i) (Z i) ≤ ∑ i ∈ J, v := sum_le_sum fun i _ => trf_G_diag hΦ _
      _ = (J.card : ℝ) * v := by rw [sum_const, nsmul_eq_mul]
      _ ≤ N * v := by
        apply mul_le_mul_of_nonneg_right _ hv
        have h1 : J.card ≤ Fintype.card (Fin N) := card_le_univ J
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1
  rw [hint, hsplit]
  have hT := le_abs_self (∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j))
  linarith

/-- Marginal of the product law. -/
theorem trf_marg {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (F : Phase → ℝ) (i : Fin N) :
    ∫ w : Fin N → Phase, F (w i) ∂(Measure.pi fun _ : Fin N => μ) = ∫ z, F z ∂μ := by
  have key := integral_fintype_prod_eq_prod (fun j (z : Phase) => if j = i then F z else 1)
    (μ := fun _ => μ)
  have hl : ∀ x : Fin N → Phase, ∏ j, (if j = i then F (x j) else 1) = F (x i) := fun x => by
    simp
  have hr : ∀ j : Fin N, ∫ x, (if j = i then F x else 1) ∂μ = if j = i then ∫ z, F z ∂μ else 1 := by
    intro j
    split_ifs <;> simp
  simp only [hl, hr] at key
  simpa using key

/-- D4. Rows: Bernstein, given the mark of the target `i ∉ J`. -/
theorem trf_row_tail (μ : Measure Phase) [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hΦ : TrfKer μ Φ β v B M) (J : Finset (Fin N)) (i : Fin N) (hi : i ∉ J) (s : ℝ) (hs : 0 ≤ s) :
    (Measure.pi fun _ : Fin N => μ) {Z | Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖} ≤
      ENNReal.ofReal (6 * Real.exp (-s)) := by
  have hWi : Measurable fun Z : Fin N → Phase => trfW Φ J Z (Z i) :=
    Finset.measurable_sum _ fun j _ => by
      have hij : Measurable fun Z : Fin N → Phase => (Z i, Z j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hΦ.meas.comp hij
  have hmeasS : MeasurableSet {Z : Fin N → Phase |
      Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖} :=
    measurableSet_le measurable_const hWi.norm
  apply trp_fubini_le μ J _ hmeasS (ENNReal.ofReal (6 * Real.exp (-s)))
  intro Z₀
  set z := Z₀ i with hz
  set g : Fin N → Phase → Pos := fun k x => if k ∈ J then Φ z x else 0 with hg
  have hmeasg : ∀ k, Measurable (g k) := by
    intro k
    by_cases hk : k ∈ J
    · simp only [hg, if_pos hk]
      exact hΦ.meas.comp (measurable_const.prodMk measurable_id)
    · simp only [hg, if_neg hk]
      exact measurable_const
  have hmeasY : ∀ k, Measurable fun ω : Fin N → Phase => g k (ω k) := fun k =>
    (hmeasg k).comp (measurable_pi_apply k)
  have hindep : iIndepFun (fun k (ω : Fin N → Phase) => g k (ω k)) (Measure.pi fun _ : Fin N => μ) :=
    iIndepFun_pi (X := g) (fun k => (hmeasg k).aemeasurable)
  have hcentred : ∀ k (j : Fin 3), ∫ ω', (g k (ω' k)) j ∂(Measure.pi fun _ : Fin N => μ) = 0 := by
    intro k j
    by_cases hk : k ∈ J
    · have hm := trf_marg μ (fun x : Phase => Φ z x j) k
      simp only [hg, if_pos hk]
      rw [hm]
      have hint : Integrable (fun x => Φ z x) μ :=
        trf_int_bdd (hΦ.meas.comp (measurable_const.prodMk measurable_id) : Measurable fun x : Phase => Φ z x)
          (fun x => hΦ.cap z x)
      have hL := ContinuousLinearMap.integral_comp_comm (EuclideanSpace.proj j : Pos →L[ℝ] ℝ) hint
      rw [hΦ.cen z] at hL
      simpa using hL
    · simp [hg, if_neg hk]
  have hvar : ∑ k, ∫ ω', ‖g k (ω' k)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤ (N : ℝ) * v := by
    calc ∑ k, ∫ ω', ‖g k (ω' k)‖ ^ 2 ∂(Measure.pi fun _ : Fin N => μ) ≤ ∑ _k : Fin N, v :=
          sum_le_sum fun k _ => by
            by_cases hk : k ∈ J
            · have hm := trf_marg μ (fun x : Phase => ‖Φ z x‖ ^ 2) k
              simp only [hg, if_pos hk]
              rw [hm]
              exact hΦ.row z
            · simp only [hg, if_neg hk, norm_zero]
              simp [hv]
      _ = (N : ℝ) * v := by simp
  have hbound : ∀ k (j : Fin 3), ∀ᵐ ω ∂(Measure.pi fun _ : Fin N => μ), |(g k (ω k)) j| ≤ β := by
    intro k j
    refine ae_of_all _ fun ω => ?_
    by_cases hk : k ∈ J
    · simp only [hg, if_pos hk]
      have hn : ‖Φ z (ω k)‖ ≤ β := hΦ.cap z (ω k)
      have hc : |Φ z (ω k) j| ≤ ‖Φ z (ω k)‖ := by
        have h2 : (Φ z (ω k) j) ^ 2 ≤ ‖Φ z (ω k)‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          simp only [Real.norm_eq_abs, sq_abs]
          exact Finset.single_le_sum (f := fun j' : Fin 3 => Φ z (ω k) j' ^ 2) (fun j' _ => sq_nonneg _)
            (Finset.mem_univ j)
        have := sq_le_sq.1 h2
        rwa [abs_norm] at this
      exact hc.trans hn
    · simp only [hg, if_neg hk]
      simp [hβ.le]
  have hset : {w : Fin N → Phase | J.piecewise w Z₀ ∈ {Z : Fin N → Phase |
      Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖}} ⊆
      {ω : Fin N → Phase | Real.sqrt 3 * (Real.sqrt (2 * ((N : ℝ) * v) * s) + 2 / 3 * β * s) ≤
        ‖∑ k, g k (ω k)‖} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    have hsum : ∑ k, g k (w k) = ∑ j ∈ J, Φ z (w j) := by
      simp only [hg]
      rw [← Finset.sum_filter]
      congr 1
      ext k
      simp
    have hT : trfW Φ J (J.piecewise w Z₀) (J.piecewise w Z₀ i) = ∑ j ∈ J, Φ z (w j) := by
      unfold trfW
      rw [Finset.piecewise_eq_of_notMem _ _ _ hi]
      exact sum_congr rfl fun j hj => by rw [Finset.piecewise_eq_of_mem _ _ _ hj]
    rw [hT] at hw
    rw [hsum]
    exact hw
  calc (Measure.pi fun _ : Fin N => μ) {w : Fin N → Phase | J.piecewise w Z₀ ∈ {Z : Fin N → Phase |
        Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖}}
      ≤ (Measure.pi fun _ : Fin N => μ) {ω : Fin N → Phase | Real.sqrt 3 *
          (Real.sqrt (2 * ((N : ℝ) * v) * s) + 2 / 3 * β * s) ≤ ‖∑ k, g k (ω k)‖} := measure_mono hset
    _ ≤ ENNReal.ofReal (6 * Real.exp (-s)) :=
        CoulombCutoff.bernstein_signed_vector (Measure.pi fun _ : Fin N => μ) (fun k ω => g k (ω k)) β ((N : ℝ) * v) hβ
          (mul_nonneg (Nat.cast_nonneg _) hv) hmeasY hindep hcentred hbound hvar s hs

end ChaosF.Proofs
