module

public import ChaosF.Final.Proofs.TrjFarD0
public import ChaosF.Final.Proofs.TrjFarD1
public import ChaosF.Final.Proofs.TrjFarD2

/-! # Part F, far force at a fixed time: sums over the targets of a centred kernel, for one colouring

Abstract setting: `μ` a probability on `Phase`, `Φ : Phase → Phase → Pos` bounded, measurable, `∫ Φ(z,z') dμ(z') = 0`.
`J` = the sources, `A` = the targets, disjoint; `W(Z,z) = ∑_{j ∈ J} Φ(z,Z_j)`.
Definitions in `TrjFarD0`; the theorems `trf_gram_facts`, `trf_L2`, `trf_row_tail` in `TrjFarD1`;
`trf_degenerate_on`, `trf_chernoff` in `TrjFarD2`; this file proves `trf_one_colour`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open scoped ENNReal

variable {N : ℕ}

/-- Jensen for the square: `(∫ f)² ≤ ∫ f²` for a bounded nonnegative measurable `f`. -/
theorem trf_sq_int_le (μ : Measure Phase) [IsProbabilityMeasure μ] {f : Phase → ℝ} (hf : Measurable f)
    (h0 : ∀ z, 0 ≤ f z) {C : ℝ} (hC : ∀ z, |f z| ≤ C) :
    (∫ z, f z ∂μ) ^ 2 ≤ ∫ z, f z ^ 2 ∂μ := by
  have hi : Integrable f μ := trf_int_real hf hC
  have hi2 : Integrable (fun z => f z ^ 2) μ := by
    refine trf_int_real (hf.pow_const 2) (C := C ^ 2) fun z => ?_
    have h := hC z
    have h1 := abs_nonneg (f z)
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [mul_nonneg (sub_nonneg.2 h) (add_nonneg h1 (h1.trans h)), sq_abs (f z)]
  have hJ := (convexOn_pow 2).map_integral_le (g := fun x : ℝ => x ^ 2) (s := Set.Ici 0)
    (f := f) (μ := μ) (continuous_pow 2).continuousOn isClosed_Ici (ae_of_all _ fun z => h0 z) hi hi2
  exact hJ

/-- A bound on the force: `‖W(z)‖ ≤ N β`. -/
theorem trf_W_bound {μ : Measure Phase} {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hβ : 0 < β) (hΦ : TrfKer μ Φ β v B M) (J : Finset (Fin N)) (Z : Fin N → Phase) (z : Phase) :
    ‖trfW Φ J Z z‖ ≤ N * β := by
  unfold trfW
  calc ‖∑ j ∈ J, Φ z (Z j)‖ ≤ ∑ j ∈ J, ‖Φ z (Z j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ J, β := sum_le_sum fun j _ => hΦ.cap z (Z j)
    _ = (J.card : ℝ) * β := by rw [sum_const, nsmul_eq_mul]
    _ ≤ N * β := by
        apply mul_le_mul_of_nonneg_right _ hβ.le
        have h1 : J.card ≤ Fintype.card (Fin N) := card_le_univ J
        rw [Fintype.card_fin] at h1
        exact_mod_cast h1

/-- One colouring: outside a measurable set of probability `≤ 6 N e^{-s} + 2 e^{-s}`,
`∑_{i ∈ A} |W(Z_i)| ≤ 2 N √(N v + 2 trfThr) + s`. -/
theorem trf_one_colour (μ : Measure Phase) [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos} {β v B M : ℝ}
    (hβ : 0 < β) (hv : 0 ≤ v) (hB : 0 < B) (hM : 0 < M) (hΦ : TrfKer μ Φ β v B M)
    (J A : Finset (Fin N)) (hJA : Disjoint J A) (s : ℝ) (hs : 2 ≤ s)
    (hone : Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ 1) :
    ∃ Bad : Set (Fin N → Phase), MeasurableSet Bad ∧
      (Measure.pi fun _ : Fin N => μ) Bad ≤ ENNReal.ofReal ((6 * N + 2) * Real.exp (-s)) ∧
      ∀ Z ∉ Bad, ∑ i ∈ A, ‖trfW Φ J Z (Z i)‖ ≤ 2 * (N * Real.sqrt (N * v + 2 * trfThr N B M s)) + s := by
  have hs0 : 0 ≤ s := by linarith
  have hG := trf_gram_facts μ hΦ
  have hWi : ∀ i : Fin N, Measurable fun Z : Fin N → Phase => trfW Φ J Z (Z i) := fun i =>
    Finset.measurable_sum _ fun j _ => by
      have hij : Measurable fun Z : Fin N → Phase => (Z i, Z j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hΦ.meas.comp hij
  have hmeasW : ∀ i : Fin N, MeasurableSet {Z : Fin N → Phase |
      Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖} := fun i =>
    measurableSet_le measurable_const (hWi i).norm
  have hmeasE1 : MeasurableSet {Z : Fin N → Phase |
      trfThr N B M s ≤ |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)|} := by
    refine measurableSet_le measurable_const (Measurable.abs ?_)
    refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
    have hij : Measurable fun Z : Fin N → Phase => (Z i, Z j) :=
      (measurable_pi_apply i).prodMk (measurable_pi_apply j)
    exact hG.1.comp hij
  have hmeasW1 : Measurable fun p : (Fin N → Phase) × Phase => min ‖trfW Φ J p.1 p.2‖ 1 := by
    have hs : Measurable fun p : (Fin N → Phase) × Phase => trfW Φ J p.1 p.2 :=
      Finset.measurable_sum _ fun j _ => by
        have hpj : Measurable fun p : (Fin N → Phase) × Phase => (p.2, p.1 j) :=
          measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst)
        exact hΦ.meas.comp hpj
    exact hs.norm.min measurable_const
  have hmeasm : Measurable fun Z : Fin N → Phase => ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ :=
    (hmeasW1.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hmeasE5 : MeasurableSet {Z : Fin N → Phase |
      2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1} :=
    measurableSet_le (((hmeasm.const_mul (N : ℝ)).const_mul 2).add_const s)
      (Finset.measurable_sum _ fun i _ => (hWi i).norm.min measurable_const)
  refine ⟨(⋃ i ∈ A, {Z : Fin N → Phase | Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤
      ‖trfW Φ J Z (Z i)‖}) ∪ {Z : Fin N → Phase | trfThr N B M s ≤
      |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)|} ∪
      {Z : Fin N → Phase | 2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1},
    ((Finset.measurableSet_biUnion A fun i _ => hmeasW i).union hmeasE1).union hmeasE5, ?_, ?_⟩
  · -- the measure bound
    have hc0 : 0 ≤ 6 * Real.exp (-s) := by positivity
    have he0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
    have hrow_i : ∀ i ∈ A, (Measure.pi fun _ : Fin N => μ) {Z : Fin N → Phase |
        Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖} ≤
        ENNReal.ofReal (6 * Real.exp (-s)) := fun i hi =>
      trf_row_tail μ hβ hv hΦ J i (fun h => Finset.disjoint_left.1 hJA h hi) s hs0
    have hU : (Measure.pi fun _ : Fin N => μ) (⋃ i ∈ A, {Z : Fin N → Phase |
        Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖}) ≤
        ENNReal.ofReal (A.card * (6 * Real.exp (-s))) := by
      refine (measure_biUnion_finset_le A _).trans ((sum_le_sum hrow_i).trans_eq ?_)
      rw [← ENNReal.ofReal_sum_of_nonneg (f := fun _ => 6 * Real.exp (-s)) (fun _ _ => hc0),
        sum_const, nsmul_eq_mul]
    have hE1 : (Measure.pi fun _ : Fin N => μ) {Z : Fin N → Phase | trfThr N B M s ≤
        |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)|} ≤ ENNReal.ofReal (Real.exp (-s)) :=
      trf_degenerate_on μ J (trfG2 μ Φ) hG.1 hG.2.1 hG.2.2 hB hM hs (fun z z' => hΦ.gram z z')
        (fun z => hΦ.gram1 z)
    have hE5 : (Measure.pi fun _ : Fin N => μ) {Z : Fin N → Phase |
        2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1} ≤
        ENNReal.ofReal (Real.exp (-s)) :=
      trf_chernoff μ hΦ.meas J A hJA s
    calc _ ≤ (Measure.pi fun _ : Fin N => μ) (⋃ i ∈ A, {Z : Fin N → Phase |
          Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) ≤ ‖trfW Φ J Z (Z i)‖}) +
          (Measure.pi fun _ : Fin N => μ) {Z : Fin N → Phase | trfThr N B M s ≤
            |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)|} +
          (Measure.pi fun _ : Fin N => μ) {Z : Fin N → Phase |
            2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1} := by
          refine (measure_union_le _ _).trans ?_
          exact add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (A.card * (6 * Real.exp (-s))) + ENNReal.ofReal (Real.exp (-s)) +
          ENNReal.ofReal (Real.exp (-s)) := add_le_add (add_le_add hU hE1) hE5
      _ = ENNReal.ofReal (A.card * (6 * Real.exp (-s)) + Real.exp (-s) + Real.exp (-s)) := by
          rw [ENNReal.ofReal_add (by positivity) he0, ENNReal.ofReal_add (by positivity) he0]
      _ ≤ ENNReal.ofReal ((6 * N + 2) * Real.exp (-s)) := by
          apply ENNReal.ofReal_le_ofReal
          have hA : (A.card : ℝ) ≤ N := by
            have h1 : A.card ≤ Fintype.card (Fin N) := card_le_univ A
            rw [Fintype.card_fin] at h1
            exact_mod_cast h1
          nlinarith
  · -- the good event
    intro Z hZ
    have hnot_row : ∀ i ∈ A, ‖trfW Φ J Z (Z i)‖ < Real.sqrt 3 * (Real.sqrt (2 * (N * v) * s) + 2 / 3 * β * s) := by
      intro i hi
      by_contra hcon
      exact hZ (Or.inl (Or.inl (Set.mem_iUnion₂.2 ⟨i, hi, not_lt.1 hcon⟩)))
    have hE1 : ¬ (trfThr N B M s ≤ |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)|) :=
      fun h => hZ (Or.inl (Or.inr h))
    have hE5 : ¬ (2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1) :=
      fun h => hZ (Or.inr h)
    have hlt1 : ∑ i ∈ A, ‖trfW Φ J Z (Z i)‖ = ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1 :=
      sum_congr rfl fun i hi => (min_eq_left ((hnot_row i hi).le.trans hone)).symm
    have hE5' := not_le.1 hE5
    rw [hlt1] at ⊢
    -- Jensen and the degenerate bound
    set I := ∫ z, ‖trfW Φ J Z z‖ ∂μ with hI
    set m := ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ with hm
    have hm0 : 0 ≤ m := integral_nonneg fun z => le_min (norm_nonneg _) zero_le_one
    have hWint : Measurable fun z => trfW Φ J Z z := by
      exact Finset.measurable_sum _ fun j _ => trf_meas_phi hΦ.meas (Z j)
    have hWm : Measurable fun z => ‖trfW Φ J Z z‖ := hWint.norm
    have hbdW : ∀ z, |‖trfW Φ J Z z‖| ≤ N * β := fun z => by
      rw [abs_of_nonneg (norm_nonneg _)]; exact trf_W_bound hβ hΦ J Z z
    have hJ := trf_sq_int_le μ hWm (fun z => norm_nonneg _) hbdW
    have hmI : m ≤ I := integral_mono_of_nonneg (ae_of_all _ fun z => le_min (norm_nonneg _) zero_le_one)
      (trf_int_real hWm (C := N * β) hbdW) (ae_of_all _ fun z => min_le_left _ _)
    have hL2 := trf_L2 μ hΦ J Z
    have hthr : |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j)| < trfThr N B M s :=
      not_le.1 hE1
    have hsq : m ^ 2 ≤ N * v + 2 * trfThr N B M s := by
      have h1 : m ^ 2 ≤ I ^ 2 := pow_le_pow_left₀ hm0 hmI 2
      have h2 : I ^ 2 ≤ ∫ z, ‖trfW Φ J Z z‖ ^ 2 ∂μ := hJ
      have h3 := le_abs_self (∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), trfG2 μ Φ (Z i) (Z j))
      linarith
    have hmsq : m ≤ Real.sqrt (N * v + 2 * trfThr N B M s) :=
      (le_abs_self m).trans (Real.abs_le_sqrt hsq)
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    have := mul_le_mul_of_nonneg_left hmsq hN0
    linarith
