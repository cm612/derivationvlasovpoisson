module

public import ChaosF.Final.Proofs.TrjFarD1

/-! # Part F, far force at a fixed time, proofs of `trf_chernoff` and `trf_degenerate_on` (prefix `trf_`) -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset ProbabilityTheory
open scoped ENNReal

variable {N : ℕ}

theorem trf_int_real {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {f : X → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  trf_int_bdd hf (fun x => by rw [Real.norm_eq_abs]; exact hC x)

/-- Chernoff for i.i.d. coordinates with values in `[0,1]`: the sum over `A` exceeds `2 n m + s`
with probability at most `e^{-s}`, where `m` is the mean and `|A| ≤ n`. -/
theorem trf_chernoff_aux (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → ℝ) (hg : Measurable g)
    (h0 : ∀ z, 0 ≤ g z) (h1 : ∀ z, g z ≤ 1) (A : Finset (Fin N)) (n : ℝ) (hn : (A.card : ℝ) ≤ n)
    (s : ℝ) :
    (Measure.pi fun _ : Fin N => μ) {w | 2 * (n * ∫ z, g z ∂μ) + s ≤ ∑ i ∈ A, g (w i)} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  set m := ∫ z, g z ∂μ with hm_def
  have hm0 : 0 ≤ m := integral_nonneg h0
  set P := Measure.pi fun _ : Fin N => μ with hP
  have hgb : Measurable fun z => g z := hg
  have hg_int : Integrable g μ := trf_int_real hg (C := 1) fun z => by rw [abs_of_nonneg (h0 z)]; exact h1 z
  have hexp1 : ∫ z, Real.exp (1 * g z) ∂μ ≤ 1 + 2 * m := by
    have hle : ∀ z, Real.exp (1 * g z) ≤ 1 + 2 * g z := by
      intro z
      have e1 : |1 * g z| = g z := by rw [one_mul, abs_of_nonneg (h0 z)]
      have habs : |1 * g z| ≤ 1 := by rw [e1]; exact h1 z
      have h2 := Real.abs_exp_sub_one_le habs
      rw [e1] at h2
      linarith [le_abs_self (Real.exp (1 * g z) - 1)]
    have hi1 : Integrable (fun z => Real.exp (1 * g z)) μ := by
      refine trf_int_real (Real.continuous_exp.measurable.comp (measurable_const.mul hg)) (C := Real.exp 1)
        fun z => ?_
      rw [abs_of_nonneg (Real.exp_pos _).le]
      apply Real.exp_le_exp.2
      nlinarith [h0 z, h1 z]
    have hi2 : Integrable (fun z => 1 + 2 * g z) μ := (integrable_const _).add (hg_int.const_mul 2)
    calc ∫ z, Real.exp (1 * g z) ∂μ ≤ ∫ z, (1 + 2 * g z) ∂μ := integral_mono hi1 hi2 hle
      _ = 1 + 2 * m := by
        rw [integral_add (integrable_const _) (hg_int.const_mul 2), integral_const, integral_const_mul]
        simp [hm_def]
  have hmarg : ∀ (F : Phase → ℝ) (i : Fin N), ∫ w, F (w i) ∂P = ∫ z, F z ∂μ := by
    intro F i
    have key := integral_fintype_prod_eq_prod (fun j (z : Phase) => if j = i then F z else 1)
      (μ := fun _ => μ)
    have hl : ∀ x : Fin N → Phase, ∏ j, (if j = i then F (x j) else 1) = F (x i) := fun x => by
      simp
    have hr : ∀ j : Fin N, ∫ x, (if j = i then F x else 1) ∂μ = if j = i then ∫ z, F z ∂μ else 1 := by
      intro j
      split_ifs <;> simp
    simp only [hl, hr] at key
    simpa using key
  have hmeas_i : ∀ i : Fin N, Measurable (fun w : Fin N → Phase => g (w i)) :=
    fun i => hg.comp (measurable_pi_apply i)
  have hmgf1 : ∀ i : Fin N, mgf (fun w : Fin N → Phase => g (w i)) P 1 = ∫ z, Real.exp (1 * g z) ∂μ := by
    intro i
    show ∫ w, Real.exp (1 * g (w i)) ∂P = _
    exact hmarg (fun z => Real.exp (1 * g z)) i
  have hmgf_le : ∀ i ∈ A, mgf (fun w : Fin N → Phase => g (w i)) P 1 ≤ Real.exp (2 * m) := by
    intro i _
    rw [hmgf1]
    exact le_trans hexp1 (by linarith [Real.add_one_le_exp (2 * m)])
  have hsum_fun : (fun w : Fin N → Phase => ∑ i ∈ A, g (w i)) = ∑ i ∈ A, (fun w : Fin N → Phase => g (w i)) := by
    funext w
    simp [Finset.sum_apply]
  have hind : iIndepFun (fun (i : Fin N) (w : Fin N → Phase) => g (w i)) P :=
    iIndepFun_pi (X := fun _ => g) (fun _ => hg.aemeasurable)
  have hmgf_sum : mgf (fun w : Fin N → Phase => ∑ i ∈ A, g (w i)) P 1 =
      ∏ i ∈ A, mgf (fun w : Fin N → Phase => g (w i)) P 1 := by
    rw [hsum_fun]
    exact hind.mgf_sum (fun i => hmeas_i i) A
  have hprod_le : mgf (fun w : Fin N → Phase => ∑ i ∈ A, g (w i)) P 1 ≤
      Real.exp (2 * m * A.card) := by
    rw [hmgf_sum]
    calc ∏ i ∈ A, mgf (fun w : Fin N → Phase => g (w i)) P 1 ≤ ∏ _i ∈ A, Real.exp (2 * m) :=
          Finset.prod_le_prod₀ (fun i _ => mgf_nonneg) hmgf_le
      _ = Real.exp (2 * m * A.card) := by
          rw [Finset.prod_const, ← Real.exp_nat_mul]
          congr 1
          ring
  have hX : Measurable fun w : Fin N → Phase => ∑ i ∈ A, g (w i) :=
    Finset.measurable_sum _ fun i _ => hmeas_i i
  have h_int : Integrable (fun ω : Fin N → Phase => Real.exp (1 * ∑ i ∈ A, g (ω i))) P := by
    refine trf_int_real (Real.continuous_exp.measurable.comp (measurable_const.mul hX)) (C := Real.exp A.card)
      fun ω => ?_
    have hn0 : 0 ≤ ∑ i ∈ A, g (ω i) := sum_nonneg fun i _ => h0 _
    have hn1 : ∑ i ∈ A, g (ω i) ≤ A.card := by
      calc ∑ i ∈ A, g (ω i) ≤ ∑ _i ∈ A, (1 : ℝ) := sum_le_sum fun i _ => h1 _
        _ = A.card := by simp
    rw [abs_of_nonneg (Real.exp_pos _).le]
    apply Real.exp_le_exp.2
    nlinarith
  have hM := measure_ge_le_exp_mul_mgf (μ := P) (X := fun ω : Fin N → Phase => ∑ i ∈ A, g (ω i))
    (t := 1) (2 * (A.card * m) + s) zero_le_one h_int
  have hsub : {w : Fin N → Phase | 2 * (n * m) + s ≤ ∑ i ∈ A, g (w i)} ⊆
      {w | 2 * (A.card * m) + s ≤ ∑ i ∈ A, g (w i)} := by
    intro w hw
    have : (A.card : ℝ) * m ≤ n * m := mul_le_mul_of_nonneg_right hn hm0
    simp only [Set.mem_setOf_eq] at hw ⊢
    linarith
  have hfin : P.real {w : Fin N → Phase | 2 * (n * m) + s ≤ ∑ i ∈ A, g (w i)} ≤ Real.exp (-s) := by
    calc P.real {w : Fin N → Phase | 2 * (n * m) + s ≤ ∑ i ∈ A, g (w i)}
        ≤ P.real {w : Fin N → Phase | 2 * (A.card * m) + s ≤ ∑ i ∈ A, g (w i)} :=
          measureReal_mono hsub
      _ ≤ Real.exp (-1 * (2 * (A.card * m) + s)) * mgf (fun ω : Fin N → Phase => ∑ i ∈ A, g (ω i)) P 1 := hM
      _ ≤ Real.exp (-1 * (2 * (A.card * m) + s)) * Real.exp (2 * m * A.card) :=
          mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos _).le
      _ = Real.exp (-s) := by
          rw [← Real.exp_add]
          congr 1
          ring
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal hfin

/-- D5. Chernoff for the targets `A`, given the sources `J`. -/
theorem trf_chernoff (μ : Measure Phase) [IsProbabilityMeasure μ] {Φ : Phase → Phase → Pos}
    (hΦ : Measurable (Function.uncurry Φ)) (J A : Finset (Fin N)) (hJA : Disjoint J A) (s : ℝ) :
    (Measure.pi fun _ : Fin N => μ) {Z | 2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤ ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  have hWj : ∀ j : Fin N, Measurable fun p : (Fin N → Phase) × Phase => Φ p.2 (p.1 j) := fun j =>
    hΦ.comp (measurable_snd.prodMk ((measurable_pi_apply j).comp measurable_fst))
  have hmeasW : Measurable fun p : (Fin N → Phase) × Phase => min ‖trfW Φ J p.1 p.2‖ 1 := by
    have hs : Measurable fun p : (Fin N → Phase) × Phase => trfW Φ J p.1 p.2 :=
      Finset.measurable_sum _ fun j _ => hWj j
    exact hs.norm.min measurable_const
  have hmeasm : Measurable fun Z : Fin N → Phase => ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ :=
    (hmeasW.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  have hWi : ∀ i : Fin N, Measurable fun Z : Fin N → Phase => min ‖trfW Φ J Z (Z i)‖ 1 := by
    intro i
    have hs : Measurable fun Z : Fin N → Phase => trfW Φ J Z (Z i) :=
      Finset.measurable_sum _ fun j _ => by
        have hij : Measurable fun Z : Fin N → Phase => (Z i, Z j) :=
          (measurable_pi_apply i).prodMk (measurable_pi_apply j)
        exact hΦ.comp hij
    exact hs.norm.min measurable_const
  have hmeasS : MeasurableSet {Z : Fin N → Phase | 2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤
      ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1} :=
    measurableSet_le (((hmeasm.const_mul (N : ℝ)).const_mul 2).add_const s)
      (Finset.measurable_sum _ fun i _ => hWi i)
  apply trp_fubini_le μ A _ hmeasS (ENNReal.ofReal (Real.exp (-s)))
  intro Z₀
  set g : Phase → ℝ := fun z => min ‖trfW Φ J Z₀ z‖ 1 with hg_def
  have hg_meas : Measurable g :=
    (Finset.measurable_sum _ fun j _ => trf_meas_phi hΦ (Z₀ j)).norm.min measurable_const
  have hpiece : ∀ w z, trfW Φ J (A.piecewise w Z₀) z = trfW Φ J Z₀ z := by
    intro w z
    unfold trfW
    refine sum_congr rfl fun j hj => ?_
    rw [Finset.piecewise_eq_of_notMem _ _ _ (Finset.disjoint_left.1 hJA hj)]
  have hset : {w : Fin N → Phase | A.piecewise w Z₀ ∈ {Z : Fin N → Phase | 2 * (N * ∫ z, min ‖trfW Φ J Z z‖ 1 ∂μ) + s ≤
      ∑ i ∈ A, min ‖trfW Φ J Z (Z i)‖ 1}} ⊆
      {w | 2 * ((N : ℝ) * ∫ z, g z ∂μ) + s ≤ ∑ i ∈ A, g (w i)} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw ⊢
    have e1 : ∫ z, g z ∂μ = ∫ z, min ‖trfW Φ J (A.piecewise w Z₀) z‖ 1 ∂μ := by
      simp only [hg_def, hpiece]
    have e2 : ∑ i ∈ A, g (w i) = ∑ i ∈ A, min ‖trfW Φ J (A.piecewise w Z₀) ((A.piecewise w Z₀) i)‖ 1 :=
      sum_congr rfl fun i hi => by rw [hpiece, Finset.piecewise_eq_of_mem _ _ _ hi]
    rw [e1, e2]
    exact hw
  have hcard : (A.card : ℝ) ≤ N := by
    have h1 : A.card ≤ Fintype.card (Fin N) := card_le_univ A
    rw [Fintype.card_fin] at h1
    exact_mod_cast h1
  exact (measure_mono hset).trans (trf_chernoff_aux μ g hg_meas (fun z => le_min (norm_nonneg _) zero_le_one)
    (fun z => min_le_right _ _) A (N : ℝ) hcard s)

/-- The law of the coordinates along an injection `e` is the product law. -/
theorem trf_map_sub {N n : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (e : Fin n → Fin N)
    (he : Function.Injective e) :
    (Measure.pi fun _ : Fin N => μ).map (fun Z k => Z (e k)) = Measure.pi fun _ : Fin n => μ := by
  have h0 : iIndepFun (fun (i : Fin N) (Z : Fin N → Phase) => Z i) (Measure.pi fun _ => μ) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have hind : iIndepFun (fun (k : Fin n) (Z : Fin N → Phase) => Z (e k)) (Measure.pi fun _ => μ) :=
    h0.precomp he
  have key : (Measure.pi fun _ : Fin N => μ).map (fun Z k => Z (e k)) =
      Measure.pi fun k : Fin n => (Measure.pi fun _ : Fin N => μ).map (fun Z => Z (e k)) :=
    (iIndepFun_iff_map_fun_eq_pi_map (fun k => (measurable_pi_apply (e k)).aemeasurable)).1 hind
  rw [key]
  congr 1
  funext k
  have h1 := Measure.pi_map_eval (μ := fun _ : Fin N => μ) (e k)
  simp only [measure_univ, Finset.prod_const_one, one_smul] at h1
  exact h1

/-- Reindexing a double sum over `J` by the increasing enumeration of `J`. -/
theorem trf_reindex {N n : ℕ} (J : Finset (Fin N)) (e : Fin n ↪o Fin N)
    (hJ : ∀ i, i ∈ J ↔ ∃ k, e k = i) (F : Fin N → Fin N → ℝ) :
    ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), F i j = ∑ k : Fin n, ∑ l ∈ Ioi k, F (e k) (e l) := by
  have hJ' : J = univ.map e.toEmbedding := by
    ext i
    rw [hJ i]
    simp
  rw [hJ', sum_map]
  refine sum_congr rfl fun k _ => ?_
  rw [Finset.filter_map, sum_map]
  refine sum_congr ?_ fun l _ => rfl
  ext l
  simp [e.lt_iff_lt]

theorem trf_thr_mono {B M s : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (hs0 : 0 ≤ s) {n N : ℕ} (h : n ≤ N) :
    trfThr n B M s ≤ trfThr N B M s := by
  unfold trfThr
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos 1).le
  refine mul_le_mul_of_nonneg_left ?_ RepulsiveChaos.pcCg_pos.le
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num : (0 : ℝ) ≤ 8)
  have h1 : (n : ℝ) ≤ N := by exact_mod_cast h
  have h2 : Real.sqrt (n : ℝ) ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
  have ha : 0 ≤ Real.sqrt s * Real.sqrt (B * M) := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb : 0 ≤ s * M := mul_nonneg hs0 hM0
  have hcc : 0 ≤ s ^ (3 / 2 : ℝ) * Real.sqrt (B * M) :=
    mul_nonneg (Real.rpow_nonneg hs0 _) (Real.sqrt_nonneg _)
  have e1 := mul_le_mul_of_nonneg_right h1 ha
  have e2 := mul_le_mul_of_nonneg_right h1 hb
  have e3 := mul_le_mul_of_nonneg_right h2 hcc
  linarith

theorem trf_thr_pos {B M s : ℝ} (hB : 0 < B) (hM0 : 0 ≤ M) (hs : 0 < s) (N : ℕ) :
    0 < trfThr N B M s := by
  unfold trfThr
  apply mul_pos (Real.exp_pos 1)
  apply mul_pos RepulsiveChaos.pcCg_pos
  apply mul_pos (by norm_num)
  have h1 : 0 ≤ (N : ℝ) * (Real.sqrt s * Real.sqrt (B * M)) := by positivity
  have h2 : 0 ≤ (N : ℝ) * (s * M) := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hs.le hM0)
  have h3 : 0 ≤ Real.sqrt N * (s ^ (3 / 2 : ℝ) * Real.sqrt (B * M)) :=
    mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.rpow_nonneg hs.le _) (Real.sqrt_nonneg _))
  have h4 : 0 < s ^ 2 * B := mul_pos (pow_pos hs 2) hB
  linarith

theorem trf_thr_eq {B M s : ℝ} (hB0 : 0 ≤ B) (hM0 : 0 ≤ M) (hs0 : 0 ≤ s) (n : ℕ) (hn : 0 < n) :
    Real.exp 1 * (RepulsiveChaos.pcCg * (8 * (Real.sqrt s * Real.sqrt (B * M) + s * M +
      s ^ (3 / 2 : ℝ) / Real.sqrt (n : ℝ) * Real.sqrt (B * M) + s ^ 2 / (n : ℝ) * B))) * (n : ℝ) =
      trfThr n B M s := by
  unfold trfThr
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hr0 : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hnr
  have hr : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hnr.le
  set r := Real.sqrt (n : ℝ) with hr_def
  rw [← hr]
  field_simp

/-- D1 (proof). -/
theorem trf_degenerate_on (μ : Measure Phase) [IsProbabilityMeasure μ] (J : Finset (Fin N))
    (H : Phase → Phase → ℝ) (hH : Measurable (Function.uncurry H)) (hsym : ∀ z z', H z z' = H z' z)
    (hcen : ∀ z, ∫ z', H z z' ∂μ = 0) {B M s : ℝ} (hB : 0 < B) (hM : 0 < M) (hs : 2 ≤ s)
    (hbd : ∀ z z', |H z z'| ≤ 8 * B) (hrow : ∀ z, ∫ z', |H z z'| ∂μ ≤ 8 * M) :
    (Measure.pi fun _ : Fin N => μ) {Z | trfThr N B M s ≤ |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), H (Z i) (Z j)|} ≤
      ENNReal.ofReal (Real.exp (-s)) := by
  have hs0 : 0 ≤ s := by linarith
  rcases Nat.eq_zero_or_pos J.card with h0 | hpos
  · have hJe : J = ∅ := Finset.card_eq_zero.1 h0
    have hthr := trf_thr_pos hB hM.le (by linarith : (0 : ℝ) < s) N
    have hempty : {Z : Fin N → Phase | trfThr N B M s ≤
        |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), H (Z i) (Z j)|} = ∅ := by
      ext Z
      simp only [hJe, sum_empty, abs_zero, mem_setOf_eq, mem_empty_iff_false, iff_false, not_le]
      exact hthr
    rw [hempty, measure_empty]
    exact zero_le
  · obtain ⟨e, hrange⟩ : ∃ e : Fin J.card ↪o Fin N, ∀ i, i ∈ J ↔ ∃ k, e k = i :=
      ⟨J.orderEmbOfFin rfl, fun i => by
        rw [← Finset.mem_coe, ← Finset.range_orderEmbOfFin J rfl]
        exact Iff.rfl⟩
    have hdeg := trp_degenerate (N := J.card) hpos μ H hH hsym hcen hB hM (by linarith) hbd hrow
    dsimp only at hdeg
    have hpos' : (0 : ℝ) < J.card := by exact_mod_cast hpos
    have hTmeas : MeasurableSet {W : Fin J.card → Phase | Real.exp 1 * (RepulsiveChaos.pcCg * (8 *
        (Real.sqrt s * Real.sqrt (B * M) + s * M + s ^ (3 / 2 : ℝ) / Real.sqrt (J.card : ℝ) * Real.sqrt (B * M) +
          s ^ 2 / (J.card : ℝ) * B))) ≤ |((J.card : ℝ))⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (W i) (W j)|} := by
      refine measurableSet_le measurable_const ?_
      refine Measurable.abs (Measurable.const_mul ?_ _)
      refine Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => ?_
      have hij : Measurable fun W : Fin J.card → Phase => (W i, W j) :=
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact hH.comp hij
    have hY : Measurable fun Z : Fin N → Phase => fun k => Z (e k) :=
      measurable_pi_iff.2 fun k => measurable_pi_apply (e k)
    calc (Measure.pi fun _ : Fin N => μ) {Z | trfThr N B M s ≤
          |∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), H (Z i) (Z j)|}
        ≤ (Measure.pi fun _ : Fin N => μ) ((fun Z (k : Fin J.card) => Z (e k)) ⁻¹' {W : Fin J.card → Phase |
            Real.exp 1 * (RepulsiveChaos.pcCg * (8 *
              (Real.sqrt s * Real.sqrt (B * M) + s * M + s ^ (3 / 2 : ℝ) / Real.sqrt (J.card : ℝ) * Real.sqrt (B * M) +
                s ^ 2 / (J.card : ℝ) * B))) ≤ |((J.card : ℝ))⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (W i) (W j)|}) := by
          refine measure_mono fun Z hZ => ?_
          simp only [mem_setOf_eq] at hZ
          simp only [Set.mem_preimage, mem_setOf_eq]
          have hsum : ∑ i ∈ J, ∑ j ∈ J.filter (fun j => i < j), H (Z i) (Z j) =
              ∑ k : Fin J.card, ∑ l ∈ Ioi k, H (Z (e k)) (Z (e l)) :=
            trf_reindex J e hrange (fun i j => H (Z i) (Z j))
          rw [hsum] at hZ
          have hmono := trf_thr_mono hB.le hM.le hs0 (show J.card ≤ N from by
            have h1 := card_le_univ J
            rw [Fintype.card_fin] at h1
            exact h1)
          have heq := trf_thr_eq hB.le hM.le hs0 J.card hpos
          have key : Real.exp 1 * (RepulsiveChaos.pcCg * (8 *
              (Real.sqrt s * Real.sqrt (B * M) + s * M + s ^ (3 / 2 : ℝ) / Real.sqrt (J.card : ℝ) * Real.sqrt (B * M) +
                s ^ 2 / (J.card : ℝ) * B))) = ((J.card : ℝ))⁻¹ * trfThr J.card B M s := by
            rw [← heq]
            field_simp
          rw [key, abs_mul, abs_of_pos (inv_pos.2 hpos')]
          exact mul_le_mul_of_nonneg_left (hmono.trans hZ) (inv_nonneg.2 hpos'.le)
      _ = (Measure.pi fun _ : Fin N => μ).map (fun Z (k : Fin J.card) => Z (e k)) {W : Fin J.card → Phase |
            Real.exp 1 * (RepulsiveChaos.pcCg * (8 *
              (Real.sqrt s * Real.sqrt (B * M) + s * M + s ^ (3 / 2 : ℝ) / Real.sqrt (J.card : ℝ) * Real.sqrt (B * M) +
                s ^ 2 / (J.card : ℝ) * B))) ≤ |((J.card : ℝ))⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (W i) (W j)|} :=
          (Measure.map_apply hY hTmeas).symm
      _ = (Measure.pi fun _ : Fin J.card => μ) {W : Fin J.card → Phase |
            Real.exp 1 * (RepulsiveChaos.pcCg * (8 *
              (Real.sqrt s * Real.sqrt (B * M) + s * M + s ^ (3 / 2 : ℝ) / Real.sqrt (J.card : ℝ) * Real.sqrt (B * M) +
                s ^ 2 / (J.card : ℝ) * B))) ≤ |((J.card : ℝ))⁻¹ * ∑ i, ∑ j ∈ Ioi i, H (W i) (W j)|} := by
          rw [trf_map_sub μ e e.injective]
      _ ≤ ENNReal.ofReal (Real.exp (-s)) := hdeg

end ChaosF.Proofs
