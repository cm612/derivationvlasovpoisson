module
public import RepulsiveChaos.Restart.Variation.SignedTail

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Composition of a jointly measurable three-variable function with measurable arguments. -/
theorem measurable_M3 {α : Type*} [MeasurableSpace α] {M' : Phase → Phase → ℝ → ℝ}
    (hM : Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2))
    {u v : α → Phase} {w : α → ℝ} (hu : Measurable u) (hv : Measurable v) (hw : Measurable w) :
    Measurable (fun a => M' (u a) (v a) (w a)) := by
  have h := hM.comp (hu.prodMk (hv.prodMk hw))
  exact h

/-- Measurability of the parametric integral `(z, s) ↦ ∫ M' z w s dμ(w)`. -/
theorem measurable_int_M3 (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ)
    (hM : Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2)) :
    Measurable (fun x : Phase × ℝ => ∫ w, M' x.1 w x.2 ∂μ) := by
  have hF : Measurable (fun p : (Phase × ℝ) × Phase => M' p.1.1 p.2 p.1.2) :=
    measurable_M3 hM (measurable_fst.comp measurable_fst) measurable_snd
      (measurable_snd.comp measurable_fst)
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable

/-- (VT6-1) Measurability of the event of `positive_colour_tail`. -/
theorem positive_event_measurable {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (M' : Phase → Phase → ℝ → ℝ)
    (hM : Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2))
    (I J S : Finset (Fin N)) (wt : Config N → Fin N → ℝ)
    (hwt : Measurable (fun p : Config N × Fin N => wt p.1 p.2)) (b1 b2 b3 : ℝ) :
    MeasurableSet {Z : Config N | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ b1) ∧
      (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ b2 ∧
      b3 ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} := by
  have hwi : ∀ i : Fin N, Measurable (fun Z : Config N => wt Z i) := fun i =>
    hwt.comp (measurable_id.prodMk measurable_const)
  have hMi : ∀ i j : Fin N, Measurable (fun Z : Config N => M' (Z i) (Z j) (wt Z i)) := fun i j =>
    measurable_M3 hM (measurable_pi_apply i) (measurable_pi_apply j) (hwi i)
  have hIi : ∀ i : Fin N, Measurable (fun Z : Config N => ∫ w, M' (Z i) w (wt Z i) ∂μ) := fun i =>
    (measurable_int_M3 μ M' hM).comp ((measurable_pi_apply i).prodMk (hwi i))
  have hS : ∀ j : Fin N, Measurable (fun Z : Config N => ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)) :=
    fun j => Finset.measurable_sum _ fun i _ => hMi i j
  have hA : MeasurableSet {Z : Config N | ∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ b1} :=
    measurableSet_forall_mem (J ∩ S) (fun j Z => ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ b1)
      (fun j => measurableSet_le (hS j) measurable_const)
  have hB : MeasurableSet {Z : Config N | (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ b2} :=
    measurableSet_le ((Finset.measurable_sum _ fun i _ => hIi i).mul measurable_const) measurable_const
  have hC : MeasurableSet {Z : Config N | b3 ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => hS j)
  rw [Set.ofPred_and, Set.ofPred_and]
  exact hA.inter (hB.inter hC)

/-- (VT6-2) Fibre bound for the positive test: `conditional_nonnegative_test` with `X j w = [j ∈ J ∩ S] ∑_{i ∈ I ∩ S} M' (Y i) w (wt Y i)`. -/
theorem positive_fibre_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ),
    (∀ z s, Measurable (fun w => M' z w s)) → (∀ z z' s, 0 ≤ M' z z' s) →
    (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (wt : Config N → Fin N → ℝ),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → wt Z i = wt Z' i) → ∀ Y : Config N,
      (Measure.pi (fun _ : Fin N => μ))
        {Z' | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i) ≤
            spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ∫ w, M' (mixCopies I Y Z' i) w (wt (mixCopies I Y Z') i) ∂μ)*(N:ℝ) ≤
            (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
            ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i)} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  have hθ : (0:ℝ) < 1/6 - δ/8 := by linarith
  obtain ⟨η, hη, N₀, hN₀⟩ := conditional_nonnegative_test a γ (1/6-δ/8) hγ hθ ha
  refine ⟨η, hη, max N₀ 1, fun N hN μ _ M' hMw hnn hint I J S hdisj wt hwt Y => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb : 0 < spacingD N := Real.rpow_pos_of_pos hNpos _
  have hmixI : ∀ Z' k, k ∈ I → mixCopies I Y Z' k = Y k := fun Z' k hk => by
    show (if k ∈ I then Y k else Z' k) = Y k
    rw [if_pos hk]
  have hmixN : ∀ Z' k, k ∉ I → mixCopies I Y Z' k = Z' k := fun Z' k hk => by
    show (if k ∈ I then Y k else Z' k) = Z' k
    rw [if_neg hk]
  have hwY : ∀ Z' i, i ∈ I → wt (mixCopies I Y Z') i = wt Y i := fun Z' i hi =>
    hwt _ _ i (fun k hk => hmixI Z' k hk)
  have hmixint : ∀ Z' : Config N, (∑ i ∈ I ∩ S, ∫ w, M' (mixCopies I Y Z' i) w (wt (mixCopies I Y Z') i) ∂μ) =
      ∑ i ∈ I ∩ S, ∫ w, M' (Y i) w (wt Y i) ∂μ := by
    intro Z'
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiI : i ∈ I := (Finset.mem_inter.mp hi).1
    rw [hmixI Z' i hiI, hwY Z' i hiI]
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = ∑ i ∈ I ∩ S, ∫ w, M' (Y i) w (wt Y i) ∂μ := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by
    rw [hAdef]
    exact Finset.sum_nonneg fun i _ => integral_nonneg fun w => hnn _ _ _
  have hXeq : ∀ Z' : Config N, ∀ j ∈ J ∩ S, (∑ i ∈ I ∩ S, M' (Y i) (Z' j) (wt Y i)) =
      ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i) := by
    intro Z' j hj
    have hjI : j ∉ I := fun hjI => Finset.disjoint_left.mp hdisj hjI (Finset.mem_inter.mp hj).1
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiI : i ∈ I := (Finset.mem_inter.mp hi).1
    rw [hmixI Z' i hiI, hmixN Z' j hjI, hwY Z' i hiI]
  by_cases hcase : A * (N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N
  · have hXj : ∀ j : Fin N, Measurable (fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) w (wt Y i) else 0) ∧
        Integrable (fun w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) w (wt Y i) else 0) μ ∧
        ∀ x, 0 ≤ (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) x (wt Y i) else 0) := by
      intro j
      by_cases hj : j ∈ J ∩ S
      · simp only [hj, ite_true]
        exact ⟨Finset.measurable_sum _ fun i _ => hMw (Y i) (wt Y i),
          integrable_finsetSum _ fun i _ => hint (Y i) (wt Y i),
          fun x => Finset.sum_nonneg fun i _ => hnn _ _ _⟩
      · simp only [hj, ite_false]
        exact ⟨measurable_const, integrable_const (0:ℝ), fun x => le_refl 0⟩
    have hterm : ∀ j : Fin N, ∫ w, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) w (wt Y i) else 0) ∂μ =
        if j ∈ J ∩ S then A else 0 := by
      intro j
      by_cases hj : j ∈ J ∩ S
      · simp only [hj, ite_true]
        rw [integral_finsetSum _ fun i _ => hint (Y i) (wt Y i), hAdef]
      · simp only [hj, ite_false, integral_zero]
    have hcard : ((J ∩ S).card : ℝ) ≤ N := by
      exact_mod_cast (Finset.card_le_univ _).trans (le_of_eq (Fintype.card_fin N))
    have hmean : (∑ j : Fin N, ∫ x, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) x (wt Y i) else 0) ∂μ) ≤
        (N:ℝ)^((1/6-δ/8)-γ)*spacingD N := by
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      calc ((J ∩ S).card : ℝ) * A ≤ (N:ℝ) * A := mul_le_mul_of_nonneg_right hcard hA0
        _ = A * (N:ℝ) := mul_comm _ _
        _ ≤ _ := hcase
    have hcs := hN₀ N hN0 Phase (fun _ => μ)
      (fun j w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) w (wt Y i) else 0) (spacingD N) hb hXj hmean
    refine le_trans (measure_mono ?_) hcs
    intro Z' hZ'
    obtain ⟨h1, _, h3⟩ := hZ'
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j ∈ J ∩ S
      · show (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) (Z' j) (wt Y i) else 0) ≤ _
        rw [if_pos hj, hXeq Z' j hj]
        exact h1 j hj
      · show (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) (Z' j) (wt Y i) else 0) ≤ _
        rw [if_neg hj]
        exact mul_nonneg hb.le (Real.rpow_nonneg hNpos.le _)
    · have hsum : ∑ j : Fin N, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) (Z' j) (wt Y i) else 0) =
          ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (mixCopies I Y Z' i) (mixCopies I Y Z' j) (wt (mixCopies I Y Z') i) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl (fun j hj => hXeq Z' j hj)
      show spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
        ∑ j : Fin N, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, M' (Y i) (Z' j) (wt Y i) else 0)
      rw [hsum]
      exact h3
  · refine (le_of_eq (measure_mono_null (t := (∅ : Set (Config N)))
      (fun Z' hZ' => ?_) measure_empty)).trans zero_le
    have h := hZ'.2.1
    rw [hmixint Z', ← hAdef] at h
    exact absurd h hcase

/-- (VT6) `positive_colour_tail`, corrected statement (integrability and joint measurability of `M'`). -/
theorem positive_colour_tail (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (M' : Phase → Phase → ℝ → ℝ),
    Measurable (fun q : Phase × Phase × ℝ => M' q.1 q.2.1 q.2.2) → (∀ z z' s, 0 ≤ M' z z' s) →
    (∀ z s, Integrable (fun w => M' z w s) μ) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (wt : Config N → Fin N → ℝ),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → wt Z i = wt Z' i) → Measurable (fun p : Config N × Fin N => wt p.1 p.2) →
      (Measure.pi (fun _ : Fin N => μ))
        {Z | (∀ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i) ≤ spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ∫ w, M' (Z i) w (wt Z i) ∂μ)*(N:ℝ) ≤ (N:ℝ)^((1/6-δ/8)-γ)*spacingD N ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤ ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, M' (Z i) (Z j) (wt Z i)} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  obtain ⟨η, hη, N₀, hN₀⟩ := positive_fibre_bound δ hδ hδ' a γ ha hγ
  refine ⟨η, hη, N₀, fun N hN μ _ M' hM hnn hint I J S hdisj wt hwt hwm => ?_⟩
  have hMw : ∀ z s, Measurable (fun w => M' z w s) := fun z s => by
    have hc : Measurable (fun w : Phase => (z, w, s)) :=
      measurable_const.prodMk (measurable_id.prodMk measurable_const)
    have h := hM.comp hc
    exact h
  exact fibre_principle μ I _
    (positive_event_measurable μ M' hM I J S wt hwm (spacingD N*(N:ℝ)^(-γ))
      ((N:ℝ)^((1/6-δ/8)-γ)*spacingD N) (spacingD N*(N:ℝ)^((1/6-δ/8)-η)))
    _ (fun Y => hN₀ N hN μ M' hMw hnn hint I J S hdisj wt hwt Y)

end RepulsiveChaos
