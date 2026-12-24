module
public import RepulsiveChaos.Likelihood.Outer.RowTests
public import CoulombCutoff.Short.S3Product.ForceRows

/-! A06/A07: conditional Bernstein tests with a uniform cap on the
off-diagonal rows. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology CoulombCutoff
open scoped ENNReal

theorem outer_subset_row_good_nonneg {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (I : Finset (Fin N)) (H : α → α → ℝ)
    (hH : Measurable (Function.uncurry H)) {b m s : ℝ} (hb : 0 < b)
    (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hHbd : ∀ z z', H z z' ∈ Icc 0 b)
    (hmean : ∀ z, ∫ a, H z a ∂μ ≤ m) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal ((N:ℝ)*Real.exp (-s)) ∧
      ∀ Z ∈ G, ∀ i : Fin N,
        (∑ j ∈ I.erase i, H (Z i) (Z j)) ≤ 2*((N:ℝ)*m+s*b) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let U : Fin N → Set (Fin N → α) := fun i =>
    {Z | 2*((N:ℝ)*m+s*b) ≤ ∑ j ∈ I.erase i, H (Z i) (Z j)}
  have hUm (i : Fin N) : MeasurableSet (U i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
      (hH.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)) : Measurable (fun Z : Fin N → α => H (Z i) (Z j))))
  have hU (i : Fin N) : P (U i) ≤ ENNReal.ofReal (Real.exp (-s)) := by
    exact row_bernstein_nonneg μ i (I.erase i) (Finset.notMem_erase i _) H hH b hb hHbd
      ((N:ℝ)*m) (fun z => by
        have hc : ((I.erase i).card : ℝ) ≤ N := by
          exact_mod_cast (show (I.erase i).card ≤ N from by simpa using Finset.card_le_univ (I.erase i))
        exact (mul_le_mul_of_nonneg_left (hmean z) (Nat.cast_nonneg _)).trans
          (mul_le_mul_of_nonneg_right hc hm)) s hs
  refine ⟨(⋃ i,U i)ᶜ,(MeasurableSet.iUnion hUm).compl,?_,?_⟩
  · rw [compl_compl]
    calc
      _ ≤ ∑ i : Fin N, P (U i) := measure_iUnion_fintype_le P U
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (Real.exp (-s)) := Finset.sum_le_sum fun i _ => hU i
      _ = _ := by rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast]
  · intro Z hZ i
    exact le_of_lt (lt_of_not_ge (fun hi => hZ (Set.mem_iUnion.2 ⟨i,hi⟩)))

theorem outer_subset_row_good_signed {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (I : Finset (Fin N)) (H : α → α → Pos)
    (hH : Measurable (Function.uncurry H)) {b m s : ℝ}
    (hb : 0 < b) (hm : 0 ≤ m) (hs : 0 ≤ s)
    (hHbd : ∀ z z', ‖H z z'‖ ≤ b)
    (hmean : ∀ z, ∫ a, ‖H z a‖ ∂μ ≤ m)
    (hzero : ∀ z, ∫ a, H z a ∂μ = 0) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (6*(N:ℝ)*Real.exp (-s)) ∧
      ∀ Z ∈ G, ∀ i : Fin N,
        ‖∑ j ∈ I.erase i, H (Z i) (Z j)‖ ≤
          Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*(b*m))*s)+2/3*b*s) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  let v := b*m
  have hv : 0 ≤ v := mul_nonneg hb.le hm
  have hHi (z : α) : Integrable (H z) μ :=
    Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable b
      (ae_of_all _ (hHbd z))
  have hcent (z : α) (j : Fin 3) : ∫ z', (H z z') j ∂μ = 0 := by
    have h := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm (hHi z)
    rw [hzero z,map_zero] at h
    exact h
  have hbd (z z' : α) (j : Fin 3) : |(H z z') j| ≤ b := by
    have h := PiLp.norm_apply_le (H z z') j
    rw [Real.norm_eq_abs] at h
    exact h.trans (hHbd z z')
  have hvar (z : α) : (∫ a, ‖H z a‖^2 ∂μ) ≤ v := by
    calc
      _ ≤ ∫ a, b*‖H z a‖ ∂μ := integral_mono_of_nonneg
        (ae_of_all _ fun _ => sq_nonneg _) ((hHi z).norm.const_mul b)
        (ae_of_all _ fun a => by change ‖H z a‖^2 ≤ b*‖H z a‖; rw [pow_two]; exact mul_le_mul_of_nonneg_right (hHbd z a) (norm_nonneg _))
      _ = b*(∫ a, ‖H z a‖ ∂μ) := integral_const_mul _ _
      _ ≤ v := mul_le_mul_of_nonneg_left (hmean z) hb.le
  let B := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*s)+2/3*b*s)
  let U : Fin N → Set (Fin N → α) := fun i =>
    {Z | B ≤ ‖∑ j ∈ I.erase i, H (Z i) (Z j)‖}
  have hUm (i : Fin N) : MeasurableSet (U i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
      (hH.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)) : Measurable (fun Z : Fin N → α => H (Z i) (Z j)))).norm
  have hU (i : Fin N) : P (U i) ≤ ENNReal.ofReal (6*Real.exp (-s)) := by
    refine (measure_mono ?_).trans (row_bernstein_signed_vector μ i (I.erase i)
      (Finset.notMem_erase i _) H hH b v hb hv hcent hbd hvar s hs)
    intro Z hZ
    have hc : ((I.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (show (I.erase i).card ≤ N from by simpa using Finset.card_le_univ (I.erase i))
    have hsm : Real.sqrt 3*(Real.sqrt (2*(((I.erase i).card:ℝ)*v)*s)+2/3*b*s) ≤ B := by
      dsimp [B]
      gcongr
    exact hsm.trans hZ
  refine ⟨(⋃ i,U i)ᶜ,(MeasurableSet.iUnion hUm).compl,?_,?_⟩
  · rw [compl_compl]
    calc
      _ ≤ ∑ i : Fin N, P (U i) := measure_iUnion_fintype_le P U
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (6*Real.exp (-s)) := Finset.sum_le_sum fun i _ => hU i
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  · intro Z hZ i
    exact le_of_lt (lt_of_not_ge (fun hi => hZ (Set.mem_iUnion.2 ⟨i,hi⟩)))


theorem outer_subset_row_good_variance {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (I : Finset (Fin N)) (H : α → α → Pos)
    (hH : Measurable (Function.uncurry H)) {b v s : ℝ}
    (hb : 0 < b) (hv : 0 ≤ v) (hs : 0 ≤ s)
    (hHbd : ∀ z z', ‖H z z'‖ ≤ b)
    (hvar : ∀ z, ∫ a, ‖H z a‖^2 ∂μ ≤ v)
    (hzero : ∀ z, ∫ a, H z a ∂μ = 0) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (6*(N:ℝ)*Real.exp (-s)) ∧
      ∀ Z ∈ G, ∀ i : Fin N,
        ‖∑ j ∈ I.erase i, H (Z i) (Z j)‖ ≤
          Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*s)+2/3*b*s) := by
  let P := Measure.pi (fun _ : Fin N => μ)
  have hHi (z : α) : Integrable (H z) μ :=
    Integrable.of_bound (hH.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable b
      (ae_of_all _ (hHbd z))
  have hcent (z : α) (j : Fin 3) : ∫ z', (H z z') j ∂μ = 0 := by
    have h := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm (hHi z)
    rw [hzero z,map_zero] at h
    exact h
  have hbd (z z' : α) (j : Fin 3) : |(H z z') j| ≤ b := by
    have h := PiLp.norm_apply_le (H z z') j
    rw [Real.norm_eq_abs] at h
    exact h.trans (hHbd z z')
  let B := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*s)+2/3*b*s)
  let U : Fin N → Set (Fin N → α) := fun i =>
    {Z | B ≤ ‖∑ j ∈ I.erase i, H (Z i) (Z j)‖}
  have hUm (i : Fin N) : MeasurableSet (U i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
      (hH.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)) : Measurable (fun Z : Fin N → α => H (Z i) (Z j)))).norm
  have hU (i : Fin N) : P (U i) ≤ ENNReal.ofReal (6*Real.exp (-s)) := by
    refine (measure_mono ?_).trans (row_bernstein_signed_vector μ i (I.erase i)
      (Finset.notMem_erase i _) H hH b v hb hv hcent hbd hvar s hs)
    intro Z hZ
    have hc : ((I.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (show (I.erase i).card ≤ N from by simpa using Finset.card_le_univ (I.erase i))
    have hsm : Real.sqrt 3*(Real.sqrt (2*(((I.erase i).card:ℝ)*v)*s)+2/3*b*s) ≤ B := by
      dsimp [B]
      gcongr
    exact hsm.trans hZ
  refine ⟨(⋃ i,U i)ᶜ,(MeasurableSet.iUnion hUm).compl,?_,?_⟩
  · rw [compl_compl]
    calc
      _ ≤ ∑ i : Fin N, P (U i) := measure_iUnion_fintype_le P U
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (6*Real.exp (-s)) := Finset.sum_le_sum fun i _ => hU i
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  · intro Z hZ i
    exact le_of_lt (lt_of_not_ge (fun hi => hZ (Set.mem_iUnion.2 ⟨i,hi⟩)))

end RepulsiveChaos
