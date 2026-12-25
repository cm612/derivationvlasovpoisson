module
public import ChaosF.MathlibImports
public import ChaosF.Section6.Proofs.CoarseScales
public import RepulsiveChaos.Likelihood.Outer.RowTests

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical CoulombCutoff
open scoped ENNReal InnerProductSpace

/-- Exact squared norm variance identity for a bounded measurable
vector under a probability measure. -/
theorem coarse_centered_second {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (Y : α → Pos) (hY : Measurable Y) (b : ℝ) (hb : 0 ≤ b)
    (hbd : ∀ z, ‖Y z‖ ≤ b) :
    ∫ z, ‖Y z - ∫ x, Y x ∂μ‖^2 ∂μ ≤ ∫ z, ‖Y z‖^2 ∂μ := by
  let v := ∫ x, Y x ∂μ
  have hi : Integrable Y μ := Integrable.of_bound hY.aestronglyMeasurable b (ae_of_all _ hbd)
  have hi2 : Integrable (fun z => ‖Y z‖^2) μ :=
    Integrable.of_bound (hY.norm.pow_const 2).aestronglyMeasurable (b^2) (ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (norm_nonneg _) (hbd z) _)
  have hin : Integrable (fun z => ⟪Y z, v⟫_ℝ) μ := hi.inner_const v
  have hh : ∫ z, ⟪Y z, v⟫_ℝ ∂μ = ‖v‖^2 := by
    have he (z : α) : ⟪Y z,v⟫_ℝ = ⟪v,Y z⟫_ℝ := real_inner_comm _ _
    simp_rw [he]
    rw [integral_inner hi,real_inner_self_eq_norm_sq]
  change ∫ z, ‖Y z-v‖^2 ∂μ ≤ _
  simp_rw [norm_sub_sq_real]
  have hi' : Integrable (fun z => 2*⟪Y z,v⟫_ℝ) μ := hin.const_mul 2
  have hi'' : Integrable (fun z => ‖Y z‖^2 - 2*⟪Y z,v⟫_ℝ) μ := hi2.sub hi'
  rw [integral_add hi'' (integrable_const (‖v‖^2)), integral_sub hi2 hi',integral_const_mul,hh,integral_const]
  simp only [Measure.real,measure_univ,ENNReal.toReal_one,one_smul,smul_eq_mul,one_mul]
  nlinarith [sq_nonneg ‖v‖]

/-- Conditional vector Bernstein with a genuine second moment rather
than a cap times the first absolute moment. -/
theorem coarse_signed_rows {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (Y : α → α → Pos) (hY : Measurable (Function.uncurry Y))
    (b v t : ℝ) (hb : 0 < b) (hv : 0 ≤ v) (ht : 0 ≤ t)
    (hcap : ∀ z z', ‖Y z z'‖ ≤ b)
    (hvar : ∀ z, ∫ z', ‖Y z z'‖^2 ∂μ ≤ v) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ ENNReal.ofReal (6*(N:ℝ)*Real.exp (-t)) ∧
      ∀ Z ∈ G, ∀ i : Fin N,
        ‖∑ j ∈ Finset.univ.erase i, (Y (Z i) (Z j) - ∫ x, Y (Z i) x ∂μ)‖ ≤
          Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*t)+2/3*(2*b)*t) := by
  let m := fun z => ∫ x,Y z x ∂μ
  let H := fun z z' => Y z z'-m z
  have hm : Measurable m := hY.stronglyMeasurable.integral_prod_right'.measurable
  have hH : Measurable (Function.uncurry H) := hY.sub (hm.comp measurable_fst)
  have hYm (z : α) : Measurable (Y z) := hY.comp (measurable_const.prodMk measurable_id)
  have hYi (z : α) : Integrable (Y z) μ := Integrable.of_bound (hYm z).aestronglyMeasurable b (ae_of_all _ (hcap z))
  have hmcap (z : α) : ‖m z‖ ≤ b := by
    have hh := norm_integral_le_of_norm_le_const (μ:=μ) (ae_of_all _ (hcap z))
    simpa [m] using hh
  have hHcap (z z' : α) : ‖H z z'‖ ≤ 2*b :=
    (norm_sub_le _ _).trans (by linarith [hcap z z',hmcap z])
  have hHi (z : α) : Integrable (H z) μ := (hYi z).sub (integrable_const _)
  have hzero (z : α) : ∫ z',H z z' ∂μ=0 := by
    unfold H
    rw [integral_sub (hYi z) (integrable_const _)]
    simp [m]
  have hcent (z : α) (j : Fin 3) : ∫ z', (H z z') j ∂μ = 0 := by
    have h := (EuclideanSpace.proj (𝕜:=ℝ) j).integral_comp_comm (hHi z)
    rw [hzero z,map_zero] at h
    exact h
  have hbd (z z' : α) (j : Fin 3) : |(H z z') j| ≤ 2*b := by
    have h := PiLp.norm_apply_le (H z z') j
    rw [Real.norm_eq_abs] at h
    exact h.trans (hHcap z z')
  have hvar' (z : α) : (∫ x, ‖H z x‖^2 ∂μ) ≤ v := (coarse_centered_second μ (Y z) (hYm z) b hb.le (hcap z)).trans (hvar z)
  let B := Real.sqrt 3*(Real.sqrt (2*((N:ℝ)*v)*t)+2/3*(2*b)*t)
  let U : Fin N → Set (Fin N → α) := fun i =>
    {Z | B ≤ ‖∑ j ∈ Finset.univ.erase i, H (Z i) (Z j)‖}
  let P := Measure.pi (fun _ : Fin N => μ)
  have hUm (i : Fin N) : MeasurableSet (U i) :=
    measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ =>
      (hH.comp (show Measurable (fun Z : Fin N → α => (Z i,Z j)) from
        (measurable_pi_apply i).prodMk (measurable_pi_apply j)) : Measurable (fun Z : Fin N → α => H (Z i) (Z j)))).norm
  have hU (i : Fin N) : P (U i) ≤ ENNReal.ofReal (6*Real.exp (-t)) := by
    refine (measure_mono ?_).trans (row_bernstein_signed_vector μ i (Finset.univ.erase i)
      (Finset.notMem_erase i _) H hH (2*b) v (by positivity) hv hcent hbd hvar' t ht)
    intro Z hZ
    have hc : ((Finset.univ.erase i).card : ℝ) ≤ N := by
      exact_mod_cast (show (Finset.univ.erase i).card ≤ N from by simpa using Finset.card_le_univ (Finset.univ.erase i))
    have hsm : Real.sqrt 3*(Real.sqrt (2*(((Finset.univ.erase i).card:ℝ)*v)*t)+2/3*(2*b)*t) ≤ B := by
      dsimp [B]
      gcongr
    exact hsm.trans hZ
  refine ⟨(⋃ i,U i)ᶜ,(MeasurableSet.iUnion hUm).compl,?_,?_⟩
  · rw [compl_compl]
    calc
      _ ≤ ∑ i : Fin N, P (U i) := measure_iUnion_fintype_le P U
      _ ≤ ∑ _i : Fin N, ENNReal.ofReal (6*Real.exp (-t)) := Finset.sum_le_sum fun i _ => hU i
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
          ←ENNReal.ofReal_natCast,←ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        congr 1
        ring
  · intro Z hZ i
    exact le_of_lt (lt_of_not_ge (fun hi => hZ (Set.mem_iUnion.2 ⟨i,hi⟩)))
end ChaosF.Proofs
