module
public import RepulsiveChaos.Fast.Count.RankDuration

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- P2.2: nonnegative Tonelli over the countable family of nonempty disjoint
excursion interiors. This needs no regularity of a and no finite enumeration. -/
theorem retained_tsum_swap {n : ℕ} (a : StressPaths n) (H s rho : ℝ) (i j : Fin n)
    (select : ℝ × ℝ → Prop) (w : ℝ × ℝ → ℝ) (g : ℝ → ℝ) (hg : Measurable g) :
    (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ select e then
        ENNReal.ofReal (w e) * ∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (g τ) else 0) =
      ∫⁻ τ in Icc 0 (H * s),
        (∑' e : ℝ × ℝ, if retainedExcursion a H s rho i j e ∧ select e ∧ τ ∈ Ioo e.1 e.2 then
          ENNReal.ofReal (w e) else 0) * ENNReal.ofReal (g τ) := by
  classical
  let S : Set (ℝ × ℝ) := {e | retainedExcursion a H s rho i j e ∧ select e}
  have hS : S.PairwiseDisjoint (fun e => Ioo e.1 e.2) := by
    intro e he e' he' hne
    exact deep_excursion_disjoint he.1.1 he'.1.1 hne
  have hcount : S.Countable := hS.countable_of_isOpen (fun _ _ => isOpen_Ioo)
    (fun _ he => nonempty_Ioo.mpr he.1.1.2.1)
  letI : Countable S := hcount.to_subtype
  let F (e : ℝ × ℝ) (τ : ℝ) : ℝ≥0∞ :=
    (Ioo e.1 e.2).indicator (fun t => ENNReal.ofReal (w e)*ENNReal.ofReal (g t)) τ
  have hG : Measurable (fun τ => ENNReal.ofReal (g τ)) := ENNReal.measurable_ofReal.comp hg
  have hF (e : ℝ × ℝ) : Measurable (F e) :=
    (measurable_const.mul hG).indicator measurableSet_Ioo
  have hterm (e : S) : (∫⁻ τ in Icc 0 (H*s), F e τ) =
      ENNReal.ofReal (w e) * ∫⁻ τ in Icc e.val.1 e.val.2, ENNReal.ofReal (g τ) := by
    unfold F
    rw [lintegral_indicator measurableSet_Ioo,Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Icc_self.trans (retained_time_mem e.property.1)),
      restrict_Ioo_eq_restrict_Icc,lintegral_const_mul _ hG]
  calc
    _ = ∑' e : S, ENNReal.ofReal (w e)*∫⁻ τ in Icc e.val.1 e.val.2, ENNReal.ofReal (g τ) := by
      rw [tsum_subtype S (fun e : ℝ × ℝ => ENNReal.ofReal (w e)*∫⁻ τ in Icc e.1 e.2, ENNReal.ofReal (g τ))]
      apply tsum_congr
      intro e
      by_cases he : e ∈ S
      · rw [indicator_of_mem he,if_pos (show retainedExcursion a H s rho i j e ∧ select e from he)]
      · rw [indicator_of_notMem he,if_neg (show ¬(retainedExcursion a H s rho i j e ∧ select e) from he)]
    _ = ∑' e : S, ∫⁻ τ in Icc 0 (H*s), F e τ := tsum_congr (fun e => (hterm e).symm)
    _ = ∫⁻ τ in Icc 0 (H*s), ∑' e : S,F e τ := (lintegral_tsum (fun e : S => (hF e).aemeasurable)).symm
    _ = _ := by
      apply lintegral_congr
      intro t
      rw [tsum_subtype S (fun e : ℝ × ℝ => F e t),← ENNReal.tsum_mul_right]
      apply tsum_congr
      intro e
      by_cases he : e ∈ S
      · by_cases ht : t ∈ Ioo e.1 e.2
        · have hh : retainedExcursion a H s rho i j e ∧ select e := he
          simp [S,F,he,hh,ht]
        · simp [S,F,ht,he]
      · rw [indicator_of_notMem he,if_neg (fun hh => he ⟨hh.1,hh.2.1⟩),zero_mul]

end RepulsiveChaos
