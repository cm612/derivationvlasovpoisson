module
public import RepulsiveChaos.Fast.Impact.ShellForce

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem activeGoodDuration_measurable {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H s rho c : ℝ) (i j : Fin n) :
    Measurable (fun τ => activeGoodDurationENN p a H s rho c τ i j) := by
  classical
  let S : Set (ℝ × ℝ) := {e | i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e}
  have hS : S.PairwiseDisjoint (fun e => Ioo e.1 e.2) := by
    intro e he e' he' hne
    exact deep_excursion_disjoint he.2.1.1 he'.2.1.1 hne
  have hcount := hS.countable_of_isOpen (fun _ _ => isOpen_Ioo) (fun _ he => nonempty_Ioo.mpr he.2.1.1.2.1)
  letI : Countable S := hcount.to_subtype
  let F (e : ℝ × ℝ) (τ : ℝ) : ℝ≥0∞ := (Ioo e.1 e.2).indicator (fun _ => ENNReal.ofReal (e.2-e.1)) τ
  have hF (e : S) : Measurable (F e) := measurable_const.indicator measurableSet_Ioo
  have heq : (fun τ => activeGoodDurationENN p a H s rho c τ i j) = fun τ => ∑' e : S,F e τ := by
    funext t
    unfold activeGoodDurationENN
    rw [tsum_subtype S (fun e : ℝ × ℝ => F e t)]
    apply tsum_congr
    intro e
    by_cases he : e ∈ S
    · have hh : i ≠ j ∧ retainedExcursion a H s rho i j e ∧ fastPassage p a H c i j e ∧ fastExteriorGood a H c i j e := he
      rw [indicator_of_mem he]
      simp [F,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2,Set.indicator]
    · rw [indicator_of_notMem he]
      exact if_neg (fun hh => he ⟨hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1⟩)
  rw [heq]
  exact Measurable.tsum hF



theorem forceDirPart_aemeasurable {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s rho c : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T)
    (pred : ℝ → Fin n → Fin n → Prop)
    (hm : ∀ i l, MeasurableSet {τ | pred (pressureClamp H s τ) i l}) :
    AEMeasurable (forceDirPart p a H s rho c pred) (volume.restrict (Icc 0 (H*s))) := by
  classical
  have hHs : 0 ≤ H*s := mul_nonneg (by linarith [hH.choose_spec.2.1]) hs.1
  let cl := pressureClamp H s
  have hcl : Continuous cl := pressureClamp_cont H s
  have hmem : ∀ τ, cl τ ∈ Icc 0 (H*s) := pressureClamp_mem hHs
  have hv (i : Fin n) := (pressure_scaledV_cont p a ha H s hH hs i).comp_continuous hcl hmem
  have hw (i j : Fin n) : Continuous (fun τ => scaledW a H (cl τ) i j) := (hv i).sub (hv j)
  have hd (i j : Fin n) : Measurable (fun τ => fastDirection a H (cl τ) i j) :=
    (hw i j).norm.measurable.inv.smul (hw i j).measurable
  have hf (i l : Fin n) (hil : l ≠ i) : Continuous (fun τ => scaledForce p a H (cl τ) i l) := by
    unfold scaledForce
    apply Continuous.div_const
    exact (dimForce_continuousOn p).comp_continuous
      ((pressure_scaledR_cont p a ha H s hH hs i l).comp_continuous hcl hmem)
      (fun τ => ha.distinct _ (pressure_scaled_time_mem p H s hH hs (hmem τ)) i l hil.symm)
  have hN (i l : Fin n) (hil : l ≠ i) := (pressure_scaledN_cont p a ha H s hH hs i l hil.symm).comp_continuous hcl hmem
  have ht (i j l : Fin n) (hil : l ≠ i) : Measurable (fun τ => ENNReal.ofReal
      (scaledForce p a H (cl τ) i l*crossNorm (fastDirection a H (cl τ) i j) (scaledN a H (cl τ) i l))) :=
    ((hf i l hil).measurable.mul (crossNorm_continuous.measurable.comp ((hd i j).prodMk (hN i l hil).measurable))).ennreal_ofReal
  have he : Measurable (fun τ => forceDirPart p a H s rho c pred (cl τ)) := by
    unfold forceDirPart
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i _
    apply Finset.measurable_sum
    intro j _
    apply ((activeGoodDuration_measurable p a H s rho c i j).comp hcl.measurable).mul
    simp only [Finset.sum_filter]
    apply Finset.measurable_sum
    intro l _
    by_cases hil : l ≠ i
    · convert (ht i j l hil).ite (hm i l) (measurable_const (a := (0:ℝ≥0∞))) using 1
      funext τ
      simp [hil,cl]
      all_goals exact Classical.decPred _
    · simp [hil]
  apply he.aemeasurable.congr
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Icc (a:=(0:ℝ)) (b:=H*s))] with τ hτ
  change forceDirPart p a H s rho c pred (pressureClamp H s τ)=_
  rw [pressureClamp_eq hτ]

end RepulsiveChaos
