module

public import RieszChaos.ProofsB.VarSup.LocalOperator
public import RieszChaos.Proofs.PulledBackContinuity2

/-! # Measurability and Schur bounds for the pulled-back local kernel -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

theorem varSup_pulled_meas {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    Measurable (Function.uncurry (pulledBackKernel α f Φ t)) := by
  have h := varSup_local_generator_meas (ht.1.trans ht.2) hframe hbase.scorec hbase.fieldc
  have hslice : Measurable (fun p : Phase × Phase => -varSupGenerator α T f Φ t p.1 p.2) :=
    (h.comp (measurable_const.prodMk measurable_id)).neg
  change Measurable (fun p : Phase × Phase => pulledBackKernel α f Φ t p.1 p.2)
  simpa only [varSupGenerator_eq ht, neg_neg] using hslice

private theorem varSup_pulled_majorize {α T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (E S : ℝ) (hE : 0 ≤ E) (hS : 0 ≤ S)
    (hfield : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖rieszField α f t (position z)‖ ≤ E)
    (hscore : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, ‖velocityScore f t z‖ ≤ S)
    (s : ℝ) (hs : s ∈ profileTimeInterval T) (x y : Phase) :
    ‖pulledBackKernel α f Φ s x y‖ₑ ≤
      ENNReal.ofReal (S*(1+E)) * varSupSing α (Φ s 0 x).1 (Φ s 0 y).1 := by
  have hC : 0 ≤ S*(1+E) := mul_nonneg hS (by positivity)
  let u := Φ s 0 x
  let v := Φ s 0 y
  let d := position u - position v
  let A := ‖d‖ ^ (-α)
  have hA : 0 ≤ A := Real.rpow_nonneg (norm_nonneg _) _
  have hK : ‖rieszKernel α d‖ ≤ A := by
    by_cases hd : d = 0
    · rw [hd, rieszKernel_zero, norm_zero]
      exact hA
    · exact (norm_rieszKernel α hd).le
  have habs : |pulledBackKernel α f Φ s x y| ≤ (S*(1+E))*(1+A) := by
    calc
      _ ≤ ‖velocityScore f s u‖ * ‖rieszKernel α d - rieszField α f s (position u)‖ :=
        abs_real_inner_le_norm _ _
      _ ≤ S*(A+E) := mul_le_mul (hscore s hs u)
        ((norm_sub_le _ _).trans (add_le_add hK (hfield s hs u))) (norm_nonneg _) hS
      _ ≤ S*((1+E)*(1+A)) :=
        mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg hE hA]) hS
      _ = _ := by rw [mul_assoc]
  rw [Real.eNorm_eq_ofReal_abs]
  apply (ENNReal.ofReal_le_ofReal habs).trans_eq
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add zero_le_one hA,
    ENNReal.ofReal_one]
  rfl

theorem varSup_pulled_bounds {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : VarSupLocal α T L H E S f) (hα : 2 < α ∧ α < 3) {Φ : ℝ → ℝ → Phase → Phase}
    (hframe : IsVlasovFrame α T f Φ) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ∃ CR : ENNReal, CR < ⊤ ∧
      (∀ z : Phase, ∫⁻ z', ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) ∧
      (∀ z' : Phase, ∫⁻ z, ‖pulledBackKernel α f Φ t z z'‖ₑ ∂(vlasovMeasure f 0) ≤ CR) := by
  have hH : 0 ≤ H :=
    (mul_nonneg (by positivity) (norm_nonneg _)).trans (hbase.decay t ht 0)
  have hE : 0 ≤ E := (norm_nonneg _).trans (hbase.field t ht 0)
  have hS : 0 ≤ S := (norm_nonneg _).trans (hbase.score t ht 0)
  obtain ⟨D, g, hD, hg, hg1, hgm, henv⟩ := varSup_decay_envelope H hH
  obtain ⟨R, hR, _, hphys⟩ := varSup_physical_bound α hα hD g hg hg1 hgm
  have hrow := (hphys f t (henv (f t) (hbase.pos t ht) (hbase.decay t ht))).1
  let C := ENNReal.ofReal (S * (1 + E))
  have hmajor (x y : Phase) :
      ‖pulledBackKernel α f Φ t x y‖ₑ ≤ C * varSupSing α (Φ t 0 x).1 (Φ t 0 y).1 :=
    varSup_pulled_majorize Φ E S hE hS hbase.field hbase.score t ht x y
  have hm (x : Pos) : Measurable (fun y : Phase => varSupSing α x y.1) := by
    unfold varSupSing
    exact measurable_const.add
      ((measurable_const.sub measurable_fst).norm.pow_const (-α)).ennreal_ofReal
  have hmp := hframe.pushes_measure t ht
  have hbound (x : Phase) : (∫⁻ y, C * varSupSing α (Φ t 0 x).1 (Φ t 0 y).1
      ∂vlasovMeasure f 0) ≤ C * R := by
    calc
      _ = ∫⁻ y, C * varSupSing α (Φ t 0 x).1 y.1 ∂vlasovMeasure f t :=
        hmp.lintegral_comp (measurable_const.mul (hm (Φ t 0 x).1))
      _ ≤ C * R := by
        rw [lintegral_const_mul _ (hm (Φ t 0 x).1)]
        exact mul_le_mul_right (hrow _) _
  refine ⟨C * R, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR,
    fun x => (lintegral_mono (hmajor x)).trans (hbound x), fun y => ?_⟩
  refine (lintegral_mono (g := fun x => C * varSupSing α (Φ t 0 y).1 (Φ t 0 x).1) ?_).trans
    (hbound y)
  intro x
  have hsymm : varSupSing α (Φ t 0 y).1 (Φ t 0 x).1 =
      varSupSing α (Φ t 0 x).1 (Φ t 0 y).1 := by
    unfold varSupSing
    rw [norm_sub_rev]
  change ‖pulledBackKernel α f Φ t x y‖ₑ ≤ C * varSupSing α (Φ t 0 y).1 (Φ t 0 x).1
  rw [hsymm]
  exact hmajor x y

end RieszChaos.ProofsB
