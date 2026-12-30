module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtDefs
public import ChaosF.Section2.Proofs.ImpNorms

/-! # Mean exterior impulse of a replacement mark -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set

private lemma arr_ext_norm_swap {N : ℕ} (E : Env) (I : Step N) (b : Bool)
    (χ : ℝ → ℝ) (x z : Phase) (u : ℝ) :
    ‖arr_ext_g E I b χ x u z‖ = ‖arr_ext_g E I b χ z u x‖ := by
  unfold arr_ext_g
  rw [← neg_sub (E.φ u (I.from' b) x).1 (E.φ u (I.from' b) z).1,
    xt_out_odd, smul_neg, norm_neg]

theorem arr_ext_replace (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T → 0 < I.h →
      ∀ (b : Bool) (z : Phase),
      (∫ x, (∫ u in I.a..I.b, ‖arr_ext_g E I b χ x u z‖)
        ∂(RepulsiveChaos.markLaw E.f (I.from' b))) ≤ C * charge N * I.h := by
  let C := max 1 (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)
  refine ⟨C, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro N hN E I hE _ ht hh b z
  have hn : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn _
  have hd : 0 < dPlus I.h N := Real.rpow_pos_of_pos (mul_pos hn hh) _
  have hq : 0 ≤ charge N := (inv_pos.mpr hn).le
  have hpad : Icc I.a I.b ⊆ paddedWindow E.T pad := by
    intro u hu
    have hp := hE.data.pad_pos
    exact ⟨by linarith [ht.start, hu.1], by linarith [ht.stop, hu.2]⟩
  have hs : I.from' b ∈ paddedWindow E.T pad :=
    hpad (by cases b <;> simp [Step.from', ht.order])
  let μ := RepulsiveChaos.markLaw E.f (I.from' b)
  let ν := (volume : Measure ℝ).restrict (Ioc I.a I.b)
  let G (u : ℝ) (x : Phase) := ‖arr_ext_g E I b χ z u x‖
  haveI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData _ hs).1
  haveI : IsFiniteMeasure ν := by dsimp [ν]; infer_instance
  have hGm : AEMeasurable (Function.uncurry G) (ν.prod μ) :=
    (im_aemeas (q := charge N) (d := dPlus I.h N) hχ hE.cut hε hE.flow hs
      (S := Ioc I.a I.b) (fun _ hu => hpad ⟨hu.1.le, hu.2⟩) measurableSet_Ioc μ z).norm
  have hGi : Integrable (Function.uncurry G) (ν.prod μ) := by
    refine Integrable.mono' (integrable_const (charge N * (16 / dPlus I.h N ^ 2)))
      hGm.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
    change ‖‖arr_ext_g E I b χ z p.1 p.2‖‖ ≤ charge N * (16 / dPlus I.h N ^ 2)
    rw [Real.norm_of_nonneg (norm_nonneg _), arr_ext_g, norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ hE.cut hε hd _).2 hq
  have hslice : ∀ u ∈ Ioc I.a I.b, ‖∫ x, G u x ∂μ‖ ≤ charge N * C := by
    intro u hu
    rw [Real.norm_of_nonneg (integral_nonneg fun x => norm_nonneg _)]
    exact (im_slice_L1 hχ hE.cut hE.data hE.flow hs (hpad ⟨hu.1.le, hu.2⟩)
      hε hd hq z).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq)
  simp_rw [arr_ext_norm_swap E I b χ (z := z), intervalIntegral.integral_of_le ht.order]
  change (∫ x, ∫ u, G u x ∂ν ∂μ) ≤ _
  rw [← integral_integral_swap hGi]
  calc
    (∫ u, ∫ x, G u x ∂μ ∂ν) ≤ ‖∫ u, ∫ x, G u x ∂μ ∂ν‖ :=
      (le_abs_self _).trans (Real.norm_eq_abs _).symm.le
    _ ≤ (charge N * C) * volume.real (Ioc I.a I.b) :=
      norm_setIntegral_le_of_norm_le_const (measure_Ioc_lt_top) hslice
    _ = (charge N * C) * (I.b - I.a) := by rw [Real.volume_real_Ioc_of_le ht.order]
    _ ≤ C * charge N * I.h := by
      rw [mul_comm (charge N) C]
      exact mul_le_mul_of_nonneg_left ht.length (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) hq)

end ChaosF.Proofs
