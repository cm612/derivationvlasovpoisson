module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.ArrExtMeas
public import ChaosF.Section7.Proofs.ArrExtReplace
public import ChaosF.Section7.Proofs.ArrWeightedReplace

/-! # Replacement bound after averaging over the exterior receiver -/

@[expose] public section
namespace ChaosF.Proofs

open MeasureTheory Set S7

theorem arr_ext_change (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {N : ℕ}, 2 ≤ N → ∀ (E : Env) (I : Step N),
      E.Good pad Cf cf → E.T = T → I.InTime E.T → 0 < I.h →
      ∀ (b : Bool) (J : Finset (Fin N)) (Z Z' : Config N) (k : Fin N),
        (∀ i, i ≠ k → Z i = Z' i) →
        let μ := RepulsiveChaos.markLaw E.f (I.from' b)
        (∫ x, arr_ext_A E I b χ J Z x ∂μ) -
          (∫ x, arr_ext_A E I b χ J Z' x ∂μ) ≤ C * charge N * I.h + C * charge N * I.h := by
  obtain ⟨C, hC, hreplace⟩ := arr_ext_replace χ hχ T pad Cf cf
  refine ⟨C, hC, ?_⟩
  intro N hn E I he hT ht hh b J Z Z' k heq μ
  let s := I.from' b
  have hW : Icc I.a I.b ⊆ paddedWindow E.T pad := by
    intro u hu
    have hp := he.data.pad_pos
    exact ⟨by linarith [ht.start, hu.1], by linarith [ht.stop, hu.2]⟩
  have hs : s ∈ paddedWindow E.T pad := hW (by cases b <;> simp [s, Step.from', ht.order])
  have : IsProbabilityMeasure μ := (dns_markLaw_facts he.data.toDensData s hs).1
  have hn₀ : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hε : 0 < E.ε N := Real.rpow_pos_of_pos hn₀ _
  have hd : 0 < dPlus I.h N := Real.rpow_pos_of_pos (mul_pos hn₀ hh) _
  have hq : 0 ≤ charge N := (inv_pos.mpr hn₀).le
  let M := charge N * (16 / dPlus I.h N ^ 2)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  let c (u : ℝ) := max I.a (min u I.b)
  have hc : Continuous c := continuous_const.max (continuous_id.min continuous_const)
  have hcm (u : ℝ) : c u ∈ Icc I.a I.b :=
    ⟨le_max_left _ _, max_le ht.order (min_le_right _ _)⟩
  have hce (u : ℝ) (hu : u ∈ Icc I.a I.b) : c u = u := by
    simp [c, min_eq_left hu.2, max_eq_right hu.1]
  have hflow := visit_flow_continuous_on_clock he.flow hs c hc (fun u => hW (hcm u))
  let g (u : ℝ) (p : Phase × Phase) := arr_ext_g E I b χ p.1 (c u) p.2
  have hg : Measurable (Function.uncurry g) := by
    have h₁ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.1) :=
      hflow.comp ((continuous_fst.comp continuous_snd).prodMk continuous_fst)
    have h₂ : Continuous (fun p : ℝ × (Phase × Phase) => E.φ (c p.1) s p.2.2) :=
      hflow.comp ((continuous_snd.comp continuous_snd).prodMk continuous_fst)
    exact ((xt_out_meas hχ he.cut hε (dPlus I.h N)).comp (h₁.fst.sub h₂.fst).measurable).const_smul (charge N)
  have hcap (u : ℝ) (p : Phase × Phase) : ‖g u p‖ ≤ M := by
    unfold g arr_ext_g
    rw [norm_smul, Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (xt_out_le hχ he.cut hε hd _).2 hq
  let D (z x : Phase) := ∫ u in I.a..I.b, ‖arr_ext_g E I b χ x u z‖
  have hD (z x : Phase) : D z x = ∫ u in I.a..I.b, ‖g u (x,z)‖ := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le ht.order] at hu
    simp only [g, hce u hu]
  have hDi (z : Phase) : Integrable (D z) μ := by
    have hm : Measurable (fun p : Phase × ℝ => (p.2, (p.1,z))) :=
      measurable_snd.prodMk (measurable_fst.prodMk measurable_const)
    have hDm : Measurable (D z) := by
      rw [show D z = (fun x => ∫ u in I.a..I.b, ‖g u (x,z)‖) from funext (hD z)]
      simp only [intervalIntegral.integral_of_le ht.order]
      have hswap : Measurable (fun p : Phase × ℝ => ‖g p.2 (p.1,z)‖) :=
        (hg.comp hm).norm
      exact (hswap.stronglyMeasurable.integral_prod_right
        (ν := volume.restrict (Ioc I.a I.b))).measurable
    refine Integrable.mono' (integrable_const (M * |I.b - I.a|)) hDm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    rw [hD]
    exact intervalIntegral.norm_integral_le_of_norm_le_const
      (fun u _ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hcap u (x,z))
  have hpoint (x : Phase) :
      arr_ext_A E I b χ J Z x - arr_ext_A E I b χ J Z' x ≤ D (Z k) x + D (Z' k) x := by
    have hm : Measurable (fun p : ℝ × Phase => (p.1, (x,p.2))) :=
      measurable_fst.prodMk (measurable_const.prodMk measurable_snd)
    have hgm : Measurable (fun p : ℝ × Phase => g p.1 (x,p.2)) := by
      have hcomp := hg.comp hm
      exact hcomp
    have hZ (Y : Config N) (t : ℝ) (htu : t ∈ Icc I.a I.b) :
        arr_weighted_Z μ J (arr_ext_g E I b χ x) I.a t Y =
          arr_weighted_Z μ J (fun u z => g u (x,z)) I.a t Y := by
      unfold arr_weighted_Z
      apply intervalIntegral.integral_congr
      intro u hu
      rw [uIcc_of_le htu.1] at hu
      simp only [g, hce u ⟨hu.1, hu.2.trans htu.2⟩]
    have hA (Y : Config N) : arr_ext_A E I b χ J Y x =
        sSup ((fun t => ‖arr_weighted_Z μ J (fun u z => g u (x,z)) I.a t Y‖) '' Icc I.a I.b) := by
      unfold arr_ext_A
      rw [Set.image_congr (fun t ht' => congrArg norm (hZ Y t ht'))]
    rw [hA, hA, hD, hD]
    exact arr_weighted_replace μ J (fun u z => g u (x,z)) hgm ht.order hM
      (fun u _ z => hcap u (x,z)) Z Z' k heq
  obtain ⟨hAm, ⟨B, hB⟩, _⟩ := arr_ext_meas hn he ht hh b χ hχ J
  have hAi (Y : Config N) : Integrable (arr_ext_A E I b χ J Y) μ :=
    Integrable.mono' (integrable_const B)
      (hAm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => hB Y x)
  rw [← integral_sub (hAi Z) (hAi Z')]
  refine (integral_mono ((hAi Z).sub (hAi Z')) ((hDi _).add (hDi _)) hpoint).trans ?_
  rw [integral_add' (hDi (Z k)) (hDi (Z' k))]
  exact add_le_add (hreplace hn E I he hT ht hh b (Z k))
    (hreplace hn E I he hT ht hh b (Z' k))

end ChaosF.Proofs
