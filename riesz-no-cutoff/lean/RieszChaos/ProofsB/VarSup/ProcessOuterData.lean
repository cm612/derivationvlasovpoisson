module

public import RieszChaos.ProofsB.VarSup.ProcessOuterCenter
public import RieszChaos.ProofsB.VarSup.ProcessOuterSmooth
public import RieszChaos.ProofsB.IndDbMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

private theorem varSup_outer_data_meas {K : Phase → Phase → Pos}
    {G : Phase → Phase → Pos → ℝ} (hK : Measurable (Function.uncurry K))
    (hG : Measurable (fun p : (Phase × Phase) × Pos => G p.1.1 p.1.2 p.2)) :
    Measurable (fun p : Phase × Phase × Phase => G p.1 p.2.1 (K p.1 p.2.2)) := by
  have hpair : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  exact hG.comp ((measurable_fst.prodMk measurable_snd.fst).prodMk (hK.comp hpair))

/-- Measurability, boundedness and centring of the three-variable outer kernel. -/
theorem varSup_outer_data {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {r h s : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T) {b : ℝ} (hb : 0 < b) :
    let μ := vlasovMeasure f s
    let m := fun x y z => ind_g T h α χ r f Φ s x y (ind_kout α f b s x z)
    (∀ z, Integrable (fun x => ‖ind_kout α f b s x z‖) μ) ∧
      Measurable (fun p : Phase × Phase × Phase => m p.1 p.2.1 p.2.2) ∧
      (∃ M : ℝ, ∀ x y z, |m x y z| ≤ M) ∧
      (∀ x z, ∫ y, m x y z ∂μ = 0) ∧
      (∀ x y, ∫ z, m x y z ∂μ = 0) := by
  intro μ m
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let F (x z : Phase) := ind_Kout α b (position x - position z)
  let K := ind_kout α f b s
  let G := ind_g T h α χ r f Φ s
  let B := b ^ (-α)
  have hF (x z : Phase) : ‖F x z‖ ≤ B := by
    unfold F ind_Kout ind_Kin
    split_ifs with hz
    · rw [sub_self, norm_zero]
      exact Real.rpow_nonneg hb.le _
    · rw [sub_zero, norm_rieszKernel α (norm_pos_iff.mp (hb.trans (lt_of_not_ge hz)))]
      exact Real.rpow_le_rpow_of_nonpos hb (le_of_not_ge hz) (by linarith [hα.one_lt])
  have hFi (x : Phase) : Integrable (F x) μ := by
    have hm : Measurable (F x) :=
      (inddb_Kout_meas α b).comp (measurable_const.sub measurable_fst)
    exact Integrable.of_bound hm.aestronglyMeasurable B (ae_of_all _ (hF x))
  have hKmeas : Measurable (Function.uncurry K) := inddb_ind_kout_meas α b
  have hK (x z : Phase) : ‖K x z‖ ≤ B + B := by
    have havg : ‖∫ w, F x w ∂μ‖ ≤ B := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have hle := integral_mono (hFi x).norm (integrable_const B) (hF x)
      simpa only [integral_const, probReal_univ, one_smul] using hle
    exact (norm_sub_le (F x z) (∫ w, F x w ∂μ)).trans (add_le_add (hF x z) havg)
  obtain ⟨hd, C, hC, hdB⟩ := varSup_outer_smooth hf hα hχ hΦ hr hh hs
  have hdiff := hd.differentiable (by norm_num)
  have hGmeas : Measurable (fun p : (Phase × Phase) × Pos => G p.1.1 p.1.2 p.2) :=
    inddb_ind_g_apply_meas hdiff
  refine ⟨?_, ?_, ⟨C * (B + B), ?_⟩, ?_, ?_⟩
  · intro z
    refine Integrable.of_bound hKmeas.of_uncurry_right.norm.aestronglyMeasurable
      (B + B) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hK x z
  · exact varSup_outer_data_meas (K := K) (G := fun x y v => G x y v) hKmeas hGmeas
  · intro x y z
    change |G x y (K x z)| ≤ _
    rw [← Real.norm_eq_abs]
    let D := fderiv ℝ (Function.uncurry (shlP T h α χ r f Φ s)) (x, y)
    have heq : G x y (K x z) = D ((0, K x z), 0) := indd_ind_g_eq hdiff x y (K x z)
    have hn : ‖(((0, K x z), 0) : Phase × Phase)‖ = ‖K x z‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
        max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    rw [heq]
    exact (D.le_opNorm _).trans (by
      rw [hn]
      exact mul_le_mul (hdB x y) (hK x z) (norm_nonneg _) hC)
  · intro x z
    exact varSup_outer_center hf hα hχ hΦ hr hh hs hd hdB x (K x z)
  · intro x y
    have hi : Integrable (K x) μ :=
      (hFi x).sub (integrable_const (∫ w, F x w ∂μ))
    have hz : (∫ z, K x z ∂μ) = 0 := by
      change (∫ z, F x z - (∫ w, F x w ∂μ) ∂μ) = 0
      rw [integral_sub (hFi x) (integrable_const _), integral_const, probReal_univ, one_smul, sub_self]
    change (∫ z, G x y (K x z) ∂μ) = 0
    calc
      (∫ z, G x y (K x z) ∂μ) = G x y (∫ z, K x z ∂μ) :=
        (G x y).integral_comp_comm hi
      _ = 0 := by rw [hz, map_zero]

end RieszChaos.ProofsB
