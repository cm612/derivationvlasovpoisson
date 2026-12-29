module

public import RieszChaos.ProofsB.VarSup.ProcessOuterIBP
public import RieszChaos.ProofsB.VarSup.ProcessOuterSmooth
public import RieszChaos.ProofsB.VarSup.ProcessCompL2
public import RieszChaos.ProofsB.IndEAbsA
public import RieszChaos.ProofsB.IndDbMeas

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal InnerProductSpace

private theorem varSup_outer_projection_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
    {P Q : Phase → Phase → ℝ} {M A C : ℝ} (hM : 0 ≤ M)
    (hp : Measurable (Function.uncurry P))
    (hq : VarSupUniform μ Q (ENNReal.ofReal M))
    (hb : ∀ x y, |P x y| ≤ C)
    (ha : ∀ y, (∫⁻ x, ENNReal.ofReal (P x y ^ 2) ∂μ) ≤ ENNReal.ofReal (A ^ 2)) :
    (∫ p : Phase × Phase, (kernelComposition μ (transposedKernel P) Q p.1 p.2)^2
      ∂μ.prod μ) ≤ (M*A)^2 := by
  let L := transposedKernel P
  have hlm : Measurable (Function.uncurry L) := hp.comp measurable_swap
  have hlp : MemLp (Function.uncurry L) 2 (μ.prod μ) :=
    MemLp.of_bound hlm.aestronglyMeasurable C (Eventually.of_forall fun p => by
      change ‖P p.2 p.1‖ ≤ C
      rw [Real.norm_eq_abs]
      exact hb p.2 p.1)
  have hl2 : (∫ p : Phase × Phase, (L p.1 p.2)^2 ∂μ.prod μ) ≤ A^2 := by
    have hli : Integrable (fun p : Phase × Phase => (L p.1 p.2)^2) (μ.prod μ) := hlp.integrable_sq
    apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg A)).mp
    have hm : Measurable (fun p : Phase × Phase => ENNReal.ofReal (L p.1 p.2 ^ 2)) :=
      (hlm.pow_const 2).ennreal_ofReal
    rw [ofReal_integral_eq_lintegral_ofReal hli (ae_of_all _ fun _ => sq_nonneg _),
      lintegral_prod _ hm.aemeasurable]
    exact (lintegral_mono ha).trans_eq (by simp)
  exact (varSup_process_comp_right_l2 (μ := μ) (P := L) (Q := Q) hM hlm hlp hq).2.trans
    ((mul_le_mul_of_nonneg_left hl2 (sq_nonneg M)).trans_eq (by ring))

/-- The first projection of the outer-force triple kernel is a kernel
composition, whose squared integral is controlled by the shell and Schur bounds. -/
theorem varSup_outer_projection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {r h s : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T)
    {b M A C : ℝ} (hM : 0 ≤ M)
    (hq : VarSupUniform (vlasovMeasure f s)
      (fun x y => inner ℝ (velocityScore f s x) (ind_kout α f b s x y)) (ENNReal.ofReal M))
    (hi : ∀ z, Integrable (fun x => ‖ind_kout α f b s x z‖) (vlasovMeasure f s))
    (hb : ∀ x y, |shlP T h α χ r f Φ s x y| ≤ C)
    (ha : ∀ y, (∫⁻ x, ENNReal.ofReal (shlP T h α χ r f Φ s x y ^ 2) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (A ^ 2)) :
    let μ := vlasovMeasure f s
    let m := fun x y z => ind_g T h α χ r f Φ s x y (ind_kout α f b s x z)
    (∫ p : Phase × Phase, inde_q μ m p.1 p.2 ^ 2 ∂μ.prod μ) ≤ (M*A)^2 := by
  intro μ m
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let P := shlP T h α χ r f Φ s
  let Q (x z : Phase) := inner ℝ (velocityScore f s x) (ind_kout α f b s x z)
  obtain ⟨hd, D, _, hD⟩ := varSup_outer_smooth hf hα hχ hΦ hr hh hs
  have hP : ContDiff ℝ 1 (Function.uncurry P) := hd
  have hdiff : Differentiable ℝ (Function.uncurry (shlP T h α χ r f Φ s)) :=
    hd.differentiable (by norm_num)
  have he (y z : Phase) : inde_q μ m y z = -kernelComposition μ (transposedKernel P) Q y z := by
    let a (u : Pos) := ind_Kout α b (u - position z) -
      ∫ w : Phase, ind_Kout α b (u - position w) ∂μ
    have hconst : Measurable (fun u : Pos => ind_Kout α b (u - position z)) :=
      (inddb_Kout_meas α b).comp (measurable_id.sub_const _)
    have hconv : Measurable (fun u : Pos =>
        ∫ w : Phase, ind_Kout α b (u - position w) ∂μ) :=
      inddb_conv_meas (f := f) (s := s) (inddb_Kout_meas α b)
    have ham : Measurable a := hconst.sub hconv
    have hai : Integrable (fun x : Phase => ‖a x.1‖) (vlasovMeasure f s) := hi z
    have hIBP := varSup_outer_ibp (P := P) (a := a) hf hs' hP
      (C := max C D) (fun x y => (hb x y).trans (le_max_left _ _))
      (fun x y => (hD x y).trans (le_max_right _ _)) ham hai y
    calc
      inde_q μ m y z = ∫ x, fderiv ℝ (Function.uncurry P) (x,y) ((0,a x.1),0) ∂μ :=
        integral_congr_ae (ae_of_all _ fun x => indd_ind_g_eq hdiff x y (ind_kout α f b s x z))
      _ = _ := hIBP
  have heq : (fun p : Phase × Phase => (inde_q μ m p.1 p.2)^2) =
      fun p => (kernelComposition μ (transposedKernel P) Q p.1 p.2)^2 := by
    funext p
    rw [he, neg_sq]
  rw [heq]
  exact varSup_outer_projection_bound (μ := μ) (P := P) (Q := Q) hM hP.continuous.measurable hq hb ha

end RieszChaos.ProofsB
