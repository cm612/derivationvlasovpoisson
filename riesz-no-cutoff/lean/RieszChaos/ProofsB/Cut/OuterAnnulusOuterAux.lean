module
public import RieszChaos.ProofsB.Cut.OuterKoutCenter

public import RieszChaos.ProofsB.Cut.OuterAnnulusTarget
public import RieszChaos.ProofsB.VarSup.ProcessOuter
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology RieszChaos.Proofs
open scoped ENNReal InnerProductSpace

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 630000 in
theorem cut_outer_annulus_action_smooth {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {a r h s : ℝ} (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T) :
    let P := cut_outer_annulus_primitive T h α χ a r f Φ s
    ContDiff ℝ 1 (Function.uncurry P) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ x y, ‖fderiv ℝ (Function.uncurry P) (x, y)‖ ≤ C := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨cut_outer_annulus_primitive_diff hα hf hΦ hχ ha har hh hs, ?_⟩, ?_⟩
  · have hβc := cut_outer_annulus_continuousOn hα hf hχ ha har
    have hβd : ∀ t ∈ profileTimeInterval T, ∀ w : Phase × Phase,
        DifferentiableAt ℝ (fun q : Phase × Phase => bKernel (cut_annulus_pair α χ a r f) t q.1 q.2) w :=
      fun t ht w => (cut_outer_annulus_hasFDerivAt hα hf hχ ha har ht w).differentiableAt
    have hβpg := cut_outer_annulus_fderiv_continuousOn hα hf hχ ha har
    exact ind_slice_continuous (msh_micTri_fderiv_continuousOn hf.hT hΦ hh hβc hβd hβpg) hs'
  · obtain ⟨M, _, hM⟩ := rk_flow_fderiv_bound hf hΦ
    obtain ⟨M', _, hM'⟩ := indb_flow_back_fderiv_bound hf hΦ
    obtain ⟨C, hC, hbound⟩ := cut_outer_annulus_primitive_fderiv_le hα hf hΦ hχ ha har hh hM hM'
    exact ⟨C, hC, fun x y => hbound s hs' (x, y)⟩

private theorem cut_outer_annulus_center_derivative {μ : Measure Phase} [IsFiniteMeasure μ]
    (P : Phase × Phase → ℝ) (hd : ContDiff ℝ 1 P)
    {C : ℝ} (hg : ∀ x y, ‖fderiv ℝ P (x,y)‖ ≤ C)
    (hi : ∀ x, Integrable (fun y => P (x,y)) μ)
    (hc : ∀ x, (∫ y, P (x,y) ∂μ) = 0) (x w : Phase) :
    (∫ y, fderiv ℝ P (x,y) (w,0) ∂μ) = 0 := by
  let F (t : ℝ) (y : Phase) := P (x + t • w,y)
  let G (t : ℝ) (y : Phase) := fderiv ℝ P (x + t • w,y) (w,0)
  have hGc : Continuous (G 0) :=
    ((hd.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hb (y : Phase) (t : ℝ) : ‖G t y‖ ≤ C * ‖((w,0) : Phase × Phase)‖ :=
    ((fderiv ℝ P (x + t • w,y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _))
  have hder (y : Phase) (t : ℝ) : HasDerivAt (fun r => F r y) (G t y) t := by
    have hline : HasDerivAt (fun r : ℝ => x + r • w) w t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    exact (((hd.differentiable (by norm_num)) (x + t • w,y)).hasFDerivAt).comp_hasDerivAt t
      (hline.prodMk (hasDerivAt_const t y))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) (x₀ := (0 : ℝ)) (s := univ)
    (bound := fun _ => C * ‖((w,0) : Phase × Phase)‖) univ_mem
    (Eventually.of_forall fun t => (hi (x + t • w)).aestronglyMeasurable) (hi _)
    hGc.aestronglyMeasurable (ae_of_all _ fun y t _ => hb y t) (integrable_const _)
    (ae_of_all _ fun y t _ => hder y t)
  have hconst : HasDerivAt (fun t => ∫ y, F t y ∂μ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => hc _)
  simpa only [G, zero_smul, add_zero] using hmain.2.unique hconst

set_option maxHeartbeats 630000 in
/-- The velocity derivative in the first argument of the triangular shell
average retains centring in the second argument. -/
theorem cut_outer_annulus_action_center {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {a r h s : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T)
    (hd : ContDiff ℝ 1 (Function.uncurry (cut_outer_annulus_primitive T h α χ a r f Φ s)))
    {C : ℝ} (hg : ∀ x y, ‖fderiv ℝ (Function.uncurry (cut_outer_annulus_primitive T h α χ a r f Φ s)) (x,y)‖ ≤ C)
    (x : Phase) (v : Pos) :
    ∫ y, cut_outer_annulus_g T h α χ a r f Φ s x y v ∂vlasovMeasure f s = 0 := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hp (t : ℝ) (ht : t ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f t) :=
    hf.isProbabilityMeasure_vlasovMeasure hΦ ht
  let : IsProbabilityMeasure (vlasovMeasure f s) := hp s hs'
  let β := bKernel (cut_annulus_pair α χ a r f)
  obtain ⟨B, _, hB⟩ := cut_outer_annulus_bounded hα hf hχ ha har
  have hfub (z : Phase) := msh_fubini_integrable (β := β) hf.hT hΦ hh
    (cut_outer_annulus_continuousOn hα hf hχ ha har) hB hs' z
  have hi (z : Phase) : Integrable (cut_outer_annulus_primitive T h α χ a r f Φ s z) (vlasovMeasure f s) := by
    unfold cut_outer_annulus_primitive micTriKernel
    simp only [intervalIntegral.integral_of_le hh.le]
    exact (hfub z).integral_prod_left
  have hc (z : Phase) : (∫ y, cut_outer_annulus_primitive T h α χ a r f Φ s z y ∂vlasovMeasure f s) = 0 :=
    mic_tri_centre_first (β := β) hf.hT hΦ hh hp
      (fun t ht w => (cut_outer_annulus_hasFDerivAt hα hf hχ ha har ht w).differentiableAt)
      (fun t ht => cut_outer_annulus_centred hα hf hχ ha har ht) hs' hfub z
  have hdiff : Differentiable ℝ (Function.uncurry (cut_outer_annulus_primitive T h α χ a r f Φ s)) :=
    hd.differentiable (by norm_num)
  simp_rw [cut_outer_annulus_g_eq hdiff]
  exact cut_outer_annulus_center_derivative _ hd hg hi hc x (0,v)

private theorem cut_outer_annulus_data_meas {K : Phase → Phase → Pos}
    {G : Phase → Phase → Pos → ℝ} (hK : Measurable (Function.uncurry K))
    (hG : Measurable (fun p : Phase × Phase × Pos => G p.1 p.2.1 p.2.2)) :
    Measurable (fun p : Phase × Phase × Phase => G p.1 p.2.1 (K p.1 p.2.2)) := by
  have hpair : Measurable (fun p : Phase × Phase × Phase => (p.1, p.2.2)) :=
    measurable_fst.prodMk measurable_snd.snd
  exact hG.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk (hK.comp hpair)))

set_option maxHeartbeats 790000 in
/-- Measurability, boundedness and centring of the three-variable outer kernel. -/
theorem cut_outer_annulus_data {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {a r h s : ℝ}
    (ha : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T) {b : ℝ} (hb : 0 < b) :
    let μ := vlasovMeasure f s
    let m := fun x y z => cut_outer_annulus_g T h α χ a r f Φ s x y (ind_kout α f b s x z)
    (∀ z, Integrable (fun x => ‖ind_kout α f b s x z‖) μ) ∧
      Measurable (fun p : Phase × Phase × Phase => m p.1 p.2.1 p.2.2) ∧
      (∃ M : ℝ, ∀ x y z, |m x y z| ≤ M) ∧
      (∀ x z, ∫ y, m x y z ∂μ = 0) ∧
      (∀ x y, ∫ z, m x y z ∂μ = 0) := by
  intro μ m
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let K := ind_kout α f b s
  let G := cut_outer_annulus_g T h α χ a r f Φ s
  let B := b ^ (-α)
  obtain ⟨hKmeas,hK,hKc⟩ := cut_outer_kout_center (f:=f) (s:=s) hα hb
  obtain ⟨hKi,hKz⟩ := cut_outer_kout_pairing hKmeas hK hKc G
  obtain ⟨hd, C, hC, hdB⟩ := cut_outer_annulus_action_smooth hf hα hχ hΦ ha har hh hs
  have hdiff := hd.differentiable (by norm_num)
  have hGmeas := cut_outer_annulus_g_meas hdiff
  refine ⟨hKi,cut_outer_annulus_data_meas (K:=K) (G:=fun x y v => G x y v) hKmeas hGmeas,
    ⟨C * (B + B), ?_⟩, ?_, hKz⟩
  · intro x y z
    change |G x y (K x z)| ≤ _
    rw [← Real.norm_eq_abs]
    let D := fderiv ℝ (Function.uncurry (cut_outer_annulus_primitive T h α χ a r f Φ s)) (x, y)
    have heq : G x y (K x z) = D ((0, K x z), 0) := cut_outer_annulus_g_eq hdiff x y (K x z)
    have hn : ‖(((0, K x z), 0) : Phase × Phase)‖ = ‖K x z‖ := by
      rw [Prod.norm_def, Prod.norm_def, norm_zero, norm_zero,
        max_eq_right (norm_nonneg _), max_eq_left (norm_nonneg _)]
    rw [heq]
    exact (D.le_opNorm _).trans (by
      rw [hn]
      exact mul_le_mul (hdB x y) (hK x z) (norm_nonneg _) hC)
  · intro x z
    exact cut_outer_annulus_action_center hf hα hχ hΦ ha har hh hs hd hdB x (K x z)

private theorem cut_outer_annulus_projection_bound {μ : Measure Phase} [IsProbabilityMeasure μ]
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

set_option maxHeartbeats 630000 in
theorem cut_outer_annulus_projection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {a r h s : ℝ}
    (ha₀ : 0 < a) (har : a ≤ r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T)
    {b M A C : ℝ} (hM : 0 ≤ M)
    (hq : VarSupUniform (vlasovMeasure f s)
      (fun x y => inner ℝ (velocityScore f s x) (ind_kout α f b s x y)) (ENNReal.ofReal M))
    (hi : ∀ z, Integrable (fun x => ‖ind_kout α f b s x z‖) (vlasovMeasure f s))
    (hb : ∀ x y, |cut_outer_annulus_primitive T h α χ a r f Φ s x y| ≤ C)
    (ha : ∀ y, (∫⁻ x, ENNReal.ofReal (cut_outer_annulus_primitive T h α χ a r f Φ s x y ^ 2) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (A ^ 2)) :
    let μ := vlasovMeasure f s
    let m := fun x y z => cut_outer_annulus_g T h α χ a r f Φ s x y (ind_kout α f b s x z)
    (∫ p : Phase × Phase, inde_q μ m p.1 p.2 ^ 2 ∂μ.prod μ) ≤ (M*A)^2 := by
  intro μ m
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let P := cut_outer_annulus_primitive T h α χ a r f Φ s
  let Q (x z : Phase) := inner ℝ (velocityScore f s x) (ind_kout α f b s x z)
  obtain ⟨hd, D, _, hD⟩ := cut_outer_annulus_action_smooth hf hα hχ hΦ ha₀ har hh hs
  have hP : ContDiff ℝ 1 (Function.uncurry P) := hd
  have hdiff : Differentiable ℝ (Function.uncurry (cut_outer_annulus_primitive T h α χ a r f Φ s)) :=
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
        integral_congr_ae (ae_of_all _ fun x => cut_outer_annulus_g_eq hdiff x y (ind_kout α f b s x z))
      _ = _ := hIBP
  have heq : (fun p : Phase × Phase => (inde_q μ m p.1 p.2)^2) =
      fun p => (kernelComposition μ (transposedKernel P) Q p.1 p.2)^2 := by
    funext p
    rw [he, neg_sq]
  rw [heq]
  exact cut_outer_annulus_projection_bound (μ := μ) (P := P) (Q := Q) hM hP.continuous.measurable hq hb ha

set_option maxHeartbeats 630000 in
theorem cut_outer_annulus_triple {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {a r h s : ℝ} (ha₀ : 0 < a) (har : a ≤ r) (hh : 0 < h)
    (hs : s ∈ Icc (0 : ℝ) T) {b A B : ℝ}
    (ha : ∀ x, (∫⁻ y, ENNReal.ofReal (cut_outer_annulus_sliced_grad T h α χ a r f Φ s x y ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal (A^2))
    (hb : ∀ x, (∫⁻ z, ENNReal.ofReal (‖ind_kout α f b s x z‖ ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal (B^2)) :
    let m := fun x y z => cut_outer_annulus_g T h α χ a r f Φ s x y (ind_kout α f b s x z)
    (∫ x : Fin 3 → Phase, m (x 0) (x 1) (x 2) ^ 2
      ∂(Measure.pi fun _ : Fin 3 => vlasovMeasure f s)) ≤ (A * B)^2 := by
  intro m
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ
    ⟨hs.1, by linarith [hs.2]⟩
  let ν := Measure.pi (fun _ : Fin 3 => μ)
  let G := cut_outer_annulus_sliced_grad T h α χ a r f Φ s
  let K := ind_kout α f b s
  have hd := cut_outer_annulus_primitive_diff hα hf hΦ hχ ha₀ har hh hs
  have hGm : Measurable (Function.uncurry G) := cut_outer_annulus_sliced_meas hd
  have hKm : Measurable (Function.uncurry K) := inddb_ind_kout_meas (f := f) (s := s) α b
  let X (x : Fin 3 → Phase) := m (x 0) (x 1) (x 2)^2
  change (∫ x, X x ∂ν) ≤ (A*B)^2
  by_cases hXi : Integrable X ν
  · have hpoint (x y z : Phase) :
        ENNReal.ofReal (m x y z ^ 2) ≤ ENNReal.ofReal (G x y ^ 2) * ENNReal.ofReal (‖K x z‖ ^ 2) := by
      rw [← ENNReal.ofReal_mul (sq_nonneg _), ← mul_pow]
      apply ENNReal.ofReal_le_ofReal
      rw [← sq_abs (m x y z)]
      exact pow_le_pow_left₀ (abs_nonneg _) (by
        rw [← Real.norm_eq_abs]
        exact cut_outer_annulus_g_le hd x y (K x z)) 2
    have hL : (∫⁻ x, ENNReal.ofReal (X x) ∂ν) ≤ ENNReal.ofReal ((A*B)^2) := by
      rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg A)]
      refine (lintegral_mono (fun x : Fin 3 → Phase => hpoint (x 0) (x 1) (x 2))).trans ?_
      exact indeb_fin3_prod_bound μ (fun x y => ENNReal.ofReal (G x y ^ 2))
        (fun x y => ENNReal.ofReal (‖K x y‖ ^ 2))
        (hGm.pow_const 2).ennreal_ofReal (hKm.norm.pow_const 2).ennreal_ofReal _ _ ha hb
    have hX0 (x : Fin 3 → Phase) : 0 ≤ X x := sq_nonneg _
    rw [← ofReal_integral_eq_lintegral_ofReal hXi (Eventually.of_forall hX0)] at hL
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg (A*B))).mp hL
  · rw [integral_undef hXi]
    exact sq_nonneg _

end RieszChaos.ProofsB
