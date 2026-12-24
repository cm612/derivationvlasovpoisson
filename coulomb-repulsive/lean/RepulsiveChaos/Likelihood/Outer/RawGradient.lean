module

public import RepulsiveChaos.Likelihood.Outer.VisitRows
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! A05: velocity derivative of the uncentered middle integrand. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

/-- The spatial score is continuously differentiable with a global bound on
its derivative and its value, on each padded reference time. -/
theorem outer_score_spatial_bounds {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad) :
    ContDiff ℝ 1 (score f s) ∧
    (∀ z, ‖score f s z‖ ≤ C) ∧
    (∀ z, ‖fderiv ℝ (score f s) z‖ ≤ C) ∧
    (∀ z z', ‖score f s z-score f s z'‖ ≤
      2*C*min 1 (‖z.1-z'.1‖+‖z.2-z'.2‖)) := by
  have hsm : ContDiff ℝ 1 (score f s) := by
    have h : ContDiffOn ℝ 1 (fun p : ℝ × Phase => score f p.1 p.2)
        (paddedWindow T pad ×ˢ (univ : Set Phase)) := (outer_score_smooth hf).of_le (by norm_num)
    exact h.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun z => ⟨hs,mem_univ z⟩)
  have h0 (z : Phase) : ‖score f s z‖ ≤ C := by
    have hh := hf.field_score_derivatives s hs z 0 (by norm_num)
    simp only [norm_iteratedFDeriv_zero] at hh
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  have h1 (z : Phase) : ‖fderiv ℝ (score f s) z‖ ≤ C := by
    have hh := hf.field_score_derivatives s hs z 1 (by norm_num)
    simp only [norm_iteratedFDeriv_one] at hh
    exact (le_add_of_nonneg_left (norm_nonneg _)).trans hh
  refine ⟨hsm,h0,h1,?_⟩
  intro z z'
  have hC : 0 ≤ C := hf.C_pos.le
  have hA : ‖score f s z-score f s z'‖ ≤ 2*C :=
    (norm_sub_le _ _).trans (by linarith [h0 z,h0 z'])
  have hB := (convex_univ : Convex ℝ (univ : Set Phase)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hsm.differentiable one_ne_zero z) (fun z _ => h1 z) (mem_univ z') (mem_univ z)
  have hB' : ‖score f s z-score f s z'‖ ≤ C*(‖z.1-z'.1‖+‖z.2-z'.2‖) := by
    refine hB.trans (mul_le_mul_of_nonneg_left ?_ hC)
    rw [Prod.norm_def,Prod.sub_def]
    exact max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _))
  by_cases hh : ‖z.1-z'.1‖+‖z.2-z'.2‖ ≤ 1
  · rw [min_eq_right hh]
    nlinarith [mul_nonneg hC (show 0 ≤ ‖z.1-z'.1‖+‖z.2-z'.2‖ by positivity)]
  · rw [min_eq_left (le_of_not_ge hh),mul_one]
    exact hA

/-- Product rule with the operator norm, for a real scalar inner product. -/
theorem outer_fderiv_inner_le {F G : Pos → Pos} {v : Pos}
    (hF : DifferentiableAt ℝ F v) (hG : DifferentiableAt ℝ G v) :
    ‖fderiv ℝ (fun w => inner ℝ (F w) (G w)) v‖ ≤
      ‖fderiv ℝ F v‖*‖G v‖ + ‖F v‖*‖fderiv ℝ G v‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [fderiv_inner_apply ℝ hF hG,Real.norm_eq_abs]
  calc _ ≤ |inner ℝ (F v) (fderiv ℝ G v w)| + |inner ℝ (fderiv ℝ F v w) (G v)| := abs_add_le _ _
    _ ≤ ‖F v‖*‖fderiv ℝ G v w‖ + ‖fderiv ℝ F v w‖*‖G v‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖F v‖*(‖fderiv ℝ G v‖*‖w‖) + (‖fderiv ℝ F v‖*‖w‖)*‖G v‖ :=
      add_le_add (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
    _ = _ := by ring

/-- Raw derivative in the initial velocity: the derivative of the score has
no time loss, whereas differentiating the relative position contributes u.
The score difference is retained as a localized co-moving weight. -/
theorem outer_raw_velocity_bound {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {s : ℝ} (hs : s ∈ paddedWindow T pad)
    {K : Pos → Pos} (hK : Differentiable ℝ K) (Φ : Phase → Phase)
    (hΦ : Differentiable ℝ Φ)
    {L u : ℝ} (hL : 0 ≤ L) (hu : 0 ≤ u)
    (hD : ∀ x v, ‖fderiv ℝ (fun w : Pos => Φ (x,w)) v‖ ≤ L)
    (hX : ∀ x v, ‖fderiv ℝ (fun w : Pos => (Φ (x,w)).1) v‖ ≤ u*L)
    (z z' : Phase) :
    let a := Φ z
    let b := Φ z'
    let d := a.1-b.1
    let m := min 1 (‖d‖+‖a.2-b.2‖)
    ‖fderiv ℝ (fun w : Pos => pairScore f K s (Φ (z.1,w)) b) z.2‖ ≤
      C*L*‖K d‖ + 2*C*m*(‖fderiv ℝ K d‖*(u*L)) := by
  dsimp only
  let a := Φ z
  let b := Φ z'
  let d := a.1-b.1
  let m := min 1 (‖d‖+‖a.2-b.2‖)
  let A : Pos → Phase := fun w => Φ (z.1,w)
  let X : Pos → Pos := fun w => (A w).1-b.1
  let S : Pos → Pos := fun w => score f s (A w)-score f s b
  let W : Pos → Pos := fun w => K (X w)
  have hS0 := outer_score_spatial_bounds hf hs
  have hAd : DifferentiableAt ℝ A z.2 :=
    (hΦ (z.1,z.2)).comp _ (hasFDerivAt_prodMk_right z.1 z.2).differentiableAt
  have hXd : DifferentiableAt ℝ X z.2 := hAd.fst.sub_const _
  have hSd : DifferentiableAt ℝ S z.2 :=
    ((hS0.1.differentiable one_ne_zero (A z.2)).comp _ hAd).sub_const _
  have hWd : DifferentiableAt ℝ W z.2 := (hK _).comp _ hXd
  have hDS : ‖fderiv ℝ S z.2‖ ≤ C*L := by
    unfold S
    rw [fderiv_sub_const]
    change ‖fderiv ℝ (score f s ∘ A) z.2‖ ≤ _
    rw [fderiv_comp _ (hS0.1.differentiable one_ne_zero _) hAd]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (hS0.2.2.1 _) (hD _ _) (norm_nonneg _) hf.C_pos.le)
  have hDW : ‖fderiv ℝ W z.2‖ ≤ ‖fderiv ℝ K d‖*(u*L) := by
    change ‖fderiv ℝ (K ∘ X) z.2‖ ≤ _
    rw [fderiv_comp _ (hK _) hXd]
    have hh : ‖fderiv ℝ X z.2‖ ≤ u*L := by
      unfold X
      rw [fderiv_sub_const]
      exact hX _ _
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  have he : ‖S z.2‖ ≤ 2*C*m := hS0.2.2.2 a b
  have hm : 0 ≤ 2*C*m := (norm_nonneg _).trans he
  change ‖fderiv ℝ (fun w => inner ℝ (S w) (W w)) z.2‖ ≤ _
  calc _ ≤ ‖fderiv ℝ S z.2‖*‖W z.2‖+‖S z.2‖*‖fderiv ℝ W z.2‖ :=
      outer_fderiv_inner_le hSd hWd
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right hDS (norm_nonneg _))
      (mul_le_mul he hDW (norm_nonneg _) hm)

/-- Joint spatial differentiability of a raw flowed score for all times in
a compact averaging window. -/
theorem outer_raw_integrand_C1_on {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    (t τ : ℝ) (I : Set ℝ) (htimeI : ∀ u ∈ I, t+u ∈ paddedWindow T pad) :
    ContDiffOn ℝ 1 (fun p : (Phase × Phase) × ℝ =>
      (1-p.2/τ)* pairScore f K (t+p.2) (ψ (t+p.2) t p.1.1) (ψ (t+p.2) t p.1.2))
      (univ ×ˢ I) := by
  let S : Set ((Phase × Phase) × ℝ) := univ ×ˢ I
  let a : (Phase × Phase) × ℝ → Phase := fun p => ψ (t+p.2) t p.1.1
  let b : (Phase × Phase) × ℝ → Phase := fun p => ψ (t+p.2) t p.1.2
  have ha : ContDiff ℝ 1 a :=
    hψC.comp ((contDiff_const.add contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_fst.comp contDiff_fst)))
  have hb : ContDiff ℝ 1 b :=
    hψC.comp ((contDiff_const.add contDiff_snd).prodMk
      (contDiff_const.prodMk (contDiff_snd.comp contDiff_fst)))
  have hsc : ContDiffOn ℝ 1 (fun p : ℝ × Phase => score f p.1 p.2)
      (paddedWindow T pad ×ˢ (univ : Set Phase)) := (outer_score_smooth hf).of_le (by norm_num)
  have htime (p : (Phase × Phase) × ℝ) (hp : p ∈ S) : t+p.2 ∈ paddedWindow T pad :=
    htimeI _ hp.2
  have hsa : ContDiffOn ℝ 1 (fun p => score f (t+p.2) (a p)) S :=
    hsc.comp (((contDiff_const.add contDiff_snd).prodMk ha).contDiffOn)
      (fun p hp => ⟨htime p hp,mem_univ _⟩)
  have hsb : ContDiffOn ℝ 1 (fun p => score f (t+p.2) (b p)) S :=
    hsc.comp (((contDiff_const.add contDiff_snd).prodMk hb).contDiffOn)
      (fun p hp => ⟨htime p hp,mem_univ _⟩)
  have hKab : ContDiff ℝ 1 (fun p => K ((a p).1-(b p).1)) :=
    hK.comp ((contDiff_fst.comp ha).sub (contDiff_fst.comp hb))
  exact (contDiff_const.sub (contDiff_snd.div_const τ)).contDiffOn.mul
    ((hsa.sub hsb).inner ℝ hKab.contDiffOn)

end RepulsiveChaos
