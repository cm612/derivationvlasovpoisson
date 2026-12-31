module

public import RieszChaos.ProofsB.ZeroSub.Zsp9Ibp
public import RieszChaos.ProofsB.ZeroSub.Zsp9Aux

/-! # zsp_9: velocity integration by parts for the static error (core assembly) -/

@[expose] public section

open MeasureTheory Filter Set Finset
open scoped InnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- Pointwise-in-`y` bound of the integral of `|K(·,y)|` against the one-particle measure. -/
theorem zsp9_K_bound {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hpos : ∀ z, 0 < f t z)
    {lam : ℝ} {cl KR : ℝ≥0∞}
    (hKRb : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ KR)
    (hWl : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-lam)) * g (x - w.1) ∂vlasovMeasure f t ≤
        cl * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hS : ∀ z, ‖velocityScore f t z‖ ≤ Cs * f t z ^ (-lam))
    {Ce : ℝ} (hCe0 : 0 ≤ Ce) (hCe : ∀ x, ‖rieszField α f t x‖ ≤ Ce) (y : Phase) :
    ∫⁻ w, ENNReal.ofReal ‖linearisedKernel α f t w y‖ ∂vlasovMeasure f t ≤
      ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
        ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos))) := by
  have hpt : ∀ w : Phase, ENNReal.ofReal ‖linearisedKernel α f t w y‖ ≤
      ENNReal.ofReal Cs * (ENNReal.ofReal (f t w ^ (-lam)) *
        ENNReal.ofReal (‖rieszKernel α (y.1 - w.1)‖ + Ce)) := by
    intro w
    have hK' : ‖linearisedKernel α f t w y‖ ≤
        Cs * f t w ^ (-lam) * (‖rieszKernel α (y.1 - w.1)‖ + Ce) := by
      have e : linearisedKernel α f t w y = ⟪velocityScore f t w,
          rieszKernel α (w.1 - y.1) - rieszField α f t w.1⟫_ℝ := rfl
      have hn : ‖rieszKernel α (w.1 - y.1)‖ = ‖rieszKernel α (y.1 - w.1)‖ := by
        rw [← pr_norm_riesz_neg α (y.1 - w.1), neg_sub]
      rw [e]
      calc ‖⟪velocityScore f t w, rieszKernel α (w.1 - y.1) - rieszField α f t w.1⟫_ℝ‖
          ≤ ‖velocityScore f t w‖ * ‖rieszKernel α (w.1 - y.1) - rieszField α f t w.1‖ :=
            norm_inner_le_norm _ _
        _ ≤ (Cs * f t w ^ (-lam)) * (‖rieszKernel α (y.1 - w.1)‖ + Ce) := by
            apply mul_le_mul (hS w) _ (norm_nonneg _)
              (mul_nonneg hCs (Real.rpow_nonneg (hpos w).le _))
            refine (norm_sub_le _ _).trans ?_
            rw [hn]
            linarith [hCe w.1]
        _ = Cs * f t w ^ (-lam) * (‖rieszKernel α (y.1 - w.1)‖ + Ce) := rfl
    calc ENNReal.ofReal ‖linearisedKernel α f t w y‖
        ≤ ENNReal.ofReal (Cs * f t w ^ (-lam) * (‖rieszKernel α (y.1 - w.1)‖ + Ce)) :=
          ENNReal.ofReal_le_ofReal hK'
      _ = ENNReal.ofReal Cs * (ENNReal.ofReal (f t w ^ (-lam)) *
          ENNReal.ofReal (‖rieszKernel α (y.1 - w.1)‖ + Ce)) := by
          rw [ENNReal.ofReal_mul (mul_nonneg hCs (Real.rpow_nonneg (hpos w).le _)),
            ENNReal.ofReal_mul hCs]
          ring
  have hg : Measurable (fun u : Pos => ENNReal.ofReal (‖rieszKernel α u‖ + Ce)) :=
    ((pr_rieszKernel_measurable α).norm.add_const Ce).ennreal_ofReal
  have hA : Measurable (fun v : Pos => ENNReal.ofReal (bkA v)) :=
    ((measurable_const.add measurable_norm).pow_const _).ennreal_ofReal
  have hin : ∫⁻ v, ENNReal.ofReal (‖rieszKernel α (y.1 - v)‖ + Ce) * ENNReal.ofReal (bkA v)
      ∂(volume : Measure Pos) ≤
      KR + ENNReal.ofReal Ce * ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos) := by
    have hsplit : ∀ v : Pos, ENNReal.ofReal (‖rieszKernel α (y.1 - v)‖ + Ce) *
        ENNReal.ofReal (bkA v) = ENNReal.ofReal ‖rieszKernel α (y.1 - v)‖ * ENNReal.ofReal (bkA v)
        + ENNReal.ofReal Ce * ENNReal.ofReal (bkA v) := by
      intro v
      rw [ENNReal.ofReal_add (norm_nonneg _) hCe0]
      ring
    rw [lintegral_congr hsplit]
    have hm1 : Measurable (fun v : Pos => ENNReal.ofReal ‖rieszKernel α (y.1 - v)‖ *
        ENNReal.ofReal (bkA v)) :=
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_id)).norm.ennreal_ofReal).mul hA
    rw [lintegral_add_left hm1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact add_le_add (hKRb y.1) le_rfl
  calc ∫⁻ w, ENNReal.ofReal ‖linearisedKernel α f t w y‖ ∂vlasovMeasure f t
      ≤ ∫⁻ w, ENNReal.ofReal Cs * (ENNReal.ofReal (f t w ^ (-lam)) *
          ENNReal.ofReal (‖rieszKernel α (y.1 - w.1)‖ + Ce)) ∂vlasovMeasure f t :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Cs * ∫⁻ w, ENNReal.ofReal (f t w ^ (-lam)) *
          ENNReal.ofReal (‖rieszKernel α (y.1 - w.1)‖ + Ce) ∂vlasovMeasure f t :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal Cs * (cl * ∫⁻ v, ENNReal.ofReal (‖rieszKernel α (y.1 - v)‖ + Ce) *
          ENNReal.ofReal (bkA v) ∂(volume : Measure Pos)) := by
        gcongr
        exact hWl (fun u => ENNReal.ofReal (‖rieszKernel α u‖ + Ce)) hg y.1
    _ ≤ ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
          ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos))) := by
        gcongr

/-- The total `|K|`-mass on the product of the one-particle measure. -/
theorem zsp9_K_prod_lint {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} (hpos : ∀ z, 0 < f t z)
    {lam : ℝ} {cl KR : ℝ≥0∞}
    (hKRb : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ KR)
    (hWl : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-lam)) * g (x - w.1) ∂vlasovMeasure f t ≤
        cl * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hS : ∀ z, ‖velocityScore f t z‖ ≤ Cs * f t z ^ (-lam))
    {Ce : ℝ} (hCe0 : 0 ≤ Ce) (hCe : ∀ x, ‖rieszField α f t x‖ ≤ Ce)
    (hprob : IsProbabilityMeasure (vlasovMeasure f t))
    (hKm : Measurable (fun p : Phase × Phase => linearisedKernel α f t p.1 p.2)) :
    ∫⁻ p, ENNReal.ofReal ‖linearisedKernel α f t p.1 p.2‖
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      ≤ ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
        ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos))) := by
  rw [lintegral_prod_symm _ hKm.norm.ennreal_ofReal.aemeasurable]
  calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal ‖linearisedKernel α f t (x, y).1 (x, y).2‖
          ∂vlasovMeasure f t ∂vlasovMeasure f t
      ≤ ∫⁻ y, ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
          ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos))) ∂vlasovMeasure f t :=
        lintegral_mono fun y => zsp9_K_bound hpos hKRb hWl hCs hS hCe0 hCe y
    _ = _ := by simp

/-- Marginal bound of the Riesz kernel against the one-particle measure at exponent `0`. -/
theorem zsp9_K_marg {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {c0 KR : ℝ≥0∞}
    (hW0 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-(0:ℝ))) * g (x - w.1) ∂vlasovMeasure f t ≤
        c0 * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    (hKRb : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ KR) (x : Pos) :
    ∫⁻ z, ENNReal.ofReal ‖rieszKernel α (x - z.1)‖ ∂vlasovMeasure f t ≤ c0 * KR := by
  have hmain := hW0 (fun u => ENNReal.ofReal ‖rieszKernel α u‖)
    (pr_rieszKernel_measurable α).norm.ennreal_ofReal x
  simp only [neg_zero, Real.rpow_zero, ENNReal.ofReal_one, one_mul] at hmain
  calc _ ≤ _ := hmain
    _ ≤ c0 * KR := by gcongr; exact hKRb x

/-- The Riesz kernel on the product of the one-particle measure is integrable. -/
theorem zsp9_R_prod {α : ℝ} {f : ℝ → Phase → ℝ} {t : ℝ} {c0 KR : ℝ≥0∞}
    (hprob : IsProbabilityMeasure (vlasovMeasure f t)) (hc0 : c0 ≠ ⊤) (hKR : KR ≠ ⊤)
    (hW0 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-(0:ℝ))) * g (x - w.1) ∂vlasovMeasure f t ≤
        c0 * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    (hKRb : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ KR) :
    Integrable (fun p : Phase × Phase => ‖rieszKernel α (p.1.1 - p.2.1)‖)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
  have hm : Measurable (fun p : Phase × Phase => ‖rieszKernel α (p.1.1 - p.2.1)‖) :=
    ((pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))).norm
  refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
    (Filter.Eventually.of_forall fun p => norm_nonneg _)).2 ?_⟩
  rw [lintegral_prod_symm _ hm.ennreal_ofReal.aemeasurable]
  have hin : ∀ y : Phase, ∫⁻ x, ENNReal.ofReal ‖rieszKernel α ((x, y).1.1 - (x, y).2.1)‖
      ∂vlasovMeasure f t ≤ c0 * KR := by
    intro y
    have e : ∀ x : Phase, ‖rieszKernel α ((x, y).1.1 - (x, y).2.1)‖
        = ‖rieszKernel α (y.1 - x.1)‖ := fun x => by
      show ‖rieszKernel α (x.1 - y.1)‖ = _
      rw [← pr_norm_riesz_neg α (y.1 - x.1), neg_sub]
    simp only [e]
    exact zsp9_K_marg hW0 hKRb y.1
  calc ∫⁻ y, ∫⁻ x, ENNReal.ofReal ‖rieszKernel α ((x, y).1.1 - (x, y).2.1)‖
        ∂vlasovMeasure f t ∂vlasovMeasure f t
      ≤ ∫⁻ y, c0 * KR ∂vlasovMeasure f t := lintegral_mono hin
    _ < ⊤ := by
        simp only [lintegral_const, measure_univ, mul_one]
        exact (ENNReal.mul_ne_top hc0 hKR).lt_top

/-- **Core of zsp_9.** The eight conclusions of `ZspStaticIbp` for one level `N` and one time `s`,
with the constants of the weights, the field and the score. -/
theorem zsp9_core {α : ℝ} (hα : IsRieszExponent α) {f : ℝ → Phase → ℝ} {t : ℝ}
    (hd : ContDiff ℝ 1 (f t)) (hpos : ∀ z, 0 < f t z)
    (hfi : Integrable (f t) (volume : Measure Phase))
    (hprob : IsProbabilityMeasure (vlasovMeasure f t))
    {lam : ℝ} (hl0 : 0 < lam) (hl1 : lam < 1) {c0 cl KR : ℝ≥0∞} (hc0 : c0 ≠ ⊤) (hcl : cl ≠ ⊤)
    (hKR : KR ≠ ⊤)
    (hKRb : ∀ x : Pos, ∫⁻ y, ENNReal.ofReal ‖rieszKernel α (x - y)‖ * ENNReal.ofReal (bkA y)
      ∂(volume : Measure Pos) ≤ KR)
    (hW0 : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-(0:ℝ))) * g (x - w.1) ∂vlasovMeasure f t ≤
        c0 * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    (hWl : ∀ g : Pos → ℝ≥0∞, Measurable g → ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (f t w ^ (-lam)) * g (x - w.1) ∂vlasovMeasure f t ≤
        cl * ∫⁻ y, g (x - y) * ENNReal.ofReal (bkA y) ∂(volume : Measure Pos))
    {Cs : ℝ} (hCs : 0 ≤ Cs) (hS : ∀ z, ‖velocityScore f t z‖ ≤ Cs * f t z ^ (-lam))
    {Ce : ℝ} (hCe0 : 0 ≤ Ce) (hCe : ∀ x, ‖rieszField α f t x‖ ≤ Ce)
    (hψm : Measurable (fun z => velocityScore f t z))
    (hEm : Measurable (rieszField α f t))
    {Q : Phase → Phase → ℝ} {W : ℝ} (hW : 0 ≤ W)
    (hsymm : ∀ z z' : Phase, Q z z' = Q z' z)
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    (hb : ∀ z z' : Phase, |Q z z'| ≤ W ∧ ‖beG Q z z'‖ ≤ W)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f t) = 0)
    {M : ℝ} (hM : M = (ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
        ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos)))).toReal) :
    (∀ x : Phase, ∫ y, beG Q x y ∂(vlasovMeasure f t) = 0) ∧
    Integrable (fun q : Phase × Phase => Q q.1 q.2 * linearisedKernel α f t q.1 q.2)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) ∧
    (∫ q : Phase × Phase, inner ℝ (beG Q q.1 q.2) (rieszKernel α (q.1.1 - q.2.1))
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      = -∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t))) ∧
    (∀ z z' : Phase, ∫ w, inner ℝ (beG Q w z)
        (rieszKernel α (w.1 - z'.1) - rieszField α f t w.1) ∂(vlasovMeasure f t)
      = -∫ w, Q z w * linearisedKernel α f t w z' ∂(vlasovMeasure f t)) ∧
    (∀ x : Phase, ∫ y, ∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t)
        ∂(vlasovMeasure f t) = 0) ∧
    (∀ y : Phase, ∫ x, ∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t)
        ∂(vlasovMeasure f t) = 0) ∧
    (∀ x y : Phase, |∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t)|
        ≤ M * W) ∧
    |∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2
        ∂((vlasovMeasure f t).prod (vlasovMeasure f t))| ≤ M * W := by
  subst hM
  haveI := hprob
  have hKm : Measurable (fun p : Phase × Phase => linearisedKernel α f t p.1 p.2) :=
    (hψm.comp measurable_fst).inner
      (((pr_rieszKernel_measurable α).comp ((measurable_fst.comp measurable_fst).sub
        (measurable_fst.comp measurable_snd))).sub (hEm.comp (measurable_fst.comp measurable_fst)))
  have hbeGm : Measurable (fun p : Phase × Phase => beG Q p.1 p.2) := be_beG_measurable hQ
  have hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hKP := zsp9_K_prod_lint hpos hKRb hWl hCs hS hCe0 hCe hprob hKm
  set BB : ℝ≥0∞ := ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
    ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos))) with hBBdef
  have hBB : BB ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top hcl
    (ENNReal.add_ne_top.2 ⟨hKR, ENNReal.mul_ne_top ENNReal.ofReal_ne_top bkA_integral_lt_top.ne⟩))
  have hIKn : Integrable (fun p : Phase × Phase => ‖linearisedKernel α f t p.1 p.2‖)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
    (be_integral_le_of_lintegral (fun p => norm_nonneg _) hKm.norm.aestronglyMeasurable hBB
      hKP).1
  have hQK : Integrable (fun q : Phase × Phase => Q q.1 q.2 * linearisedKernel α f t q.1 q.2)
      ((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
    Integrable.mono' (hIKn.const_mul W) (hQc.measurable.mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb p.1 p.2).1 (norm_nonneg _))
  -- the centring
  have c1 : ∀ x : Phase, ∫ y, beG Q x y ∂(vlasovMeasure f t) = 0 := fun x =>
    zsp9_beG_cent hQ (fun z z' => (hb z z').1) (fun z z' => (hb z z').2) hcent x
  -- the Riesz-kernel integrability
  have hRm : Measurable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2)
      (rieszKernel α (p.1.1 - p.2.1))) :=
    hbeGm.inner ((pr_rieszKernel_measurable α).comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd)))
  have hAm : Measurable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2)
      (rieszKernel α (p.1.1 - p.2.1) - rieszField α f t p.1.1)) :=
    hbeGm.inner (((pr_rieszKernel_measurable α).comp ((measurable_fst.comp measurable_fst).sub
      (measurable_fst.comp measurable_snd))).sub (hEm.comp (measurable_fst.comp measurable_fst)))
  have hBm : Measurable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2)
      (rieszField α f t p.1.1)) :=
    hbeGm.inner (hEm.comp (measurable_fst.comp measurable_fst))
  have hRint := zsp9_R_prod hprob hc0 hKR hW0 hKRb
  have hAint : Integrable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2)
      (rieszKernel α (p.1.1 - p.2.1) - rieszField α f t p.1.1)) ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    refine Integrable.mono' ((hRint.add (integrable_const Ce)).const_mul W) hAm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hb p.1 p.2).2 ((norm_sub_le _ _).trans (add_le_add le_rfl (hCe p.1.1)))
      (norm_nonneg _) hW
  have hBint : Integrable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2)
      (rieszField α f t p.1.1)) ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    refine Integrable.mono' (integrable_const (W * Ce)) hBm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    refine (norm_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hb p.1 p.2).2 (hCe p.1.1) (norm_nonneg _) hW
  have hm : Measurable (f t) := hd.continuous.measurable
  have hc : Continuous (f t) := hd.continuous
  have hKyM : ∀ y : Phase, Measurable (fun w : Phase => linearisedKernel α f t w y) := fun y =>
    (hψm.inner (((pr_rieszKernel_measurable α).comp (measurable_fst.sub measurable_const)).sub
      (hEm.comp measurable_fst)))
  have hQx : ∀ x : Phase, Measurable (fun w : Phase => Q x w) := fun x =>
    (hQ.continuous.comp (continuous_const.prodMk continuous_id)).measurable
  have hQc' : Measurable (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous.measurable
  have hbs : ∀ x : Phase, Integrable (fun y : Phase => beG Q x y) (vlasovMeasure f t) := fun x =>
    Integrable.mono' (integrable_const W)
      (hbeGm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun y => (hb x y).2)
  have hB0 : ∀ x : Phase, ∫ y, inner ℝ (beG Q x y) (rieszField α f t x.1) ∂(vlasovMeasure f t) = 0 := by
    intro x
    have h1 : ∀ y : Phase, inner ℝ (beG Q x y) (rieszField α f t x.1)
        = inner ℝ (rieszField α f t x.1) (beG Q x y) := fun y => real_inner_comm _ _
    simp only [h1]
    rw [integral_inner (hbs x), c1 x, inner_zero_right]
  have hPB : ∫ q : Phase × Phase, inner ℝ (beG Q q.1 q.2) (rieszField α f t q.1.1) ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) = 0 := by
    rw [integral_prod _ hBint]
    simp only [hB0, integral_zero]
  have hb1 : ∀ b : Phase, ∫ x : Phase, inner ℝ (beG Q x b)
      (rieszKernel α (x.1 - b.1) - rieszField α f t x.1) ∂(vlasovMeasure f t)
      = -∫ x : Phase, Q x b * linearisedKernel α f t x b ∂(vlasovMeasure f t) := by
    intro b
    have hqC : ContDiff ℝ 1 (fun w : Phase => Q w b) := hQ.comp (contDiff_id.prodMk contDiff_const)
    exact zsp9_pair_ibp hα hd hpos hfi hl0 hl1 hc0 hcl hW0 hWl hCs hS hEm hCe0 hCe hqC hW
      (fun z => (hb z b).1) (fun z => (hb z b).2) b.1
  have hPA : ∫ q : Phase × Phase, inner ℝ (beG Q q.1 q.2)
      (rieszKernel α (q.1.1 - q.2.1) - rieszField α f t q.1.1) ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      = -∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    rw [integral_prod_symm _ hAint, integral_prod_symm _ hQK, ← integral_neg]
    exact integral_congr_ae (Filter.Eventually.of_forall hb1)
  have hsplit : ∀ q : Phase × Phase, inner ℝ (beG Q q.1 q.2) (rieszKernel α (q.1.1 - q.2.1))
      = inner ℝ (beG Q q.1 q.2) (rieszKernel α (q.1.1 - q.2.1) - rieszField α f t q.1.1)
        + inner ℝ (beG Q q.1 q.2) (rieszField α f t q.1.1) := fun q => by
    rw [← inner_add_right, sub_add_cancel]
  have hC3 : ∫ q : Phase × Phase, inner ℝ (beG Q q.1 q.2) (rieszKernel α (q.1.1 - q.2.1)) ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      = -∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsplit), integral_add hAint hBint, hPA,
      hPB, add_zero]
  have hC4 : ∀ z z' : Phase, ∫ w, inner ℝ (beG Q w z)
      (rieszKernel α (w.1 - z'.1) - rieszField α f t w.1) ∂(vlasovMeasure f t)
      = -∫ w, Q z w * linearisedKernel α f t w z' ∂(vlasovMeasure f t) := by
    intro z z'
    have hqC : ContDiff ℝ 1 (fun w : Phase => Q w z) := hQ.comp (contDiff_id.prodMk contDiff_const)
    have h := zsp9_pair_ibp hα hd hpos hfi hl0 hl1 hc0 hcl hW0 hWl hCs hS hEm hCe0 hCe hqC hW
      (fun w => (hb w z).1) (fun w => (hb w z).2) z'.1
    have e : ∫ w, Q z w * linearisedKernel α f t w z' ∂(vlasovMeasure f t)
        = ∫ w, Q w z * linearisedKernel α f t w z' ∂(vlasovMeasure f t) :=
      integral_congr_ae (Filter.Eventually.of_forall fun w =>
        congrArg (fun a => a * linearisedKernel α f t w z') (hsymm z w))
    rw [e]
    exact h
  have hK0 : ∀ w : Phase, ∫ y, linearisedKernel α f t w y ∂(vlasovMeasure f t) = 0 := by
    intro w
    have hint : ∀ x : Pos, Integrable (fun z : Phase => rieszKernel α (x - z.1)) (vlasovMeasure f t) :=
      fun x => zsp9_integrable_K hm hpos hc0 hW0 hKR hKRb x
    have hI : Integrable (fun y : Phase => rieszKernel α (w.1 - y.1) - rieszField α f t w.1) (vlasovMeasure f t) :=
      (hint w.1).sub (integrable_const _)
    have e1 : ∫ y : Phase, (rieszKernel α (w.1 - y.1) - rieszField α f t w.1) ∂(vlasovMeasure f t) = 0 := by
      rw [integral_sub (hint w.1) (integrable_const _), integral_const,
        zsp9_E_eq hc hpos hint w.1]
      simp
    show ∫ y : Phase, inner ℝ (velocityScore f t w)
      (rieszKernel α (w.1 - y.1) - rieszField α f t w.1) ∂(vlasovMeasure f t) = 0
    rw [integral_inner hI, e1, inner_zero_right]
  have hQ0 : ∀ w : Phase, ∫ x, Q x w ∂(vlasovMeasure f t) = 0 := fun w => by
    rw [show (fun x => Q x w) = (fun x => Q w x) from funext fun x => hsymm x w]
    exact hcent w
  have hXi : ∀ x : Phase, Integrable (fun p : Phase × Phase =>
      Q x p.1 * linearisedKernel α f t p.1 p.2) ((vlasovMeasure f t).prod (vlasovMeasure f t)) := fun x =>
    Integrable.mono' (hIKn.const_mul W) (((hQx x).comp measurable_fst).mul hKm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb x p.1).1 (norm_nonneg _))
  have hC5 : ∀ x : Phase, ∫ y, ∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t) ∂(vlasovMeasure f t) = 0 := by
    intro x
    have hs := integral_integral_swap (μ := (vlasovMeasure f t)) (ν := (vlasovMeasure f t))
      (f := fun a b => Q x b * linearisedKernel α f t b a) (hXi x).swap
    rw [hs]
    simp only [integral_const_mul, hK0, mul_zero, integral_zero]
  have hGb : ∀ y : Phase, Integrable (fun w => ‖linearisedKernel α f t w y‖) (vlasovMeasure f t) ∧
      ∫ w, ‖linearisedKernel α f t w y‖ ∂(vlasovMeasure f t) ≤ BB.toReal := fun y =>
    be_integral_le_of_lintegral (μ := (vlasovMeasure f t)) (G := fun w => ‖linearisedKernel α f t w y‖)
      (fun _ => norm_nonneg _) (hKyM y).norm.aestronglyMeasurable hBB
      (zsp9_K_bound hpos hKRb hWl hCs hS hCe0 hCe y)
  have hY6 : ∀ y : Phase, Integrable (fun p : Phase × Phase =>
      Q p.1 p.2 * linearisedKernel α f t p.2 y) ((vlasovMeasure f t).prod (vlasovMeasure f t)) := fun y =>
    Integrable.mono' ((hGb y).1.comp_snd (vlasovMeasure f t) |>.const_mul W)
      (hQc'.mul ((hKyM y).comp measurable_snd)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => by
        rw [norm_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right (hb p.1 p.2).1 (norm_nonneg _))
  have hC6 : ∀ y : Phase, ∫ x, ∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t) ∂(vlasovMeasure f t) = 0 := by
    intro y
    have hs := integral_integral_swap (μ := (vlasovMeasure f t)) (ν := (vlasovMeasure f t))
      (f := fun a b => Q a b * linearisedKernel α f t b y) (hY6 y)
    rw [hs]
    simp only [integral_mul_const, hQ0, zero_mul, integral_zero]
  have hbd7 : ∀ x y : Phase, |∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t)| ≤ BB.toReal * W := by
    intro x y
    have h1 : ‖∫ w, Q x w * linearisedKernel α f t w y ∂(vlasovMeasure f t)‖
        ≤ ∫ w, W * ‖linearisedKernel α f t w y‖ ∂(vlasovMeasure f t) :=
      norm_integral_le_of_norm_le ((hGb y).1.const_mul W)
        (Filter.Eventually.of_forall fun w => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hb x w).1 (norm_nonneg _))
    rw [integral_const_mul, Real.norm_eq_abs] at h1
    calc _ ≤ W * ∫ w, ‖linearisedKernel α f t w y‖ ∂(vlasovMeasure f t) := h1
      _ ≤ W * BB.toReal := mul_le_mul_of_nonneg_left (hGb y).2 hW
      _ = BB.toReal * W := mul_comm _ _
  have hIKb := be_integral_le_of_lintegral (fun p : Phase × Phase => norm_nonneg _)
    hKm.norm.aestronglyMeasurable hBB hKP
  have hbd8 : |∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t))|
      ≤ BB.toReal * W := by
    have h1 : ‖∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f t p.1 p.2 ∂((vlasovMeasure f t).prod (vlasovMeasure f t))‖
        ≤ ∫ p : Phase × Phase, W * ‖linearisedKernel α f t p.1 p.2‖ ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) :=
      norm_integral_le_of_norm_le (hIKn.const_mul W)
        (Filter.Eventually.of_forall fun p => by
          rw [norm_mul, Real.norm_eq_abs]
          exact mul_le_mul_of_nonneg_right (hb p.1 p.2).1 (norm_nonneg _))
    rw [integral_const_mul, Real.norm_eq_abs] at h1
    calc _ ≤ W * ∫ p : Phase × Phase, ‖linearisedKernel α f t p.1 p.2‖ ∂((vlasovMeasure f t).prod (vlasovMeasure f t)) := h1
      _ ≤ W * BB.toReal := mul_le_mul_of_nonneg_left hIKb.2 hW
      _ = BB.toReal * W := mul_comm _ _
  exact ⟨c1, hQK, hC3, hC4, hC5, hC6, hbd7, hbd8⟩

end RieszChaos.ProofsB
