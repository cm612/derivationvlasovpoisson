module

public import RieszChaos.Proofs.BeApplyCent

/-!
# Products, pairing and composition identities for the static error (steps C2–C5)

Integrability of the kernels on `μ ⊗ μ`, the pairing identity `hI1`, the two centring identities
for the composition kernel `QT`, and the uniform bounds on `QT` and `P0`.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal

namespace RieszChaos.Proofs

section Products

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The Riesz kernel is integrable on `μ ⊗ μ`. -/
theorem be_K_prod_int (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) :
    Integrable (fun p : Phase × Phase => rieszKernel α (p.1.1 - p.2.1))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  haveI := be_prob_vlasov h hs
  obtain ⟨CK, hCK, hrow⟩ := be_full_row h hα
  exact be_integrable_prod_of_row (G := fun x y : Phase => rieszKernel α (x.1 - y.1))
    ((pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd)))
    hCK (fun x => hrow s hs x.1)

/-- Uniform bound of the `L¹(μ ⊗ μ)` norm of the Riesz kernel. -/
theorem be_K_prod_norm_bound (h : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ Kr : ℝ, 0 ≤ Kr ∧ ∀ s ∈ profileTimeInterval T,
      ∫ p : Phase × Phase, ‖rieszKernel α (p.1.1 - p.2.1)‖
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Kr := by
  obtain ⟨CK, hCK, hrow⟩ := be_full_row h hα
  refine ⟨CK.toReal, ENNReal.toReal_nonneg, fun s hs => ?_⟩
  haveI := be_prob_vlasov h hs
  have hrowR : ∀ x : Pos, ∫ y : Phase, ‖rieszKernel α (x - y.1)‖ ∂(vlasovMeasure f s)
      ≤ CK.toReal := fun x =>
    (be_integral_le_of_lintegral (fun y => norm_nonneg _)
      (((pr_rieszKernel_measurable α).comp (measurable_const.sub measurable_fst)).norm
        ).aestronglyMeasurable hCK (hrow s hs x)).2
  have hI := (be_K_prod_int h hα hs).norm
  rw [integral_prod (fun p : Phase × Phase => ‖rieszKernel α (p.1.1 - p.2.1)‖) hI]
  calc ∫ x : Phase, ∫ y : Phase, ‖rieszKernel α (x.1 - y.1)‖ ∂(vlasovMeasure f s)
        ∂(vlasovMeasure f s)
      ≤ ∫ _x : Phase, CK.toReal ∂(vlasovMeasure f s) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun x => integral_nonneg fun y =>
          norm_nonneg _) (integrable_const _) (Filter.Eventually.of_forall fun x => hrowR x.1)
    _ = CK.toReal := by simp

/-- Integrability on `μ ⊗ μ` of a function dominated by `M (|K| + Ce)`. -/
theorem be_prod_int_of_bound {g : Phase × Phase → ℝ} (h : BaseProfile α T f)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T) {M Ce : ℝ}
    (hgm : Measurable g) (hb : ∀ p : Phase × Phase,
      ‖g p‖ ≤ M * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce)) :
    Integrable g ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  haveI := be_prob_vlasov h hs
  exact (((be_K_prod_int h hα hs).norm.add (integrable_const Ce)).const_mul M).mono'
    hgm.aestronglyMeasurable (Filter.Eventually.of_forall hb)

/-- Measurability of `Q · T` on `Phase × Phase`. -/
theorem be_QT_meas {Q : Phase → Phase → ℝ} (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2))
    {s : ℝ} (h : BaseProfile α T f) (hs : s ∈ profileTimeInterval T) :
    Measurable (fun p : Phase × Phase => Q p.1 p.2 * linearisedKernel α f s p.1 p.2) :=
  hQ.continuous.measurable.mul (pr_linK_measurable h hs)

/-- The product `Q(z,z') T(z,z')` is integrable on `μ ⊗ μ`. -/
theorem be_QT_prod_int (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C B Ce : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hC0 : 0 ≤ C) (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B)
    (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce) :
    Integrable (fun p : Phase × Phase => Q p.1 p.2 * linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  refine be_prod_int_of_bound (M := C * B) (Ce := Ce) h hα hs (be_QT_meas hQ h hs) ?_
  intro p
  rw [norm_mul, Real.norm_eq_abs]
  calc |Q p.1 p.2| * ‖linearisedKernel α f s p.1 p.2‖
      ≤ C * (B * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce)) :=
        mul_le_mul (hQb _ _) (be_T_bound h hs hB hCe p.1 p.2) (norm_nonneg _) hC0
    _ = C * B * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce) := by ring

end Products

section Identities

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The velocity gradient kernel is integrable in its second point. -/
theorem be_beG_int (h : BaseProfile α T f) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    {Q : Phase → Phase → ℝ} (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C) (x : Phase) :
    Integrable (fun y : Phase => beG Q x y) (vlasovMeasure f s) := by
  haveI := be_prob_vlasov h hs
  exact Integrable.mono' (integrable_const C)
    ((be_beG_measurable hQ).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => hQg x y)

/-- **C2, the pairing identity `hI1`.** `∫∫ ⟪∇_vQ, K(x - x')⟫ dμ dμ = -∫∫ Q·T dμ dμ`. -/
theorem be_hI1 (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hQg : ∀ z z' : Phase, ‖beG Q z z'‖ ≤ C)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0) :
    ∫ p : Phase × Phase, inner ℝ (beG Q p.1 p.2) (rieszKernel α (p.1.1 - p.2.1))
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      = -∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
  haveI := be_prob_vlasov h hs
  obtain ⟨Ce, hCe0, hCe⟩ := pr_field_bounded h.toC2
  obtain ⟨B, hB0, hB⟩ := pr_score_bound h.toC2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hQb 0 0)
  have hgm : Measurable (fun p : Phase × Phase => beG Q p.1 p.2) := be_beG_measurable hQ
  have hEm : Measurable (fun p : Phase × Phase => rieszField α f s p.1.1) :=
    (pr_field_measurable h hs).comp (measurable_fst.comp measurable_fst)
  have hKm : Measurable (fun p : Phase × Phase => rieszKernel α (p.1.1 - p.2.1)) :=
    (pr_rieszKernel_measurable α).comp
      ((measurable_fst.comp measurable_fst).sub (measurable_fst.comp measurable_snd))
  -- the field part: `⟪∇_vQ, E⟫` is bounded
  have hG2 : Integrable (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2) (rieszField α f s p.1.1))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine Integrable.mono' (integrable_const (C * Ce)) (hgm.inner hEm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    exact (norm_inner_le_norm _ _).trans
      (mul_le_mul (hQg _ _) (hCe s hs p.1.1) (norm_nonneg _) hC0)
  -- the short-field part `⟪∇_vQ, K - E⟫`
  have hG1 : Integrable (fun p : Phase × Phase =>
      inner ℝ (beG Q p.1 p.2) (rieszKernel α (p.1.1 - p.2.1) - rieszField α f s p.1.1))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine be_prod_int_of_bound (M := C) (Ce := Ce) h hα hs (hgm.inner (hKm.sub hEm))
      (fun p => ?_)
    refine (norm_inner_le_norm _ _).trans (mul_le_mul (hQg _ _) ?_ (norm_nonneg _) hC0)
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hCe s hs p.1.1))
  -- the field part vanishes by the centring of the velocity gradient
  have hE0 : ∫ p : Phase × Phase, inner ℝ (beG Q p.1 p.2) (rieszField α f s p.1.1)
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) = 0 := by
    rw [integral_prod _ hG2]
    have hx : ∀ x : Phase, ∫ y : Phase, inner ℝ (beG Q x y) (rieszField α f s x.1)
        ∂(vlasovMeasure f s) = 0 := by
      intro x
      calc ∫ y : Phase, inner ℝ (beG Q x y) (rieszField α f s x.1) ∂(vlasovMeasure f s)
          = ∫ y : Phase, inner ℝ (rieszField α f s x.1) (beG Q x y) ∂(vlasovMeasure f s) := by
            congr 1
            funext y
            exact real_inner_comm _ _
        _ = inner ℝ (rieszField α f s x.1) (∫ y : Phase, beG Q x y ∂(vlasovMeasure f s)) :=
            integral_inner (be_beG_int h hs hQ hQg x) _
        _ = 0 := by
            rw [be_beG_cent h hs hQ hQb hQg hcent x, inner_zero_right]
    simp only [hx, integral_zero]
  -- the pairing with the short-range kernel, via Fubini and `be_pair_ibp`
  have hΦ : Integrable (fun p : Phase × Phase => Q p.1 p.2 * linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    be_QT_prod_int h hα hs hQ hQb hC0 (fun z => hB s hs z) (fun x => hCe s hs x)
  have step : ∀ y : Phase, ∫ x : Phase,
      inner ℝ (beG Q x y) (rieszKernel α (x.1 - y.1) - rieszField α f s x.1) ∂(vlasovMeasure f s)
      = -∫ x : Phase, Q x y * linearisedKernel α f s x y ∂(vlasovMeasure f s) :=
    fun y => be_pair_ibp h hα hs hQ hQb hQg y y
  have hI_pair : ∫ p : Phase × Phase,
      inner ℝ (beG Q p.1 p.2) (rieszKernel α (p.1.1 - p.2.1) - rieszField α f s p.1.1)
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))
      = -∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    rw [integral_prod_symm _ hG1]
    simp only [step]
    rw [integral_neg, integral_prod_symm _ hΦ]
  have hsplit : (fun p : Phase × Phase => inner ℝ (beG Q p.1 p.2) (rieszKernel α (p.1.1 - p.2.1)))
      = fun p => inner ℝ (beG Q p.1 p.2)
          (rieszKernel α (p.1.1 - p.2.1) - rieszField α f s p.1.1)
        + inner ℝ (beG Q p.1 p.2) (rieszField α f s p.1.1) := by
    funext p
    rw [← inner_add_right, sub_add_cancel]
  rw [hsplit, integral_add hG1 hG2, hE0, add_zero, hI_pair]

/-- The composition kernel centred in its first slot: `∫_y ∫_w Q(x,w) T(w,y) = 0`. -/
theorem be_QT_c1 (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (x : Phase) :
    ∫ y : Phase, ∫ w : Phase, Q x w * linearisedKernel α f s w y ∂(vlasovMeasure f s)
      ∂(vlasovMeasure f s) = 0 := by
  haveI := be_prob_vlasov h hs
  obtain ⟨Ce, hCe0, hCe⟩ := pr_field_bounded h.toC2
  obtain ⟨B, hB0, hB⟩ := pr_score_bound h.toC2
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hQb 0 0)
  have hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hQx : Continuous (fun w : Phase => Q x w) := hQc.comp (continuous_const.prodMk continuous_id)
  have hΦ : Integrable (fun p : Phase × Phase => Q x p.1 * linearisedKernel α f s p.1 p.2)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    be_prod_int_of_bound (M := C * B) (Ce := Ce) h hα hs
      ((hQx.measurable.comp measurable_fst).mul (pr_linK_measurable h hs)) (fun p => by
        rw [norm_mul, Real.norm_eq_abs]
        calc |Q x p.1| * ‖linearisedKernel α f s p.1 p.2‖
            ≤ C * (B * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce)) :=
              mul_le_mul (hQb _ _) (be_T_bound h hs (fun z => hB s hs z) (fun x => hCe s hs x)
                p.1 p.2) (norm_nonneg _) hC0
          _ = C * B * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce) := by ring)
  have hT0 : ∀ w : Phase, ∫ y : Phase, linearisedKernel α f s w y ∂(vlasovMeasure f s) = 0 := by
    intro w
    have e : (fun y : Phase => linearisedKernel α f s w y) = fun y : Phase =>
        inner ℝ (velocityScore f s w) (rieszKernel α (w.1 - y.1) - rieszField α f s w.1) := rfl
    have hfI : Integrable (fun y : Phase => rieszKernel α (w.1 - y.1) - rieszField α f s w.1)
        (vlasovMeasure f s) := (be_K_row_int h hα hs w.1).sub (integrable_const _)
    rw [e, integral_inner hfI, integral_sub (be_K_row_int h hα hs w.1) (integrable_const _),
      be_E_eq h hs w.1]
    simp
  rw [integral_integral_swap (f := fun y w => Q x w * linearisedKernel α f s w y) hΦ.swap]
  calc ∫ w : Phase, ∫ y : Phase, Q x w * linearisedKernel α f s w y ∂(vlasovMeasure f s)
        ∂(vlasovMeasure f s)
      = ∫ w : Phase, Q x w * ∫ y : Phase, linearisedKernel α f s w y ∂(vlasovMeasure f s)
          ∂(vlasovMeasure f s) := by
        congr 1
        funext w
        exact integral_const_mul _ _
    _ = 0 := by simp [hT0]

/-- The composition kernel centred in its second slot: `∫_x ∫_w Q(x,w) T(w,y) = 0`. -/
theorem be_QT_c2 (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ}
    (hQ : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2)) {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hsymm : ∀ z z' : Phase, Q z z' = Q z' z)
    (hcent : ∀ z : Phase, ∫ z', Q z z' ∂(vlasovMeasure f s) = 0) (y : Phase) :
    ∫ x : Phase, ∫ w : Phase, Q x w * linearisedKernel α f s w y ∂(vlasovMeasure f s)
      ∂(vlasovMeasure f s) = 0 := by
  haveI := be_prob_vlasov h hs
  obtain ⟨Ce, hCe0, hCe⟩ := pr_field_bounded h.toC2
  obtain ⟨B, hB0, hB⟩ := pr_score_bound h.toC2
  obtain ⟨Kr, -, hKr⟩ := be_K_norm_bound h hα
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hQb 0 0)
  have hQc : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQ.continuous
  have hKy : Integrable (fun w : Phase => ‖rieszKernel α (w.1 - y.1)‖) (vlasovMeasure f s) :=
    (hKr s hs y.1).1
  have hΦ : Integrable (fun p : Phase × Phase => Q p.1 p.2 * linearisedKernel α f s p.2 y)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
    refine Integrable.mono' (((hKy.comp_snd (vlasovMeasure f s)).add (integrable_const Ce)).const_mul
      (C * B)) ((hQc.measurable.mul ((pr_linK_measurable h hs).comp
        (measurable_snd.prodMk measurable_const))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |Q p.1 p.2| * ‖linearisedKernel α f s p.2 y‖
        ≤ C * (B * (‖rieszKernel α (p.2.1 - y.1)‖ + Ce)) :=
          mul_le_mul (hQb _ _) (be_T_bound h hs (fun z => hB s hs z) (fun x => hCe s hs x)
            p.2 y) (norm_nonneg _) hC0
      _ = C * B * (‖rieszKernel α (p.2.1 - y.1)‖ + Ce) := by ring
  have hc : ∀ w : Phase, ∫ x : Phase, Q x w ∂(vlasovMeasure f s) = 0 := by
    intro w
    have e : (fun x : Phase => Q x w) = fun x : Phase => Q w x := funext fun x => hsymm x w
    rw [e, hcent w]
  rw [integral_integral_swap (f := fun x w => Q x w * linearisedKernel α f s w y) hΦ]
  calc ∫ w : Phase, ∫ x : Phase, Q x w * linearisedKernel α f s w y ∂(vlasovMeasure f s)
        ∂(vlasovMeasure f s)
      = ∫ w : Phase, (∫ x : Phase, Q x w ∂(vlasovMeasure f s)) * linearisedKernel α f s w y
          ∂(vlasovMeasure f s) := by
        congr 1
        funext w
        exact integral_mul_const _ _
    _ = 0 := by simp [hc]

/-- Bound of the composition kernel: `‖∫ Q(c,w) T(w,d) dμ(w)‖ ≤ C B (Kr + Ce)`. -/
theorem be_QT_abs (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ} {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hC0 : 0 ≤ C) {B Ce : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B) (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce)
    {Kr : ℝ} (hKr : ∀ x : Pos, Integrable (fun w : Phase => ‖rieszKernel α (w.1 - x)‖)
        (vlasovMeasure f s) ∧ ∫ w, ‖rieszKernel α (w.1 - x)‖ ∂(vlasovMeasure f s) ≤ Kr)
    (c d : Phase) :
    ‖∫ w : Phase, Q c w * linearisedKernel α f s w d ∂(vlasovMeasure f s)‖ ≤ C * B * (Kr + Ce) := by
  haveI := be_prob_vlasov h hs
  have hKi := (hKr d.1).1
  have hKb := (hKr d.1).2
  calc ‖∫ w : Phase, Q c w * linearisedKernel α f s w d ∂(vlasovMeasure f s)‖
      ≤ ∫ w : Phase, (C * B * ‖rieszKernel α (w.1 - d.1)‖ + C * B * Ce)
          ∂(vlasovMeasure f s) := by
        refine norm_integral_le_of_norm_le ((hKi.const_mul (C * B)).add (integrable_const _))
          (Filter.Eventually.of_forall fun w => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        calc |Q c w| * ‖linearisedKernel α f s w d‖
            ≤ C * (B * (‖rieszKernel α (w.1 - d.1)‖ + Ce)) :=
              mul_le_mul (hQb _ _) (be_T_bound h hs hB hCe w d) (norm_nonneg _) hC0
          _ = C * B * ‖rieszKernel α (w.1 - d.1)‖ + C * B * Ce := by ring
    _ = C * B * ∫ w : Phase, ‖rieszKernel α (w.1 - d.1)‖ ∂(vlasovMeasure f s) + C * B * Ce := by
        rw [integral_add (hKi.const_mul (C * B)) (integrable_const _), integral_const_mul,
          integral_const]
        simp
    _ ≤ C * B * Kr + C * B * Ce := by
        have hCB : 0 ≤ C * B := mul_nonneg hC0 hB0
        gcongr
    _ = C * B * (Kr + Ce) := by ring

/-- Bound of the pairing `P0 = ∫∫ Q·T`: `|P0| ≤ C B (Kr + Ce)`. -/
theorem be_P0_abs (h : BaseProfile α T f) (hα : IsRieszExponent α) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) {Q : Phase → Phase → ℝ} {C : ℝ}
    (hQb : ∀ z z' : Phase, |Q z z'| ≤ C) (hC0 : 0 ≤ C) {B Ce : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ z : Phase, ‖velocityScore f s z‖ ≤ B) (hCe : ∀ x : Pos, ‖rieszField α f s x‖ ≤ Ce)
    {Kr : ℝ} (hKP : ∫ p : Phase × Phase, ‖rieszKernel α (p.1.1 - p.2.1)‖
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Kr) :
    ‖∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))‖ ≤ C * B * (Kr + Ce) := by
  haveI := be_prob_vlasov h hs
  have hI := (be_K_prod_int h hα hs).norm
  calc ‖∫ p : Phase × Phase, Q p.1 p.2 * linearisedKernel α f s p.1 p.2
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))‖
      ≤ ∫ p : Phase × Phase, (C * B * ‖rieszKernel α (p.1.1 - p.2.1)‖ + C * B * Ce)
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) := by
        refine norm_integral_le_of_norm_le ((hI.const_mul (C * B)).add (integrable_const _))
          (Filter.Eventually.of_forall fun p => ?_)
        rw [norm_mul, Real.norm_eq_abs]
        calc |Q p.1 p.2| * ‖linearisedKernel α f s p.1 p.2‖
            ≤ C * (B * (‖rieszKernel α (p.1.1 - p.2.1)‖ + Ce)) :=
              mul_le_mul (hQb _ _) (be_T_bound h hs hB hCe p.1 p.2) (norm_nonneg _) hC0
          _ = C * B * ‖rieszKernel α (p.1.1 - p.2.1)‖ + C * B * Ce := by ring
    _ = C * B * ∫ p : Phase × Phase, ‖rieszKernel α (p.1.1 - p.2.1)‖
          ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) + C * B * Ce := by
        rw [integral_add (hI.const_mul (C * B)) (integrable_const _), integral_const_mul,
          integral_const]
        simp
    _ ≤ C * B * Kr + C * B * Ce := by
        have hCB : 0 ≤ C * B := mul_nonneg hC0 hB0
        gcongr
    _ = C * B * (Kr + Ce) := by ring

end Identities

end RieszChaos.Proofs
