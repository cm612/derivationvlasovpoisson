module

public import RieszChaos.Proofs.KernelP7

/-!
# The kernel `c(t,s;z,z')` of `U(t,s) - 1` (part 2: differentiability)

Continuation of `KernelP7`: `C¹` regularity of `kpC` in the phase `(z,z')` with a uniform bound
on its derivative on `[-R,R]²`, and (to follow) differentiability in `s` and `t`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-! ### Differentiation of the interval integrals and `C¹` in the phase -/

section Diff

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

lemma kp8_fderiv_le {F : X → ℝ → ℝ} (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) {a b : ℝ}
    (hab : a ≤ b) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, F y r) (∫ r in a..b, fderiv ℝ (fun y => F y r) x) x := by
  simp only [intervalIntegral.integral_of_le hab]
  refine hasFDerivAt_integral_of_continuousOn_fderiv (μ := volume) (F := F) (x₀ := x)
    (u := Set.univ) Filter.univ_mem (k := Set.Icc a b) (s := Set.Ioc a b)
    isCompact_Icc measurableSet_Ioc measure_Ioc_lt_top.ne Set.Ioc_subset_Icc_self
    hF.continuousOn (fun r _ => fun y _ => (hdiff r y).differentiableWithinAt) ?_
  exact hD.continuousOn


section Kc

lemma kp8_fderiv_intv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ → ℝ}
    (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) (a b : ℝ) (x : X) :
    HasFDerivAt (fun y => ∫ r in a..b, F y r)
      (∫ r in a..b, fderiv ℝ (fun y => F y r) x) x := by
  rcases le_total a b with hab | hab
  · exact kp8_fderiv_le hF hdiff hD hab x
  · have h := kp8_fderiv_le hF hdiff hD hab x
    have e1 : (fun y => ∫ r in a..b, F y r) = fun y => -∫ r in b..a, F y r :=
      funext fun y => by rw [intervalIntegral.integral_symm b a]
    have e2 : (∫ r in a..b, fderiv ℝ (fun y => F y r) x)
        = -∫ r in b..a, fderiv ℝ (fun y => F y r) x := by
      rw [intervalIntegral.integral_symm b a]
    rw [e1, e2]
    exact h.neg

lemma kp8_contDiff_intv {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {F : X → ℝ → ℝ}
    (hF : Continuous (fun q : X × ℝ => F q.1 q.2))
    (hdiff : ∀ r x, DifferentiableAt ℝ (fun y => F y r) x)
    (hD : Continuous (fun q : X × ℝ => fderiv ℝ (fun y => F y q.2) q.1)) (a b : ℝ) :
    ContDiff ℝ 1 (fun y => ∫ r in a..b, F y r) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun y => (kp8_fderiv_intv hF hdiff hD a b y).differentiableAt, ?_⟩
  have e : fderiv ℝ (fun y => ∫ r in a..b, F y r)
      = fun x => ∫ r in a..b, fderiv ℝ (fun y => F y r) x :=
    funext fun x => (kp8_fderiv_intv hF hdiff hD a b x).fderiv
  rw [e]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x r => fderiv ℝ (fun y => F y r) x) hD a b

/-- The nested primitive `x ↦ ∫ₛʳ B r r' x dr'` (outer parameter `r`). -/
noncomputable def kpG (hK : GlobalKernel μ Kx) (Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))
    (s r : ℝ) (x : Phase × Phase) : ℝ :=
  ∫ r' in s..r, kpB hK Tx r r' x.1 x.2

lemma kpG_fderiv (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s r : ℝ) (x : Phase × Phase) :
    HasFDerivAt (fun y => kpG hK Tx s r y) (∫ r' in s..r, kpBd hK Tx r r' x) x := by
  have hF : Continuous (fun q : (Phase × Phase) × ℝ => kpB hK Tx r q.2 q.1.1 q.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : (Phase × Phase) × ℝ =>
      (r, q.2, q.1.1, q.1.2)) (by fun_prop)
  have hD : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y => kpB hK Tx r q.2 y.1 y.2) q.1) := by
    have e : (fun q : (Phase × Phase) × ℝ =>
        fderiv ℝ (fun y => kpB hK Tx r q.2 y.1 y.2) q.1)
        = fun q => kpBd hK Tx r q.2 q.1 :=
      funext fun q => (kpB_hasFDerivAt hK Tx r q.2 q.1).fderiv
    rw [e]
    exact (kpBd_continuous hK hTc hM).comp (f := fun q : (Phase × Phase) × ℝ =>
      (r, q.2, q.1)) (by fun_prop)
  have h := kp8_fderiv_intv (F := fun y r' => kpB hK Tx r r' y.1 y.2) hF
    (fun r' y => (kpB_hasFDerivAt hK Tx r r' y).differentiableAt) hD s r x
  have e : (∫ r' in s..r, fderiv ℝ (fun y => kpB hK Tx r r' y.1 y.2) x)
      = ∫ r' in s..r, kpBd hK Tx r r' x :=
    intervalIntegral.integral_congr fun r' _ => (kpB_hasFDerivAt hK Tx r r' x).fderiv
  rw [e] at h
  exact h

lemma kpG_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous (fun q : (Phase × Phase) × ℝ => kpG hK Tx s q.2 q.1) := by
  have hF : Continuous (fun q : ((Phase × Phase) × ℝ) × ℝ =>
      kpB hK Tx q.1.2 q.2 q.1.1.1 q.1.1.2) :=
    (kpB_continuous hK hTc hM).comp (f := fun q : ((Phase × Phase) × ℝ) × ℝ =>
      (q.1.2, q.2, q.1.1.1, q.1.1.2)) (by fun_prop)
  exact kp7_cont_var (F := fun (q : (Phase × Phase) × ℝ) r' =>
      kpB hK Tx q.2 r' q.1.1 q.1.2) hF (a := fun _ : (Phase × Phase) × ℝ => s)
    (b := fun q : (Phase × Phase) × ℝ => q.2) continuous_const continuous_snd

lemma kpG_hD (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (s : ℝ) :
    Continuous (fun q : (Phase × Phase) × ℝ => fderiv ℝ (fun y => kpG hK Tx s q.2 y) q.1) := by
  have e : (fun q : (Phase × Phase) × ℝ => fderiv ℝ (fun y => kpG hK Tx s q.2 y) q.1)
      = fun q => ∫ r' in s..q.2, kpBd hK Tx q.2 r' q.1 :=
    funext fun q => (kpG_fderiv hK hTc hM s q.2 q.1).fderiv
  rw [e]
  have hF : Continuous (fun q : ((Phase × Phase) × ℝ) × ℝ => kpBd hK Tx q.1.2 q.2 q.1.1) :=
    (kpBd_continuous hK hTc hM).comp (f := fun q : ((Phase × Phase) × ℝ) × ℝ =>
      (q.1.2, q.2, q.1.1)) (by fun_prop)
  exact kp7_cont_var (F := fun (q : (Phase × Phase) × ℝ) r' => kpBd hK Tx q.2 r' q.1) hF
    (a := fun _ : (Phase × Phase) × ℝ => s) (b := fun q : (Phase × Phase) × ℝ => q.2)
    continuous_const continuous_snd

/-- `kpC t s` is `C¹` in the phase pair `(z,z')`. -/
theorem kpC_contDiff (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) :
    ContDiff ℝ 1 (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) := by
  have hFK : Continuous (fun q : (Phase × Phase) × ℝ => Kx q.2 q.1.1 q.1.2) :=
    hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1.1, q.1.2)) (by fun_prop)
  have hdiffK : ∀ (r : ℝ) (x : Phase × Phase),
      DifferentiableAt ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x :=
    fun r x => ((hK.diff r).differentiable one_ne_zero) x
  have hDK : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => Kx q.2 y.1 y.2) q.1) :=
    hK.dcont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  have h1 := kp8_contDiff_intv (F := fun (y : Phase × Phase) (r : ℝ) => Kx r y.1 y.2)
    hFK hdiffK hDK s t
  have h2 := kp8_contDiff_intv (F := fun (y : Phase × Phase) (r : ℝ) => kpG hK Tx s r y)
    (kpG_cont hK hTc hM s) (fun r x => (kpG_fderiv hK hTc hM s r x).differentiableAt)
    (kpG_hD hK hTc hM s) s t
  exact h1.neg.add h2

/-- Uniform bound of `kpBd` for `|r|,|r'| ≤ R`. -/
lemma kpBd_bound_R (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ Cb, 0 ≤ Cb ∧ ∀ r r' : ℝ, |r| ≤ R → |r'| ≤ R → ∀ x : Phase × Phase,
      ‖kpBd hK Tx r r' x‖ ≤ Cb := by
  have hC0 : 0 ≤ hK.bd.choose := hK.bd.choose_spec.1
  have hD1 : 0 ≤ hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase :
      Phase →L[ℝ] Phase × Phase)‖ := mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _)
  have hD2 : 0 ≤ hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase :
      Phase →L[ℝ] Phase × Phase)‖ := mul_nonneg hK.dbd.choose_spec.1 (norm_nonneg _)
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hE : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ := norm_nonneg _
  have hE2 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R)) :=
    mul_nonneg hE (Real.exp_pos _).le
  refine ⟨(‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R)) * hK.bd.choose) *
      (hK.dbd.choose * ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)
    + hK.bd.choose * ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * (2 * R))) *
      (hK.dbd.choose * ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖)),
    add_nonneg (mul_nonneg (mul_nonneg hE2 hC0) hD1) (mul_nonneg hC0 (mul_nonneg hE2 hD2)), ?_⟩
  intro r r' _ _ x
  have hdist : |r - r'| ≤ 2 * R := by
    have := abs_sub r r'
    have := (abs_le.1 ‹|r| ≤ R›)
    have := (abs_le.1 ‹|r'| ≤ R›)
    linarith
  have hexp : Real.exp (M * |r - r'|) ≤ Real.exp (M * (2 * R)) :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hdist hM0)
  refine (kpBd_norm_le hK hTc hM r r' x).trans (add_le_add ?_ ?_)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hE) hC0) hD1
  · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hexp hE) hD2) hC0

/-- Uniform bound of the phase derivative of `kpC` for times in `[-R,R]`. -/
theorem kpC_fderiv_bound (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) {R : ℝ} (hR : 0 ≤ R) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (-R) R, ∀ s ∈ Icc (-R) R, ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun y => kpC hK Tx t s y.1 y.2) x‖ ≤ C := by
  obtain ⟨Cb, hCb0, hCb⟩ := kpBd_bound_R hK hTc hM hR
  have hFK : Continuous (fun q : (Phase × Phase) × ℝ => Kx q.2 q.1.1 q.1.2) :=
    hK.cont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1.1, q.1.2)) (by fun_prop)
  have hdiffK : ∀ (r : ℝ) (x : Phase × Phase),
      DifferentiableAt ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x :=
    fun r x => ((hK.diff r).differentiable one_ne_zero) x
  have hDK : Continuous (fun q : (Phase × Phase) × ℝ =>
      fderiv ℝ (fun y : Phase × Phase => Kx q.2 y.1 y.2) q.1) :=
    hK.dcont.comp (f := fun q : (Phase × Phase) × ℝ => (q.2, q.1)) (by fun_prop)
  have hDC : 0 ≤ hK.dbd.choose := hK.dbd.choose_spec.1
  have hnn : 0 ≤ (hK.dbd.choose + Cb * (2 * R)) * (2 * R) :=
    mul_nonneg (add_nonneg hDC (mul_nonneg hCb0 (by linarith)))
      (by linarith)
  refine ⟨(hK.dbd.choose + Cb * (2 * R)) * (2 * R), hnn, ?_⟩
  intro t ht s hs x
  have hder : HasFDerivAt (fun y => kpC hK Tx t s y.1 y.2)
      (-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)
        + ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x) x := by
    have h1 := (kp8_fderiv_intv hFK hdiffK hDK s t x).neg
    have h2 := kp8_fderiv_intv (F := fun (y : Phase × Phase) (r : ℝ) => kpG hK Tx s r y)
      (kpG_cont hK hTc hM s) (fun r x => (kpG_fderiv hK hTc hM s r x).differentiableAt)
      (kpG_hD hK hTc hM s) s t x
    have e : (∫ r in s..t, fderiv ℝ (fun y => kpG hK Tx s r y) x)
        = ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x :=
      intervalIntegral.integral_congr fun r _ => (kpG_fderiv hK hTc hM s r x).fderiv
    rw [e] at h2
    exact h1.add h2
  rw [hder.fderiv]
  have hK' : ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖
      ≤ hK.dbd.choose * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => hK.dbd.choose_spec.2 r x
  have hin : ∀ r ∈ Set.uIoc s t, ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ Cb * (2 * R) := by
    intro r hr
    have hr1 : r ∈ Icc (-R) R := Set.uIcc_subset_Icc hs ht (Set.uIoc_subset_uIcc hr)
    have hb : ∀ r' ∈ Set.uIoc s r, ‖kpBd hK Tx r r' x‖ ≤ Cb := fun r' hr' => by
      have hr2 : r' ∈ Icc (-R) R := Set.uIcc_subset_Icc hs hr1 (Set.uIoc_subset_uIcc hr')
      exact hCb r r' (abs_le.2 ⟨hr1.1, hr1.2⟩) (abs_le.2 ⟨hr2.1, hr2.2⟩) x
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    have h2 : |r - s| ≤ 2 * R := abs_le.2 ⟨by linarith [hr1.1, hs.2], by linarith [hr1.2, hs.1]⟩
    calc _ ≤ Cb * |r - s| := h1
      _ ≤ Cb * (2 * R) := mul_le_mul_of_nonneg_left h2 hCb0
  have hN := intervalIntegral.norm_integral_le_of_norm_le_const hin
  have hts : |t - s| ≤ 2 * R := abs_le.2 ⟨by linarith [ht.1, hs.2], by linarith [ht.2, hs.1]⟩
  calc _ ≤ ‖-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x)‖ +
        ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ := norm_add_le _ _
    _ = ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ +
        ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ := by rw [norm_neg]
    _ ≤ hK.dbd.choose * |t - s| + Cb * (2 * R) * |t - s| := add_le_add hK' hN
    _ = (hK.dbd.choose + Cb * (2 * R)) * |t - s| := by ring
    _ ≤ (hK.dbd.choose + Cb * (2 * R)) * (2 * R) :=
        mul_le_mul_of_nonneg_left hts (add_nonneg hDC (mul_nonneg hCb0 (by linarith)))

end Kc

end Diff

/-! ### Triangular Fubini swap -/

open scoped Interval in
/-- Triangular Fubini identity on `a ≤ b`. -/
lemma kp8_swap {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in a..x, f x y = ∫ y in a..b, ∫ x in y..b, f x y := by
  set S := Ioc a b with hSdef
  set G : ℝ × ℝ → ℝ := {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (fun p => f p.1 p.2) with hG
  have hS : MeasurableSet S := measurableSet_Ioc
  have hT : MeasurableSet {p : ℝ × ℝ | p.2 ≤ p.1} :=
    measurableSet_le measurable_snd measurable_fst
  have hintG : Integrable G ((volume.restrict S).prod (volume.restrict S)) := by
    rw [Measure.prod_restrict]
    have hK : IsCompact (Icc a b ×ˢ Icc a b) := isCompact_Icc.prod isCompact_Icc
    have hfc : IntegrableOn (fun p : ℝ × ℝ => f p.1 p.2) (Icc a b ×ˢ Icc a b) :=
      hf.continuousOn.integrableOn_compact hK
    have hsub : S ×ˢ S ⊆ Icc a b ×ˢ Icc a b :=
      Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
    exact (hfc.mono_set hsub).indicator hT
  have hinner1 : ∀ x ∈ S, ∫ y in S, G (x, y) = ∫ y in a..x, f x y := by
    intro x hx
    have hxb : x ≤ b := hx.2
    have hax : a < x := hx.1
    have e : ∀ y, G (x, y) = (Iic x).indicator (f x) y := by
      intro y
      by_cases h : y ≤ x
      · simp [hG, Set.indicator, h]
      · simp [hG, Set.indicator, h]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Iic, intervalIntegral.integral_of_le hax.le]
    rw [show S ∩ Iic x = Ioc a x from Set.ext fun y => ⟨fun h => ⟨h.1.1, h.2⟩,
      fun h => ⟨⟨h.1, le_trans h.2 hxb⟩, h.2⟩⟩]
  have hinner2 : ∀ y ∈ S, ∫ x in S, G (x, y) = ∫ x in y..b, f x y := by
    intro y hy
    have hyb : y ≤ b := hy.2
    have hay : a < y := hy.1
    have e : ∀ x, G (x, y) = (Ici y).indicator (fun x => f x y) x := by
      intro x
      by_cases h : y ≤ x
      · simp [hG, Set.indicator, h]
      · simp [hG, Set.indicator, h]
    simp only [e]
    rw [setIntegral_indicator measurableSet_Ici]
    rw [show S ∩ Ici y = Icc y b from Set.ext fun x =>
      ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨lt_of_lt_of_le hay h.1, h.2⟩, h.1⟩⟩]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hyb]
  have LHS : ∫ x in a..b, ∫ y in a..x, f x y = ∫ x in S, ∫ y in S, G (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun hS fun x hx => (hinner1 x hx).symm
  have RHS : ∫ y in a..b, ∫ x in y..b, f x y = ∫ y in S, ∫ x in S, G (x, y) := by
    rw [intervalIntegral.integral_of_le hab]
    exact setIntegral_congr_fun hS fun y hy => (hinner2 y hy).symm
  rw [LHS, RHS]
  exact integral_integral_swap (f := fun x y => G (x, y)) hintG

/-- Second triangular Fubini identity on `a ≤ b`. -/
lemma kp8_swap2 {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) {a b : ℝ}
    (hab : a ≤ b) :
    ∫ x in a..b, ∫ y in x..b, f x y = ∫ y in a..b, ∫ x in a..y, f x y := by
  have hf' : Continuous (fun p : ℝ × ℝ => (fun x y => f y x) p.1 p.2) :=
    hf.comp continuous_swap
  exact (kp8_swap hf' hab).symm

/-- Triangular Fubini identity for arbitrary orientation of the endpoints. -/
lemma kp8_swap_gen {f : ℝ → ℝ → ℝ} (hf : Continuous (fun p : ℝ × ℝ => f p.1 p.2)) (a b : ℝ) :
    ∫ x in a..b, ∫ y in a..x, f x y = ∫ y in a..b, ∫ x in y..b, f x y := by
  rcases le_total a b with hab | hab
  · exact kp8_swap hf hab
  · have h := kp8_swap2 hf hab
    have eA : ∫ x in a..b, ∫ y in a..x, f x y = ∫ x in b..a, ∫ y in x..a, f x y := by
      rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ => ?_
      rw [intervalIntegral.integral_symm x a, neg_neg]
    have eR : ∫ y in a..b, ∫ x in y..b, f x y = ∫ y in b..a, ∫ x in b..y, f x y := by
      rw [intervalIntegral.integral_symm b a, ← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun y _ => ?_
      rw [intervalIntegral.integral_symm y b]
    rw [eA, eR]
    exact h

/-! ### Differentiability of `kpC` in `s` and `t` -/

lemma kp8_B_cont (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (z z' : Phase) :
    Continuous (fun q : ℝ × ℝ => kpB hK Tx q.1 q.2 z z') :=
  (kpB_continuous hK hTc hM).comp (f := fun q : ℝ × ℝ => (q.1, q.2, z, z')) (by fun_prop)

lemma kp8_K_cont (hK : GlobalKernel μ Kx) (z z' : Phase) :
    Continuous (fun r : ℝ => Kx r z z') :=
  hK.cont.comp (f := fun r : ℝ => (r, z, z')) (by fun_prop)

/-- `kpC` is differentiable in the upper time `t`. -/
theorem kpC_hasDerivAt_t (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z z' : Phase) :
    HasDerivAt (fun τ => kpC hK Tx τ s z z')
      (-Kx t z z' + ∫ r' in s..t, kpB hK Tx t r' z z') t := by
  have hKc := kp8_K_cont hK z z'
  have hG : Continuous (fun r : ℝ => kpG hK Tx s r (z, z')) :=
    (kpG_cont hK hTc hM s).comp (f := fun r : ℝ => ((z, z'), r)) (by fun_prop)
  have h1 : HasDerivAt (fun τ => ∫ r in s..τ, Kx r z z') (Kx t z z') t :=
    intervalIntegral.integral_hasDerivAt_right (hKc.intervalIntegrable _ _)
      (hKc.stronglyMeasurableAtFilter volume _) hKc.continuousAt
  have h2 : HasDerivAt (fun τ => ∫ r in s..τ, kpG hK Tx s r (z, z')) (kpG hK Tx s t (z, z')) t :=
    intervalIntegral.integral_hasDerivAt_right (hG.intervalIntegrable _ _)
      (hG.stronglyMeasurableAtFilter volume _) hG.continuousAt
  have e : (fun τ => kpC hK Tx τ s z z')
      = fun τ => -(∫ r in s..τ, Kx r z z') + ∫ r in s..τ, kpG hK Tx s r (z, z') := rfl
  rw [e]
  exact h1.neg.add h2

/-- `kpC` is differentiable in the lower time `s`. -/
theorem kpC_hasDerivAt_s (hK : GlobalKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (t s : ℝ) (z z' : Phase) :
    HasDerivAt (fun σ => kpC hK Tx t σ z z')
      (Kx s z z' - ∫ r in s..t, kpB hK Tx r s z z') s := by
  have hKc := kp8_K_cont hK z z'
  have hBc := kp8_B_cont hK hTc hM z z'
  have hF : Continuous (fun q : ℝ × ℝ => kpB hK Tx q.2 q.1 z z') := hBc.comp continuous_swap
  have hHc : Continuous (fun r' : ℝ => ∫ r in r'..t, kpB hK Tx r r' z z') :=
    kp7_cont_var (F := fun (r' : ℝ) (r : ℝ) => kpB hK Tx r r' z z') hF continuous_id
      continuous_const
  have hkey : ∀ σ, kpC hK Tx t σ z z'
      = -(∫ r in σ..t, Kx r z z') + ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z' := by
    intro σ
    have hswap := kp8_swap_gen (f := fun r r' => kpB hK Tx r r' z z') hBc σ t
    unfold kpC
    congr 1
  have e : (fun σ => kpC hK Tx t σ z z')
      = fun σ => -(∫ r in σ..t, Kx r z z') + ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z' :=
    funext hkey
  have hK1 : HasDerivAt (fun σ => ∫ r in σ..t, Kx r z z') (-Kx s z z') s :=
    intervalIntegral.integral_hasDerivAt_left (hKc.intervalIntegrable _ _)
      (hKc.stronglyMeasurableAtFilter volume _) hKc.continuousAt
  have hH1 : HasDerivAt (fun σ => ∫ r' in σ..t, ∫ r in r'..t, kpB hK Tx r r' z z')
      (-∫ r in s..t, kpB hK Tx r s z z') s :=
    intervalIntegral.integral_hasDerivAt_left (hHc.intervalIntegrable _ _)
      (hHc.stronglyMeasurableAtFilter volume _) hHc.continuousAt
  rw [e]
  convert hK1.neg.add hH1 using 1
  ring

end RieszChaos.Proofs

end
