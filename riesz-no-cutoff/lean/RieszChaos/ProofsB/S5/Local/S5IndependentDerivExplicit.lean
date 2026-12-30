module

public import RieszChaos.ProofsB.S5.Local.S5LocalDerivBase

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos

/-! # Explicit uniform independent scaled derivative bound

The production `independentScaledDerivBound` is a `Classical.choose` of a
per-parameter existential statement, so its value cannot be bounded from its
`_spec` lemma.  Here we construct the explicit witness `K * exp K + 1` from the
Lipschitz constant `K` of the base field (which depends only on the profile,
not on `N`, `b` or `h`) and reprove the two production estimates with that
witness.  The resulting constant `independentScaledDerivBoundExplicit` has an
explicit formula, is nonnegative, and is independent of `N`, `b`, `h`, `r`,
`s` and `z`. -/

/-- A fixed Lipschitz constant of the base Vlasov field, depending only on the
profile `hbase`. -/
noncomputable def vlasovFieldLipConst
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) : ℝ :=
  Classical.choose (exists_vlasovField_lipschitz_base (α := α) (T := T) (f := f) hbase)

lemma vlasovFieldLipConst_one_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    1 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
  (Classical.choose_spec (exists_vlasovField_lipschitz_base (α := α) (T := T) (f := f) hbase)).1

lemma vlasovFieldLipConst_lip
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤
        vlasovFieldLipConst (α := α) (T := T) (f := f) hbase * ‖z - z'‖ :=
  (Classical.choose_spec (exists_vlasovField_lipschitz_base (α := α) (T := T) (f := f) hbase)).2

/-- Explicit uniform bound for the independent scaled derivative. -/
noncomputable def independentScaledDerivBoundExplicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) : ℝ :=
  let K := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
  K * Real.exp K + 1

lemma independentScaledDerivBoundExplicit_nonneg
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hbase : BaseProfile α T f) :
    0 ≤ independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hbase := by
  have hK1 := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
    le_trans zero_le_one hK1
  dsimp [independentScaledDerivBoundExplicit]
  positivity

set_option maxHeartbeats 400000 in
lemma norm_fderiv_independentPath_sub_id_le_explicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h : ℝ} (_hh0 : 0 ≤ h) (hh1 : h ≤ 1) :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => independentPath Φ s r w) z -
        ContinuousLinearMap.id ℝ Phase‖ ≤
        vlasovFieldLipConst (α := α) (T := T) (f := f) hbase *
          Real.exp (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase) * r := by
  let K : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase
  have hK1 : 1 ≤ K := vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hKLip : ∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
      ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖ :=
    vlasovFieldLipConst_lip (α := α) (T := T) (f := f) hbase
  have hKpos : 0 < K := lt_of_lt_of_le zero_lt_one hK1
  intro r hr z
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 hh1
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr0], by linarith [hs.2, hr1]⟩
  let F : Phase → Phase := fun w => independentPath Φ s r w
  have hFcd : ContDiff ℝ 1 F := by
    have h := characteristic_shifted_contDiff hΦ hsr_profile hs_profile
    simpa [F, independentPath] using h
  have hFdiff : DifferentiableAt ℝ F z := hFcd.differentiable (by simp) z
  have hFderiv : HasFDerivAt F (fderiv ℝ F z) z := hFdiff.hasFDerivAt
  have hcont_on : ∀ w : Phase,
      ContinuousOn (fun q : ℝ => independentPath Φ s q w) (Set.Icc (0 : ℝ) r) := by
    intro w
    exact continuousOn_independentPath (Φ := Φ) hΦ hs hT hr1 w
  have hder_on : ∀ w : Phase, ∀ q ∈ Set.Ico (0 : ℝ) r,
      HasDerivWithinAt (fun q' : ℝ => independentPath Φ s q' w)
        (vlasovField α f (s + q) (independentPath Φ s q w)) (Set.Ici q) q :=
    fun w q hq => hasDerivWithinAt_independentPath_right hΦ hs hT hr0 hr1 w q hq
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (mul_nonneg hKpos.le (Real.exp_pos K).le) hr0) ?_
  intro v
  have hvec : ‖(fderiv ℝ F z) v - v‖ ≤ K * Real.exp K * r * ‖v‖ := by
    by_cases hv : v = 0
    · subst hv
      simp
    have hline : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
      have h1 : HasDerivAt (fun t : ℝ => t • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const v
      have h2 : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
        simpa using h1.const_add z
      exact h2
    have hFline : HasDerivAt (fun t : ℝ => F (z + t • v))
        ((fderiv ℝ F z) v) 0 := by
      have hFderiv' : HasFDerivAt (fun w : Phase => independentPath Φ s r w)
          (fderiv ℝ F z) (z + (0 : ℝ) • v) := by
        simpa [F] using hFderiv
      have h := hFderiv'.comp_hasDerivAt 0 hline
      exact h
    have hslope : Tendsto (fun t : ℝ => t⁻¹ • (F (z + t • v) - F z))
        (𝓝[>] (0 : ℝ)) (𝓝 ((fderiv ℝ F z) v)) := by
      have h := hFline.tendsto_slope_zero_right
      simpa [add_zero] using h
    have hlim : Tendsto (fun t : ℝ => ‖t⁻¹ • (F (z + t • v) - F z) - v‖)
        (𝓝[>] (0 : ℝ)) (𝓝 ‖(fderiv ℝ F z) v - v‖) :=
      (hslope.sub tendsto_const_nhds).norm
    have hbound_all : ∀ t : ℝ, 0 < t →
        ‖t⁻¹ • (F (z + t • v) - F z) - v‖ ≤ K * Real.exp K * r * ‖v‖ := by
      intro t ht
      let w1 : Phase := z + t • v
      let d : ℝ → Phase := fun q =>
        independentPath Φ s q w1 - independentPath Φ s q z - t • v
      let d' : ℝ → Phase := fun q =>
        vlasovField α f (s + q) (independentPath Φ s q w1) -
          vlasovField α f (s + q) (independentPath Φ s q z)
      have hdcont : ContinuousOn d (Set.Icc (0 : ℝ) r) := by
        have h1 := (hcont_on w1).sub (hcont_on z)
        exact h1.sub continuousOn_const
      have hdder : ∀ q ∈ Set.Ico (0 : ℝ) r, HasDerivWithinAt d (d' q) (Set.Ici q) q := by
        intro q hq
        have h1 := hder_on w1 q hq
        have h0 := hder_on z q hq
        have hsub := h1.sub h0
        have hc : HasDerivWithinAt (fun _ : ℝ => t • v) (0 : Phase) (Set.Ici q) q :=
          hasDerivWithinAt_const q (Set.Ici q) (t • v)
        have h2 := hsub.sub hc
        have hfun : (((fun q' : ℝ => independentPath Φ s q' w1) -
            (fun q' : ℝ => independentPath Φ s q' z)) - (fun _ : ℝ => t • v)) = d := by
          funext q'
          simp [d]
        have hder_eq : vlasovField α f (s + q) (independentPath Φ s q w1) -
            vlasovField α f (s + q) (independentPath Φ s q z) - 0 = d' q := by
          simp [d']
        rw [hfun, hder_eq] at h2
        exact h2
      have hd0 : ‖d 0‖ ≤ 0 := by
        have h0 : independentPath Φ s 0 w1 = w1 := by
          unfold independentPath
          simpa using hΦ.identity s hs_profile w1
        have h1 : independentPath Φ s 0 z = z := by
          unfold independentPath
          simpa using hΦ.identity s hs_profile z
        rw [show d 0 = 0 from by simp [d, h0, h1, w1]]
        simp
      have hdbound : ∀ q ∈ Set.Ico (0 : ℝ) r,
          ‖d' q‖ ≤ K * ‖d q‖ + K * t * ‖v‖ := by
        intro q hq
        have hq1 : q < 1 := lt_of_lt_of_le hq.2 hr1
        have hs_q : s + q ∈ profileTimeInterval T :=
          ⟨by linarith [hs.1, hq.1], by linarith [hs.2, hq1]⟩
        have hlip := hKLip (s + q) hs_q
          (independentPath Φ s q w1) (independentPath Φ s q z)
        have hrel : independentPath Φ s q w1 - independentPath Φ s q z = d q + t • v := by
          simp [d]
        have hnorm_d' : ‖d' q‖ = ‖vlasovField α f (s + q) (independentPath Φ s q w1) -
            vlasovField α f (s + q) (independentPath Φ s q z)‖ := rfl
        rw [hnorm_d']
        calc ‖vlasovField α f (s + q) (independentPath Φ s q w1) -
              vlasovField α f (s + q) (independentPath Φ s q z)‖
            ≤ K * ‖independentPath Φ s q w1 - independentPath Φ s q z‖ := hlip
          _ = K * ‖d q + t • v‖ := by rw [hrel]
          _ ≤ K * (‖d q‖ + ‖t • v‖) := by
              exact mul_le_mul_of_nonneg_left (norm_add_le _ _) hKpos.le
          _ = K * ‖d q‖ + K * t * ‖v‖ := by
              rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht]
              ring
      have hgron := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := d) (f' := d') (δ := 0) (K := K) (ε := K * t * ‖v‖)
        (a := 0) (b := r) hdcont hdder hd0 hdbound r ⟨hr0, le_rfl⟩
      have hgb : gronwallBound 0 K (K * t * ‖v‖) r =
          t * ‖v‖ * (Real.exp (K * r) - 1) := by
        rw [gronwallBound_of_K_ne_0 hKpos.ne']
        field_simp [hKpos.ne']
        ring
      rw [sub_zero, hgb] at hgron
      have hexp : Real.exp (K * r) - 1 ≤ K * r * Real.exp K := by
        have hx0 : 0 ≤ K * r := mul_nonneg hKpos.le hr0
        have hxK : K * r ≤ K := by
          calc K * r ≤ K * 1 := mul_le_mul_of_nonneg_left hr1 hKpos.le
            _ = K := mul_one K
        exact exp_sub_one_le_mul_exp hx0 hxK
      have hnorm_eq : ‖t⁻¹ • (F (z + t • v) - F z) - v‖ = t⁻¹ * ‖d r‖ := by
        have hEq : t⁻¹ • (F (z + t • v) - F z) - v = t⁻¹ • d r := by
          dsimp [F, d, w1]
          have htv : (t⁻¹ : ℝ) • ((t : ℝ) • v) = v := by
            rw [smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
          simp [smul_sub, htv]
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have h1 : t⁻¹ * ‖d r‖ ≤ t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) :=
        mul_le_mul_of_nonneg_left hgron (inv_nonneg.mpr ht.le)
      have h2 : t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) =
          ‖v‖ * (Real.exp (K * r) - 1) := by
        field_simp [ht.ne']
      have h3 : ‖v‖ * (Real.exp (K * r) - 1) ≤ ‖v‖ * (K * r * Real.exp K) :=
        mul_le_mul_of_nonneg_left hexp (norm_nonneg v)
      calc ‖t⁻¹ • (F (z + t • v) - F z) - v‖
          = t⁻¹ * ‖d r‖ := hnorm_eq
        _ ≤ t⁻¹ * (t * ‖v‖ * (Real.exp (K * r) - 1)) := h1
        _ = ‖v‖ * (Real.exp (K * r) - 1) := h2
        _ ≤ ‖v‖ * (K * r * Real.exp K) := h3
        _ = K * Real.exp K * r * ‖v‖ := by ring
    refine le_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact hbound_all t ht
  simpa [sub_apply] using hvec


set_option maxHeartbeats 400000 in
lemma norm_fderiv_scaledPath_independent_le_explicit
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (_hbh : b ≤ h) :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z‖ ≤
        independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hbase := by
  let C0 : ℝ := vlasovFieldLipConst (α := α) (T := T) (f := f) hbase *
    Real.exp (vlasovFieldLipConst (α := α) (T := T) (f := f) hbase)
  have hK1 : 1 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
    vlasovFieldLipConst_one_le (α := α) (T := T) (f := f) hbase
  have hC0 : 0 ≤ C0 := by
    have hK0 : 0 ≤ vlasovFieldLipConst (α := α) (T := T) (f := f) hbase :=
      le_trans zero_le_one hK1
    dsimp [C0]
    positivity
  have hC0bound : ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (fun w : Phase => independentPath Φ s r w) z -
        ContinuousLinearMap.id ℝ Phase‖ ≤ C0 * r :=
    norm_fderiv_independentPath_sub_id_le_explicit (α := α) (T := T) (f := f) (Φ := Φ)
      hbase hΦ hs hT hhpos.le hh1
  let S : Phase →L[ℝ] Phase := scalePhaseCLM b h
  let U : Phase →L[ℝ] Phase := unscalePhaseCLM b h
  have hSU : S.comp U = ContinuousLinearMap.id ℝ Phase :=
    scalePhaseCLM_comp_unscalePhaseCLM hb.ne' hhpos.ne'
  have hSnorm : ‖S‖ ≤ 1 / b := norm_scalePhaseCLM_le hb hhpos hh1
  have hUnorm : ‖U‖ ≤ b / h := norm_unscalePhaseCLM_le hb hhpos hh1
  intro r hr z
  have hsr_profile : s + r ∈ profileTimeInterval T :=
    ⟨by linarith [hs.1, hr.1], by linarith [hs.2, le_trans hr.2 hh1]⟩
  have hs_profile : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  let F : Phase → Phase := fun w => independentPath Φ s r w
  have hFcd : ContDiff ℝ 1 F := by
    have h := characteristic_shifted_contDiff hΦ hsr_profile hs_profile
    simpa [F, independentPath] using h
  have hFdiff : DifferentiableAt ℝ F (U z) := hFcd.differentiable (by simp) (U z)
  have hS : HasFDerivAt (fun x : Phase => S x) S (F (U z)) := S.hasFDerivAt
  have hU : HasFDerivAt (fun x : Phase => U x) U z := U.hasFDerivAt
  have hF : HasFDerivAt F (fderiv ℝ F (U z)) (U z) := hFdiff.hasFDerivAt
  have hcomp := hS.comp z (hF.comp z hU)
  have hfun : (fun x : Phase => S x) ∘ (F ∘ fun x : Phase => U x) =
      scaledPath b h (fun q w => independentPath Φ s q w) r := by
    funext x
    simp [S, U, F, scaledPath_eq_clm, Function.comp_def]
  have hfd : fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z =
      S.comp ((fderiv ℝ F (U z)).comp U) := by
    have := hcomp.fderiv
    rw [hfun] at this
    exact this
  rw [hfd]
  let D : Phase →L[ℝ] Phase := fderiv ℝ F (U z)
  have hDsub : ‖D - ContinuousLinearMap.id ℝ Phase‖ ≤ C0 * r := hC0bound r hr (U z)
  have hsplit : S.comp (D.comp U) =
      S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U) +
        ContinuousLinearMap.id ℝ Phase := by
    apply ContinuousLinearMap.ext
    intro x
    have hx : S (U x) = x := by
      have h := congrArg (fun L : Phase →L[ℝ] Phase => L x) hSU
      simpa using h
    change S (D (U x)) =
      S ((D - ContinuousLinearMap.id ℝ Phase) (U x)) + x
    rw [show (D - ContinuousLinearMap.id ℝ Phase) (U x) = D (U x) - U x from rfl]
    simp [hx]
  calc ‖S.comp (D.comp U)‖
      = ‖S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U) +
          ContinuousLinearMap.id ℝ Phase‖ := by rw [hsplit]
    _ ≤ ‖S.comp ((D - ContinuousLinearMap.id ℝ Phase).comp U)‖ +
          ‖ContinuousLinearMap.id ℝ Phase‖ := norm_add_le _ _
    _ ≤ ‖S‖ * ‖(D - ContinuousLinearMap.id ℝ Phase).comp U‖ + 1 := by
          have h1 := ContinuousLinearMap.opNorm_comp_le S
            ((D - ContinuousLinearMap.id ℝ Phase).comp U)
          have h2 : ‖ContinuousLinearMap.id ℝ Phase‖ ≤ 1 :=
            ContinuousLinearMap.norm_id_le
          exact add_le_add h1 h2
    _ ≤ ‖S‖ * (‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖) + 1 := by
          have hS0 : 0 ≤ ‖S‖ := norm_nonneg _
          have hcomp := ContinuousLinearMap.opNorm_comp_le
            (D - ContinuousLinearMap.id ℝ Phase) U
          have hmul := mul_le_mul_of_nonneg_left hcomp hS0
          linarith
    _ ≤ (1 / b) * ((C0 * r) * (b / h)) + 1 := by
          have hprod : ‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖ ≤
              (C0 * r) * (b / h) :=
            mul_le_mul hDsub hUnorm (norm_nonneg U) (mul_nonneg hC0 hr.1)
          have h1 : ‖S‖ * (‖D - ContinuousLinearMap.id ℝ Phase‖ * ‖U‖) ≤
              (1 / b) * ((C0 * r) * (b / h)) :=
            mul_le_mul hSnorm hprod (mul_nonneg (norm_nonneg _) (norm_nonneg _))
              (by positivity)
          linarith
    _ = (C0 * (r / h)) + 1 := by
          have hbne : b ≠ 0 := hb.ne'
          have hhne : h ≠ 0 := hhpos.ne'
          field_simp [hbne, hhne]
    _ ≤ C0 + 1 := by
          have hratio : r / h ≤ 1 := (div_le_one hhpos).mpr hr.2
          have hC : C0 * (r / h) ≤ C0 * 1 :=
            mul_le_mul_of_nonneg_left hratio hC0
          linarith
    _ = independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hbase := by
          dsimp [independentScaledDerivBoundExplicit, C0]

lemma independentScaledDerivBoundExplicit_spec
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (hT : 0 ≤ T)
    {h b : ℝ} (hb : 0 < b) (hhpos : 0 < h) (hh1 : h ≤ 1) (hbh : b ≤ h) :
    ∀ r ∈ Set.Icc (0 : ℝ) h, ∀ z : Phase,
      ‖fderiv ℝ (scaledPath b h (fun q w => independentPath Φ s q w) r) z‖ ≤
        independentScaledDerivBoundExplicit (α := α) (T := T) (f := f) hbase :=
  norm_fderiv_scaledPath_independent_le_explicit (α := α) (T := T) (f := f) (Φ := Φ)
    hbase hΦ hs hT hb hhpos hh1 hbh


end RieszChaos
