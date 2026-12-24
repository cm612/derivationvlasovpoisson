module

public import RieszChaos.Proofs.RegBackward2
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.Proofs.KleinMass

/-!
# Hilbert–Schmidt path regularity for the backward trace-log lemma (file 1)

Lemmas `hp_*`: the operator-norm derivative of `s ↦ P_R UR s t`, the Hilbert–Schmidt
path continuity of the kernels `T_s`, `P_s`, the operator-norm continuity of the inverse
`M_s^{-1}`, and the coordinate Taylor estimate of `s ↦ hlJ e (A_s)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.Proofs

/-- Operator-norm derivative of `s ↦ P_R UR s t` at `s`, in the form used for the backward
equation (copy of the first-variable derivative in `lemma_backward_operator_proof`). -/
theorem hp_P_hasDerivWithinAt {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (hbase : BaseProfile α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {R : ℝ} (hR : 0 < R)
    (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun r => P_R D.UR r t)
      (-((D.TR s)† * ((D.UR t s)† * D.UR t s) + ((D.UR t s)† * D.UR t s) * D.TR s))
      (profileTimeInterval T) s := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  have hT0 : (0 : ℝ) < T := hbase.hT
  have hab : (0 : ℝ) ≤ T + 1 := by linarith
  have hJ : (0 : ℝ) < T + 1 := by linarith
  have hTc : ContinuousOn D.TR (profileTimeInterval T) :=
    rb_regTR_continuousOn hα hbase hχ hR D.base.frame D.regularisedPropagator.represents
  -- the propagator is the Dyson sum of the (clamped) generator
  have hTc' : ContinuousOn D.TR (Set.Icc 0 (T + 1)) := hTc
  have hV := rb_isLinearisedPropagator_pr (K := regularisedPulledBackKernel α χ R f D.base.Φ)
    (T := D.TR) hab D.regularisedPropagator.represents hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1)
    (K := regularisedPulledBackKernel α χ R f D.base.Φ) (T := D.TR)
    D.regularisedPropagator hV hTc'
  set Tt : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => D.TR (Set.projIcc 0 (T + 1) hab r) with hTt
  have hid' : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      D.UR r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 (T + 1) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := T + 1) hTcont hTb hC0
  have hUb : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖D.UR r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- the Dyson sum at the base point and its first-variable derivative
  have hTs : Tt s = D.TR s := by
    show D.TR ((Set.projIcc 0 (T + 1) hab s : Set.Icc (0 : ℝ) (T + 1)) : ℝ) = D.TR s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => D.UR r s) (-(D.TR s)) (profileTimeInterval T) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : D.UR s s = 1 := D.regularisedPropagator.identity s hs
  have hHd : HasDerivWithinAt (fun r => D.UR s r) (D.TR s) (profileTimeInterval T) s := by
    have hGH : (fun r => D.UR r s) s * (fun r => D.UR s r) s = 1 := by
      show D.UR s s * D.UR s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ profileTimeInterval T, (fun r => D.UR s r) r * (fun r => D.UR r s) r = 1 := by
      intro r hr
      have hc := D.regularisedPropagator.composition s hs r hr s hs
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ profileTimeInterval T, ‖(fun r => D.UR s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  -- the algebra: `P_{r,t}^R = 1 - (U_{s,r})^* Q U_{s,r}` on the interval
  set Q : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    (D.UR t s)† * D.UR t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => (D.UR s r)† * Q * D.UR s r)
      ((D.TR s)† * Q + Q * D.TR s) (profileTimeInterval T) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (profileTimeInterval T) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ profileTimeInterval T,
      P_R D.UR r t = 1 - (D.UR s r)† * Q * D.UR s r := by
    intro r hr
    have hc := D.regularisedPropagator.composition t ht s hs r hr
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R D.UR r t) (-((D.TR s)† * Q + Q * D.TR s))
      (profileTimeInterval T) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  exact hPd


/-! ### Generic Hilbert–Schmidt estimates -/

theorem hp_bilin_left {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} (C C' : E →L[ℝ] E) {X X' : E →L[ℝ] E}
    (hX : IsHilbertSchmidt X) (hX' : IsHilbertSchmidt X') :
    ‖hlJ e (C ∘L X) - hlJ e (C' ∘L X')‖ ≤
      ‖C - C'‖ * ‖hlJ e X‖ + ‖C'‖ * ‖hlJ e X - hlJ e X'‖ := by
  have hsplit : C ∘L X - C' ∘L X' = (C - C') ∘L X + C' ∘L (X - X') := by
    ext v; simp
  have h1 : IsHilbertSchmidt ((C - C') ∘L X) := hl_isHilbertSchmidt_comp_left (C - C') hX
  have h2 : IsHilbertSchmidt (C' ∘L (X - X')) :=
    hl_isHilbertSchmidt_comp_left C' (hl_isHilbertSchmidt_sub hX hX')
  have hJ : hlJ e (C ∘L X - C' ∘L X') = hlJ e ((C - C') ∘L X) + hlJ e (C' ∘L (X - X')) := by
    rw [← hl_add h1 h2 e, hsplit]
  rw [← hl_sub (hl_isHilbertSchmidt_comp_left C hX) (hl_isHilbertSchmidt_comp_left C' hX') e, hJ]
  have hA := hl_norm_comp_left (C - C') hX e
  have hB := hl_norm_comp_left C' (hl_isHilbertSchmidt_sub hX hX') e
  rw [hl_sub hX hX' e] at hB
  calc ‖hlJ e ((C - C') ∘L X) + hlJ e (C' ∘L (X - X'))‖
      ≤ ‖hlJ e ((C - C') ∘L X)‖ + ‖hlJ e (C' ∘L (X - X'))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hA hB

theorem hp_bilin_right {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} (C C' : E →L[ℝ] E) {X X' : E →L[ℝ] E}
    (hX : IsHilbertSchmidt X) (hX' : IsHilbertSchmidt X') :
    ‖hlJ e (X ∘L C) - hlJ e (X' ∘L C')‖ ≤
      ‖hlJ e X - hlJ e X'‖ * ‖C‖ + ‖hlJ e X'‖ * ‖C - C'‖ := by
  have hsplit : X ∘L C - X' ∘L C' = (X - X') ∘L C + X' ∘L (C - C') := by
    ext v; simp
  have h1 : IsHilbertSchmidt ((X - X') ∘L C) :=
    hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_sub hX hX') C
  have h2 : IsHilbertSchmidt (X' ∘L (C - C')) := hl_isHilbertSchmidt_comp_right hX' (C - C')
  have hJ : hlJ e (X ∘L C - X' ∘L C') = hlJ e ((X - X') ∘L C) + hlJ e (X' ∘L (C - C')) := by
    rw [← hl_add h1 h2 e, hsplit]
  rw [← hl_sub (hl_isHilbertSchmidt_comp_right hX C) (hl_isHilbertSchmidt_comp_right hX' C') e,
    hJ]
  have hA := hl_norm_comp_right (hl_isHilbertSchmidt_sub hX hX') C e
  have hB := hl_norm_comp_right hX' (C - C') e
  rw [hl_sub hX hX' e] at hA
  calc ‖hlJ e ((X - X') ∘L C) + hlJ e (X' ∘L (C - C'))‖
      ≤ ‖hlJ e ((X - X') ∘L C)‖ + ‖hlJ e (X' ∘L (C - C'))‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hA hB

/-- Adjoints preserve the Hilbert–Schmidt norm in a basis. -/
theorem hp_norm_adj {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} {Y : E →L[ℝ] E} (hY : IsHilbertSchmidt Y) :
    ‖hlJ e (Y†)‖ = ‖hlJ e Y‖ :=
  (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (hl_norm_sq_adjoint hY e)

/-- Left multiplication by an operator-norm continuous family preserves continuity in the
Hilbert–Schmidt basis coordinates. -/
theorem hp_cont_left {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} {S : Set ℝ} {s₀ : ℝ} {C X : ℝ → E →L[ℝ] E}
    (hX : ∀ s ∈ S, IsHilbertSchmidt (X s)) (hC : ContinuousWithinAt C S s₀)
    (hXc : ContinuousWithinAt (fun s => hlJ e (X s)) S s₀) (hs₀ : s₀ ∈ S) :
    ContinuousWithinAt (fun s => hlJ e (C s ∘L X s)) S s₀ := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s => ‖C s - C s₀‖) (𝓝[S] s₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hC
  have h2 : Tendsto (fun s => ‖hlJ e (X s)‖) (𝓝[S] s₀) (𝓝 ‖hlJ e (X s₀)‖) := hXc.norm
  have h3 : Tendsto (fun s => ‖hlJ e (X s) - hlJ e (X s₀)‖) (𝓝[S] s₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hXc
  have hb : Tendsto (fun s => ‖C s - C s₀‖ * ‖hlJ e (X s)‖ +
      ‖C s₀‖ * ‖hlJ e (X s) - hlJ e (X s₀)‖) (𝓝[S] s₀) (𝓝 0) := by
    simpa using (h1.mul h2).add (h3.const_mul ‖C s₀‖)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun s _ => norm_nonneg _) ?_ hb
  refine eventually_nhdsWithin_of_forall fun s hs => ?_
  exact hp_bilin_left (C s) (C s₀) (hX s hs) (hX s₀ hs₀)

/-! ### Coordinates in `ℓ²` and the fundamental theorem on a closed interval -/

/-- The `i`-th coordinate of an `ℓ²`-vector, as a continuous linear map. -/
noncomputable def hp_eval {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ι) :
    lp (fun _ : ι => E) 2 →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := fun x => x i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 (fun x => by
        have h := lp.norm_apply_le_norm (p := 2) (by norm_num) x i
        simpa using h)

theorem hp_eval_apply {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (i : ι)
    (x : lp (fun _ : ι => E) 2) : hp_eval i x = x i := rfl

/-- Fundamental theorem of calculus for a Banach-valued function, with derivative within a
closed interval `[L,U]`, for any ordering of the endpoints. -/
theorem hp_ftc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {L U s s' : ℝ} {g g' : ℝ → E} (hs : s ∈ Icc L U) (hs' : s' ∈ Icc L U)
    (hcont : ContinuousOn g (Icc L U))
    (hd : ∀ r ∈ Icc L U, HasDerivWithinAt g (g' r) (Icc L U) r)
    (hint : ContinuousOn g' (Icc L U)) :
    ∫ r in s..s', g' r = g s' - g s := by
  have key : ∀ a b : ℝ, a ∈ Icc L U → b ∈ Icc L U → a ≤ b →
      ∫ r in a..b, g' r = g b - g a := by
    intro a b ha hb hab
    have hsub : Icc a b ⊆ Icc L U := Icc_subset_Icc ha.1 hb.2
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
      (hcont.mono hsub) (fun r hr => ?_)
      ((hint.mono hsub).intervalIntegrable_of_Icc hab)
    have hrU : r ∈ Ioo L U := ⟨lt_of_le_of_lt ha.1 hr.1, lt_of_lt_of_le hr.2 hb.2⟩
    exact ((hd r (Ioo_subset_Icc_self hrU)).hasDerivAt (Icc_mem_nhds hrU.1 hrU.2))
  rcases le_total s s' with h | h
  · exact key s s' hs hs' h
  · rw [intervalIntegral.integral_symm, key s' s hs' hs h, neg_sub]

/-- Hilbert–Schmidt Taylor estimate for the path `s ↦ hlJ e (A s)` on an interval. -/
theorem hp_taylor {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} {L U : ℝ} {A X : ℝ → E →L[ℝ] E}
    (hAd : ∀ r ∈ Icc L U, HasDerivWithinAt A (X r) (Icc L U) r)
    (hXop : ContinuousOn X (Icc L U))
    (hAHS : ∀ r ∈ Icc L U, IsHilbertSchmidt (A r))
    (hXHS : ∀ r ∈ Icc L U, IsHilbertSchmidt (X r))
    (hXJ : ContinuousOn (fun r => hlJ e (X r)) (Icc L U)) :
    ∀ s ∈ Icc L U, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ Icc L U, |s' - s| < δ →
      ‖hlJ e (A s') - hlJ e (A s) - (s' - s) • hlJ e (X s)‖ ≤ ε * |s' - s| := by
  intro s hs ε hε
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousWithinAt_iff.1 (hXJ s hs) ε hε
  refine ⟨δ, hδ, fun s' hs' hd => ?_⟩
  have hint : IntervalIntegrable (fun r => hlJ e (X r)) volume s s' :=
    (hXJ.mono (uIcc_subset_Icc hs hs')).intervalIntegrable
  -- coordinatewise identity `A s' - A s = ∫ X r` in `ℓ²`
  have hdiff : hlJ e (A s') - hlJ e (A s) = ∫ r in s..s', hlJ e (X r) := by
    refine lp.ext ?_
    funext i
    have hcomm := ContinuousLinearMap.intervalIntegral_comp_comm (hp_eval i) hint
    have hcoord : ∀ r ∈ uIcc s s', hp_eval i (hlJ e (X r)) = X r (e i) := by
      intro r hr
      rw [hp_eval_apply, hl_coe (hXHS r (uIcc_subset_Icc hs hs' hr)) e i]
    have hftc : ∫ r in s..s', X r (e i) = A s' (e i) - A s (e i) := by
      have hcontA : ContinuousOn (fun r => A r (e i)) (Icc L U) := fun r hr =>
        ((ContinuousLinearMap.apply ℝ E (e i)).continuous.continuousAt.comp_continuousWithinAt
          (hAd r hr).continuousWithinAt)
      have hdA : ∀ r ∈ Icc L U, HasDerivWithinAt (fun r => A r (e i)) (X r (e i)) (Icc L U) r :=
        fun r hr => by
          have := (hAd r hr).clm_apply (hasDerivWithinAt_const r (Icc L U) (e i))
          simpa using this
      have hcontX : ContinuousOn (fun r => X r (e i)) (Icc L U) := fun r hr =>
        ((ContinuousLinearMap.apply ℝ E (e i)).continuous.continuousAt.comp_continuousWithinAt
          (hXop r hr))
      exact hp_ftc hs hs' hcontA hdA hcontX
    have hLHS : (hlJ e (A s') - hlJ e (A s)) i = A s' (e i) - A s (e i) := by
      rw [lp.coeFn_sub, Pi.sub_apply, hl_coe (hAHS s' hs') e i, hl_coe (hAHS s hs) e i]
    rw [hLHS, ← hftc, ← hp_eval_apply, ← hcomm]
    exact intervalIntegral.integral_congr fun r hr => (hcoord r hr).symm
  have hsub : hlJ e (A s') - hlJ e (A s) - (s' - s) • hlJ e (X s) =
      ∫ r in s..s', (hlJ e (X r) - hlJ e (X s)) := by
    rw [hdiff, intervalIntegral.integral_sub hint intervalIntegrable_const,
      intervalIntegral.integral_const]
  rw [hsub]
  have hbd : ∀ x ∈ Set.uIoc s s', ‖hlJ e (X x) - hlJ e (X s)‖ ≤ ε := by
    intro x hx
    have hxI : x ∈ uIcc s s' := Set.uIoc_subset_uIcc hx
    have hxL : x ∈ Icc L U := uIcc_subset_Icc hs hs' hxI
    have habs : |x - s| ≤ |s' - s| := by
      rcases Set.mem_uIcc.1 hxI with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith : (0:ℝ) ≤ x - s),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ s' - s)]
        linarith
      · rw [abs_of_nonpos (by linarith : x - s ≤ 0), abs_of_nonpos (by linarith : s' - s ≤ 0)]
        linarith
    have hdist : dist x s < δ := by
      rw [Real.dist_eq]
      exact lt_of_le_of_lt habs hd
    have := hclose hxL hdist
    rw [dist_eq_norm] at this
    exact this.le
  exact intervalIntegral.norm_integral_le_of_norm_le_const hbd

/-- Right multiplication by an operator-norm continuous family, Hilbert–Schmidt side on the
left. -/
theorem hp_cont_right {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} {S : Set ℝ} {s₀ : ℝ} {C X : ℝ → E →L[ℝ] E}
    (hX : ∀ s ∈ S, IsHilbertSchmidt (X s)) (hC : ContinuousWithinAt C S s₀)
    (hXc : ContinuousWithinAt (fun s => hlJ e (X s)) S s₀) (hs₀ : s₀ ∈ S) :
    ContinuousWithinAt (fun s => hlJ e (X s ∘L C s)) S s₀ := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h1 : Tendsto (fun s => ‖C s - C s₀‖) (𝓝[S] s₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hC
  have h2 : Tendsto (fun s => ‖C s‖) (𝓝[S] s₀) (𝓝 ‖C s₀‖) := hC.norm
  have h3 : Tendsto (fun s => ‖hlJ e (X s) - hlJ e (X s₀)‖) (𝓝[S] s₀) (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.1 hXc
  have hb : Tendsto (fun s => ‖hlJ e (X s) - hlJ e (X s₀)‖ * ‖C s‖ +
      ‖hlJ e (X s₀)‖ * ‖C s - C s₀‖) (𝓝[S] s₀) (𝓝 0) := by
    simpa using (h3.mul h2).add (h1.const_mul ‖hlJ e (X s₀)‖)
  refine squeeze_zero' (eventually_nhdsWithin_of_forall fun s _ => norm_nonneg _) ?_ hb
  refine eventually_nhdsWithin_of_forall fun s hs => ?_
  exact hp_bilin_right (C s) (C s₀) (hX s hs) (hX s₀ hs₀)

/-- The Hilbert–Schmidt adjoint of an `ℓ²`-continuous family is `ℓ²`-continuous. -/
theorem hp_cont_adj {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {e : HilbertBasis ι ℝ E} {S : Set ℝ} {s₀ : ℝ} {Y : ℝ → E →L[ℝ] E}
    (hY : ∀ s ∈ S, IsHilbertSchmidt (Y s)) (hs₀ : s₀ ∈ S)
    (hc : ContinuousWithinAt (fun s => hlJ e (Y s)) S s₀) :
    ContinuousWithinAt (fun s => hlJ e ((Y s)†)) S s₀ := by
  rw [ContinuousWithinAt, tendsto_iff_norm_sub_tendsto_zero]
  have h := tendsto_iff_norm_sub_tendsto_zero.1 hc
  refine h.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hsub : (Y s)† - (Y s₀)† = (Y s - Y s₀)† := by simp
  rw [← hl_sub (hl_isHilbertSchmidt_adjoint (hY s hs)) (hl_isHilbertSchmidt_adjoint (hY s₀ hs₀)) e,
    hsub, hp_norm_adj (hl_isHilbertSchmidt_sub (hY s hs) (hY s₀ hs₀)), hl_sub (hY s hs) (hY s₀ hs₀) e]

/-! ### Path facts for the regularised backward data -/

theorem hp_bound_norm {x C : ℝ} (h : |x| ≤ C) : ‖x‖ ≤ C := by rwa [Real.norm_eq_abs]

section Specific

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}

theorem hp_TR_hs (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s : ℝ}
    (hs : s ∈ profileTimeInterval T) : IsHilbertSchmidt (D.TR s) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, _, hM⟩ := rb_regPulled_bound hα hbase hχ hR D.base.Φ
  exact hk_isHS (pr_reg_pulled_measurable hbase hχ hR D.base.frame hs)
    (fun z z' => hp_bound_norm (hM s hs z z')) (D.regularisedPropagator.represents s hs)

theorem hp_P_hs (hbase : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (P_R D.UR s t) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨C, _, hC⟩ := D.bounded
  exact hk_isHS (D.phase_contDiff s hs t ht).continuous.measurable
    (fun z z' => hp_bound_norm (hC s hs t ht z z')) (D.represents_Pkernel s hs t ht)

theorem hp_P_J_cont (hbase : BaseProfile α T f) (D : RegularisedBackwardData α T f χ R)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (P_R D.UR s t)) (profileTimeInterval T) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨C, _, hC⟩ := D.bounded
  refine hk_continuousOn e (S := profileTimeInterval T) (Top := fun s => P_R D.UR s t)
    (kk := fun s => D.Pkernel s t) (C := C) ?_ ?_ ?_ ?_
  · intro s hs
    exact (D.phase_contDiff s hs t ht).continuous.measurable
  · intro s hs z z'
    exact hp_bound_norm (hC s hs t ht z z')
  · intro s hs
    exact D.represents_Pkernel s hs t ht
  · intro z z'
    have hf : ContinuousOn (fun s : ℝ => ((s, t), (z, z'))) (profileTimeInterval T) :=
      (continuous_id.prodMk continuous_const |>.prodMk continuous_const).continuousOn
    have hmap : MapsTo (fun s : ℝ => ((s, t), (z, z')))  (profileTimeInterval T)
        ((profileTimeInterval T ×ˢ profileTimeInterval T) ×ˢ (Set.univ : Set (Phase × Phase))) :=
      fun s hs => ⟨⟨hs, ht⟩, Set.mem_univ _⟩
    exact D.joint_continuous.comp hf hmap

theorem hp_TR_J_cont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (D.TR s)) (profileTimeInterval T) := by
  haveI := isProbabilityMeasure_vlasovMeasure_zero hbase
  obtain ⟨M, _, hM⟩ := rb_regPulled_bound hα hbase hχ hR D.base.Φ
  refine hk_continuousOn e (S := profileTimeInterval T) (kk := fun s =>
    regularisedPulledBackKernel α χ R f D.base.Φ s) (C := M) ?_ ?_ ?_ ?_
  · intro s hs
    exact pr_reg_pulled_measurable hbase hχ hR D.base.frame hs
  · intro s hs z z'
    exact hp_bound_norm (hM s hs z z')
  · intro s hs
    exact D.regularisedPropagator.represents s hs
  · intro z z'
    exact rb_regPulled_continuousOn_time hα hbase hχ hR D.base.frame z z'

theorem hp_P_opcont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => P_R D.UR s t) (profileTimeInterval T) := fun s hs =>
  (hp_P_hasDerivWithinAt hα hbase hχ hR D hs ht).continuousWithinAt

/-- `1 - P_{s,t} = (U_{t,s})^* U_{t,s}`. -/
theorem hp_one_sub_P (D : RegularisedBackwardData α T f χ R) (s t : ℝ) :
    1 - P_R D.UR s t = (D.UR t s)† ∘L D.UR t s := by
  unfold P_R
  exact sub_sub_cancel _ _

theorem hp_isUnit_one_sub (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsUnit (1 - P_R D.UR s t) := by
  have hc1 := D.regularisedPropagator.composition t ht s hs t ht
  have hc2 := D.regularisedPropagator.composition s hs t ht s hs
  rw [D.regularisedPropagator.identity t ht] at hc1
  rw [D.regularisedPropagator.identity s hs] at hc2
  -- `A = UR t s`, `B = UR s t`: `A ∘ B = 1`, `B ∘ A = 1`
  have hA1 : (D.UR t s)† ∘L (D.UR s t)† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc2, ContinuousLinearMap.adjoint_one]
  have hB1 : (D.UR s t)† ∘L (D.UR t s)† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc1, ContinuousLinearMap.adjoint_one]
  have h1 : ∀ w, D.UR t s (D.UR s t w) = w := fun w => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) => L w)
      hc1
    simpa using this
  have h2 : ∀ v, ((D.UR t s)†) (((D.UR s t)†) v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) => L v)
      hA1
    simpa using this
  have h3 : ∀ u, ((D.UR s t)†) (((D.UR t s)†) u) = u := fun u => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) => L u)
      hB1
    simpa using this
  have h4 : ∀ v, D.UR s t (D.UR t s v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) => L v)
      hc2
    simpa using this
  rw [hp_one_sub_P]
  refine ⟨⟨(D.UR t s)† ∘L D.UR t s, D.UR s t ∘L (D.UR s t)†, ?_, ?_⟩, rfl⟩
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h1, h2]; rfl
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h3, h4]; rfl

theorem hp_Minv_cont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => Ring.inverse (1 - P_R D.UR s t)) (profileTimeInterval T) := by
  intro s hs
  have hu := hp_isUnit_one_sub D hs ht
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [IsUnit.unit_spec] at hc
  have hf : ContinuousWithinAt (fun r => 1 - P_R D.UR r t) (profileTimeInterval T) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0)))).sub ((hp_P_opcont hα hbase hχ hR D ht) s hs)
  exact ContinuousAt.comp_continuousWithinAt (f := fun r => 1 - P_R D.UR r t)
    (g := Ring.inverse) (by simpa [IsUnit.unit_spec] using hc) hf

/-- The operator `X_{s,t} = (T_s)^* M_{s,t} + M_{s,t} T_s` with `M = 1 - P`; it is the
operator-norm derivative of `s ↦ -P_{s,t}` (`hp_A_deriv`). -/
noncomputable def hp_Xop {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (D : RegularisedBackwardData α T f χ R) (s t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  (D.TR s)† ∘L (1 - P_R D.UR s t) + (1 - P_R D.UR s t) ∘L D.TR s

/-- The Newton-type operator `G_{s,t} = ½ A_{s,t} M_{s,t}^{-1}`, with `A = -P`. -/
noncomputable def hp_G {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {R : ℝ}
    (D : RegularisedBackwardData α T f χ R) (s t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  (1 / 2 : ℝ) • ((-P_R D.UR s t) ∘L Ring.inverse (1 - P_R D.UR s t))

theorem hp_Xop_hs (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R)
    {s t : ℝ} (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsHilbertSchmidt (hp_Xop D s t) := by
  unfold hp_Xop
  have hT := hp_TR_hs hα hbase hχ hR D hs
  have hP := hp_P_hs hbase D hs ht
  exact hl_isHilbertSchmidt_add
    (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hT) _)
    (hl_isHilbertSchmidt_comp_left _ hT)

theorem hp_A_deriv (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun r => -P_R D.UR r t) (hp_Xop D s t) (profileTimeInterval T) s := by
  have h := (hp_P_hasDerivWithinAt hα hbase hχ hR D hs ht).neg
  rw [neg_neg] at h
  unfold hp_Xop
  rw [hp_one_sub_P]
  exact h

theorem hp_Xop_opcont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => hp_Xop D s t) (profileTimeInterval T) := by
  have hTc := rb_regTR_continuousOn hα hbase hχ hR D.base.frame D.regularisedPropagator.represents
  have hPc := hp_P_opcont hα hbase hχ hR D ht
  have hQc : ContinuousOn (fun s => 1 - P_R D.UR s t) (profileTimeInterval T) :=
    continuousOn_const.sub hPc
  have hadj : Continuous (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => A†) := ContinuousLinearMap.adjoint.continuous
  have h1 : ContinuousOn (fun s => (D.TR s)† ∘L (1 - P_R D.UR s t)) (profileTimeInterval T) :=
    (hadj.comp_continuousOn hTc).clm_comp hQc
  have h2 : ContinuousOn (fun s => (1 - P_R D.UR s t) ∘L D.TR s) (profileTimeInterval T) :=
    hQc.clm_comp hTc
  exact h1.add h2

theorem hp_neg_J_cont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (-P_R D.UR s t)) (profileTimeInterval T) := by
  exact ContinuousOn.congr (hp_P_J_cont hbase D ht e).neg
    (fun s hs => hl_neg (hp_P_hs hbase D hs ht) e)

theorem hp_Xop_J_cont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (hp_Xop D s t)) (profileTimeInterval T) := by
  intro s hs
  have hQ : ContinuousWithinAt (fun r => 1 - P_R D.UR r t) (profileTimeInterval T) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0)))).sub ((hp_P_opcont hα hbase hχ hR D ht) s hs)
  have hTJ : ContinuousWithinAt (fun r => hlJ e (D.TR r)) (profileTimeInterval T) s :=
    (hp_TR_J_cont hα hbase hχ hR D e) s hs
  have hA := hp_cont_right (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => 1 - P_R D.UR r t) (X := fun r => (D.TR r)†)
    (fun r hr => hl_isHilbertSchmidt_adjoint (hp_TR_hs hα hbase hχ hR D hr)) hQ
    (hp_cont_adj (Y := D.TR) (fun r hr => hp_TR_hs hα hbase hχ hR D hr) hs hTJ) hs
  have hB := hp_cont_left (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => 1 - P_R D.UR r t) (X := D.TR)
    (fun r hr => hp_TR_hs hα hbase hχ hR D hr) hQ hTJ hs
  refine (hA.add hB).congr (fun r hr => ?_) ?_
  · unfold hp_Xop
    exact hl_add (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint
      (hp_TR_hs hα hbase hχ hR D hr)) _) (hl_isHilbertSchmidt_comp_left _
      (hp_TR_hs hα hbase hχ hR D hr)) e
  · unfold hp_Xop
    exact hl_add (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint
      (hp_TR_hs hα hbase hχ hR D hs)) _) (hl_isHilbertSchmidt_comp_left _
      (hp_TR_hs hα hbase hχ hR D hs)) e

theorem hp_G_J_cont (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (hp_G D s t)) (profileTimeInterval T) := by
  intro s hs
  have hAJ : ContinuousWithinAt (fun r => hlJ e (-P_R D.UR r t)) (profileTimeInterval T) s :=
    (hp_neg_J_cont hα hbase hχ hR D ht e) s hs
  have hAHS : ∀ r ∈ profileTimeInterval T, IsHilbertSchmidt (-P_R D.UR r t) := fun r hr =>
    hl_isHilbertSchmidt_neg (hp_P_hs hbase D hr ht)
  have hMc : ContinuousWithinAt (fun r => Ring.inverse (1 - P_R D.UR r t))
      (profileTimeInterval T) s := (hp_Minv_cont hα hbase hχ hR D ht) s hs
  have hY := hp_cont_right (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => Ring.inverse (1 - P_R D.UR r t)) (X := fun r => -P_R D.UR r t)
    hAHS hMc hAJ hs
  refine (hY.const_smul (1 / 2 : ℝ)).congr (fun r hr => ?_) ?_
  · unfold hp_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS r hr) _) _ e
  · unfold hp_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS s hs) _) _ e

theorem hp_path_taylor (hα : IsRieszExponent α) (hbase : BaseProfile α T f) (hχ : SmoothCutoff χ)
    (hR : 0 < R) (D : RegularisedBackwardData α T f χ R) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ∀ s ∈ Icc 0 t, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ Icc 0 t, |s' - s| < δ →
      ‖hlJ e (-P_R D.UR s' t) - hlJ e (-P_R D.UR s t) - (s' - s) • hlJ e (hp_Xop D s t)‖
        ≤ ε * |s' - s| := by
  have hsub : Icc 0 t ⊆ profileTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  exact hp_taylor (L := 0) (U := t) (A := fun r => -P_R D.UR r t)
    (X := fun r => hp_Xop D r t)
    (fun r hr => (hp_A_deriv hα hbase hχ hR D (hsub hr) ht).mono hsub)
    ((hp_Xop_opcont hα hbase hχ hR D ht).mono hsub)
    (fun r hr => hl_isHilbertSchmidt_neg (hp_P_hs hbase D (hsub hr) ht))
    (fun r hr => hp_Xop_hs hα hbase hχ hR D (hsub hr) ht)
    ((hp_Xop_J_cont hα hbase hχ hR D ht e).mono hsub)

end Specific

end RieszChaos.Proofs
