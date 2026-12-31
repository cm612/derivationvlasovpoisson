module

public import RieszChaos.Proofs.BackwardTraceLog
public import RieszChaos.Proofs.HSpath
public import RieszChaos.ProofsB.ZeroSub.Zsp3L2

/-! # zsp_3, abstract operator layer

For a linearised propagator `U` on `profileTimeInterval T` with generator `TR` (no base profile),
the operators `P_{s,t} = P_R U s t`, `X_{s,t}` and `G_{s,t}` of the trace-log identity. These are
the copies of the `hp_*` lemmas of `Proofs/HSpath`, with the facts about the propagator made
explicit in `Zsp3Hyp`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {μ : Measure Phase}

/-- The operator `X_{s,t} = (T_s)^* M_{s,t} + M_{s,t} T_s` with `M = 1 - P`. -/
noncomputable def zsp3_X (TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (s t : ℝ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (TR s)† ∘L (1 - P_R U s t) + (1 - P_R U s t) ∘L TR s

/-- The Newton operator `G_{s,t} = ½ A_{s,t} M_{s,t}^{-1}`, with `A = -P`. -/
noncomputable def zsp3_G (U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (s t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (1 / 2 : ℝ) • ((-P_R U s t) ∘L Ring.inverse (1 - P_R U s t))

/-- The facts about a linearised propagator `U` on `profileTimeInterval T` used by the trace
layer: the propagator with generator `TR` and kernel `K`, operator-norm continuity and
Hilbert–Schmidt property of `TR`, continuity of `s ↦ J(TR s)`, Hilbert–Schmidt property of
`P_{s,t}`, and continuity of `t ↦ J(P_{0,t})`. -/
structure Zsp3Hyp {κ : Type*} (e : HilbertBasis κ ℝ (Lp ℝ 2 μ)) (T : ℝ)
    (K : ℝ → Phase → Phase → ℝ) (TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)
    (U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) : Prop where
  prop : IsLinearisedPropagator (profileTimeInterval T) K TR U
  cont : ContinuousOn TR (profileTimeInterval T)
  hsTR : ∀ s ∈ profileTimeInterval T, IsHilbertSchmidt (TR s)
  jTR : ContinuousOn (fun s => hlJ e (TR s)) (profileTimeInterval T)
  hsP : ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
    IsHilbertSchmidt (P_R U s t)
  jP0 : ContinuousOn (fun t => hlJ e (P_R U 0 t)) (profileTimeInterval T)

section Abs

variable {κ : Type*} {e : HilbertBasis κ ℝ (Lp ℝ 2 μ)} {T : ℝ} {K : ℝ → Phase → Phase → ℝ}
  {TR : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} {U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}

/-- `1 - P_{s,t} = (U_{t,s})^* U_{t,s}`. -/
theorem zsp3_one_sub (U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) (s t : ℝ) :
    1 - P_R U s t = (U t s)† ∘L U t s := by
  unfold P_R
  exact sub_sub_cancel _ _

/-- Operator-norm derivative of `r ↦ P_{r,t}` in the initial time (copy of `hp_P_hasDerivWithinAt`). -/
theorem zsp3_P_deriv (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U)
    (hTc : ContinuousOn TR (profileTimeInterval T)) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun r => P_R U r t)
      (-((TR s)† * ((U t s)† * U t s) + ((U t s)† * U t s) * TR s))
      (profileTimeInterval T) s := by
  have hab : (0 : ℝ) ≤ T + 1 := hs.1.trans hs.2
  have hTc' : ContinuousOn TR (Set.Icc 0 (T + 1)) := hTc
  have hV := rb_isLinearisedPropagator_pr (K := K) (T := TR) hab prop.represents hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1) (K := K) (T := TR)
    prop hV hTc'
  set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r => TR (Set.projIcc 0 (T + 1) hab r) with hTt
  have hid' : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      U r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 (T + 1) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := T + 1) hTcont hTb hC0
  have hUb : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      ‖U r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hTs : Tt s = TR s := by
    show TR ((Set.projIcc 0 (T + 1) hab s : Set.Icc (0 : ℝ) (T + 1)) : ℝ) = TR s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => U r s) (-(TR s)) (profileTimeInterval T) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : U s s = 1 := prop.identity s hs
  have hHd : HasDerivWithinAt (fun r => U s r) (TR s) (profileTimeInterval T) s := by
    have hGH : (fun r => U r s) s * (fun r => U s r) s = 1 := by
      show U s s * U s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ profileTimeInterval T, (fun r => U s r) r * (fun r => U r s) r = 1 := by
      intro r hr
      have hc := prop.composition s hs r hr s hs
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ profileTimeInterval T, ‖(fun r => U s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  set Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := (U t s)† * U t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => (U s r)† * Q * U s r)
      ((TR s)† * Q + Q * TR s) (profileTimeInterval T) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (profileTimeInterval T) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ profileTimeInterval T, P_R U r t = 1 - (U s r)† * Q * U s r := by
    intro r hr
    have hc := prop.composition t ht s hs r hr
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R U r t) (-((TR s)† * Q + Q * TR s))
      (profileTimeInterval T) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  exact hPd

/-- Derivative of `r ↦ -P_{r,t}` is `X_{s,t}` (copy of `hp_A_deriv`). -/
theorem zsp3_A_deriv (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U)
    (hTc : ContinuousOn TR (profileTimeInterval T)) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    HasDerivWithinAt (fun r => -P_R U r t) (zsp3_X TR U s t) (profileTimeInterval T) s := by
  have h := (zsp3_P_deriv prop hTc hs ht).neg
  rw [neg_neg] at h
  unfold zsp3_X
  rw [zsp3_one_sub]
  exact h

theorem zsp3_P_opcont (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U)
    (hTc : ContinuousOn TR (profileTimeInterval T)) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => P_R U s t) (profileTimeInterval T) := fun s hs =>
  (zsp3_P_deriv prop hTc hs ht).continuousWithinAt

/-- `t ↦ P_{0,t}` is continuous in operator norm: `U_{t,0}` is the Dyson sum `pr_U` of the
clamped generator, differentiable in its first variable. -/
theorem zsp3_P0_opcont (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U)
    (hTc : ContinuousOn TR (profileTimeInterval T)) :
    ContinuousOn (fun t => P_R U 0 t) (profileTimeInterval T) := by
  intro t0 ht0
  have hab : (0 : ℝ) ≤ T + 1 := ht0.1.trans ht0.2
  have hTc' : ContinuousOn TR (Set.Icc 0 (T + 1)) := hTc
  have hV := rb_isLinearisedPropagator_pr (K := K) (T := TR) hab prop.represents hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T + 1) (K := K) (T := TR)
    prop hV hTc'
  set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := fun r => TR (Set.projIcc 0 (T + 1) hab r) with hTt
  have hid' : ∀ r ∈ profileTimeInterval T, ∀ u ∈ profileTimeInterval T,
      U r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 (T + 1) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T + 1)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 (T + 1) hab r).2
  have h0S : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hab⟩
  have hd := pr_W_hasDerivAt hTcont hTb 0 t0
  have hUc : ContinuousWithinAt (fun r => U r 0) (profileTimeInterval T) t0 :=
    (hd.continuousAt.continuousWithinAt).congr (fun r hr => hid' r hr 0 h0S)
      (hid' t0 ht0 0 h0S)
  have hadj : Continuous (fun A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => A†) :=
    ContinuousLinearMap.adjoint.continuous
  have hAc : ContinuousWithinAt (fun r => (U r 0)† ∘L U r 0) (profileTimeInterval T) t0 :=
    (hadj.continuousAt.comp_continuousWithinAt hUc).clm_comp hUc
  show ContinuousWithinAt (fun r => 1 - (U r 0)† ∘L U r 0) (profileTimeInterval T) t0
  exact continuousWithinAt_const.sub hAc

/-- The unit property `1 - P_{s,t} = (U_{t,s})^* U_{t,s}` is invertible. -/
theorem zsp3_isUnit (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U) {s t : ℝ}
    (hs : s ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T) :
    IsUnit (1 - P_R U s t) := by
  have hc1 := prop.composition t ht s hs t ht
  have hc2 := prop.composition s hs t ht s hs
  rw [prop.identity t ht] at hc1
  rw [prop.identity s hs] at hc2
  have hA1 : (U t s)† ∘L (U s t)† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc2, ContinuousLinearMap.adjoint_one]
  have hB1 : (U s t)† ∘L (U t s)† = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc1, ContinuousLinearMap.adjoint_one]
  have h1 : ∀ w, U t s (U s t w) = w := fun w => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L w) hc1
    simpa using this
  have h2 : ∀ v, ((U t s)†) (((U s t)†) v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L v) hA1
    simpa using this
  have h3 : ∀ u, ((U s t)†) (((U t s)†) u) = u := fun u => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L u) hB1
    simpa using this
  have h4 : ∀ v, U s t (U t s v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L v) hc2
    simpa using this
  rw [zsp3_one_sub]
  refine ⟨⟨(U t s)† ∘L U t s, U s t ∘L (U s t)†, ?_, ?_⟩, rfl⟩
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h1, h2]; rfl
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h3, h4]; rfl

/-- Continuity of the inverse of a family of units (generic form). -/
theorem zsp3_inv_contOn (F : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {S : Set ℝ}
    (hF : ContinuousOn F S) (hu : ∀ s ∈ S, IsUnit (F s)) :
    ContinuousOn (fun s => Ring.inverse (F s)) S := by
  intro s hs
  have hc := NormedRing.inverse_continuousAt (hu s hs).unit
  rw [IsUnit.unit_spec] at hc
  exact ContinuousAt.comp_continuousWithinAt (f := F) (g := Ring.inverse)
    (by simpa [IsUnit.unit_spec] using hc) (hF s hs)

theorem zsp3_Minv_cont (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (hP : ContinuousOn (fun s => P_R U s t)
      (profileTimeInterval T)) :
    ContinuousOn (fun s => Ring.inverse (1 - P_R U s t)) (profileTimeInterval T) :=
  zsp3_inv_contOn (fun s => 1 - P_R U s t) (continuousOn_const.sub hP)
    (fun s hs => zsp3_isUnit prop hs ht)

/-- Operator-norm continuity of `s ↦ X_{s,t}`. -/
theorem zsp3_X_opcont (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => zsp3_X TR U s t) (profileTimeInterval T) := by
  have hPc := zsp3_P_opcont H.prop H.cont ht
  have hQc : ContinuousOn (fun s => 1 - P_R U s t) (profileTimeInterval T) :=
    continuousOn_const.sub hPc
  have hadj : Continuous (fun A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => A†) :=
    ContinuousLinearMap.adjoint.continuous
  have h1 : ContinuousOn (fun s => (TR s)† ∘L (1 - P_R U s t)) (profileTimeInterval T) :=
    (hadj.comp_continuousOn H.cont).clm_comp hQc
  have h2 : ContinuousOn (fun s => (1 - P_R U s t) ∘L TR s) (profileTimeInterval T) :=
    hQc.clm_comp H.cont
  exact h1.add h2

theorem zsp3_X_hs (H : Zsp3Hyp e T K TR U) {s : ℝ} (hs : s ∈ profileTimeInterval T)
    (t : ℝ) : IsHilbertSchmidt (zsp3_X TR U s t) := by
  unfold zsp3_X
  have hT := H.hsTR s hs
  exact hl_isHilbertSchmidt_add
    (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hT) _)
    (hl_isHilbertSchmidt_comp_left _ hT)

theorem zsp3_G_hs {s t : ℝ} (hsP : IsHilbertSchmidt (P_R U s t)) :
    IsHilbertSchmidt (zsp3_G U s t) :=
  hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right
    (hl_isHilbertSchmidt_neg hsP) _) _

/-- Continuity of `s ↦ J(X_{s,t})`. -/
theorem zsp3_X_J (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => hlJ e (zsp3_X TR U s t)) (profileTimeInterval T) := by
  intro s hs
  have hQ : ContinuousWithinAt (fun r => 1 - P_R U r t) (profileTimeInterval T) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))).sub
      ((zsp3_P_opcont H.prop H.cont ht) s hs)
  have hTJ : ContinuousWithinAt (fun r => hlJ e (TR r)) (profileTimeInterval T) s :=
    H.jTR s hs
  have hA := hp_cont_right (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => 1 - P_R U r t) (X := fun r => (TR r)†)
    (fun r hr => hl_isHilbertSchmidt_adjoint (H.hsTR r hr)) hQ
    (hp_cont_adj (Y := TR) H.hsTR hs hTJ) hs
  have hB := hp_cont_left (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => 1 - P_R U r t) (X := TR) H.hsTR hQ hTJ hs
  refine (hA.add hB).congr (fun r hr => ?_) ?_
  · unfold zsp3_X
    exact hl_add (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint
      (H.hsTR r hr)) _) (hl_isHilbertSchmidt_comp_left _ (H.hsTR r hr)) e
  · unfold zsp3_X
    exact hl_add (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint
      (H.hsTR s hs)) _) (hl_isHilbertSchmidt_comp_left _ (H.hsTR s hs)) e

/-- A Taylor estimate in the Hilbert–Schmidt coordinates gives continuity. -/
theorem zsp3_cont_of_taylor {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set ℝ} {A v : ℝ → E}
    (h : ∀ s ∈ S, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ S, |s' - s| < δ →
      ‖A s' - A s - (s' - s) • v s‖ ≤ ε * |s' - s|) :
    ContinuousOn A S := by
  intro s hs
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  obtain ⟨δ₁, hδ₁, hT⟩ := h s hs 1 one_pos
  have hc : 0 < ‖v s‖ + 1 := by positivity
  refine ⟨min δ₁ (ε / (‖v s‖ + 1)), lt_min hδ₁ (by positivity), fun s' hs' hd => ?_⟩
  rw [Real.dist_eq] at hd
  have hd1 : |s' - s| < δ₁ := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s' - s| < ε / (‖v s‖ + 1) := lt_of_lt_of_le hd (min_le_right _ _)
  have h1 := hT s' hs' hd1
  have hlt : |s' - s| * (‖v s‖ + 1) < ε := by
    rwa [lt_div_iff₀ hc] at hd2
  have hsplit : A s' - A s = (A s' - A s - (s' - s) • v s) + (s' - s) • v s := by abel
  rw [dist_eq_norm]
  rw [hsplit]
  have hn : ‖(s' - s) • v s‖ = |s' - s| * ‖v s‖ := by
    rw [norm_smul, Real.norm_eq_abs]
  calc ‖(A s' - A s - (s' - s) • v s) + (s' - s) • v s‖
      ≤ ‖A s' - A s - (s' - s) • v s‖ + ‖(s' - s) • v s‖ := norm_add_le _ _
    _ ≤ 1 * |s' - s| + |s' - s| * ‖v s‖ := by
        rw [hn]
        have := h1
        linarith
    _ < ε := by nlinarith [abs_nonneg (s' - s)]

/-- Continuity of `s ↦ J(-P_{s,t})` (copy of the first-variable part of `hp_neg_J_cont`). -/
theorem zsp3_P_J (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => hlJ e (-P_R U s t)) (profileTimeInterval T) := by
  refine zsp3_cont_of_taylor (A := fun s => hlJ e (-P_R U s t))
    (v := fun s => hlJ e (zsp3_X TR U s t)) ?_
  intro s hs
  exact hp_taylor (e := e) (L := 0) (U := T + 1) (A := fun r => -P_R U r t)
    (X := fun r => zsp3_X TR U r t)
    (fun r hr => zsp3_A_deriv H.prop H.cont hr ht)
    (zsp3_X_opcont H ht)
    (fun r hr => hl_isHilbertSchmidt_neg (H.hsP r hr t ht))
    (fun r hr => zsp3_X_hs H hr t)
    (zsp3_X_J H ht) s hs

/-- Continuity of `s ↦ J(G_{s,t})` (copy of `hp_G_J_cont`). -/
theorem zsp3_G_J (H : Zsp3Hyp e T K TR U) {t : ℝ} (ht : t ∈ profileTimeInterval T) :
    ContinuousOn (fun s => hlJ e (zsp3_G U s t)) (profileTimeInterval T) := by
  intro s hs
  have hAJ : ContinuousWithinAt (fun r => hlJ e (-P_R U r t)) (profileTimeInterval T) s :=
    zsp3_P_J H ht s hs
  have hAHS : ∀ r ∈ profileTimeInterval T, IsHilbertSchmidt (-P_R U r t) := fun r hr =>
    hl_isHilbertSchmidt_neg (H.hsP r hr t ht)
  have hMc : ContinuousWithinAt (fun r => Ring.inverse (1 - P_R U r t))
      (profileTimeInterval T) s :=
    (zsp3_Minv_cont H.prop ht (zsp3_P_opcont H.prop H.cont ht)) s hs
  have hY := hp_cont_right (e := e) (S := profileTimeInterval T) (s₀ := s)
    (C := fun r => Ring.inverse (1 - P_R U r t)) (X := fun r => -P_R U r t)
    hAHS hMc hAJ hs
  refine (hY.const_smul (1 / 2 : ℝ)).congr (fun r hr => ?_) ?_
  · unfold zsp3_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS r hr) _) _ e
  · unfold zsp3_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS s hs) _) _ e

/-- Eigen-identity of `G_{r,t}` on the spectral basis of `-P_{r,t}` (copy of `hp_G_eigen`). -/
theorem zsp3_G_eigen (prop : IsLinearisedPropagator (profileTimeInterval T) K TR U) {r t : ℝ}
    (hr : r ∈ profileTimeInterval T) (ht : t ∈ profileTimeInterval T)
    (res : HasSpectralResolution (-P_R U r t)) (i : res.ι) :
    zsp3_G U r t (res.b i) = km_dg (res.lam i) • res.b i := by
  have hu := zsp3_isUnit prop hr ht
  have hM : Ring.inverse (1 - P_R U r t) * (1 + -P_R U r t) = 1 := by
    rw [← sub_eq_add_neg]
    exact Ring.inverse_mul_cancel _ hu
  exact bt_G_eigen (-P_R U r t) _ res hM i

end Abs

end RieszChaos.ProofsB
