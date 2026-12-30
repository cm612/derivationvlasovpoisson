module

public import RieszChaos.ProofsB.SoftReverse.Sde4A

/-! # Trace identity for a general kernel `W`: derivative of `s ↦ P_R (U) s t` and the
operators `X`, `G`, `M` (prefix `sde4_`, part B)

Port of `ExactCoulombIdentityTrace.lean` (`ec_P_hasDerivWithinAt` through `ec_G_isHilbertSchmidt`). -/

@[expose] public section

set_option linter.unusedSectionVars false

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {C d T : ℝ} {W : ℝ → Phase → Phase → ℝ}

/-- Operator-norm derivative of `s ↦ P_R (U) s t`. -/
theorem sde4_P_hasDerivWithinAt (O : SdyOps C d T μ W) {s t : ℝ}
    (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) :
    HasDerivWithinAt (fun r : ℝ => P_R O.U r t)
      (-(((O.Tt s)†) * (((O.U t s)†) * O.U t s) +
        (((O.U t s)†) * O.U t s) * (O.Tt s)))
      (softTimeInterval T) s := by
  have hab : (0 : ℝ) ≤ T := hs.1.trans hs.2
  set Td : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := O.Tt with hTd
  set U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := O.U with hU
  have hTc : ContinuousOn Td (softTimeInterval T) := O.T_cont
  have hTc' : ContinuousOn Td (Set.Icc 0 T) := hTc
  have hV := rb_isLinearisedPropagator_pr (μ := μ) (a := 0) (b := T) hab
    (K := W) (T := Td)
    (fun r hr => O.T_rep r hr) hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T)
    (K := W) (T := Td) O.prop hV hTc'
  set Tt : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :=
    fun r => Td (Set.projIcc 0 T hab r) with hTt
  have hid' : ∀ r ∈ softTimeInterval T, ∀ u ∈ softTimeInterval T,
      U r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 T hab x).2)
  obtain ⟨CT, hCT⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ CT := fun r => hCT _ (Set.projIcc 0 T hab r).2
  have hC0 : 0 ≤ CT := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := T) hTcont hTb hC0
  have hUb : ∀ r ∈ softTimeInterval T, ∀ u ∈ softTimeInterval T,
      ‖U r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hTs : Tt s = Td s := by
    show Td ((Set.projIcc 0 T hab s : Set.Icc (0 : ℝ) T) : ℝ) = Td s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => U r s) (-(Td s)) (softTimeInterval T) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : U s s = 1 := O.prop.identity s hs
  have hHd : HasDerivWithinAt (fun r => U s r) (Td s) (softTimeInterval T) s := by
    have hGH : (fun r => U r s) s * (fun r => U s r) s = 1 := by
      show U s s * U s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ softTimeInterval T, (fun r => U s r) r * (fun r => U r s) r = 1 := by
      intro r hr
      have hc := O.prop.composition s hs r hr s hs
      change U s r ∘L U r s = U s s at hc
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ softTimeInterval T, ‖(fun r => U s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  set Q : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := ((U t s)†) * U t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => ((U s r)†) * Q * U s r)
      (((Td s)†) * Q + Q * Td s) (softTimeInterval T) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (softTimeInterval T) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ softTimeInterval T,
      P_R U r t = 1 - ((U s r)†) * Q * U s r := by
    intro r hr
    have hc := O.prop.composition t ht s hs r hr
    change U t s ∘L U s r = U t r at hc
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R U r t)
      (-(((Td s)†) * Q + Q * Td s)) (softTimeInterval T) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  exact hPd

/-- The operator `1 - P_R (U) s t` is `U_{t,s}^* U_{t,s}`. -/
lemma sde4_one_sub_P (O : SdyOps C d T μ W) (s t : ℝ) :
    1 - P_R O.U s t = ((O.U t s)†) ∘L O.U t s := by
  unfold P_R
  exact sub_sub_cancel _ _

/-- `1 - P_R (U) s t` is a unit. -/
lemma sde4_isUnit_one_sub (O : SdyOps C d T μ W) {s t : ℝ}
    (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) :
    IsUnit (1 - P_R O.U s t) := by
  have hc1 := O.prop.composition t ht s hs t ht
  have hc2 := O.prop.composition s hs t ht s hs
  rw [O.prop.identity t ht] at hc1
  rw [O.prop.identity s hs] at hc2
  have hA1 : ((O.U t s)†) ∘L ((O.U s t)†) = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc2, ContinuousLinearMap.adjoint_one]
  have hB1 : ((O.U s t)†) ∘L ((O.U t s)†) = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc1, ContinuousLinearMap.adjoint_one]
  have h1 : ∀ w, O.U t s (O.U s t w) = w := fun w => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L w) hc1
    simpa using this
  have h2 : ∀ v, ((O.U t s)†) (((O.U s t)†) v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L v) hA1
    simpa using this
  have h3 : ∀ u, ((O.U s t)†) (((O.U t s)†) u) = u := fun u => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L u) hB1
    simpa using this
  have h4 : ∀ v, O.U s t (O.U t s v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => L v) hc2
    simpa using this
  rw [sde4_one_sub_P O s t]
  refine ⟨⟨((O.U t s)†) ∘L O.U t s, O.U s t ∘L ((O.U s t)†), ?_, ?_⟩, rfl⟩
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h1, h2]; rfl
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h3, h4]; rfl

/-- The operator `X_{s,t} = (T_s)^* M_{s,t} + M_{s,t} T_s` with `M = 1 - P`. -/
noncomputable def sde4_Xop (O : SdyOps C d T μ W) (s t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  ((O.Tt s)†) ∘L (1 - P_R O.U s t) + (1 - P_R O.U s t) ∘L (O.Tt s)

/-- The Newton-type operator `G_{s,t} = ½ A_{s,t} M_{s,t}^{-1}` with `A = -P`. -/
noncomputable def sde4_G (O : SdyOps C d T μ W) (s t : ℝ) :
    Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ :=
  (1 / 2 : ℝ) • ((-P_R O.U s t) ∘L Ring.inverse (1 - P_R O.U s t))

/-- `X_{s,t}` is Hilbert-Schmidt for `s, t ∈ [0,T]`. -/
lemma sde4_Xop_isHS (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {s t : ℝ} (hs : s ∈ softTimeInterval T) :
    IsHilbertSchmidt (sde4_Xop O s t) := by
  unfold sde4_Xop
  have hT := sde4_T_HS O hWc hWb hs
  exact hl_isHilbertSchmidt_add
    (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hT) _)
    (hl_isHilbertSchmidt_comp_left _ hT)

lemma sde4_A_hasDerivWithinAt (O : SdyOps C d T μ W) {s t : ℝ}
    (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) :
    HasDerivWithinAt (fun r : ℝ => -P_R O.U r t) (sde4_Xop O s t)
      (softTimeInterval T) s := by
  have h := (sde4_P_hasDerivWithinAt O hs ht).neg
  rw [neg_neg] at h
  unfold sde4_Xop
  rw [sde4_one_sub_P O s t]
  exact h

lemma sde4_P_op_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    ContinuousOn (fun s : ℝ => P_R O.U s t) (softTimeInterval T) :=
  fun _ hs => (sde4_P_hasDerivWithinAt O hs ht).continuousWithinAt

lemma sde4_Minv_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    ContinuousOn (fun s : ℝ => Ring.inverse (1 - P_R O.U s t))
      (softTimeInterval T) := by
  intro s hs
  have hu := sde4_isUnit_one_sub O hs ht
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [IsUnit.unit_spec] at hc
  have hfcont : ContinuousWithinAt (fun r : ℝ => 1 - P_R O.U r t)
      (softTimeInterval T) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))).sub
      ((sde4_P_op_cont O ht) s hs)
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun r => 1 - P_R O.U r t)
    (g := Ring.inverse) (by simpa [IsUnit.unit_spec] using hc) hfcont

lemma sde4_Xop_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T) :
    ContinuousOn (fun s : ℝ => sde4_Xop O s t) (softTimeInterval T) := by
  have hTc := O.T_cont
  have hPc := sde4_P_op_cont O ht
  have hQc : ContinuousOn (fun s : ℝ => 1 - P_R O.U s t)
      (softTimeInterval T) := continuousOn_const.sub hPc
  have hadj : Continuous (fun A : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => A†) :=
    ContinuousLinearMap.adjoint.continuous
  have h1 : ContinuousOn (fun s : ℝ => ((O.Tt s)†) ∘L (1 - P_R O.U s t))
      (softTimeInterval T) :=
    (hadj.comp_continuousOn hTc).clm_comp hQc
  have h2 : ContinuousOn (fun s : ℝ => (1 - P_R O.U s t) ∘L (O.Tt s))
      (softTimeInterval T) :=
    hQc.clm_comp hTc
  exact h1.add h2

lemma sde4_neg_P_J_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ContinuousOn (fun s : ℝ => hlJ e (-P_R O.U s t)) (softTimeInterval T) := by
  exact ContinuousOn.congr (sde4_P_J_cont O ht e).neg
    (fun s hs => hl_neg (sde4_P_HS O hs ht) e)

lemma sde4_Xop_J_cont (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {t : ℝ} (ht : t ∈ softTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ContinuousOn (fun s : ℝ => hlJ e (sde4_Xop O s t)) (softTimeInterval T) := by
  intro s hs
  have hQ : ContinuousWithinAt (fun r : ℝ => 1 - P_R O.U r t)
      (softTimeInterval T) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ))).sub
      ((sde4_P_op_cont O ht) s hs)
  have hTJ : ContinuousWithinAt (fun r : ℝ => hlJ e (O.Tt r))
      (softTimeInterval T) s :=
    (sde4_T_J_cont O hWc hWb e) s hs
  have hA := hp_cont_right (e := e) (S := softTimeInterval T) (s₀ := s)
    (C := fun r : ℝ => 1 - P_R O.U r t)
    (X := fun r : ℝ => (O.Tt r)†)
    (fun r hr => hl_isHilbertSchmidt_adjoint
      (sde4_T_HS O hWc hWb hr)) hQ
    (hp_cont_adj (Y := fun r : ℝ => O.Tt r)
      (fun r hr => sde4_T_HS O hWc hWb hr) hs hTJ) hs
  have hB := hp_cont_left (e := e) (S := softTimeInterval T) (s₀ := s)
    (C := fun r : ℝ => 1 - P_R O.U r t)
    (X := fun r : ℝ => O.Tt r)
    (fun r hr => sde4_T_HS O hWc hWb hr) hQ hTJ hs
  have hNB : ∀ r ∈ softTimeInterval T,
      ((O.Tt r)†) ∘L (1 - P_R O.U r t) +
        (1 - P_R O.U r t) ∘L O.Tt r = sde4_Xop O r t := by
    intro r hr; rfl
  refine (hA.add hB).congr (fun r hr => ?_) ?_
  · dsimp [sde4_Xop]
    exact hl_add (hl_isHilbertSchmidt_comp_right
      (hl_isHilbertSchmidt_adjoint (sde4_T_HS O hWc hWb hr)) _)
      (hl_isHilbertSchmidt_comp_left _ (sde4_T_HS O hWc hWb hr)) e
  · dsimp [sde4_Xop]
    exact hl_add (hl_isHilbertSchmidt_comp_right
      (hl_isHilbertSchmidt_adjoint (sde4_T_HS O hWc hWb hs)) _)
      (hl_isHilbertSchmidt_comp_left _ (sde4_T_HS O hWc hWb hs)) e

lemma sde4_G_J_cont (O : SdyOps C d T μ W) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {ι : Type*} [Countable ι] (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ContinuousOn (fun s : ℝ => hlJ e (sde4_G O s t)) (softTimeInterval T) := by
  intro s hs
  have hAJ : ContinuousWithinAt (fun r : ℝ => hlJ e (-P_R O.U r t))
      (softTimeInterval T) s :=
    (sde4_neg_P_J_cont O ht e) s hs
  have hAHS : ∀ r ∈ softTimeInterval T,
      IsHilbertSchmidt (-P_R O.U r t) := fun r hr =>
    hl_isHilbertSchmidt_neg (sde4_P_HS O hr ht)
  have hMc : ContinuousWithinAt (fun r : ℝ => Ring.inverse (1 - P_R O.U r t))
      (softTimeInterval T) s := (sde4_Minv_cont O ht) s hs
  have hY := hp_cont_right (e := e) (S := softTimeInterval T) (s₀ := s)
    (C := fun r : ℝ => Ring.inverse (1 - P_R O.U r t))
    (X := fun r : ℝ => -P_R O.U r t)
    hAHS hMc hAJ hs
  refine (hY.const_smul (1 / 2 : ℝ)).congr (fun r hr => ?_) ?_
  · unfold sde4_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS r hr) _) _ e
  · unfold sde4_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS s hs) _) _ e

/-- Taylor expansion of `s ↦ hlJ e (-P_R (U) s t)` with derivative `X`. -/
lemma sde4_path_taylor (O : SdyOps C d T μ W) {B : ℝ}
    (hWc : ContinuousOn (fun p : ℝ × (Phase × Phase) => W p.1 p.2.1 p.2.2)
      (softTimeInterval T ×ˢ (univ : Set (Phase × Phase))))
    (hWb : ∀ u ∈ softTimeInterval T, ∀ a b : Phase, |W u a b| ≤ B)
    {t : ℝ} (ht : t ∈ softTimeInterval T) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 μ)) :
    ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ Set.Icc (0 : ℝ) t,
      |s' - s| < δ →
      ‖hlJ e (-P_R O.U s' t) - hlJ e (-P_R O.U s t) -
          (s' - s) • hlJ e (sde4_Xop O s t)‖ ≤ ε * |s' - s| := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  exact hp_taylor (L := 0) (U := t) (A := fun r => -P_R O.U r t)
    (X := fun r => sde4_Xop O r t)
    (fun r hr => (sde4_A_hasDerivWithinAt O (hsub hr) ht).mono hsub)
    ((sde4_Xop_cont O ht).mono hsub)
    (fun r hr => hl_isHilbertSchmidt_neg (sde4_P_HS O (hsub hr) ht))
    (fun r hr => sde4_Xop_isHS O hWc hWb (hsub hr))
    ((sde4_Xop_J_cont O hWc hWb ht e).mono hsub)

/-- `G_{s,t}` is Hilbert-Schmidt. -/
lemma sde4_G_isHS (O : SdyOps C d T μ W) {s t : ℝ}
    (hs : s ∈ softTimeInterval T) (ht : t ∈ softTimeInterval T) :
    IsHilbertSchmidt (sde4_G O s t) :=
  hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right
    (hl_isHilbertSchmidt_neg (sde4_P_HS O hs ht)) _) _

end RieszChaos.ProofsB
