module

public import RieszChaos.Proofs.RegBackward2

/-! # Backward operator equation in a prescribed transport frame -/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- The backward equation only needs a norm-continuous generator. -/
theorem zsr_backward_operator {μ : Measure Phase} {B : ℝ} (hJ : 0 < B)
    {K : ℝ → Phase → Phase → ℝ}
    {G : ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    {U : ℝ → ℝ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ}
    (hprop : IsLinearisedPropagator (Icc (0 : ℝ) B) K G U)
    (hTc : ContinuousOn G (Icc (0 : ℝ) B))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) B) (ht : t ∈ Icc (0 : ℝ) B) :
    fderivWithin ℝ (fun r => P_R U r t) (Icc (0 : ℝ) B) s 1 =
      -b_s G s + (G s)† ∘L P_R U s t + P_R U s t ∘L G s := by
  have hab : 0 ≤ B := hJ.le
  -- the propagator is the Dyson sum of the (clamped) generator
  have hTc : ContinuousOn G (Set.Icc 0 (B)) := hTc
  have hV := rb_isLinearisedPropagator_pr (K := K)
    (T := G) hab hprop.represents hTc
  have hid := IsLinearisedPropagator.unique (a := 0) (b := B)
    (K := K) (T := G)
    hprop hV hTc
  set Tt : ℝ → (Lp ℝ 2 (μ) →L[ℝ] Lp ℝ 2 (μ)) :=
    fun r => G (Set.projIcc 0 (B) hab r) with hTt
  have hid' : ∀ r ∈ Icc (0 : ℝ) B, ∀ u ∈ Icc (0 : ℝ) B,
      U r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 (B) hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := B)).exists_bound_of_continuousOn hTc
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 (B) hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := B) hTcont hTb hC0
  have hUb : ∀ r ∈ Icc (0 : ℝ) B, ∀ u ∈ Icc (0 : ℝ) B,
      ‖U r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  -- the Dyson sum at the base point and its first-variable derivative
  have hTs : Tt s = G s := by
    show G ((Set.projIcc 0 (B) hab s : Set.Icc (0 : ℝ) (B)) : ℝ) = G s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => U r s) (-(G s)) (Icc (0 : ℝ) B) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : U s s = 1 := hprop.identity s hs
  have hHd : HasDerivWithinAt (fun r => U s r) (G s) (Icc (0 : ℝ) B) s := by
    have hGH : (fun r => U r s) s * (fun r => U s r) s = 1 := by
      show U s s * U s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ Icc (0 : ℝ) B, (fun r => U s r) r * (fun r => U r s) r = 1 := by
      intro r hr
      have hc := hprop.composition s hs r hr s hs
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ Icc (0 : ℝ) B, ‖(fun r => U s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  -- the algebra: `P_{r,t}^R = 1 - (U_{s,r})^* Q U_{s,r}` on the interval
  set Q : Lp ℝ 2 (μ) →L[ℝ] Lp ℝ 2 (μ) :=
    (U t s)† * U t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => (U s r)† * Q * U s r)
      ((G s)† * Q + Q * G s) (Icc (0 : ℝ) B) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (Icc (0 : ℝ) B) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ Icc (0 : ℝ) B,
      P_R U r t = 1 - (U s r)† * Q * U s r := by
    intro r hr
    have hc := hprop.composition t ht s hs r hr
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R U r t) (-((G s)† * Q + Q * G s))
      (Icc (0 : ℝ) B) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) B) s :=
    (uniqueDiffOn_Icc hJ).uniqueDiffWithinAt hs
  have hPs : P_R U s t = 1 - Q := rfl
  rw [(hPd.hasFDerivWithinAt).fderivWithin hu]
  simp only [ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  rw [hPs]
  unfold b_s
  change -((G s)† * Q + Q * G s) =
    -(G s + (G s)†) + (G s)† * (1 - Q) + (1 - Q) * G s
  noncomm_ring


#print axioms zsr_backward_operator

end RieszChaos.ProofsB
