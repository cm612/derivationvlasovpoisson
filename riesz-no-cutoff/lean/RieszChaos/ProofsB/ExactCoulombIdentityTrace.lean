module
public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.ExactCoulombProjection
public import RieszChaos.ProofsB.FinalProjection
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.ProofsB.SoftPositivity
public import RieszChaos.Proofs.BackwardTraceLog
public import RieszChaos.Proofs.HSpath
public import RieszChaos.Proofs.KleinMass
public import RieszChaos.Proofs.RegBackward2
@[expose] public section
open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs

/-- The exact-Coulomb Vlasov frame is a `SoftVlasovFrameFields`. -/
lemma ec_frameFields {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) :
    SoftVlasovFrameFields T0 f D.Φ :=
  softVlasovFrameFields_of_isSoftVlasovFrameOn D.frame

/-- Probability of the initial one-particle measure. -/
lemma ec_isProbabilityMeasure_vlasovMeasure_zero {σ T0 : ℝ} {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} (D : ExactCoulombSetup σ T0 χ f) :
    IsProbabilityMeasure (vlasovMeasure f 0) :=
  SoftProfileCoulomb.isProbabilityMeasure_vlasovMeasure_zero D.base.limiting D.base.hT0.le

/-- Continuity in operator norm of the regularised generator `Td`. -/
lemma ec_Td_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) :
    ContinuousOn (D.ops.Td N) (softTimeInterval T0) := by
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  exact m14_regTR_continuousOn hf (ec_frameFields D) hT0 hχ hd0 (D.ops.Td_rep N)

/-- Uniform bound on the regularised pulled-back kernel. -/
lemma ec_regPulled_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
      |regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ t z z'| ≤ M := by
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  obtain ⟨B, hB0, hB⟩ := m14_regPulled_bound hf (ec_frameFields D) hT0 hχ hd0
  refine ⟨B * (softCutoffScale σ N ^ (-2 : ℝ) + softCutoffScale σ N ^ (-2 : ℝ)),
    mul_nonneg hB0 (add_nonneg (Real.rpow_nonneg hd0.le _) (Real.rpow_nonneg hd0.le _)),
    ?_⟩
  intro t ht z z'
  exact hB t ht z z'

/-- `D.ops.Td N s` is Hilbert–Schmidt. -/
lemma ec_Td_isHilbertSchmidt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {s : ℝ}
    (hs : s ∈ softTimeInterval T0) :
    IsHilbertSchmidt (D.ops.Td N s) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  obtain ⟨M, hM0, hM⟩ := ec_regPulled_bound D hN
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  exact hk_isHS (m14_reg_pulled_measurable hf (ec_frameFields D) hT0 hχ hd0 hs)
    (fun z z' => hp_bound_norm (hM s hs z z')) (D.ops.Td_rep N s hs)

/-- `P_R (Ud N) s t` is Hilbert–Schmidt. -/
lemma ec_P_isHilbertSchmidt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsHilbertSchmidt (P_R (D.ops.Ud N) s t) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  obtain ⟨C, hC0, hC⟩ := D.ops.Pkernel_bounded
  have hcont : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous
  exact hk_isHS hcont.measurable
    (fun z z' => by
      rw [Real.norm_eq_abs]
      exact hC N hN s hs t ht z z')
    (D.ops.Pkernel_rep N s hs t ht)

/-- Operator-norm derivative of `s ↦ P_R (Ud N) s t`. -/
lemma ec_P_hasDerivWithinAt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    HasDerivWithinAt (fun r : ℝ => P_R (D.ops.Ud N) r t)
      (-(((D.ops.Td N s)†) * (((D.ops.Ud N t s)†) * D.ops.Ud N t s) +
        (((D.ops.Ud N t s)†) * D.ops.Ud N t s) * (D.ops.Td N s)))
      (softTimeInterval T0) s := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  have hab : (0 : ℝ) ≤ T0 := hT0.le
  set K : ℝ → Phase → Phase → ℝ :=
    fun r => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ r
  set Td : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    D.ops.Td N
  set U : ℝ → ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    D.ops.Ud N
  have hTc : ContinuousOn Td (softTimeInterval T0) := ec_Td_continuousOn D hN
  have hTc' : ContinuousOn Td (Set.Icc 0 T0) := hTc
  have hV := rb_isLinearisedPropagator_pr (μ := vlasovMeasure f 0) (a := 0) (b := T0) hab
    (K := K) (T := Td)
    (by intro r hr; exact D.ops.Td_rep N r hr) hTc'
  have hid := IsLinearisedPropagator.unique (a := 0) (b := T0)
    (K := K) (T := Td) (D.ops.Ud_prop N) hV hTc'
  set Tt : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun r => Td (Set.projIcc 0 T0 hab r) with hTt
  have hid' : ∀ r ∈ softTimeInterval T0, ∀ u ∈ softTimeInterval T0,
      U r u = pr_U Tt r u := fun r hr u hu => hid u hu r hr
  have hTcont : Continuous Tt :=
    hTc'.comp_continuous (continuous_subtype_val.comp continuous_projIcc)
      (fun x => (Set.projIcc 0 T0 hab x).2)
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T0)).exists_bound_of_continuousOn hTc'
  have hTb : ∀ r, ‖Tt r‖ ≤ C := fun r => hC _ (Set.projIcc 0 T0 hab r).2
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hTb 0)
  obtain ⟨K0, hK0⟩ := rb_pr_U_norm_le (L := T0) hTcont hTb hC0
  have hUb : ∀ r ∈ softTimeInterval T0, ∀ u ∈ softTimeInterval T0,
      ‖U r u‖ ≤ K0 := by
    intro r hr u hu
    rw [hid' r hr u hu]
    apply hK0
    have h1 := hr.1; have h2 := hr.2; have h3 := hu.1; have h4 := hu.2
    exact abs_sub_le_iff.2 ⟨by linarith, by linarith⟩
  have hTs : Tt s = Td s := by
    show Td ((Set.projIcc 0 T0 hab s : Set.Icc (0 : ℝ) T0) : ℝ) = Td s
    rw [Set.projIcc_of_mem hab hs]
  have hGd : HasDerivWithinAt (fun r => U r s) (-(Td s)) (softTimeInterval T0) s := by
    have hd1 : HasDerivAt (fun r => pr_U Tt r s) (-(Tt s * pr_U Tt s s)) s :=
      pr_W_hasDerivAt hTcont hTb s s
    rw [pr_U_self, mul_one, hTs] at hd1
    exact (hd1.hasDerivWithinAt).congr (fun r hr => hid' r hr s hs) (hid' s hs s hs)
  have hUs : U s s = 1 := (D.ops.Ud_prop N).identity s hs
  have hHd : HasDerivWithinAt (fun r => U s r) (Td s) (softTimeInterval T0) s := by
    have hGH : (fun r => U r s) s * (fun r => U s r) s = 1 := by
      show U s s * U s s = 1
      rw [hUs, one_mul]
    have hHG : ∀ r ∈ softTimeInterval T0, (fun r => U s r) r * (fun r => U r s) r = 1 := by
      intro r hr
      have hc := (D.ops.Ud_prop N).composition s hs r hr s hs
      change U s r ∘L U r s = U s s at hc
      rw [hUs] at hc
      exact hc
    have hHb : ∀ r ∈ softTimeInterval T0, ‖(fun r => U s r) r‖ ≤ K0 :=
      fun r hr => hUb s hs r hr
    have h := rb_inv_hasDerivWithinAt hGd hGH hHG hHb
    rw [hUs] at h
    simpa using h
  set Q : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
    ((U t s)†) * U t s with hQ
  have hA := rb_adjoint_hasDerivWithinAt hHd
  have hF : HasDerivWithinAt (fun r => ((U s r)†) * Q * U s r)
      (((Td s)†) * Q + Q * Td s) (softTimeInterval T0) s := by
    have h := (hA.mul (hasDerivWithinAt_const s (softTimeInterval T0) Q)).mul hHd
    convert h using 1
    simp [hUs, ContinuousLinearMap.adjoint_one]
  have hPr : ∀ r ∈ softTimeInterval T0,
      P_R U r t = 1 - ((U s r)†) * Q * U s r := by
    intro r hr
    have hc := (D.ops.Ud_prop N).composition t ht s hs r hr
    change U t s ∘L U s r = U t r at hc
    unfold P_R
    rw [← hc, ContinuousLinearMap.adjoint_comp, hQ]
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc]
  have hPd : HasDerivWithinAt (fun r => P_R U r t)
      (-(((Td s)†) * Q + Q * Td s)) (softTimeInterval T0) s := by
    have h := hF.const_sub 1
    exact h.congr (fun r hr => hPr r hr) (hPr s hs)
  exact hPd

/-- Hilbert–Schmidt continuity of `s ↦ P_R (Ud N) s t`. -/
lemma ec_P_J_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (P_R (D.ops.Ud N) s t)) (softTimeInterval T0) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  obtain ⟨C, hC0, hC⟩ := D.ops.Pkernel_bounded
  refine hk_continuousOn e (S := softTimeInterval T0) (Top := fun s => P_R (D.ops.Ud N) s t)
    (kk := fun s => D.ops.Pkernel N s t) (C := C / softCutoffScale σ N) ?_ ?_ ?_ ?_
  · intro s hs
    exact (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  · intro s hs z z'
    rw [Real.norm_eq_abs]
    exact hC N hN s hs t ht z z'
  · intro s hs
    exact D.ops.Pkernel_rep N s hs t ht
  · intro z z'
    have hmap : ContinuousOn (fun s : ℝ => ((s, t), (z, z'))) (softTimeInterval T0) :=
      (continuous_id.prodMk continuous_const).prodMk continuous_const |>.continuousOn
    refine (D.ops.Pkernel_joint_continuous N).comp hmap ?_
    intro s hs
    exact ⟨⟨hs, ht⟩, Set.mem_univ _⟩

/-- Hilbert–Schmidt continuity of `s ↦ Td N s`. -/
lemma ec_Td_J_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N)
    {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s => hlJ e (D.ops.Td N s)) (softTimeInterval T0) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hf := D.base.limiting
  have hT0 := D.base.hT0
  have hχ := D.base.cutoff
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos hN
  obtain ⟨M, hM0, hM⟩ := ec_regPulled_bound D hN
  refine hk_continuousOn e (S := softTimeInterval T0)
    (Top := fun s => D.ops.Td N s)
    (kk := fun s => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)
    (C := M) ?_ ?_ ?_ ?_
  · intro s hs
    exact m14_reg_pulled_measurable hf (ec_frameFields D) hT0 hχ hd0 hs
  · intro s hs z z'
    exact hp_bound_norm (hM s hs z z')
  · intro s hs
    exact D.ops.Td_rep N s hs
  · intro z z'
    exact m14_regPulled_continuousOn_time hf (ec_frameFields D) hT0 hχ hd0 z z'

/-- The operator `X_{s,t} = (T_s)^* M_{s,t} + M_{s,t} T_s` with `M = 1 - P`. -/
noncomputable def ec_Xop {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  ((D.ops.Td N s)†) ∘L (1 - P_R (D.ops.Ud N) s t) +
    (1 - P_R (D.ops.Ud N) s t) ∘L (D.ops.Td N s)

/-- The Newton-type operator `G_{s,t} = ½ A_{s,t} M_{s,t}^{-1}` with `A = -P`. -/
noncomputable def ec_G {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0) :=
  (1 / 2 : ℝ) • ((-P_R (D.ops.Ud N) s t) ∘L
    Ring.inverse (1 - P_R (D.ops.Ud N) s t))

lemma ec_one_sub_P {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (s t : ℝ) :
    1 - P_R (D.ops.Ud N) s t = ((D.ops.Ud N t s)†) ∘L D.ops.Ud N t s := by
  unfold P_R
  exact sub_sub_cancel _ _

lemma ec_isUnit_one_sub {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsUnit (1 - P_R (D.ops.Ud N) s t) := by
  have hc1 := (D.ops.Ud_prop N).composition t ht s hs t ht
  have hc2 := (D.ops.Ud_prop N).composition s hs t ht s hs
  rw [(D.ops.Ud_prop N).identity t ht] at hc1
  rw [(D.ops.Ud_prop N).identity s hs] at hc2
  have hA1 : ((D.ops.Ud N t s)†) ∘L ((D.ops.Ud N s t)†) = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc2, ContinuousLinearMap.adjoint_one]
  have hB1 : ((D.ops.Ud N s t)†) ∘L ((D.ops.Ud N t s)†) = 1 := by
    rw [← ContinuousLinearMap.adjoint_comp, hc1, ContinuousLinearMap.adjoint_one]
  have h1 : ∀ w, D.ops.Ud N t s (D.ops.Ud N s t w) = w := fun w => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => L w) hc1
    simpa using this
  have h2 : ∀ v, ((D.ops.Ud N t s)†) (((D.ops.Ud N s t)†) v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => L v) hA1
    simpa using this
  have h3 : ∀ u, ((D.ops.Ud N s t)†) (((D.ops.Ud N t s)†) u) = u := fun u => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => L u) hB1
    simpa using this
  have h4 : ∀ v, D.ops.Ud N s t (D.ops.Ud N t s v) = v := fun v => by
    have := congrArg (fun L : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => L v) hc2
    simpa using this
  rw [ec_one_sub_P D N s t]
  refine ⟨⟨((D.ops.Ud N t s)†) ∘L D.ops.Ud N t s,
    D.ops.Ud N s t ∘L ((D.ops.Ud N s t)†), ?_, ?_⟩, rfl⟩
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h1, h2]; rfl
  · ext v
    simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [h3, h4]; rfl

lemma ec_Xop_isHilbertSchmidt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsHilbertSchmidt (ec_Xop D N s t) := by
  unfold ec_Xop
  have hT := ec_Td_isHilbertSchmidt D (by omega : 0 < N) hs
  have hP := ec_P_isHilbertSchmidt D hN hs ht
  exact hl_isHilbertSchmidt_add
    (hl_isHilbertSchmidt_comp_right (hl_isHilbertSchmidt_adjoint hT) _)
    (hl_isHilbertSchmidt_comp_left _ hT)

lemma ec_A_hasDerivWithinAt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    HasDerivWithinAt (fun r : ℝ => -P_R (D.ops.Ud N) r t) (ec_Xop D N s t)
      (softTimeInterval T0) s := by
  have h := (ec_P_hasDerivWithinAt D hN hs ht).neg
  rw [neg_neg] at h
  unfold ec_Xop
  rw [ec_one_sub_P D N s t]
  exact h

lemma ec_P_op_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun s : ℝ => P_R (D.ops.Ud N) s t) (softTimeInterval T0) :=
  fun s hs => (ec_P_hasDerivWithinAt D hN hs ht).continuousWithinAt

lemma ec_Minv_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun s : ℝ => Ring.inverse (1 - P_R (D.ops.Ud N) s t))
      (softTimeInterval T0) := by
  intro s hs
  have hu := ec_isUnit_one_sub D N hs ht
  have hc := NormedRing.inverse_continuousAt hu.unit
  rw [IsUnit.unit_spec] at hc
  have hfcont : ContinuousWithinAt (fun r : ℝ => 1 - P_R (D.ops.Ud N) r t)
      (softTimeInterval T0) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0)))).sub ((ec_P_op_continuousOn D hN ht) s hs)
  exact ContinuousAt.comp_continuousWithinAt
    (f := fun r => 1 - P_R (D.ops.Ud N) r t)
    (g := Ring.inverse) (by simpa [IsUnit.unit_spec] using hc) hfcont

lemma ec_Xop_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) :
    ContinuousOn (fun s : ℝ => ec_Xop D N s t) (softTimeInterval T0) := by
  have hTc := ec_Td_continuousOn D hN
  have hPc := ec_P_op_continuousOn D hN ht
  have hQc : ContinuousOn (fun s : ℝ => 1 - P_R (D.ops.Ud N) s t)
      (softTimeInterval T0) := continuousOn_const.sub hPc
  have hadj : Continuous (fun A : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0) => A†) := ContinuousLinearMap.adjoint.continuous
  have h1 : ContinuousOn (fun s : ℝ => ((D.ops.Td N s)†) ∘L
      (1 - P_R (D.ops.Ud N) s t)) (softTimeInterval T0) :=
    (hadj.comp_continuousOn hTc).clm_comp hQc
  have h2 : ContinuousOn (fun s : ℝ => (1 - P_R (D.ops.Ud N) s t) ∘L
      (D.ops.Td N s)) (softTimeInterval T0) :=
    hQc.clm_comp hTc
  exact h1.add h2

lemma ec_neg_P_J_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s : ℝ => hlJ e (-P_R (D.ops.Ud N) s t))
      (softTimeInterval T0) := by
  exact ContinuousOn.congr (ec_P_J_cont D hN ht e).neg
    (fun s hs => hl_neg (ec_P_isHilbertSchmidt D hN hs ht) e)

lemma ec_Xop_J_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 0 < N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s : ℝ => hlJ e (ec_Xop D N s t)) (softTimeInterval T0) := by
  intro s hs
  have hQ : ContinuousWithinAt (fun r : ℝ => 1 - P_R (D.ops.Ud N) r t)
      (softTimeInterval T0) s :=
    (continuousWithinAt_const (b := (1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ]
      Lp ℝ 2 (vlasovMeasure f 0)))).sub ((ec_P_op_continuousOn D hN ht) s hs)
  have hTJ : ContinuousWithinAt (fun r : ℝ => hlJ e (D.ops.Td N r))
      (softTimeInterval T0) s :=
    (ec_Td_J_cont D hN e) s hs
  have hA := hp_cont_right (e := e) (S := softTimeInterval T0) (s₀ := s)
    (C := fun r : ℝ => 1 - P_R (D.ops.Ud N) r t)
    (X := fun r : ℝ => (D.ops.Td N r)†)
    (fun r hr => hl_isHilbertSchmidt_adjoint
      (ec_Td_isHilbertSchmidt D hN hr)) hQ
    (hp_cont_adj (Y := fun r : ℝ => D.ops.Td N r)
      (fun r hr => ec_Td_isHilbertSchmidt D hN hr) hs hTJ) hs
  have hB := hp_cont_left (e := e) (S := softTimeInterval T0) (s₀ := s)
    (C := fun r : ℝ => 1 - P_R (D.ops.Ud N) r t)
    (X := fun r : ℝ => D.ops.Td N r)
    (fun r hr => ec_Td_isHilbertSchmidt D hN hr) hQ hTJ hs
  have hNB : ∀ r ∈ softTimeInterval T0,
      ((D.ops.Td N r)†) ∘L (1 - P_R (D.ops.Ud N) r t) +
        (1 - P_R (D.ops.Ud N) r t) ∘L D.ops.Td N r = ec_Xop D N r t := by
    intro r hr; rfl
  refine (hA.add hB).congr (fun r hr => ?_) ?_
  · dsimp [ec_Xop]
    exact hl_add (hl_isHilbertSchmidt_comp_right
      (hl_isHilbertSchmidt_adjoint (ec_Td_isHilbertSchmidt D hN hr)) _)
      (hl_isHilbertSchmidt_comp_left _ (ec_Td_isHilbertSchmidt D hN hr)) e
  · dsimp [ec_Xop]
    exact hl_add (hl_isHilbertSchmidt_comp_right
      (hl_isHilbertSchmidt_adjoint (ec_Td_isHilbertSchmidt D hN hs)) _)
      (hl_isHilbertSchmidt_comp_left _ (ec_Td_isHilbertSchmidt D hN hs)) e

lemma ec_G_J_continuousOn {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ContinuousOn (fun s : ℝ => hlJ e (ec_G D N s t)) (softTimeInterval T0) := by
  intro s hs
  have hAJ : ContinuousWithinAt (fun r : ℝ => hlJ e (-P_R (D.ops.Ud N) r t))
      (softTimeInterval T0) s :=
    (ec_neg_P_J_continuousOn D hN ht e) s hs
  have hAHS : ∀ r ∈ softTimeInterval T0,
      IsHilbertSchmidt (-P_R (D.ops.Ud N) r t) := fun r hr =>
    hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN hr ht)
  have hMc : ContinuousWithinAt (fun r : ℝ => Ring.inverse (1 - P_R (D.ops.Ud N) r t))
      (softTimeInterval T0) s := (ec_Minv_continuousOn D (by omega : 0 < N) ht) s hs
  have hY := hp_cont_right (e := e) (S := softTimeInterval T0) (s₀ := s)
    (C := fun r : ℝ => Ring.inverse (1 - P_R (D.ops.Ud N) r t))
    (X := fun r : ℝ => -P_R (D.ops.Ud N) r t)
    hAHS hMc hAJ hs
  refine (hY.const_smul (1 / 2 : ℝ)).congr (fun r hr => ?_) ?_
  · unfold ec_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS r hr) _) _ e
  · unfold ec_G
    exact hl_smul (hl_isHilbertSchmidt_comp_right (hAHS s hs) _) _ e

lemma ec_path_taylor {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {ι : Type*} [Countable ι]
    (e : HilbertBasis ι ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ∀ s ∈ Set.Icc (0 : ℝ) t, ∀ ε > 0, ∃ δ > 0, ∀ s' ∈ Set.Icc (0 : ℝ) t,
      |s' - s| < δ →
      ‖hlJ e (-P_R (D.ops.Ud N) s' t) - hlJ e (-P_R (D.ops.Ud N) s t) -
          (s' - s) • hlJ e (ec_Xop D N s t)‖ ≤ ε * |s' - s| := by
  have hsub : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  exact hp_taylor (L := 0) (U := t) (A := fun r => -P_R (D.ops.Ud N) r t)
    (X := fun r => ec_Xop D N r t)
    (fun r hr => (ec_A_hasDerivWithinAt D (by omega : 0 < N) (hsub hr) ht).mono hsub)
    ((ec_Xop_continuousOn D (by omega : 0 < N) ht).mono hsub)
    (fun r hr => hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN (hsub hr) ht))
    (fun r hr => ec_Xop_isHilbertSchmidt D hN (hsub hr) ht)
    ((ec_Xop_J_continuousOn D (by omega : 0 < N) ht e).mono hsub)

lemma ec_G_isHilbertSchmidt {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) :
    IsHilbertSchmidt (ec_G D N s t) :=
  hl_isHilbertSchmidt_smul (hl_isHilbertSchmidt_comp_right
    (hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN hs ht)) _) _

lemma ec_G_eigen {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) {r t : ℝ}
    (hr : r ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (res : HasSpectralResolution (-P_R (D.ops.Ud N) r t)) (i : res.ι) :
    ec_G D N r t (res.b i) = km_dg (res.lam i) • res.b i := by
  have hu := ec_isUnit_one_sub D N hr ht
  have hM : Ring.inverse (1 - P_R (D.ops.Ud N) r t) *
      (1 + -P_R (D.ops.Ud N) r t) = 1 := by
    rw [← sub_eq_add_neg]
    exact Ring.inverse_mul_cancel _ hu
  exact bt_G_eigen (-P_R (D.ops.Ud N) r t) _ res hM i

lemma ec_inner_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    {κ : Type*} (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ =
      ⟪hlJ e (-P_R (D.ops.Ud N) s t), hlJ e (D.ops.Td N s)⟫_ℝ := by
  have hu := ec_isUnit_one_sub D N hs ht
  have hMN : (1 - P_R (D.ops.Ud N) s t) *
      Ring.inverse (1 - P_R (D.ops.Ud N) s t) = 1 :=
    Ring.mul_inverse_cancel _ hu
  have hNM : Ring.inverse (1 - P_R (D.ops.Ud N) s t) *
      (1 - P_R (D.ops.Ud N) s t) = 1 :=
    Ring.inverse_mul_cancel _ hu
  have hPa : (P_R (D.ops.Ud N) s t)† = P_R (D.ops.Ud N) s t := by
    unfold P_R
    rw [map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.adjoint_comp,
      ContinuousLinearMap.adjoint_adjoint]
  have hMa : (1 - P_R (D.ops.Ud N) s t)† = 1 - P_R (D.ops.Ud N) s t := by
    rw [map_sub, ContinuousLinearMap.adjoint_one, hPa]
  have hAa : (-P_R (D.ops.Ud N) s t)† = -P_R (D.ops.Ud N) s t := by
    rw [map_neg, hPa]
  have hMA : (1 - P_R (D.ops.Ud N) s t) * (-P_R (D.ops.Ud N) s t) =
      (-P_R (D.ops.Ud N) s t) * (1 - P_R (D.ops.Ud N) s t) := by
    noncomm_ring
  have hA := hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN hs ht)
  have hT := ec_Td_isHilbertSchmidt D (by omega : 0 < N) hs
  exact bt_inner_alg (-P_R (D.ops.Ud N) s t) (1 - P_R (D.ops.Ud N) s t)
    (Ring.inverse (1 - P_R (D.ops.Ud N) s t)) (D.ops.Td N s) e hA hT
    hMN hNM hMa hAa hMA

lemma ec_pairing_eq {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ =
      - kernelPairing (vlasovMeasure f 0) (D.ops.Pkernel N s t)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  rw [ec_inner_eq D hN hs ht e, hl_neg (ec_P_isHilbertSchmidt D hN hs ht) e, inner_neg_left]
  congr 1
  obtain ⟨M, hM0, hM⟩ := ec_regPulled_bound D (by omega : 0 < N)
  obtain ⟨C, hC0, hC⟩ := D.ops.Pkernel_bounded
  unfold kernelPairing
  have hPm : Measurable (fun p : Phase × Phase =>
      D.ops.Pkernel N s t p.1 p.2) :=
    (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous.measurable
  have hKm : Measurable (fun p : Phase × Phase =>
      regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s p.1 p.2) :=
    m14_reg_pulled_measurable D.base.limiting (ec_frameFields D) D.base.hT0
      D.base.cutoff (softCutoffScale_pos (by omega : 0 < N)) hs
  exact hk_inner (μ := vlasovMeasure f 0) e
    (k := D.ops.Pkernel N s t)
    (l := regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)
    hPm
    (fun z z' => by rw [Real.norm_eq_abs]; exact hC N hN s hs t ht z z')
    hKm
    (fun z z' => by rw [Real.norm_eq_abs]; exact hM s hs z z')
    (D.ops.Pkernel_rep N s hs t ht) (D.ops.Td_rep N s hs)

theorem ec_deriv {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) t) :
    HasDerivWithinAt (fun r : ℝ => RieszChaos.m (-P_R (D.ops.Ud N) r t))
      ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ (Set.Icc (0 : ℝ) t) s := by
  have hsP : ∀ r ∈ Set.Icc (0 : ℝ) t, r ∈ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hsP' : s ∈ softTimeInterval T0 := hsP s hs
  have hres : ∀ r ∈ Set.Icc (0 : ℝ) t,
      Nonempty (HasSpectralResolution (-P_R (D.ops.Ud N) r t)) := fun r hr =>
    bt_spectral (D.ops.Ud_prop N) (hsP r hr) ht
      (hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN (hsP r hr) ht))
  have hsand : ∀ r ∈ Set.Icc (0 : ℝ) t,
      ⟪hlJ e (ec_G D N s t), hlJ e (-P_R (D.ops.Ud N) r t - -P_R (D.ops.Ud N) s t)⟫_ℝ ≤
          RieszChaos.m (-P_R (D.ops.Ud N) r t) - RieszChaos.m (-P_R (D.ops.Ud N) s t) ∧
        RieszChaos.m (-P_R (D.ops.Ud N) r t) - RieszChaos.m (-P_R (D.ops.Ud N) s t) ≤
          ⟪hlJ e (ec_G D N r t), hlJ e (-P_R (D.ops.Ud N) r t - -P_R (D.ops.Ud N) s t)⟫_ℝ := by
    intro r hr
    have hBA := hl_isHilbertSchmidt_sub
      (hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN (hsP r hr) ht))
      (hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN hsP' ht))
    exact bt_sandwich (-P_R (D.ops.Ud N) s t) (-P_R (D.ops.Ud N) r t)
      (ec_G D N s t) (ec_G D N r t)
      (hres s hs).some (hres r hr).some e
      (ec_G_isHilbertSchmidt D hN hsP' ht)
      (ec_G_isHilbertSchmidt D hN (hsP r hr) ht) hBA
      (ec_G_eigen D N hsP' ht (hres s hs).some)
      (ec_G_eigen D N (hsP r hr) ht (hres r hr).some)
  have htay := ec_path_taylor D hN ht e s hs
  have hGc : ContinuousWithinAt (fun r : ℝ => hlJ e (ec_G D N r t))
      (Set.Icc (0 : ℝ) t) s :=
    ((ec_G_J_continuousOn D hN ht e) s hsP').mono (fun r hr => hsP r hr)
  rw [hasDerivWithinAt_iff_isLittleO]
  refine Asymptotics.isLittleO_iff.2 fun c hc => ?_
  have hgX : ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ =
      ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ := rfl
  obtain ⟨ε, hεpos, hε1, hε2⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧
      ε ≤ c / (2 * (‖hlJ e (ec_G D N s t)‖ + 1)) :=
    ⟨min (c / (2 * (‖hlJ e (ec_G D N s t)‖ + 1))) 1, lt_min (by positivity) one_pos,
      min_le_right _ _, min_le_left _ _⟩
  obtain ⟨δ₁, hδ₁, hT⟩ := htay ε hεpos
  have hη : 0 < c / (2 * (‖hlJ e (ec_Xop D N s t)‖ + 1)) := by positivity
  obtain ⟨δ₂, hδ₂, hG⟩ := Metric.continuousWithinAt_iff.1 hGc _ hη
  refine hp_eventually_nhdsWithin ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun r' hr' hrδ => ?_⟩
  have hPr : IsHilbertSchmidt (-P_R (D.ops.Ud N) r' t) :=
    hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN (hsP r' hr') ht)
  have hPs : IsHilbertSchmidt (-P_R (D.ops.Ud N) s t) :=
    hl_isHilbertSchmidt_neg (ec_P_isHilbertSchmidt D hN hsP' ht)
  obtain ⟨hL, hU⟩ := hsand r' hr'
  have hD : hlJ e (-P_R (D.ops.Ud N) r' t - -P_R (D.ops.Ud N) s t) =
      hlJ e (-P_R (D.ops.Ud N) r' t) - hlJ e (-P_R (D.ops.Ud N) s t) := hl_sub hPr hPs e
  rw [hD] at hL hU
  have hTr := hT r' hr' (lt_of_lt_of_le hrδ (min_le_left _ _))
  have hGr' : dist (hlJ e (ec_G D N r' t)) (hlJ e (ec_G D N s t)) <
      c / (2 * (‖hlJ e (ec_Xop D N s t)‖ + 1)) :=
    hG hr' (by rw [Real.dist_eq]; exact lt_of_lt_of_le hrδ (min_le_right _ _))
  rw [dist_eq_norm] at hGr'
  show ‖RieszChaos.m (-P_R (D.ops.Ud N) r' t) - RieszChaos.m (-P_R (D.ops.Ud N) s t) -
      (r' - s) * ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ‖ ≤ c * ‖r' - s‖
  set g := hlJ e (ec_G D N s t) with hg
  set g' := hlJ e (ec_G D N r' t) with hg'
  set X := hlJ e (ec_Xop D N s t) with hXd
  set Dd := hlJ e (-P_R (D.ops.Ud N) r' t) - hlJ e (-P_R (D.ops.Ud N) s t) with hDd
  set φr := RieszChaos.m (-P_R (D.ops.Ud N) r' t) with hφr
  set φs := RieszChaos.m (-P_R (D.ops.Ud N) s t) with hφs
  have hIR : ⟪g, Dd⟫_ℝ - (r' - s) * ⟪g, X⟫_ℝ = ⟪g, Dd - (r' - s) • X⟫_ℝ := by
    simp only [inner_sub_right, real_inner_smul_right]
  have hR1 := abs_le.1 (abs_real_inner_le_norm g (Dd - (r' - s) • X))
  have hG1 : ⟪g', Dd⟫_ℝ - ⟪g, Dd⟫_ℝ = ⟪g' - g, Dd⟫_ℝ := (inner_sub_left _ _ _).symm
  have hG2 := abs_le.1 (abs_real_inner_le_norm (g' - g) Dd)
  have hDdb : ‖Dd‖ ≤ (‖X‖ + 1) * |r' - s| := by
    have h1 : Dd = (r' - s) • X + (Dd - (r' - s) • X) := by abel
    calc ‖Dd‖ = ‖(r' - s) • X + (Dd - (r' - s) • X)‖ := by rw [← h1]
      _ ≤ ‖(r' - s) • X‖ + ‖Dd - (r' - s) • X‖ := norm_add_le _ _
      _ ≤ |r' - s| * ‖X‖ + ε * |r' - s| := by
          rw [norm_smul, Real.norm_eq_abs]
          exact add_le_add (le_of_eq (by ring)) hTr
      _ ≤ (‖X‖ + 1) * |r' - s| := by
          nlinarith [abs_nonneg (r' - s), norm_nonneg X]
  have hkey1 : ‖g' - g‖ * ‖Dd‖ ≤ c / 2 * |r' - s| := by
    have hq : ‖g' - g‖ * (‖X‖ + 1) ≤ c / 2 := by
      have hpos : (0 : ℝ) < 2 * (‖X‖ + 1) := by positivity
      rw [lt_div_iff₀ hpos] at hGr'
      nlinarith
    calc ‖g' - g‖ * ‖Dd‖ ≤ ‖g' - g‖ * ((‖X‖ + 1) * |r' - s|) :=
          mul_le_mul_of_nonneg_left hDdb (norm_nonneg _)
      _ = (‖g' - g‖ * (‖X‖ + 1)) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  have hkey2 : ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ c / 2 * |r' - s| := by
    have hpos : (0 : ℝ) < 2 * (‖g‖ + 1) := by positivity
    have hq : ε * (‖g‖ + 1) ≤ c / 2 := by
      rw [le_div_iff₀ hpos] at hε2
      nlinarith
    calc ‖g‖ * ‖Dd - (r' - s) • X‖ ≤ ‖g‖ * (ε * |r' - s|) :=
          mul_le_mul_of_nonneg_left hTr (norm_nonneg _)
      _ = (ε * ‖g‖) * |r' - s| := by ring
      _ ≤ c / 2 * |r' - s| := by
          apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
          nlinarith [norm_nonneg g]
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith [abs_nonneg (r' - s)]

theorem ec_pairing_integral_eq_m {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) {t : ℝ}
    (ht : t ∈ softTimeInterval T0) (ht0 : 0 ≤ t) {κ : Type*} [Countable κ]
    (e : HilbertBasis κ ℝ (Lp ℝ 2 (vlasovMeasure f 0))) :
    IntervalIntegrable (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
        (D.ops.Pkernel N s t)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) volume 0 t ∧
      (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
        (D.ops.Pkernel N s t)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) =
        RieszChaos.m (A_t_R (D.ops.Ud N) t) := by
  haveI := ec_isProbabilityMeasure_vlasovMeasure_zero D
  have hIcc : Set.Icc (0 : ℝ) t ⊆ softTimeInterval T0 :=
    fun r hr => ⟨hr.1, hr.2.trans ht.2⟩
  have hF_cont : ContinuousOn (fun s : ℝ =>
      ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ) (Set.Icc 0 t) :=
    (ContinuousOn.inner (ec_G_J_continuousOn D hN ht e)
      (ec_Xop_J_continuousOn D (by omega : 0 < N) ht e)).mono hIcc
  have hKF : ∀ s ∈ Set.Icc (0 : ℝ) t, kernelPairing (vlasovMeasure f 0)
      (D.ops.Pkernel N s t)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s) =
      -⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ := fun s hs => by
    have := ec_pairing_eq D hN (hIcc hs) ht e
    linarith
  have hK_cont : ContinuousOn (fun s : ℝ => kernelPairing (vlasovMeasure f 0)
      (D.ops.Pkernel N s t)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s))
      (Set.Icc 0 t) :=
    (hF_cont.neg).congr hKF
  have hφc : ContinuousOn (fun s : ℝ => RieszChaos.m (-P_R (D.ops.Ud N) s t))
      (Set.Icc 0 t) := fun s hs => (ec_deriv D hN ht e hs).continuousWithinAt
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun s : ℝ => RieszChaos.m (-P_R (D.ops.Ud N) s t))
        ⟪hlJ e (ec_G D N x t), hlJ e (ec_Xop D N x t)⟫_ℝ x := fun x hx =>
    (ec_deriv D hN ht e (Set.Ioo_subset_Icc_self hx)).hasDerivAt
      (Icc_mem_nhds hx.1 hx.2)
  have hFint := hF_cont.intervalIntegrable_of_Icc (μ := volume) ht0
  have hFT := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht0 hφc hderiv hFint
  have hKint := hK_cont.intervalIntegrable_of_Icc (μ := volume) ht0
  have hKeq : (∫ s in (0 : ℝ)..t, kernelPairing (vlasovMeasure f 0)
      (D.ops.Pkernel N s t)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ s)) =
      -∫ s in (0 : ℝ)..t,
        ⟪hlJ e (ec_G D N s t), hlJ e (ec_Xop D N s t)⟫_ℝ := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le ht0] at hs
    exact hKF s hs
  refine ⟨hKint, ?_⟩
  rw [hKeq, hFT]
  have hPt : P_R (D.ops.Ud N) t t = 0 := by
    unfold P_R
    rw [(D.ops.Ud_prop N).identity t ht]
    ext x
    simp
  have hm0 : RieszChaos.m (-P_R (D.ops.Ud N) t t) = 0 := by
    rw [hPt, neg_zero, RieszChaos.m_zero]
  show -(RieszChaos.m (-P_R (D.ops.Ud N) t t) -
    RieszChaos.m (-P_R (D.ops.Ud N) 0 t)) = RieszChaos.m (A_t_R (D.ops.Ud N) t)
  rw [hm0]
  unfold A_t_R
  ring

end RieszChaos.ProofsB
