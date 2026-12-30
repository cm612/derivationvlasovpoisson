module

public import RieszChaos.ProofsB.E4Disc.DiscForceBounds
public import RieszChaos.ProofsB.E4Disc.ChainingPrime
public import RieszChaos.ProofsB.E4Free.E4FreeQuadFinal
public import RieszChaos.ProofsB.E4Free.E4FreeQuadBoundA
public import RieszChaos.ProofsB.E3Grad.E3GradClosing
public import RieszChaos.ProofsB.M2TruncatedQuadraticAvg

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc
open RieszChaos.ProofsB.E3

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma beG_sub {Q₁ Q₂ : Phase → Phase → ℝ}
    (h₁ : Differentiable ℝ (fun p : Phase × Phase => Q₁ p.1 p.2))
    (h₂ : Differentiable ℝ (fun p : Phase × Phase => Q₂ p.1 p.2)) (z z' : Phase) :
    beG (fun z z' => Q₁ z z' - Q₂ z z') z z' = beG Q₁ z z' - beG Q₂ z z' := by
  have hsub : Differentiable ℝ (fun p : Phase × Phase =>
      (fun z z' => Q₁ z z' - Q₂ z z') p.1 p.2) := by
    have hfun : (fun p : Phase × Phase => (fun z z' => Q₁ z z' - Q₂ z z') p.1 p.2) =
        (fun p : Phase × Phase => Q₁ p.1 p.2) - (fun p : Phase × Phase => Q₂ p.1 p.2) := rfl
    rw [hfun]
    exact h₁.sub h₂
  rw [beG_eq_comp_inr (Q := fun z z' => Q₁ z z' - Q₂ z z') hsub z z',
    beG_eq_comp_inr h₁ z z', beG_eq_comp_inr h₂ z z']
  have hfder : fderiv ℝ (fun p : Phase × Phase =>
        (fun z z' => Q₁ z z' - Q₂ z z') p.1 p.2) (z, z') =
      fderiv ℝ (fun p : Phase × Phase => Q₁ p.1 p.2) (z, z') -
        fderiv ℝ (fun p : Phase × Phase => Q₂ p.1 p.2) (z, z') := by
    have hfun : (fun p : Phase × Phase => (fun z z' => Q₁ z z' - Q₂ z z') p.1 p.2) =
        (fun p : Phase × Phase => Q₁ p.1 p.2) - (fun p : Phase × Phase => Q₂ p.1 p.2) := rfl
    rw [hfun, fderiv_sub (h₁ (z, z')) (h₂ (z, z'))]
  rw [hfder]
  ext v
  simp

lemma physKernel_beG_sub_eq_increment (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t t' : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (ht' : t' ∈ softTimeInterval T0) :
    (fun z z' =>
        beG (fun z z' => exactCoulombPhysicalKernel D N t' s z z') z z' -
          beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') z z') =
      beG (physIncrementKernel D N s t t') := by
  have hcd1 : Differentiable ℝ (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t' s p.1 p.2) :=
    (contDiff_physKernel_phase (N := N) D hs ht').differentiable one_ne_zero
  have hcd2 : Differentiable ℝ (fun p : Phase × Phase =>
      exactCoulombPhysicalKernel D N t s p.1 p.2) :=
    (contDiff_physKernel_phase (N := N) D hs ht).differentiable one_ne_zero
  funext z z'
  rw [← beG_sub hcd1 hcd2 z z']
  congr 1

/-- Reordering the distinct-triple sum as a sum over `(i,k)` of the inner
product of the `j`-sum with the force kernel. -/
lemma tripleDotSum_eq_sum_inner_sum {N : ℕ} (g : Phase → Phase → Pos)
    (L : Phase → Phase → Pos) (Z : Config N) :
    tripleDotSum g L N Z =
      ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ k : Fin N,
        if k ≠ i then
          inner ℝ (∑ j ∈ (Finset.univ.erase i).erase k, g (Z i) (Z j)) (L (Z i) (Z k))
        else 0 := by
  classical
  unfold tripleDotSum indeA tripleDotKernel
  congr 1
  have hinner : ∀ i : Fin N,
      (∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ j ≠ k ∧ i ≠ k then inner ℝ (g (Z i) (Z j)) (L (Z i) (Z k)) else 0) =
      ∑ k : Fin N, if k ≠ i then
        ∑ j ∈ (Finset.univ.erase i).erase k, inner ℝ (g (Z i) (Z j)) (L (Z i) (Z k))
        else 0 := by
    intro i
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hki : k ≠ i
    · rw [ite_eq_left hki, ← sum_inner, ← Finset.sum_filter, sum_inner]
      have hset : (Finset.univ.erase i).erase k =
          Finset.univ.filter (fun j : Fin N => i ≠ j ∧ j ≠ k ∧ i ≠ k) := by
        ext j
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, and_true, true_and]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨Ne.symm h2, h1, Ne.symm hki⟩
        · rintro ⟨h1, h2, h3⟩
          exact ⟨h2, Ne.symm h1⟩
      rw [hset]
    · have hik : i = k := by
        by_contra h
        exact hki (Ne.symm h)
      rw [ite_eq_right hki]
      have hL : (∑ j : Fin N, if i ≠ j ∧ j ≠ k ∧ i ≠ k then
          inner ℝ (g (Z i) (Z j)) (L (Z i) (Z k)) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        have hnot : ¬ (i ≠ j ∧ j ≠ k ∧ i ≠ k) := by
          intro h; exact h.2.2 hik
        rw [ite_eq_right hnot]
      rw [hL]
  rw [Finset.sum_congr rfl (fun i _ => hinner i)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro k _
  by_cases hki : k ≠ i
  · rw [ite_eq_left hki, ite_eq_left hki, sum_inner]
  · rw [ite_eq_right hki, ite_eq_right hki]

/-- Centring of the velocity gradient of the physical kernel in its second
variable. -/
lemma physKernel_beG_centred (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0) (x : Phase) :
    ∫ y : Phase,
      beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y
      ∂(vlasovMeasure f s) = 0 := by
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    soft_isProbabilityMeasure_zero D.base.limiting D.base.hT0
  haveI hprobs : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  let Q : Phase → Phase → ℝ := fun z z' => exactCoulombPhysicalKernel D N t s z z'
  have hQcd : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) :=
    contDiff_physKernel_phase (N := N) D hs ht
  obtain ⟨CP, hCP0, hCP⟩ := D.ops.Pkernel_bounded
  have hd0 : 0 < softCutoffScale σ N := softCutoffScale_pos (by omega)
  let Cb : ℝ := 2 * (CP / softCutoffScale σ N)
  have hCb0 : 0 ≤ Cb := by positivity
  have hQb : ∀ z z', |Q z z'| ≤ Cb := by
    intro z z'
    have h1 := hCP N hN s hs t ht (D.Φ 0 s z) (D.Φ 0 s z')
    have h1' : |D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z')| ≤
        CP / softCutoffScale σ N := h1
    simp only [Q, exactCoulombPhysicalKernel, Cb]
    linarith [abs_nonneg (D.ops.Pkernel N s t (D.Φ 0 s z) (D.Φ 0 s z'))]
  obtain ⟨MP, hMP0, hMP⟩ := physKernel_beG_norm_le D
  let Cg : ℝ := MP / (softCutoffScale σ N) ^ 3
  have hCg0 : 0 ≤ Cg := by positivity
  have hQg : ∀ z z', ‖beG Q z z'‖ ≤ Cg := by
    intro z z'
    simpa [Q, Cg] using hMP N hN s hs t ht z z'
  have hm : Measurable (Function.uncurry (D.ops.Pkernel N s t)) := by
    have hc : Continuous (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2) :=
      (D.ops.Pkernel_phase_contDiff N s hs t ht).continuous
    change Measurable (fun p : Phase × Phase => D.ops.Pkernel N s t p.1 p.2)
    exact hc.measurable
  have hPb : ∀ z z', |D.ops.Pkernel N s t z z'| ≤ CP / softCutoffScale σ N :=
    fun z z' => hCP N hN s hs t ht z z'
  have hpull := isSeparatelyCentred_pullback_backward D hs hm (div_nonneg hCP0 hd0.le) hPb
    (D.ops.Pkernel_centred N s hs t ht)
  have hQcent : ∀ z : Phase, ∫ z' : Phase, Q z z' ∂(vlasovMeasure f s) = 0 := by
    intro z
    exact hpull.1 z
  have hQb' : ∀ z z', |Q z z'| ≤ max Cb Cg :=
    fun z z' => (hQb z z').trans (le_max_left _ _)
  have hQg' : ∀ z z', ‖beG Q z z'‖ ≤ max Cb Cg :=
    fun z z' => (hQg z z').trans (le_max_right _ _)
  have hcent := beG_cent_of_centred (μ := vlasovMeasure f s) (Q := Q)
    hQcd hQb' hQg' hQcent x
  simpa [Q] using hcent

lemma physKernel_beG_zero_at_s (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    {s : ℝ} (hs : s ∈ softTimeInterval T0) (x y : Phase) :
    beG (fun z z' => exactCoulombPhysicalKernel D N s s z z') x y = 0 := by
  have hzero : (fun z z' => exactCoulombPhysicalKernel D N s s z z') = fun _ _ => 0 := by
    funext z z'
    unfold exactCoulombPhysicalKernel
    exact ec_Pkernel_diagonal_zero D hN hs (D.Φ 0 s z) (D.Φ 0 s z')
  rw [hzero]
  simp [beG, gradient]

/-- `L²` increment bound for the velocity gradient of the physical kernel. -/
theorem physKernel_beG_increment_l2_bound
    (D : ExactCoulombSetup σ T0 χ f) {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        ∫ x : Phase, ∫ y : Phase,
          ‖beG (fun z z' => exactCoulombPhysicalKernel D N t' s z z') x y -
            beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s) ≤
        (C * (1 / softCutoffScale σ N) *
          min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2 := by
  obtain ⟨Ms, hMs0, hMs⟩ := soft_backward_flow_fderiv_bound D.base.limiting D.frame D.base.hT0
  obtain ⟨Cg, hCg0, hCg⟩ := eq_softgrad_grad_Pkernel D hTpos hT
  refine ⟨Ms * Cg, mul_nonneg hMs0 hCg0, ?_⟩
  filter_upwards [hCg, eventually_ge_atTop 1] with N hN hN1
  intro s hs t ht t' ht'
  have hs0 : s ∈ softTimeInterval T0 := ⟨hs.1, hs.2.trans hT⟩
  have ht0 : t ∈ softTimeInterval T0 := ⟨le_trans hs.1 ht.1, le_trans ht.2 hT⟩
  have ht0' : t' ∈ softTimeInterval T0 :=
    ⟨le_trans (le_trans hs.1 ht.1) ht'.1, le_trans ht'.2 hT⟩
  have hMs' : ∀ w : Phase, ‖fderiv ℝ (fun z : Phase => D.Φ 0 s z) w‖ ≤ Ms :=
    fun w => hMs s hs0 w
  have h1 := beG_physIncrementKernel_sq_integral_le D hN1 hs0 ht0 ht0' hMs0 hMs'
  have h2 := hN s hs t ht t' ht'
  simp_rw [show ∀ x y : Phase,
      beG (fun z z' => exactCoulombPhysicalKernel D N t' s z z') x y -
        beG (fun z z' => exactCoulombPhysicalKernel D N t s z z') x y =
      beG (physIncrementKernel D N s t t') x y from fun x y => by
        have h := physKernel_beG_sub_eq_increment D hN1 hs0 ht0 ht0'
        exact congrFun (congrFun h x) y]
  calc ∫ x : Phase, ∫ y : Phase,
        ‖beG (physIncrementKernel D N s t t') x y‖ ^ 2
          ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
      ≤ Ms ^ 2 * (gradL2 (vlasovMeasure f 0) (qKernelD D N s t t')) ^ 2 := h1
    _ ≤ Ms ^ 2 * (Cg * (1 / softCutoffScale σ N) *
          min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg Ms)
        exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h2 2
    _ = (Ms * Cg * (1 / softCutoffScale σ N) *
          min (Real.sqrt (t' - t)) ((t' - t) / Real.sqrt (softCutoffScale σ N))) ^ 2 := by
        ring

end RieszChaos.ProofsB.E4Disc
