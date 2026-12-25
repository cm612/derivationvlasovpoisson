module

public import RieszChaos.Soft.ExactCoulombDefs
public import RieszChaos.ProofsB.ECM1SoftOps
public import RieszChaos.Proofs.KernelHS
public import RieszChaos.Proofs.RegBackwardData
public import RieszChaos.Proofs.BeKernelAlg
public import RieszChaos.Proofs.BeOpenPos
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import RieszChaos.ProofsB.ECM1FixedTime

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB

/-- Conversion from the frozen frame structure to the local field record. -/
theorem m6_frameFields {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (h : IsSoftVlasovFrameOn T0 f Φ) : SoftVlasovFrameFields T0 f Φ where
  identity := h.identity
  composition := h.composition
  contDiffOn := h.contDiffOn
  contDiffOn_backward := h.contDiffOn_backward
  deriv := h.deriv
  pushes_measure := h.pushes_measure
  pushes_measure_backward := h.pushes_measure_backward

/-- Chosen regularised generator at scale `R = softCutoffScale σ N`, for `N ≥ 1`;
at `N = 0` it is `0` (the record uses the explicit zero-scale package there). -/
noncomputable def m6Td {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) (N : ℕ) :
    ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) :=
  if hN : N = 0 then fun _ => 0
  else
    Classical.choose (ecm1_regTR_exists (R := softCutoffScale σ N) hb.limiting
      (m6_frameFields hΦ) hb.hT0 hb.cutoff
      (softCutoffScale_pos (σ := σ) (Nat.pos_of_ne_zero hN)))

lemma m6Td_rep {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ t)
        (m6Td hb hΦ N t) := by
  have hN0 : N ≠ 0 := by omega
  have hpos : 0 < softCutoffScale σ N :=
    softCutoffScale_pos (σ := σ) (Nat.pos_of_ne_zero hN0)
  have h := Classical.choose_spec
    (ecm1_regTR_exists (R := softCutoffScale σ N) hb.limiting
      (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
  dsimp only [m6Td]
  rw [dite_eq_right hN0]
  exact h

/-- The clamped operator family associated with `m6Td` at scale `N`. -/
noncomputable def m6TX {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) (N : ℕ) :
    ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) :=
  kpExt (m6Td hb hΦ N) 0 T0

lemma m6TX_cont {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (m6TX hb hΦ N) := by
  have hrep := m6Td_rep hb hΦ hN
  have hcont : ContinuousOn (m6Td hb hΦ N) (softTimeInterval T0) :=
    ecm1_regTR_continuousOn hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff
      (softCutoffScale_pos (σ := σ) (by omega : 0 < N)) hrep
  exact m6_contOn_comp_cont (f := m6Td hb hΦ N) (s := softTimeInterval T0)
    (g := fun r : ℝ => kpProj 0 T0 r) hcont (kpProj_continuous 0 T0)
    (fun r => kpProj_mem hb.hT0.le r)

lemma m6TX_exists_bound {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r : ℝ, ‖m6TX hb hΦ N r‖ ≤ M := by
  have hrep := m6Td_rep hb hΦ hN
  have hcont : ContinuousOn (m6Td hb hΦ N) (softTimeInterval T0) :=
    ecm1_regTR_continuousOn hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff
      (softCutoffScale_pos (σ := σ) (by omega : 0 < N)) hrep
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, le_max_right M 0, fun r => ?_⟩
  have := hM (kpProj 0 T0 r) (kpProj_mem hb.hT0.le r)
  exact this.trans (le_max_left M 0)

lemma m6TX_rep {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) {N : ℕ} (hN : 1 ≤ N) :
    ∀ r : ℝ,
      RepresentsIntegralOperator
        (fun z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ
          (kpProj 0 T0 r) z z')
        (m6TX hb hΦ N r) := by
  intro r
  exact m6Td_rep hb hΦ hN (kpProj 0 T0 r) (kpProj_mem hb.hT0.le r)

/-- Canonical continuous kernel constructed from the weak-kernel Dyson chain. -/
noncomputable def m6CanonP {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (N : ℕ) (s t : ℝ) (z z' : Phase) : ℝ :=
  if hN : N = 0 then 0
  else
    let hpos : 0 < softCutoffScale σ N :=
      softCutoffScale_pos (σ := σ) (Nat.pos_of_ne_zero hN)
    letI : IsProbabilityMeasure (vlasovMeasure f 0) :=
      ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
    kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
      (m6TX hb hΦ N) s t z z'


/-! ## Zero-scale companions and spectral resolutions -/

lemma m6_P_R_one_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (s t : ℝ) :
    P_R (fun _ _ : ℝ => (1 : E →L[ℝ] E)) s t = 0 := by
  unfold P_R
  ext x
  simp

lemma m6_zeroScale_rep {σ : ℝ} (hσ : 0 < σ) {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} :
    ∀ t ∈ (Set.univ : Set ℝ),
      RepresentsIntegralOperator
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ t)
        (0 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
  intro t _
  have hscale : softCutoffScale σ 0 = 0 := softCutoffScale_zero hσ
  have hker : regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ t =
      fun _ _ => 0 := by
    rw [hscale]
    exact ecm1_regPulled_eq_zero_of_nonpos (by norm_num) f Φ t
  intro g
  rw [hker]
  filter_upwards [Lp.coeFn_zero ℝ 2 (vlasovMeasure f 0)] with x hx
  change (0 : Lp ℝ 2 (vlasovMeasure f 0)) x =
    ∫ y : Phase, (0 : ℝ) * (g : Phase → ℝ) y ∂(vlasovMeasure f 0)
  rw [hx]
  simp

lemma m6_zeroScale_prop {σ T0 : ℝ} (hσ : 0 < σ) {χ : ℝ → ℝ}
    {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} :
    IsLinearisedPropagator (μ := vlasovMeasure f 0) (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ (softCutoffScale σ 0) f Φ)
      (fun _ : ℝ => (0 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f))
      (fun _ _ : ℝ => (1 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)) := by
  have hrep := m6_zeroScale_rep (f := f) (Φ := Φ) hσ (χ := χ)
  refine ⟨fun s hs => rfl, fun t ht s hs r hr => by ext x; simp, ?_, ?_, ?_⟩
  · intro s hs t ht g
    simp
  · intro s ht t hs g
    simp
  · intro t ht
    exact hrep t (mem_univ t)

noncomputable def m6_spectral_zero {μ : Measure Phase} (t : ℝ) :
    HasSpectralResolution
      (A_t_R (fun _ _ : ℝ => (1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)) t) :=
  let h := exists_hilbertBasis (𝕜 := ℝ) (E := Lp ℝ 2 μ)
  let w := Classical.choose h
  let b := Classical.choose (Classical.choose_spec h)
  { ι := w
    b := b
    lam := fun _ => 0
    eigen := fun i => by
      unfold A_t_R
      rw [m6_P_R_one_zero]
      simp
    summable_sq := by simp
    one_add_pos := fun i => by norm_num }

/-- Hilbert–Schmidt property of `A_t^R` from a continuous bounded kernel. -/
theorem m6_A_HS {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} {R : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    {Td : ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)}
    {Ud : ℝ → ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)}
    (hU : IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ R f Φ) Td Ud)
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hPcont : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      Continuous (fun p : Phase × Phase => P s t p.1 p.2))
    (hPbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase, |P s t z z'| ≤ C)
    (hPrep : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P s t) (P_R Ud s t))
    {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    IsHilbertSchmidt (A_t_R Ud t) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  obtain ⟨C, hC0, hC⟩ := hPbdd
  have hcont : Continuous (fun p : Phase × Phase => P 0 t p.1 p.2) := hPcont 0 h0 t ht
  have hK : IsHilbertSchmidtKernel (vlasovMeasure f 0) (P 0 t) := by
    unfold IsHilbertSchmidtKernel
    refine MemLp.of_bound hcont.aestronglyMeasurable C (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs]
    exact hC 0 h0 t ht p.1 p.2
  have hPHS : IsHilbertSchmidt (P_R Ud 0 t) :=
    isHilbertSchmidt_of_representsIntegralOperator_proof hK (hPrep 0 h0 t ht)
  obtain ⟨w, b, hs⟩ := hPHS
  refine ⟨w, b, ?_⟩
  unfold A_t_R
  simpa [norm_neg] using hs

noncomputable def m6_exists_spectralResolution {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) {χ : ℝ → ℝ} {R : ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    {Td : ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)}
    {Ud : ℝ → ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f)}
    (hU : IsLinearisedPropagator (softTimeInterval T0)
      (regularisedPulledBackKernel 2 χ R f Φ) Td Ud)
    {P : ℝ → ℝ → Phase → Phase → ℝ}
    (hPcont : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      Continuous (fun p : Phase × Phase => P s t p.1 p.2))
    (hPbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase, |P s t z z'| ≤ C)
    (hPrep : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
      RepresentsIntegralOperator (P s t) (P_R Ud s t)) :
    ∀ t ∈ softTimeInterval T0, HasSpectralResolution (A_t_R Ud t) := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  have h0 : (0 : ℝ) ∈ softTimeInterval T0 := ⟨le_rfl, hT0.le⟩
  intro t ht
  have hHS := m6_A_HS hf hT0 hU hPcont hPbdd hPrep ht
  exact (bd_spectral_of_prop hU h0 ht hHS).some


lemma m6_zero_represents_zero {μ : Measure Phase} [IsProbabilityMeasure μ] :
    RepresentsIntegralOperator (fun _ _ : Phase => (0 : ℝ))
      (0 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) := by
  intro φ
  filter_upwards [Lp.coeFn_zero ℝ 2 μ] with x hx
  change (0 : Lp ℝ 2 μ) x = ∫ y : Phase, (0 : ℝ) * (φ : Phase → ℝ) y ∂μ
  rw [hx]
  simp

/-- **Exact-Coulomb operator record from the two uniform kernel bounds**
(no joint-in-time `C²` hypothesis on the profile). -/
theorem m6_exists_exactCoulombOperators_of_kernel_bounds
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (hPbdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ C / softCutoffScale σ N)
    (hPgrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) (z, z')‖ ≤
          C / (softCutoffScale σ N) ^ 3) :
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hT0 : 0 < T0 := hb.hT0
  obtain ⟨T, hT⟩ := ecm1_exists_pulledBackOperator hf hΦf hT0
  let Udfun : ℕ → ℝ → ℝ → (ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) :=
    fun N => if hN : N = 0 then (fun _ _ => 1)
      else fun t s => pr_U (m6TX hb hΦ N) t s
  -- per-scale generator/propagator data for `N ≥ 1`
  have hTXext : ∀ N : ℕ, 1 ≤ N →
      kpExt (m6TX hb hΦ N) 0 T0 = m6TX hb hΦ N := by
    intro N hN
    funext r
    calc kpExt (m6TX hb hΦ N) 0 T0 r
        = m6TX hb hΦ N (kpProj 0 T0 r) := rfl
      _ = m6Td hb hΦ N (kpProj 0 T0 (kpProj 0 T0 r)) := rfl
      _ = m6Td hb hΦ N (kpProj 0 T0 r) := by rw [kpProj_of_mem (kpProj_mem hb.hT0.le r)]
      _ = m6TX hb hΦ N r := rfl
  have hUdProp_pos : ∀ N : ℕ, 1 ≤ N →
      IsLinearisedPropagator (softTimeInterval T0)
        (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ)
        (m6TX hb hΦ N) (fun t s => pr_U (m6TX hb hΦ N) t s) := by
    intro N hN
    have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
    have hcont := m6TX_cont hb hΦ hN
    have hrep := m6TX_rep hb hΦ hN
    have hprop := kp_isProp (K := fun r z z' =>
        regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z')
      (T := m6TX hb hΦ N) (a := 0) (b := T0)
      (fun t _ => hrep t) hcont.continuousOn hT0.le
    have hUeq : (fun t s => pr_U (kpExt (m6TX hb hΦ N) 0 T0) t s)
        = fun t s => pr_U (m6TX hb hΦ N) t s := by
      funext t s
      rw [hTXext N hN]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro s hs
      have h := hprop.identity s hs
      simpa only [hTXext N hN] using h
    · intro t ht s hs r hr
      have h := hprop.composition t ht s hs r hr
      simpa only [hTXext N hN] using h
    · intro s hs t ht u
      have h := hprop.integral_eq s hs t ht u
      simpa only [hTXext N hN] using h
    · intro s hs t ht u
      have h := hprop.integrable s hs t ht u
      simpa only [hTXext N hN] using h
    · intro t ht
      have h := hprop.represents t ht
      simpa only [kpProj_of_mem ht] using h
  -- the record kernel is the canonical weak-chain kernel
  have hPjoint : ∀ N : ℕ, ContinuousOn
      (fun p : (ℝ × ℝ) × (Phase × Phase) =>
        m6CanonP hb hΦ N p.1.1 p.1.2 p.2.1 p.2.2)
      (((softTimeInterval T0 ×ˢ softTimeInterval T0)) ×ˢ
        (Set.univ : Set (Phase × Phase))) := by
    intro N
    by_cases hN0 : N = 0
    · subst hN0
      have e : (fun p : (ℝ × ℝ) × (Phase × Phase) =>
          m6CanonP hb hΦ 0 p.1.1 p.1.2 p.2.1 p.2.2) = fun _ => (0 : ℝ) := by
        funext p
        dsimp only [m6CanonP]
        rw [dite_eq_left rfl]
      rw [e]
      exact continuousOn_const
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN1
      have hcont := kp10_joint_cont (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN1) hM
      refine hcont.continuousOn.congr (fun p hp => ?_)
      dsimp only [m6CanonP]
      rw [dite_eq_right hN0]
  have hPcd : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0,
        ContDiff ℝ 1 (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) := by
    intro N s hs t ht
    by_cases hN0 : N = 0
    · subst hN0
      have e : (fun p : Phase × Phase => m6CanonP hb hΦ 0 s t p.1 p.2) =
          fun _ => (0 : ℝ) := by
        funext p
        dsimp only [m6CanonP]
        rw [dite_eq_left rfl]
      rw [e]
      exact contDiff_const
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN1
      have hcd := kp11_kp10P_contDiff (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN1) hM s t
      have heq : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
          fun p => kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
            (m6TX hb hΦ N) s t p.1 p.2 := by
        funext p
        dsimp only [m6CanonP]
        rw [dite_eq_right hN0]
      rw [heq]
      exact hcd
  have hPdiff : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        DifferentiableWithinAt ℝ (fun r : ℝ => m6CanonP hb hΦ N r t z z')
          (softTimeInterval T0) s := by
    intro N s hs t ht z z'
    by_cases hN0 : N = 0
    · subst hN0
      have e : (fun r : ℝ => m6CanonP hb hΦ 0 r t z z') = fun _ => (0 : ℝ) := by
        funext r
        dsimp only [m6CanonP]
        rw [dite_eq_left rfl]
      rw [e]
      exact (differentiableWithinAt_const (c := (0 : ℝ)) : DifferentiableWithinAt ℝ (fun _ : ℝ => (0 : ℝ)) (softTimeInterval T0) s)
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN1
      have hd := kp11_kp10P_differentiable_s (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN1) hM t s z z'
      have heq : (fun r : ℝ => m6CanonP hb hΦ N r t z z') =
          fun r => kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
            (m6TX hb hΦ N) r t z z' := by
        funext r
        dsimp only [m6CanonP]
        rw [dite_eq_right hN0]
      rw [heq]
      exact hd.differentiableWithinAt
  have hPsym : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        m6CanonP hb hΦ N s t z z' = m6CanonP hb hΦ N s t z' z := by
    intro N s hs t ht z z'
    by_cases hN0 : N = 0
    · subst hN0
      simp [m6CanonP]
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      have hs' := kp10_symm (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos) s t z z'
      dsimp only [m6CanonP]
      rw [dite_eq_right hN0, dite_eq_right hN0]
      exact hs'
  have hPcen : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0,
        IsSeparatelyCentredKernel (vlasovMeasure f 0) (m6CanonP hb hΦ N s t) := by
    intro N s hs t ht
    by_cases hN0 : N = 0
    · subst hN0
      have e : m6CanonP hb hΦ 0 s t = fun _ _ => (0 : ℝ) := by
        funext z z'
        dsimp only [m6CanonP]
        rw [dite_eq_left rfl]
      rw [e]
      exact ⟨fun z => by simp, fun z' => by simp⟩
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN1
      have hc := kp12_kp10P_centred (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN1) hM s t
      have e : m6CanonP hb hΦ N s t =
          kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
            (m6TX hb hΦ N) s t := by
        funext z z'
        dsimp only [m6CanonP]
        rw [dite_eq_right hN0]
      rw [e]
      exact hc
  have hPrep : ∀ N : ℕ, ∀ s ∈ softTimeInterval T0,
      ∀ t ∈ softTimeInterval T0,
        RepresentsIntegralOperator (m6CanonP hb hΦ N s t) (P_R (Udfun N) s t) := by
    intro N s hs t ht
    by_cases hN0 : N = 0
    · subst hN0
      have hU0 : Udfun 0 = fun _ _ => (1 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
        funext t s
        simp only [Udfun, dite_eq_left rfl]
      have hK0 : m6CanonP hb hΦ 0 s t = fun _ _ => (0 : ℝ) := by
        funext z z'
        dsimp only [m6CanonP]
        rw [dite_eq_left rfl]
      rw [hK0, hU0, m6_P_R_one_zero]
      exact m6_zero_represents_zero
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hpos : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega : 0 < N)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN1
      have hrep := kp10_represents (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN1) hM (m6TX_rep hb hΦ hN1) s t
      have hU : Udfun N = fun t s => pr_U (m6TX hb hΦ N) t s := by
        funext t s
        simp only [Udfun, dite_eq_right hN0]
      rw [hU]
      -- replace the kernel by `m6CanonP`
      intro φ
      filter_upwards [hrep φ] with x hx
      rw [hx]
      apply integral_congr_ae
      filter_upwards with y
      have heq : m6CanonP hb hΦ N s t x y =
          kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
            (m6TX hb hΦ N) s t x y := by
        dsimp only [m6CanonP]
        rw [dite_eq_right hN0]
      rw [heq]
  -- assemble the record
  refine ⟨{
    T := T
    T_rep := hT
    Td := m6TX hb hΦ
    Td_rep := ?_
    Ud := Udfun
    Ud_prop := ?_
    Pkernel := m6CanonP hb hΦ
    Pkernel_joint_continuous := hPjoint
    Pkernel_phase_contDiff := hPcd
    Pkernel_bounded := ?_
    Pkernel_differentiable_s := hPdiff
    Pkernel_phase_deriv_bounded := ?_
    Pkernel_symmetric := hPsym
    Pkernel_centred := hPcen
    Pkernel_rep := hPrep
    spectral_A := ?_ }⟩
  · intro N t ht
    by_cases hN0 : N = 0
    · subst hN0
      have hzero : m6TX hb hΦ 0 = fun _ => (0 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
        funext r
        simp [m6TX, kpExt, m6Td]
      rw [hzero]
      simpa only using m6_zeroScale_rep (f := f) (Φ := Φ) hb.hσ0 t (mem_univ t)
    · exact (by
        simpa only [kpProj_of_mem ht] using
          m6TX_rep hb hΦ (Nat.one_le_iff_ne_zero.mpr hN0) t)
  · intro N
    by_cases hN0 : N = 0
    · subst hN0
      have hU0 : Udfun 0 = fun _ _ => (1 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
        funext t s
        simp only [Udfun, dite_eq_left rfl]
      have hT0' : m6TX hb hΦ 0 = fun _ => (0 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
        funext r
        simp [m6TX, kpExt, m6Td]
      rw [hU0, hT0']
      exact m6_zeroScale_prop hb.hσ0
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hUeq : Udfun N = fun t s => pr_U (m6TX hb hΦ N) t s := by
        funext t s
        simp only [Udfun, dite_eq_right hN0]
      rw [hUeq]
      exact hUdProp_pos N hN1
  · rcases hPbdd with ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun N hN s hs t ht z z' => hC N hN s hs t ht z z'⟩
  · rcases hPgrad with ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun N hN s hs t ht z z' => hC N hN s hs t ht z z'⟩
  · intro N t ht
    by_cases hN0 : N = 0
    · subst hN0
      have hU0 : Udfun 0 = fun _ _ => (1 : ExactCoulombSpace f →L[ℝ] ExactCoulombSpace f) := by
        funext t s
        simp only [Udfun, dite_eq_left rfl]
      rw [hU0]
      exact m6_spectral_zero (μ := vlasovMeasure f 0) t
    · have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN0
      have hUrec := hUdProp_pos N hN1
      have hUdef : (fun t s => pr_U (m6TX hb hΦ N) t s) =
          fun t s => pr_U (m6TX hb hΦ N) t s := rfl
      -- spectral resolution for this fixed scale
      have hPcont_N : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
          Continuous (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) :=
        fun s hs t ht => (hPcd N s hs t ht).continuous
      have hPbdd_N : ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ softTimeInterval T0,
          ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
            |m6CanonP hb hΦ N s t z z'| ≤ C := by
        rcases hPbdd with ⟨C, hC0, hC⟩
        refine ⟨C / softCutoffScale σ N, div_nonneg hC0 (softCutoffScale_nonneg σ N),
          fun s hs t ht z z' => hC N hN1 s hs t ht z z'⟩
      have hPrep_N : ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
          RepresentsIntegralOperator (m6CanonP hb hΦ N s t) (P_R (Udfun N) s t) :=
        fun s hs t ht => hPrep N s hs t ht
      have hUrewrite : IsLinearisedPropagator (softTimeInterval T0)
          (regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ)
          (m6TX hb hΦ N) (Udfun N) := by
        simpa only [Udfun, dite_eq_right hN0] using hUrec
      exact m6_exists_spectralResolution hf hT0 hUrewrite hPcont_N hPbdd_N hPrep_N t ht


lemma m6CanonP_phase_cont_bdd {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) (s t : ℝ) :
    Continuous (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) ∧
      ∃ B : ℝ, 0 ≤ B ∧ ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ B := by
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hN0 : N ≠ 0 := by omega
  have hpos : 0 < softCutoffScale σ N :=
    softCutoffScale_pos (σ := σ) (Nat.pos_of_ne_zero hN0)
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hcd := kp11_kp10P_contDiff (Tx := m6TX hb hΦ N)
    (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
    (m6TX_cont hb hΦ hN) hM s t
  have heq : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
      fun p => kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX hb hΦ N) s t p.1 p.2 := by
    funext p
    dsimp only [m6CanonP]
    rw [dite_eq_right hN0]
  have hcont : Continuous (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) := by
    rw [heq]; exact hcd.continuous
  refine ⟨hcont, ?_⟩
  set R : ℝ := |s| + |t| + 1 with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  obtain ⟨B, hB0, hB⟩ := kp10_bdd_R (Tx := m6TX hb hΦ N)
    (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
    (m6TX_cont hb hΦ hN) hM hR0
  have hsR : |s| ≤ R := by rw [hRdef]; linarith [abs_nonneg t]
  have htR : |t| ≤ R := by rw [hRdef]; linarith [abs_nonneg s]
  refine ⟨B, hB0, fun z z' => ?_⟩
  have heq' : m6CanonP hb hΦ N s t z z' =
      kp10P (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX hb hΦ N) s t z z' := by
    dsimp only [m6CanonP]
    rw [dite_eq_right hN0]
  rw [heq']
  have hsI : s ∈ Icc (-R) R := by
    rw [Set.mem_Icc]
    constructor <;> linarith [abs_le.1 hsR, abs_nonneg s, abs_nonneg t, hRdef]
  have htI : t ∈ Icc (-R) R := by
    rw [Set.mem_Icc]
    constructor <;> linarith [abs_le.1 htR, abs_nonneg s, abs_nonneg t, hRdef]
  exact hB s hsI t htI z z'

/-- Conditional existence where the two analytic bounds are stated for an
arbitrary continuous bounded representative of `P_R(Ud)` (not necessarily the
canonical `kp10P`).  Uniqueness of continuous kernels on the open-positive
measure identifies any such representative with `m6CanonP`. -/
theorem m6_exists_exactCoulombOperators_of_representative_bounds
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    (hBdd : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        ∃ Q : Phase → Phase → ℝ,
          Continuous (fun p : Phase × Phase => Q p.1 p.2) ∧
          (∃ B : ℝ, ∀ z z' : Phase, |Q z z'| ≤ B) ∧
          RepresentsIntegralOperator Q
            (P_R (fun t s => pr_U (m6TX hb hΦ N) t s) s t) ∧
          ∀ z z' : Phase, |Q z z'| ≤ C / softCutoffScale σ N)
    (hGrad : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        ∃ Q : Phase → Phase → ℝ,
          Continuous (fun p : Phase × Phase => Q p.1 p.2) ∧
          (∃ B : ℝ, ∀ z z' : Phase, |Q z z'| ≤ B) ∧
          ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) ∧
          RepresentsIntegralOperator Q
            (P_R (fun t s => pr_U (m6TX hb hΦ N) t s) s t) ∧
          ∀ z z' : Phase,
            ‖fderiv ℝ (fun p : Phase × Phase => Q p.1 p.2) (z, z')‖ ≤
              C / (softCutoffScale σ N) ^ 3) :
    Nonempty (ExactCoulombOperators T0 f χ σ Φ) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  haveI : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hb.hT0
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure := by
    refine be_openPos_of_pos ?_ ?_
    · exact ((hf.regularity.slice_contDiff 0 ⟨le_rfl, hb.hT0.le⟩).continuous).measurable
    · exact hf.positive
  -- uniqueness of continuous bounded representatives
  have huniq : ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        ∀ Q : Phase → Phase → ℝ,
          Continuous (fun p : Phase × Phase => Q p.1 p.2) →
          (∃ B : ℝ, ∀ z z' : Phase, |Q z z'| ≤ B) →
          RepresentsIntegralOperator Q
            (P_R (fun t s => pr_U (m6TX hb hΦ N) t s) s t) →
          ∀ z z', Q z z' = m6CanonP hb hΦ N s t z z' := by
    intro N hN s hs t ht Q hQc hQb hQrep
    obtain ⟨hPc, hPb⟩ := m6CanonP_phase_cont_bdd hb hΦ hN s t
    have hPrep : RepresentsIntegralOperator (m6CanonP hb hΦ N s t)
        (P_R (fun t s => pr_U (m6TX hb hΦ N) t s) s t) := by
      have hN0 : N ≠ 0 := by omega
      have hpos : 0 < softCutoffScale σ N :=
        softCutoffScale_pos (σ := σ) (Nat.pos_of_ne_zero hN0)
      obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
      have hrep := kp10_represents (Tx := m6TX hb hΦ N)
        (m6W hb.limiting (m6_frameFields hΦ) hb.hT0 hb.cutoff hpos)
        (m6TX_cont hb hΦ hN) hM (m6TX_rep hb hΦ hN) s t
      intro φ
      filter_upwards [hrep φ] with x hx
      rw [hx]
      apply integral_congr_ae
      filter_upwards with y
      dsimp only [m6CanonP]
      rw [dite_eq_right hN0]
    obtain ⟨Bt, hBt0, hBt⟩ := hPb
    have hsymm := bq_unique (μ := vlasovMeasure f 0) hQc hPc hQb ⟨Bt, hBt⟩ hQrep hPrep
    intro z z'
    exact hsymm z z'
  have hPbdd' : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        |m6CanonP hb hΦ N s t z z'| ≤ C / softCutoffScale σ N := by
    rcases hBdd with ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun N hN s hs t ht z z' => ?_⟩
    obtain ⟨Q, hQc, hQb, hQrep, hQbound⟩ := hC N hN s hs t ht
    rw [← huniq N hN s hs t ht Q hQc hQb hQrep z z']
    exact hQbound z z'
  have hPgrad' : ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0, ∀ z z' : Phase,
        ‖fderiv ℝ (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) (z, z')‖ ≤
          C / (softCutoffScale σ N) ^ 3 := by
    rcases hGrad with ⟨C, hC0, hC⟩
    refine ⟨C, hC0, fun N hN s hs t ht z z' => ?_⟩
    obtain ⟨Q, hQc, hQb, hQcd, hQrep, hQbound⟩ := hC N hN s hs t ht
    have hQeq : Q = m6CanonP hb hΦ N s t := by
      funext z0 z0'
      exact huniq N hN s hs t ht Q hQc hQb hQrep z0 z0'
    rw [← hQeq]
    exact hQbound z z'
  exact m6_exists_exactCoulombOperators_of_kernel_bounds hb hΦ hPbdd' hPgrad'

end RieszChaos.ProofsB.M6
