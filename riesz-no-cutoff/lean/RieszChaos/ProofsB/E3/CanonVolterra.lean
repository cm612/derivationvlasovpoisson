module

public import RieszChaos.ProofsB.E3.RowComp

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.SoftGrad

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- The regularised pulled-back kernel family without clamping, indexed by the
Kernel-P machinery as `Kx`. -/
noncomputable def canonK (χ : ℝ → ℝ) (d : ℝ) (f : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (r : ℝ) (z z' : Phase) : ℝ :=
  regularisedPulledBackKernel 2 χ d f Φ r z z'

lemma m6CanonP_volterra
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s t : ℝ}
    (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hst : s ≤ t) (z z' : Phase) :
    m6CanonP hb hΦ N s t z z' =
      -∫ u in s..t, bi_Gk (vlasovMeasure f 0)
        (canonK χ (softCutoffScale σ N) f Φ)
        (fun r z z' => m6CanonP hb hΦ N r t z z') u z z' := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  haveI hopen : (vlasovMeasure f 0).IsOpenPosMeasure := by
    refine be_openPos_of_pos ?_ ?_
    · exact ((hf.regularity.slice_contDiff 0 ⟨le_rfl, hT0.le⟩).continuous).measurable
    · exact hf.positive
  have hN0 : N ≠ 0 := by omega
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  set R : ℝ := softCutoffScale σ N with hRdef
  let Tx : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    m6TX hb hΦ N
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ R f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦfields hT0 hχ hR
  obtain ⟨CK, hCK0, hCK⟩ := hK.bd
  have hTc : Continuous Tx := m6TX_cont hb hΦ hN
  obtain ⟨M, hM0, hM⟩ := m6TX_exists_bound hb hΦ hN
  have hKrep : ∀ r, RepresentsIntegralOperator (Kx r) (Tx r) := m6TX_rep hb hΦ hN
  obtain ⟨B0, hB00, hB0⟩ := kp10_bdd_R hK hTc hM (R := T0) hT0.le
  have hPk_cont : Continuous (fun q : ℝ × (Phase × Phase) =>
      kp10P hK Tx (kpProj 0 T0 q.1) t q.2.1 q.2.2) :=
    m2_kp10P_clamped_joint_cont hK hTc hM 0 T0 t
  have hPb : ∀ r z z', |kp10P hK Tx (kpProj 0 T0 r) t z z'| ≤ B0 := by
    intro r z z'
    have hrmem := kpProj_mem hT0.le r
    have hr : kpProj 0 T0 r ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [hrmem.1, hrmem.2, neg_abs_le T0, abs_nonneg T0, hT0.le]
    have ht' : t ∈ Set.Icc (-T0) T0 := by
      constructor <;> linarith [ht.1, ht.2, hT0.le]
    exact hB0 _ hr t ht' z z'
  have hvol := m2_kp10P_volterra_abstract (μ := vlasovMeasure f 0) hT0.le (t := t)
    (M := M) (CK := CK) (B0 := B0) (Kx := Kx) (Tx := Tx)
    hK hTc hM hKrep hCK hPk_cont hPb ht
  have hcanon : ∀ r z0 z1, m6CanonP hb hΦ N r t z0 z1 =
      kp10P hK Tx r t z0 z1 := by
    intro r z0 z1
    simp only [m6CanonP]
    rw [dite_eq_right hN0]
  have hs_eq : kp10P hK Tx s t z z' = m6CanonP hb hΦ N s t z z' :=
    (hcanon s z z').symm
  rw [← hs_eq, hvol s hs z z']
  refine congrArg Neg.neg ?_
  -- replace clamped arguments inside the integral
  have hcongr : ∀ u ∈ Set.Icc s t,
      bi_Gk (vlasovMeasure f 0) Kx
          (fun r z0 z1 => kp10P hK Tx (kpProj 0 T0 r) t z0 z1) u z z' =
        bi_Gk (vlasovMeasure f 0) (canonK χ R f Φ)
          (fun r z0 z1 => m6CanonP hb hΦ N r t z0 z1) u z z' := by
    intro u hu
    have huI : u ∈ softTimeInterval T0 := ⟨le_trans hs.1 hu.1, le_trans hu.2 ht.2⟩
    have hproj : kpProj 0 T0 u = u := kpProj_of_mem huI
    have hKx_u : Kx u = canonK χ R f Φ u := by
      funext z0 z1
      dsimp [Kx, canonK]
      rw [hproj]
    have hP_u : (fun z0 z1 => kp10P hK Tx (kpProj 0 T0 u) t z0 z1) =
        (fun z0 z1 => m6CanonP hb hΦ N u t z0 z1) := by
      funext z0 z1
      rw [hproj]
      exact (hcanon u z0 z1).symm
    dsimp only [bi_Gk]
    rw [hKx_u, hP_u]
  refine intervalIntegral.integral_congr ?_
  intro u hu
  rw [Set.uIcc_of_le hst] at hu
  exact hcongr u hu

end RieszChaos.ProofsB.SoftGrad
