module

public import RieszChaos.ProofsB.ECKernelDeriv

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs
open RieszChaos.ProofsB.M6

/-- The canonical weak kernel for the regularised pulled-back kernel at scale
`N` (clamped to the soft time interval). -/
noncomputable def ecWK
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    WKernel (vlasovMeasure f 0)
      (fun r z z' => regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f D.Φ
        (kpProj 0 T0 r) z z') :=
  M6.m6W D.base.limiting (M6.m6_frameFields D.frame) D.base.hT0 D.base.cutoff
    (softCutoffScale_pos (by omega : 0 < N))

/-- The clamped canonical generator family. -/
noncomputable def ecTX
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) :
    ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
  M6.m6TX D.base D.frame N

lemma ecTX_cont
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    Continuous (ecTX D N) :=
  M6.m6TX_cont D.base D.frame hN

lemma ecTX_exists_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ r, ‖ecTX D N r‖ ≤ M :=
  M6.m6TX_exists_bound D.base D.frame hN

/-- Chosen norm bound for `ecTX D N`. -/
noncomputable def ecTXM
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) : ℝ :=
  Classical.choose (ecTX_exists_bound D hN)

lemma ecTXM_nonneg
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ ecTXM D hN :=
  (Classical.choose_spec (ecTX_exists_bound D hN)).1

lemma ecTXM_bound
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N) :
    ∀ r, ‖ecTX D N r‖ ≤ ecTXM D hN :=
  (Classical.choose_spec (ecTX_exists_bound D hN)).2

/-- The canonical kernel equals the weak-chain kernel by definition. -/
lemma m6CanonP_eq_kp10P
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (s t : ℝ) (z z' : Phase) :
    M6.m6CanonP D.base D.frame N s t z z' =
      M6.kp10P (ecWK D hN) (ecTX D N) s t z z' := by
  unfold M6.m6CanonP
  rw [dite_eq_right (by omega : N ≠ 0)]
  rfl

/-- Explicit initial-time derivative of `Pkernel` along the canonical weak
chain. -/
noncomputable def ecPkernelDeriv
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (t s : ℝ) (z z' : Phase) : ℝ :=
  kp10PDerivS (ecWK D hN) (ecTX_cont D hN) (ecTXM_bound D hN) t s z z'

/-- `Pkernel` is differentiable in its initial-time variable with the explicit
derivative `ecPkernelDeriv`. -/
theorem ecPkernel_hasDerivWithinAt
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (z z' : Phase) :
    HasDerivWithinAt (fun r => D.ops.Pkernel N r t z z')
      (ecPkernelDeriv D hN t s z z') (softTimeInterval T0) s := by
  have hd := kp10P_hasDerivAt_s_formula (ecWK D hN) (ecTX_cont D hN)
    (ecTXM_bound D hN) t s z z'
  have hd' := hd.hasDerivWithinAt (s := softTimeInterval T0)
  have hEq : Set.EqOn (fun r => D.ops.Pkernel N r t z z')
      (fun r => M6.kp10P (ecWK D hN) (ecTX D N) r t z z')
      (softTimeInterval T0) := by
    intro r hr
    change D.ops.Pkernel N r t z z' = M6.kp10P (ecWK D hN) (ecTX D N) r t z z'
    rw [exactCoulomb_Pkernel_eq_canon D hN hr ht z z']
    exact m6CanonP_eq_kp10P D hN r t z z'
  exact HasDerivWithinAt.congr hd' (fun r hr => hEq hr) (hEq hs)

/-- Joint continuity of the initial-time derivative of `Pkernel` on the soft
time box. -/
theorem continuousOn_ecPkernelDeriv
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)] :
    ContinuousOn (fun q : (ℝ × ℝ) × (Phase × Phase) =>
      ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2)
      ((softTimeInterval T0 ×ˢ softTimeInterval T0) ×ˢ
        (Set.univ : Set (Phase × Phase))) := by
  have h := continuousOn_kp10PDerivS (ecWK D hN) (ecTX_cont D hN)
    (ecTXM_bound D hN) D.base.hT0.le
  simpa only [softTimeInterval, ecPkernelDeriv] using h

end RieszChaos.ProofsB

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Continuity of the initial-time derivative at fixed terminal time and
phases. -/
lemma continuousOn_ecPkernelDeriv_fixed
    {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) {N : ℕ} (hN : 1 ≤ N)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {t : ℝ} (ht : t ∈ softTimeInterval T0) (z z' : Phase) :
    ContinuousOn (fun u : ℝ => ecPkernelDeriv D hN t u z z') (softTimeInterval T0) := by
  have hjoint := continuousOn_ecPkernelDeriv D hN
  have hmap : ContinuousOn (fun u : ℝ => (((t, u), (z, z')) : (ℝ × ℝ) × (Phase × Phase)))
      (softTimeInterval T0) := by
    refine ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
  have hcomp := hjoint.comp hmap (fun u hu => ⟨⟨ht, hu⟩, mem_univ _⟩)
  have hfun : ((fun q : (ℝ × ℝ) × (Phase × Phase) => ecPkernelDeriv D hN q.1.1 q.1.2 q.2.1 q.2.2) ∘
      fun u : ℝ => (((t, u), (z, z')) : (ℝ × ℝ) × (Phase × Phase))) =
      fun u : ℝ => ecPkernelDeriv D hN t u z z' := by
    rfl
  rw [hfun] at hcomp
  exact hcomp

end RieszChaos.ProofsB
