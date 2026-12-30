module

public import RieszChaos.ProofsB.Lead.KrnJ
public import RieszChaos.ProofsB.Lead.KrnA
public import RieszChaos.ProofsB.Lead.KrnHS
public import RieszChaos.ProofsB.Lead.LimMassAbs
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.ProofsB.SoftReverse.SdoDefs

/-! # Setting for the covariance and mass limits (prefix `sdfc_`)

`SdfcHyp`: all hypotheses of the block, in one Prop-structure.  `sdfcF W t` is the kernel of `J_t`
(`∫_0^t (W_r + W_r^T)`), `sdfcAk ops t` the kernel `A_t = -P_{0,t}` of the operator `famA`.
The kernel-to-operator bridge (representation, Hilbert-Schmidt norm as a kernel integral) is proved
here for an arbitrary `SdyOps`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProduct

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- The kernel of `J_t`: `F_t(z,z') = ∫_0^t (W_r z z' + W_r z' z) dr`. -/
noncomputable def sdfcF (W : ℝ → Phase → Phase → ℝ) (t : ℝ) (p : Phase × Phase) : ℝ :=
  ∫ r in (0 : ℝ)..t, (W r p.1 p.2 + W r p.2 p.1)

/-- The kernel of `A_t = -P_{0,t}` (curried). -/
noncomputable def sdfcAk {C' d T : ℝ} {μ : Measure Phase} {W : ℝ → Phase → Phase → ℝ}
    (ops : SdyOps C' d T μ W) (t : ℝ) (z z' : Phase) : ℝ :=
  -ops.P 0 t z z'

/-- Hypotheses of the covariance and mass block for the family `O N` (`N ≥ N₀`). -/
structure SdfcHyp (C₁ T : ℝ) (μ : Measure Phase) (N₀ : ℕ) (d ℓ : ℕ → ℝ)
    (W : ℕ → ℝ → Phase → Phase → ℝ) (β : ℝ → ℝ) (Cβ C₂ K : ℝ)
    (O : ∀ N : ℕ, N₀ ≤ N → SdyOps C₁ (d N) T μ (W N)) : Prop where
  prob : IsProbabilityMeasure μ
  T_pos : 0 < T
  T_le : T ≤ 1
  d_pos : ∀ N, N₀ ≤ N → 0 < d N
  d_le : ∀ N, N₀ ≤ N → d N ≤ 1
  ℓ_eq : ∀ N, N₀ ≤ N → ℓ N = Real.log (1 / d N)
  ℓ_top : Tendsto ℓ atTop atTop
  W_cont : ∀ N, N₀ ≤ N → ContinuousOn (fun q : ℝ × (Phase × Phase) => W N q.1 q.2.1 q.2.2)
    (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase)))
  W_bdd : ∀ N, N₀ ≤ N → ∃ B : ℝ, ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, |W N s z z'| ≤ B
  β_cont : ContinuousOn β (softTimeInterval T)
  β_nonneg : ∀ t ∈ softTimeInterval T, 0 ≤ β t
  β_le : ∀ t ∈ softTimeInterval T, β t ≤ Cβ * t
  J_mass : ∀ N, N₀ ≤ N → ∀ t u : ℝ, 0 < t → t ≤ u → u ≤ T →
    |∫ p, sdfcF (W N) t p * sdfcF (W N) u p ∂(μ.prod μ) - 4 * ℓ N * β t|
      ≤ K * t * (1 + |Real.log t|)
  J_sq : ∀ N, N₀ ≤ N → ∀ t ∈ softTimeInterval T,
    ∫ p, (sdfcF (W N) t p) ^ 2 ∂(μ.prod μ) ≤ C₂ * t * (1 + ℓ N)
  fam : ∃ M : ℝ, 1 ≤ M ∧ ∃ C₄ : ℝ, 0 ≤ C₄ ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
    ∃ K' : ℝ, 0 ≤ K' ∧ ∃ N₁ : ℕ, ∀ N (hN : N₀ ≤ N), N₁ ≤ N →
      ∃ w : ℝ, 0 ≤ w ∧ w ≤ C₄ * δ ^ ((1 : ℝ) / 4) ∧
        LeadFamily (O N hN).Tt (fun s => (O N hN).U s 0) T M K' w

/-- A kernel bounded by `B` and measurable is Schur (probability measure). -/
lemma sdfc_schur_of_bounded {μ : Measure Phase} [IsProbabilityMeasure μ] {K : Phase → Phase → ℝ}
    {B : ℝ} (hm : Measurable (Function.uncurry K)) (hb : ∀ z z' : Phase, |K z z'| ≤ B) :
    IsSchurKernel μ K := by
  have hbin : ∀ z z' : Phase, ‖K z z'‖ₑ ≤ ENNReal.ofReal B := fun z z' => by
    rw [Real.enorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (hb z z')
  refine ⟨hm, ⟨B.toNNReal, ae_of_all _ fun z => ?_⟩, ⟨B.toNNReal, ae_of_all _ fun z' => ?_⟩⟩
  · calc ∫⁻ z', ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _z', ENNReal.ofReal B ∂μ := lintegral_mono (fun z' => hbin z z')
      _ = ENNReal.ofReal B := by simp
      _ = ((B.toNNReal : NNReal) : ENNReal) := rfl
  · calc ∫⁻ z, ‖K z z'‖ₑ ∂μ ≤ ∫⁻ _z, ENNReal.ofReal B ∂μ := lintegral_mono (fun z => hbin z z')
      _ = ENNReal.ofReal B := by simp
      _ = ((B.toNNReal : NNReal) : ENNReal) := rfl

/-- Representation, `L²` kernel and Hilbert-Schmidt property of `famJ` for the kernel `W`. -/
lemma sdfc_famJ_rep {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    (ops : SdyOps C' d T μ W) {B : ℝ}
    (hcont : ContinuousOn (fun q : ℝ × (Phase × Phase) => W q.1 q.2.1 q.2.2)
      (softTimeInterval T ×ˢ (Set.univ : Set (Phase × Phase))))
    (hB : ∀ s ∈ softTimeInterval T, ∀ z z' : Phase, |W s z z'| ≤ B)
    {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    RepresentsIntegralOperator (fun z z' => sdfcF W t (z, z')) (famJ ops.Tt t) ∧
      MemLp (Function.uncurry fun z z' => sdfcF W t (z, z')) 2 (μ.prod μ) ∧
      IsHilbertSchmidt (famJ ops.Tt t) := by
  have hIcc : Icc (0 : ℝ) t ⊆ softTimeInterval T := fun r hr => ⟨hr.1, hr.2.trans htT⟩
  have hschur : ∀ r ∈ Icc (0 : ℝ) t, IsSchurKernel μ (W r) := by
    intro r hr
    have hc : Continuous (fun p : Phase × Phase => W r p.1 p.2) := by
      have h1 : ContinuousOn (fun p : Phase × Phase => (fun q : ℝ × (Phase × Phase) =>
          W q.1 q.2.1 q.2.2) (r, p)) univ :=
        hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun p _ => ⟨hIcc hr, mem_univ _⟩)
      exact continuousOn_univ.mp h1
    exact sdfc_schur_of_bounded hc.measurable (hB r (hIcc hr))
  exact krn_J_abstract (μ := μ) (T := ops.Tt) (K := W) (CK := B)
    (jk := fun z z' => sdfcF W t (z, z')) ht0 htT hcont hB
    (ops.T_cont.mono hIcc)
    (fun r hr => ops.T_rep r (hIcc hr)) (fun r hr => hschur r hr) (fun z z' => rfl)

/-- Representation of `famA` by `-P_{0,t}`, and its Hilbert-Schmidt property. -/
lemma sdfc_famA_rep {C' d T : ℝ} {μ : Measure Phase} [IsProbabilityMeasure μ] {W : ℝ → Phase → Phase → ℝ}
    (ops : SdyOps C' d T μ W) {t : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    RepresentsIntegralOperator (sdfcAk ops t) (famA (fun s => ops.U s 0) t) ∧
      IsHilbertSchmidt (famA (fun s => ops.U s 0) t) := by
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, ht0.trans htT⟩
  have ht : t ∈ softTimeInterval T := ⟨ht0, htT⟩
  have hop : famA (fun s => ops.U s 0) t = -P_R ops.U 0 t := by
    unfold famA P_R
    rw [neg_sub]
  have hrep : RepresentsIntegralOperator (sdfcAk ops t) (famA (fun s => ops.U s 0) t) := by
    rw [hop]
    exact krn_represents_neg (ops.P_rep 0 h0 t ht)
  have hkm : Measurable (Function.uncurry (sdfcAk ops t)) :=
    (ops.P_C1 0 h0 t ht).continuous.neg.measurable
  have hkb : ∀ z z' : Phase, ‖sdfcAk ops t z z'‖ ≤ C' / d := by
    intro z z'
    show ‖-ops.P 0 t z z'‖ ≤ C' / d
    rw [norm_neg, Real.norm_eq_abs]
    exact ops.P_sup 0 h0 t ht z z'
  exact ⟨hrep, hk_isHS hkm hkb hrep⟩

end RieszChaos.ProofsB
