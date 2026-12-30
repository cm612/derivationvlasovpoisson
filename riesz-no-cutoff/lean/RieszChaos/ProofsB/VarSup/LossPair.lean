module

public import RieszChaos.ProofsB.VarSup.LossEnvelope
public import RieszChaos.ProofsB.VarSup.LossKernelLimit
public import RieszChaos.ProofsB.VarSup.FrameGenerator

/-! # Encounter estimates in initial coordinates -/

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace RealInnerProductSpace

variable {α T σ : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- At a profile time the generator at an initial mark is the negative
physical kernel evaluated along the trajectory started at the encounter. -/
theorem varSup_loss_physical (hf : BaseProfile α T f)
    (hΦ : IsVlasovFrame α T f Φ) (hσ : σ ∈ Icc 0 T)
    {s : ℝ} (hs : s ∈ Icc 0 T) (p q : Phase) :
    varSupGenerator α T f Φ s (Φ 0 σ p) (Φ 0 σ q) =
      -linearisedKernel α f s (Φ s σ p) (Φ s σ q) := by
  have hsub : Icc 0 T ⊆ profileTimeInterval T := Icc_subset_Icc_right (by linarith)
  have h0 := hsub (left_mem_Icc.mpr hf.hT.le)
  have hc := hΦ.characteristics.composition s (hsub hs) 0 h0 σ (hsub hσ)
  rw [varSupGenerator_eq (hsub hs), pulledBackKernel, hc, hc]

/-- Control both orders of the generator by the same one-dimensional
profile along a transverse, separated encounter. -/
theorem varSup_loss_pair_bound (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (hσ : σ ∈ Icc 0 T) :
    ∃ C : ℝ, ∀ (p q : Phase) (r : ℝ), 0 < r → r ≤ 1 →
      ∀ s ∈ Icc 0 T, (r + |s - σ|) / 2 ≤
        ‖position (Φ s σ p) - position (Φ s σ q)‖ →
      |varSupGenerator α T f Φ s (Φ 0 σ p) (Φ 0 σ q)| ≤
        C * ((r + |s - σ|) / 2) ^ (-α) := by
  obtain ⟨C,_,hC⟩ := varSup_loss_envelope hf ha
  refine ⟨C,?_⟩
  intro p q r hr hr1 s hs hsep
  rw [varSup_loss_physical hf hΦ hσ hs, abs_neg]
  have hu : |s-σ| ≤ T := abs_le.mpr
    ⟨by linarith [hs.1,hσ.2], by linarith [hs.2,hσ.1]⟩
  exact hC s hs _ _ _ (by positivity) (by linarith [hf.hT]) hsep

/-- In initial coordinates the negative of the signed sum tends to
the transverse model after scaling by the encounter radius. -/
theorem varSup_loss_pair_limit (hf : BaseProfile α T f) (ha : IsRieszExponent α)
    (hΦ : IsVlasovFrame α T f Φ) (hσ : σ ∈ Ioo 0 T)
    (x v v' e : Pos) (he : ‖e‖ = 1) (hor : ⟪e,v-v'⟫_ℝ = 0) (u : ℝ) :
    let K := varSupGenerator α T f Φ
    let a := Φ 0 σ (x,v)
    let b := fun r : ℝ => Φ 0 σ (x-r • e,v')
    Tendsto (fun r : ℝ => r^α * -(K (σ+r*u) a (b r) + K (σ+r*u) (b r) a))
      (𝓝[>] 0) (𝓝 ⟪velocityScore f σ (x,v) - velocityScore f σ (x,v'),
        rieszKernel α (e + u • (v-v'))⟫_ℝ) := by
  intro K a b
  have ht : Tendsto (fun r : ℝ => σ+r*u) (𝓝[>] 0) (𝓝 σ) := by
    simpa only [zero_mul,add_zero] using
      (show Continuous (fun r : ℝ => σ+r*u) by fun_prop).continuousWithinAt
        (s := Ioi 0) (x := 0) |>.tendsto
  apply (varSup_loss_kernel_limit hf ha hΦ hσ x v v' e he hor u).congr'
  filter_upwards [ht.eventually (Icc_mem_nhds hσ.1 hσ.2)] with r hr
  dsimp only [K, a, b]
  rw [varSup_loss_physical hf hΦ (Ioo_subset_Icc_self hσ) hr,
    varSup_loss_physical hf hΦ (Ioo_subset_Icc_self hσ) hr, ← neg_add, neg_neg]
  rfl

end RieszChaos.ProofsB
