module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp3HS
public import RieszChaos.ProofsB.ZeroSub.Zsp3Deriv
public import RieszChaos.ProofsB.ZeroSub.Zsp3Diag

/-! # zsp_3_trace: the trace-log clauses of `ZspTrace`

Assembles the abstract layer (`Zsp3Abs`, `Zsp3Deriv`) with the concrete hypotheses of the
regularised backward data (`Zsp3HS`) and the identity `zsp3_m_diag`. -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The vacuum-time law `vlasovMeasure (F N) 0` is a probability measure. -/
theorem zsp3_prob (H : ZsbFamily α T f F (rieszField α f)) (N : ℕ) :
    IsProbabilityMeasure (vlasovMeasure (F N) 0) := by
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [H.hT]⟩
  have hZ := H.prob N 0 h0
  refine ⟨?_⟩
  unfold vlasovMeasure
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
    ← ofReal_integral_eq_lintegral_ofReal hZ.2.1 (Eventually.of_forall hZ.1), hZ.2.2,
    ENNReal.ofReal_one]

/-- **zsp_3_trace.** The trace-log functional `t ↦ m(A^R_t)` is continuous, `s ↦ m(-P_{s,t})`
is continuous with derivative `-⟨P_{s,t}, K_s⟩` on `(0,t)`, and `m(-P_{t,t}) = 0`. -/
theorem zsp_3_trace (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hχ : SmoothCutoff χ)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F) :
    ZspTrace D P := by
  have hsub : processTimeInterval T ⊆ profileTimeInterval T := by
    intro t ht
    simp only [processTimeInterval, profileTimeInterval, Set.mem_Icc] at ht ⊢
    constructor <;> linarith [ht.1, ht.2]
  intro R hR N hN
  haveI := zsp3_prob H N
  obtain ⟨κ, e, hc⟩ := hk_exists_countable_basis (vlasovMeasure (F N) 0)
  haveI := hc
  obtain ⟨hyp, hpair⟩ := zsp3_hyp hα1 hα2 hf H D hχ P hP hb hR hN e
  refine ⟨(zsp3_m_cont hyp).mono hsub, fun t ht => ⟨?_, ?_, ?_⟩⟩
  · -- continuity of `s ↦ m(-P_{s,t})` on `[0,t]`
    intro s hs
    exact (zsp3_deriv hyp (hsub ht) hs).continuousWithinAt
  · -- derivative on the open interval
    intro s hs
    have ht' : t ∈ profileTimeInterval T := hsub ht
    have hs' : s ∈ profileTimeInterval T := ⟨hs.1.le, hs.2.le.trans ht'.2⟩
    have hD := (zsp3_deriv hyp ht' (⟨hs.1.le, hs.2.le⟩ : s ∈ Icc 0 t)).hasDerivAt
      (Icc_mem_nhds hs.1 hs.2)
    have hv : ⟪hlJ e (zsp3_G (P R hR N hN).UR s t), hlJ e (zsp3_X (P R hR N hN).TR
          (P R hR N hN).UR s t)⟫_ℝ =
        -kernelPairing (vlasovMeasure (F N) 0) ((P R hR N hN).P s t)
          (regularisedPulledBackKernel α χ R (F N) D.Φ s) := by
      rw [zsp3_inner_eq hyp hs' ht', hl_neg (hyp.hsP s hs' t ht') e, inner_neg_left,
        hpair s hs' t ht']
    rw [← hv]
    exact hD
  · -- the trace-log functional vanishes on the diagonal
    exact zsp3_m_diag (P R hR N hN).UR t (hyp.prop.identity t (hsub ht))

end RieszChaos.ProofsB
