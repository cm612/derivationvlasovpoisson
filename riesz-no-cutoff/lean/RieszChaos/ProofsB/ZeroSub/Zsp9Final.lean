module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp9Main

/-! # zsp_9: velocity integration by parts (final statement) -/

@[expose] public section

open MeasureTheory Filter Set RieszChaos.Proofs
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

theorem zsp_9_ibp (hα1 : 1 < α) (hα2 : α ≤ maxSubcriticalAlpha) (hf : FlatProfile α T f)
    (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f) (hb : ZspBasic D F) :
    ZspStaticIbp α T F := by
  have hα : IsRieszExponent α := ⟨hα1, by rw [maxSubcriticalAlpha_eq] at hα2; linarith⟩
  obtain ⟨Cs, hCs0, hCsb⟩ := H.score (1/8) (by norm_num) (by norm_num)
  obtain ⟨Ce, hCe0, hCeb⟩ := H.field
  obtain ⟨c0, hc0t, hc0b⟩ := hb.weight 0 le_rfl zero_lt_one
  obtain ⟨cl, hclt, hclb⟩ := hb.weight (1/8) (by norm_num) (by norm_num)
  obtain ⟨KR, hKR, hKRb⟩ := zsp9_K_row hα
  refine ⟨(ENNReal.ofReal Cs * (cl * (KR + ENNReal.ofReal Ce *
    ∫⁻ v, ENNReal.ofReal (bkA v) ∂(volume : Measure Pos)))).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro N hN s hs Q W hW hsymm hQ hb' hcent
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, hs.2.trans (le_add_of_nonneg_right zero_le_one)⟩
  have hd : ContDiff ℝ 1 (F N s) := (H.smooth N s hsP).of_le (by simp)
  have hprob : IsProbabilityMeasure (vlasovMeasure (F N) s) :=
    zer_oneParticle_isProb (F N s) (H.prob N s hsP)
  exact zsp9_core hα hd ((H.trans N hN).positive s hsP) (H.prob N s hsP).2.1 hprob
    (by norm_num : (0:ℝ) < 1/8) (by norm_num : (1:ℝ)/8 < 1) hc0t.ne hclt.ne hKR hKRb
    (fun g hg x => (hc0b N hN s hsP).2 g hg x) (fun g hg x => (hclb N hN s hsP).2 g hg x)
    hCs0 (fun z => (hCsb N hN s hsP).1 z) hCe0 (fun x => (hCeb N hN s hsP x).1)
    (H.score_meas N hN s hsP) (H.field_meas N hN s hsP) hW hsymm hQ hb' hcent rfl

end RieszChaos.ProofsB
