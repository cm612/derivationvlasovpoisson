module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.OffsetDensity

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory ChaosF.S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Both permitted sampling laws have uniformly bounded reference density
ratio, and the sharper two-sided ratio 1 ± C R. -/
theorem coarse_laws (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
    F.Setup s P Bs T pad Cf cf N → ∀ μ : Measure Phase, μ = F.hatLaw N s ∨ μ = RepulsiveChaos.markLaw F.E.f s →
      IsProbabilityMeasure μ ∧
      ENNReal.ofReal (1-C*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ μ ∧
      μ ≤ ENNReal.ofReal (1+C*scRf N) • RepulsiveChaos.markLaw F.E.f s ∧
      μ ≤ ENNReal.ofReal (1+C) • RepulsiveChaos.markLaw F.E.f s := by
  obtain ⟨C,hC,N₀,hD⟩ := offset_density_proof P hP Bs T pad Cf cf
  refine ⟨C,hC,N₀,?_⟩
  intro F N s hN h μ hμ
  obtain ⟨hprob,_,_,hd⟩ := hD F N s hN h
  have hs : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.env.data.pad_pos,h.ok.start,h.mem.1],by linarith [h.env.data.pad_pos,h.ok.stop,h.mem.2]⟩
  have hfp : ∀ z, 0 ≤ F.E.f s z := fun z => (h.env.data.positive s hs z).le
  have hR := od_scRf_bounds (show 1 ≤ N from le_trans (by decide : 1 ≤ 2) h.two)
  have hplus : 0 ≤ 1+C*scRf N := by linarith [mul_nonneg hC.le hR.1]
  have hle : ENNReal.ofReal (1+C*scRf N) ≤ ENNReal.ofReal (1+C) :=
    ENNReal.ofReal_le_ofReal (by linarith [mul_le_mul_of_nonneg_left hR.2 hC.le])
  have hminus : ENNReal.ofReal (1-C*scRf N) ≤ 1 := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hC.le hR.1])
  have hplus' : 1 ≤ ENNReal.ofReal (1+C*scRf N) := by
    rw [←ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [mul_nonneg hC.le hR.1])
  have hhatlo : ENNReal.ofReal (1-C*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ F.hatLaw N s := by
    unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure Pred.hatLaw
    rw [←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    apply Filter.Eventually.of_forall
    intro z
    rw [Pi.smul_apply,smul_eq_mul,mul_comm,←ENNReal.ofReal_mul (hfp z),mul_comm]
    have hh := (abs_le.mp (hd z).2.2.1).1
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hhathi : F.hatLaw N s ≤ ENNReal.ofReal (1+C*scRf N) • RepulsiveChaos.markLaw F.E.f s := by
    unfold RepulsiveChaos.markLaw CoulombCutoff.initialMeasure Pred.hatLaw
    rw [←withDensity_smul' _ _ ENNReal.ofReal_ne_top]
    apply withDensity_mono
    apply Filter.Eventually.of_forall
    intro z
    rw [Pi.smul_apply,smul_eq_mul,←ENNReal.ofReal_mul hplus]
    have hh := (abs_le.mp (hd z).2.2.1).2
    apply ENNReal.ofReal_le_ofReal
    linarith
  have hsmul (a b : ℝ≥0∞) (hab : a ≤ b) : a • RepulsiveChaos.markLaw F.E.f s ≤ b • RepulsiveChaos.markLaw F.E.f s := by
    apply Measure.le_iff.mpr
    intro E hE
    rw [Measure.smul_apply,Measure.smul_apply]
    gcongr
  rcases hμ with rfl|rfl
  · exact ⟨hprob,hhatlo,hhathi,hhathi.trans (hsmul _ _ hle)⟩
  · have hp := (dns_markLaw_facts h.env.data.toDensData s hs).1
    have hlo : ENNReal.ofReal (1-C*scRf N) • RepulsiveChaos.markLaw F.E.f s ≤ RepulsiveChaos.markLaw F.E.f s := by
      simpa only [one_smul] using hsmul _ _ hminus
    have hhi : RepulsiveChaos.markLaw F.E.f s ≤ ENNReal.ofReal (1+C*scRf N) • RepulsiveChaos.markLaw F.E.f s := by
      simpa only [one_smul] using hsmul _ _ hplus'
    exact ⟨hp,hlo,hhi,hhi.trans (hsmul _ _ hle)⟩

end ChaosF.Proofs
