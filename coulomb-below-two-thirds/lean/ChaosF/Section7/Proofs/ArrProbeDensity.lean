module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section6.Proofs.OffsetDensity
public import RepulsiveChaos.Likelihood.Identity

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6
open scoped ENNReal

/-- One selected position shift costs a bounded density factor, uniformly in the array size. -/
theorem arr_probe_density (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ K : ℝ, 0 < K ∧ ∀ (F : Pred) (N : ℕ) (s : ℝ), F.Setup s P Bs T pad Cf cf N →
      let g := fun z => ENNReal.ofReal (F.E.f s z)
      Measurable g ∧
        (∀ (z : Phase) (x : Pos), ‖x‖ ≤ 1 →
          g (z + (scRf N • x, 0)) ≤ ENNReal.ofReal K * g z) ∧
        productLaw F.E.f s N = volume.withDensity (fun Z : Config N => ∏ i, g (Z i)) ∧
        IsProbabilityMeasure (RepulsiveChaos.markLaw F.E.f s) := by
  obtain ⟨C, hC, hlip⟩ := logLipX_const T Cf
  refine ⟨Real.exp C, Real.exp_pos _, ?_⟩
  intro F N s h
  have hd : BaseData T pad Cf cf F.E.f := by
    rw [← h.time]
    exact h.env.data
  have hθ : F.θ ≤ T := by
    have hstop := h.ok.stop
    rw [h.time] at hstop
    exact hstop
  have hs : s ∈ Icc 0 T :=
    ⟨h.ok.start.trans h.mem.1, h.mem.2.trans hθ⟩
  have hwin : s ∈ paddedWindow T pad := by
    exact ⟨by linarith [hs.1, hd.pad_pos], by linarith [hs.2, hd.pad_pos]⟩
  have hfm : Measurable (F.E.f s) := (od_slice_cont hd hwin).measurable
  have hpos (z : Phase) : 0 < F.E.f s z := hd.positive s hwin z
  have hR := od_scRf_bounds ((by decide : 1 ≤ 2).trans h.two)
  refine ⟨ENNReal.measurable_ofReal.comp hfm, ?_,
    CoulombCutoff.initialLaw_eq_withDensity hfm, (dns_markLaw_facts hd.toDensData s hwin).1⟩
  intro z x hx
  have hlog := od_log_shift (hlip F.E.f (by rw [← h.time]; exact h.env.logx) s hs) hR.1 hC z (-x) (by simpa only [norm_neg] using hx)
  have harg : ((z.1 - scRf N • (-x), z.2) : Phase) = z + (scRf N • x, 0) := by
    ext <;> simp [smul_neg, sub_neg_eq_add]
  rw [harg] at hlog
  change ENNReal.ofReal (F.E.f s (z + (scRf N • x, 0))) ≤
    ENNReal.ofReal (Real.exp C) * ENNReal.ofReal (F.E.f s z)
  rw [← ENNReal.ofReal_mul (Real.exp_pos C).le]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ F.E.f s z * Real.exp (C * scRf N) := (od_ratio (hpos _) (hpos z) hlog).2
    _ ≤ F.E.f s z * Real.exp C :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_of_le_one_right hC.le hR.2)) (hpos z).le
    _ = _ := mul_comm _ _

end ChaosF.Proofs
