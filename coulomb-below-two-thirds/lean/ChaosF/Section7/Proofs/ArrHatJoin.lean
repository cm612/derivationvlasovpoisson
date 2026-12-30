module

public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section6.Proofs.OffsetDensity
public import ChaosF.Section7.Proofs.HatTestsPullback

/-! Join and transfer two-stage good events for the translated array. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set S6
open scoped ENNReal

theorem arr_hat_inter {F : Pred} {N : ℕ} {s a : ℝ}
    {U V : Config N → (Fin N → Pos) → Prop} (hp : 1 ≤ likelihoodScale N)
    (hu : F.OffGood N s (a+1) U) (hv : F.OffGood N s (a+1) V) :
    F.OffGood N s a (fun Z ξ => U Z ξ ∧ V Z ξ) := by
  obtain ⟨G, hG, hU, H, hH, hHb, hHo⟩ := hu
  obtain ⟨G', hG', hV, H', hH', hHb', hHo'⟩ := hv
  have hb := confidence_two (a := a) le_rfl hp
  refine ⟨G ∩ G', hG.inter hG', fun z hz => ⟨hU z hz.1, hV z hz.2⟩,
    H ∩ H', hH.inter hH', ?_, ?_⟩
  · rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hHb hHb').trans hb)
  · intro Zh hZh
    have he : {ξ | (Zh, ξ) ∉ G ∩ G'} = {ξ | (Zh, ξ) ∉ G} ∪ {ξ | (Zh, ξ) ∉ G'} := by
      ext ξ
      simp only [mem_union, mem_ofPred_eq, mem_inter_iff, not_and_or]
    rw [he]
    exact (measure_union_le _ _).trans ((add_le_add (hHo Zh hZh.1) (hHo' Zh hZh.2)).trans hb)

theorem arr_hat_mono {F : Pred} {N : ℕ} {s a : ℝ}
    {U V : Config N → (Fin N → Pos) → Prop}
    (hu : F.OffGood N s a U) (h : ∀ Z ξ, U Z ξ → V Z ξ) : F.OffGood N s a V := by
  obtain ⟨G, hG, hU, H, hH, hb, ho⟩ := hu
  exact ⟨G, hG, fun z hz => h z.1 z.2 (hU z hz), H, hH, hb, ho⟩

theorem arr_hat_lift {P : Prof} {Bs : ℕ → ℝ} {T pad Cf cf a : ℝ}
    {N : ℕ} {F : Pred} {s : ℝ} (hP : P.Ok) (h : F.Setup s P Bs T pad Cf cf N)
    {G : Set (Config N)} (hG : SampleGood (2*a) 1 (productLaw F.E.f s N) G) :
    F.OffGood N s a (fun Zh ξ => shift Zh ξ ∈ G) := by
  have hT : F.θ ≤ T := by simpa only [h.time] using h.ok.stop
  have hd : BaseData T pad Cf cf F.E.f := by rw [← h.time]; exact h.env.data
  have hs : s ∈ Icc (0 : ℝ) T := ⟨h.ok.start.trans h.mem.1, h.mem.2.trans hT⟩
  have hw : s ∈ paddedWindow T pad := by
    simp only [paddedWindow, mem_Ioo]
    constructor <;> linarith [hs.1, hs.2, hd.pad_pos]
  have hg : ∀ z : Phase, 0 < F.E.f s z := hd.positive s hw
  have hgc := od_slice_cont hd hw
  have hψ : IsBump 1 F.P.ψ := by rw [h.prof]; exact hP.ψ
  have hψc := hψ.smooth.continuous
  have hψcs : HasCompactSupport F.P.ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 1)
    intro x hx
    apply hψ.support
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
  obtain ⟨C, hC, hlip⟩ := logLipX_const T Cf
  have hR := (od_scRf_bounds (show 1 ≤ N by have := h.two; omega)).1
  have hlog (z : Phase) (ξ : Pos) (hξ : ‖ξ‖ ≤ 1) :
      |Real.log (F.E.f s (z.1 - scRf N • ξ, z.2)) - Real.log (F.E.f s z)| ≤ C * scRf N :=
    od_log_shift (hlip F.E.f (by rw [← h.time]; exact h.env.logx) s hs) hR hC z ξ hξ
  have hD (z : Phase) : 0 < F.hatDens N s z :=
    (mul_pos (hg z) (Real.exp_pos _)).trans_le
      (od_H_bounds hψc hψcs hψ.nonneg (fun ξ hξ => hψ.support ξ hξ) hψ.one hgc hg hlog z).1
  have hhat : IsProbabilityMeasure (F.hatLaw N s) := by
    constructor
    rw [Pred.hatLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact od_hat_norm hψc hψcs hψ.nonneg hψ.one hgc hg
      (hd.probability s hw).1 (hd.probability s hw).2
  have hprob (z : Phase) : IsProbabilityMeasure (F.offLaw N s z) := by
    constructor
    rw [Pred.offLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact od_off_norm hψc hψcs hψ.nonneg hgc (fun z => (hg z).le) z (hD z)
  exact hat_tests_pullback s a P hP Bs T pad Cf cf h hhat hprob
    hD G hG (fun z => z ∈ G) (fun _ hz => hz)

end ChaosF.Proofs
