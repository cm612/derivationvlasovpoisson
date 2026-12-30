module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.OutOGuard
public import ChaosF.Section7.Proofs.OutORepeatEvent

/-! # Receiver-first integration of the exterior repeated majorant -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

noncomputable def out_o_GH {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (j : Fin 3) (G J : Finset ℝ) : out_o_H :=
  fun z w => out_o_majorant F L b j G J ![w 0,w 1,z]

private theorem out_o_GH_fubini (μ : Measure Phase) [IsProbabilityMeasure μ]
    (V : Set (Fin 2 → Phase)) (hV : MeasurableSet V)
    (H : (Fin 3 → Phase) → ℝ≥0∞) (hH : Measurable H) :
    (∫⁻ z, ∫⁻ w in V, H ![w 0,w 1,z] ∂(Measure.pi fun _ : Fin 2 => μ) ∂μ) =
    ∫⁻ w in {w : Fin 3 → Phase | ![w 0,w 1] ∈ V}, H w ∂Measure.pi fun _ : Fin 3 => μ := by
  let ν := Measure.pi fun _ : Fin 2 => μ
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => Phase) 2
  let A : Set (Phase × (Fin 2 → Phase)) := Prod.snd ⁻¹' V
  have hA : MeasurableSet A := hV.preimage measurable_snd
  have hpre : e ⁻¹' A = {w : Fin 3 → Phase | ![w 0,w 1] ∈ V} := by
    ext w
    have hw : (e w).2 = ![w 0,w 1] := by
      funext i
      fin_cases i <;> rfl
    change (e w).2 ∈ V ↔ _
    rw [hw]
    rfl
  have he := measurePreserving_piFinSuccAbove (fun _ : Fin 3 => μ) 2
  let f : Phase × (Fin 2 → Phase) → ℝ≥0∞ := fun p => H (e.symm p)
  have hf : Measurable f := hH.comp e.symm.measurable
  have hvec (z : Phase) (w : Fin 2 → Phase) : e.symm (z,w) = ![w 0,w 1,z] := by
    funext i
    fin_cases i <;> rfl
  rw [← hpre]
  calc
    _ = ∫⁻ z, ∫⁻ w, A.indicator f (z,w) ∂ν ∂μ := by
      apply lintegral_congr
      intro z
      rw [← lintegral_indicator hV]
      apply lintegral_congr
      intro w
      by_cases hw : w ∈ V
      · rw [indicator_of_mem hw, indicator_of_mem (show (z,w) ∈ A from hw)]
        exact (congrArg H (hvec z w)).symm
      · rw [indicator_of_notMem hw, indicator_of_notMem (show (z,w) ∉ A from hw)]
    _ = ∫⁻ p in A, f p ∂μ.prod ν := by
      rw [← lintegral_prod _ (hf.indicator hA).aemeasurable, lintegral_indicator hA]
    _ = _ := by
      rw [← he.setLIntegral_comp_preimage_emb e.measurableEmbedding f A]
      change (∫⁻ w in e ⁻¹' A, H (e.symm (e w)) ∂Measure.pi fun _ : Fin 3 => μ) = _
      simp only [MeasurableEquiv.symm_apply_apply]

theorem out_o_GH_mean (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0<C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool),
      n ≤ N → F.Setup (L.I.from' b) P Bs T pad Cf cf N → (∃ A, L.Ok F A) →
      ∀ G J, arr_RepGrid N G J → ∀ j : Fin 3, j ≠ 2 →
        Measurable (Function.uncurry (out_o_GH F L b j G J)) ∧
        (∫⁻ z, out_o_P F L b (out_o_GH F L b j G J) z
          ∂RepulsiveChaos.markLaw F.E.f (L.I.from' b)) ≤
          ENNReal.ofReal (charge N*(C*logScale N^10*(scTau N^3*scRf N^2*(charge N/scTau N)))) := by
  obtain ⟨C,hC,n₁,hmean⟩ := out_o_repeat_mean P hP Bs T pad Cf cf
  obtain ⟨n₂,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  obtain ⟨n₃,hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨C,hC,n₁+n₂+n₃,?_⟩
  intro F N L b hn h ho G J hg j hj
  obtain ⟨A,hok⟩ := ho
  have hw := hwin N (by omega) F _ h
  have hτpad := (hpad F N _ (by omega) h).1
  have hp := h.env.data.pad_pos
  have hs := arr_rep_setup hw hok (show scTau N < pad by linarith)
  have hhτ := (arr_rep_time h.two hok).2
  have hW : Icc (L.I.a-L.I.h) L.T' ⊆ paddedWindow F.E.T pad := by
    intro u hu
    exact ⟨by linarith [hu.1,hok.start,h.ok.start], by linarith [hu.2,hok.stop,h.ok.stop]⟩
  have hH := out_o_majorant_meas hs hok.suffix hW j G J
  let μ := RepulsiveChaos.markLaw F.E.f (L.I.from' b)
  have : IsProbabilityMeasure μ :=
    (dns_markLaw_facts hs.env.data.toDensData _ hs.padded).1
  have hQ := arr_rep_speed_meas (n:=0) hs (8*logScale N^2)
  have hE : MeasurableSet (arr_ext_E F L b) :=
    arr_probe_coarse_meas (L.I.from' b) P Bs T pad Cf cf h hτpad _ _ _ hQ
  constructor
  · have hvec : Measurable (fun p : Phase × (Fin 2 → Phase) => (![p.2 0,p.2 1,p.1] : Fin 3 → Phase)) := by
      apply Measurable.of_eval
      intro i
      fin_cases i
      · change Measurable (fun p : Phase × (Fin 2 → Phase) => p.2 0)
        exact (measurable_pi_apply 0).comp measurable_snd
      · change Measurable (fun p : Phase × (Fin 2 → Phase) => p.2 1)
        exact (measurable_pi_apply 1).comp measurable_snd
      · exact measurable_fst
    exact hH.comp hvec
  · have hf := out_o_GH_fubini μ (arr_ext_E F L b) hE (out_o_majorant F L b j G J) hH
    change (∫⁻ z, ∫⁻ w in arr_ext_E F L b, out_o_majorant F L b j G J ![w 0,w 1,z]
      ∂(Measure.pi fun _ : Fin 2 => μ) ∂μ) ≤ _
    rw [hf]
    have he : {w : Fin 3 → Phase | ![w 0,w 1] ∈ arr_ext_E F L b} =
        arr_probe_coarse N (n:=1) F (L.I.from' b) L.I.b L.T'
          (arr_rep_speed F L b (n:=1) (8*logScale N^2)) := rfl
    rw [he]
    have hm := hmean F N L b (by omega) h hs hok.suffix hok.stop G J hg j hj hH hQ
    have hN : 0 < N := by have := h.two; omega
    have ht : 0 < scTau N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
    apply (ENNReal.mul_le_mul_iff_right (show (N:ℝ≥0∞)^3 ≠ 0 by positivity)
      (show (N:ℝ≥0∞)^3 ≠ ∞ by simp)).mp
    refine hm.trans_eq ?_
    rw [← ENNReal.ofReal_natCast N, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ (N:ℝ)^3)]
    congr 1
    field_simp [ht.ne']

end ChaosF.Proofs
