module

public import RieszChaos.ProofsB.ZeroSub.ZspDefs

/-! # L13 measurability: the corrected likelihood `zspF` is measurable in the configuration -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ} {χ : ℝ → ℝ}

/-- The pathlog-ratio of a configuration is measurable at each time `s` in the profile. -/
theorem zsp13_pathLog_meas (H : ZsbFamily α T f F (rieszField α f)) {n : ℕ} (hn : 1 ≤ n)
    {S : ℝ → Config n → Config n} (hS : IsRieszParticleFlow α S) {s : ℝ}
    (h0 : (0 : ℝ) ∈ profileTimeInterval T) (hs : s ∈ profileTimeInterval T) :
    Measurable (fun z : Config n => pathLogRatio S (F n) (F n 0) s z) := by
  unfold pathLogRatio
  exact Finset.measurable_sum _ fun i _ =>
    (Real.measurable_log.comp ((H.meas n 0 h0).comp (measurable_pi_apply i))).sub
      (Real.measurable_log.comp ((H.meas n s hs).comp
        ((measurable_pi_apply i).comp (hS.measurable s))))

/-- The pair average of the physical kernel at a fixed time pair is measurable. -/
theorem zsp13_pkavg_meas {N : ℕ} (K : Phase × Phase → ℝ) (hK : Measurable K)
    (G : Config N → Config N) (hG : ∀ i : Fin N, Measurable fun z => G z i) :
    Measurable (fun z => pairKernelAverage (fun x y => K (x, y)) (G z)) := by
  unfold pairKernelAverage
  refine measurable_const.mul (Finset.measurable_sum _ fun i _ =>
    Finset.measurable_sum _ fun j _ => ?_)
  by_cases h : i < j
  · simp only [h, ↓reduceIte]
    exact hK.comp ((hG i).prodMk (hG j))
  · simp only [h, ↓reduceIte]
    exact measurable_const

/-- The corrected likelihood is measurable in the configuration at each time `s ∈ [0,t]`. -/
theorem zsp13_F_meas (H : ZsbFamily α T f F (rieszField α f)) (D : LinearisedData α T f)
    (P : ZsbArray D F χ) (hP : ZsbRegular P) (hb : ZspBasic D F)
    (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (S : (N : ℕ) → ℝ → Config N → Config N)
    (hS : ∀ N, IsRieszParticleFlow α (S N))
    (C : ConfigObservable N) (hC : SmoothSymmetricCorrection T (S N) C)
    {R : ℝ} (hR : 0 < R) {t s : ℝ} (ht' : t ∈ processTimeInterval T)
    (hs : s ∈ Icc 0 t) :
    Measurable (zspF D P R hR N hN (S N) C t s) := by
  have hsP : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, ht'.2]⟩
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith⟩
  have hSm : Measurable (fun z : Config N => S N s z) := (hS N).measurable s
  obtain ⟨MΦ, hMΦ0, hΦd⟩ := hb.deriv
  have hΦc : Continuous (D.Φ 0 s) := (hΦd s hsP).1.continuous
  have htP : t ∈ profileTimeInterval T := ⟨ht'.1, by linarith [ht'.2]⟩
  have hKc : Continuous (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2) :=
    (hP.1 R hR N hN).comp_continuous
      (f := fun p : Phase × Phase => ((s, t), (D.Φ 0 s p.1, D.Φ 0 s p.2)))
      (continuous_const.prodMk ((hΦc.comp continuous_fst).prodMk (hΦc.comp continuous_snd)))
      (fun _ => ⟨⟨hsP, htP⟩, mem_univ _⟩)
  have hpk := zsp13_pkavg_meas (N := N) (fun p : Phase × Phase => zspPhys D P R hR N hN s t p.1 p.2)
    hKc.measurable (fun z => S N s z) (fun i => (measurable_pi_apply i).comp hSm)
  have hCm : Measurable (fun z : Config N => C s (S N s z)) :=
    hC.measurable.comp (measurable_const.prodMk hSm)
  have hplm := zsp13_pathLog_meas H hN (hS N) h0 hsP
  unfold zspF
  exact ((hplm.sub hCm).sub hpk).add measurable_const

end RieszChaos.ProofsB
