module

public import VPFPChaos.Tracking.H2.Close.FinF4

/-!
# H2 closing, FinF5: the abstract chain from the Dynkin integrand to the interval bound
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

lemma trkH2f_chain {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s r t : ℝ} (hs : 0 ≤ s) (hsr : s ≤ r) (hrt : r ≤ t)
    (F G1 G2 G3 G3a : ℝ → Ω → ℝ) {C1 C2 C3 C3a : ℝ}
    (hFG : ∀ q ∈ Ioo (0 : ℝ) t, ∀ p, F q p = G1 q p + G2 q p + G3 q p)
    (hm1 : Measurable (fun x : ℝ × Ω => G1 x.1 x.2)) (hb1 : ∀ q ω, |G1 q ω| ≤ C1)
    (hm2 : Measurable (fun x : ℝ × Ω => G2 x.1 x.2)) (hb2 : ∀ q ω, |G2 q ω| ≤ C2)
    (hm3 : Measurable (fun x : ℝ × Ω => G3 x.1 x.2)) (hb3 : ∀ q ω, |G3 q ω| ≤ C3)
    (hm3a : Measurable (fun x : ℝ × Ω => G3a x.1 x.2)) (hb3a : ∀ q ω, |G3a q ω| ≤ C3a)
    (hG3 : ∀ q ∈ Icc (0 : ℝ) t, ∀ p, G3 q p ≤ G3a q p)
    (A B D : ℝ → ℝ) (hA : ∀ q ∈ Icc s r, A q = ∫ p, G1 q p ∂μ)
    (hB : ∀ q ∈ Icc s r, B q = ∫ p, G2 q p ∂μ) (hD : ∀ q ∈ Icc s r, D q = ∫ p, G3a q p ∂μ) :
    ∫ p, (∫ q in s..r, F q p) ∂μ ≤ ∫ q in s..r, (A q + B q + D q) := by
  have hGs_m : Measurable (fun x : ℝ × Ω => G1 x.1 x.2 + G2 x.1 x.2 + G3 x.1 x.2) :=
    (hm1.add hm2).add hm3
  have hGs_b : ∀ q ω, |G1 q ω + G2 q ω + G3 q ω| ≤ C1 + C2 + C3 := fun q ω =>
    (abs_add_three _ _ _).trans (by linarith [hb1 q ω, hb2 q ω, hb3 q ω])
  have hae : ∀ᵐ q ∂(volume : Measure ℝ), q ≠ t :=
    (measure_eq_zero_iff_ae_notMem.mp (measure_singleton t)).mono fun q hq => hq
  have step1 : ∫ p, (∫ q in s..r, F q p) ∂μ
      = ∫ p, (∫ q in s..r, (G1 q p + G2 q p + G3 q p)) ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hae] with q hq1
    intro hqI
    rw [uIoc_of_le hsr] at hqI
    exact hFG q ⟨lt_of_le_of_lt hs hqI.1, lt_of_le_of_ne (hqI.2.trans hrt) hq1⟩ p
  have step2 := trkH2f_swap μ hsr (fun q p => G1 q p + G2 q p + G3 q p) hGs_m hGs_b
  rw [step1, step2]
  have hint : ∀ q ∈ Icc s r, ∫ p, (G1 q p + G2 q p + G3 q p) ∂μ
      ≤ ∫ p, G1 q p ∂μ + ∫ p, G2 q p ∂μ + ∫ p, G3a q p ∂μ := by
    intro q hq
    have hqt : q ∈ Icc (0 : ℝ) t := ⟨hs.trans hq.1, hq.2.trans hrt⟩
    have hI1 : Integrable (fun p => G1 q p) μ := trkH2f_Gen_int μ hm1 hb1 q
    have hI2 : Integrable (fun p => G2 q p) μ := trkH2f_Gen_int μ hm2 hb2 q
    have hI3 : Integrable (fun p => G3 q p) μ := trkH2f_Gen_int μ hm3 hb3 q
    have hI3a : Integrable (fun p => G3a q p) μ := trkH2f_Gen_int μ hm3a hb3a q
    have hI12 : Integrable (fun p => G1 q p + G2 q p) μ := hI1.add hI2
    have e1 : ∫ p, (G1 q p + G2 q p + G3 q p) ∂μ
        = ∫ p, (G1 q p + G2 q p) ∂μ + ∫ p, G3 q p ∂μ := integral_add hI12 hI3
    have e2 : ∫ p, (G1 q p + G2 q p) ∂μ = ∫ p, G1 q p ∂μ + ∫ p, G2 q p ∂μ :=
      integral_add hI1 hI2
    rw [e1, e2]
    have h3 := integral_mono hI3 hI3a (fun p => hG3 q hqt p)
    linarith
  have hiiGs : IntervalIntegrable (fun q => ∫ p, (G1 q p + G2 q p + G3 q p) ∂μ) volume s r :=
    trkH2f_ii μ hsr (fun q p => G1 q p + G2 q p + G3 q p) hGs_m hGs_b
  have hiiA : IntervalIntegrable (fun q => ∫ p, G1 q p ∂μ) volume s r :=
    trkH2f_ii μ hsr G1 hm1 hb1
  have hiiB : IntervalIntegrable (fun q => ∫ p, G2 q p ∂μ) volume s r :=
    trkH2f_ii μ hsr G2 hm2 hb2
  have hiiD : IntervalIntegrable (fun q => ∫ p, G3a q p ∂μ) volume s r :=
    trkH2f_ii μ hsr G3a hm3a hb3a
  have hmono := intervalIntegral.integral_mono_on hsr hiiGs ((hiiA.add hiiB).add hiiD)
    (fun q hq => hint q hq)
  have hEq : ∫ q in s..r, (∫ p, G1 q p ∂μ + ∫ p, G2 q p ∂μ + ∫ p, G3a q p ∂μ)
      = ∫ q in s..r, (A q + B q + D q) := by
    refine intervalIntegral.integral_congr (fun q hq => ?_)
    rw [uIcc_of_le hsr] at hq
    simp only [hA q hq, hB q hq, hD q hq]
  exact hmono.trans_eq hEq

end VPFPChaos.Tracking.H2.Close
