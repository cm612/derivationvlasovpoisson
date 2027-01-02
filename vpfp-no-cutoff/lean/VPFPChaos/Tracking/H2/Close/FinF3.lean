module

public import VPFPChaos.Tracking.H2.Close.FinF2

/-!
# H2 closing, FinF3: Fubini and integrability for bounded jointly measurable families

Generic facts on `Ioc s r × Ω` for a finite measure on `Ω`, and packaging of the clamped
families of FinF0/FinF2 as measurable and uniformly bounded functions.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H2.Close

open CoulombCutoff MeasureTheory ProbabilityTheory Set Filter Classical
open scoped NNReal ENNReal Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.X2
open VPFPChaos.Dynkin
open VPFPChaos.Tracking.H2

lemma trkH2f_prod_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s r C : ℝ} (G : ℝ → Ω → ℝ) (hG : Measurable (fun x : ℝ × Ω => G x.1 x.2))
    (hGb : ∀ q ω, |G q ω| ≤ C) :
    Integrable (fun x : ℝ × Ω => G x.1 x.2) ((volume.restrict (Ioc s r)).prod μ) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc s r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  refine (integrable_const C).mono' hG.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hGb _ _

lemma trkH2f_swap_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s r C : ℝ} (G : ℝ → Ω → ℝ) (hG : Measurable (fun x : ℝ × Ω => G x.1 x.2))
    (hGb : ∀ q ω, |G q ω| ≤ C) :
    Integrable (fun x : Ω × ℝ => G x.2 x.1) (μ.prod (volume.restrict (Ioc s r))) := by
  haveI : IsFiniteMeasure (volume.restrict (Ioc s r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hG' : Measurable (fun x : Ω × ℝ => G x.2 x.1) :=
    hG.comp measurable_swap
  refine (integrable_const C).mono' hG'.aestronglyMeasurable (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hGb _ _

/-- The time-integral of a bounded jointly measurable family is a.e.-defined and interval
integrable. -/
lemma trkH2f_ii {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s r C : ℝ} (hsr : s ≤ r) (G : ℝ → Ω → ℝ) (hG : Measurable (fun x : ℝ × Ω => G x.1 x.2))
    (hGb : ∀ q ω, |G q ω| ≤ C) :
    IntervalIntegrable (fun q => ∫ p, G q p ∂μ) volume s r := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hsr]
  exact (trkH2f_prod_int μ G hG hGb).integral_prod_left

/-- Fubini on `Ioc s r × Ω`. -/
lemma trkH2f_swap {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {s r C : ℝ} (hsr : s ≤ r) (G : ℝ → Ω → ℝ) (hG : Measurable (fun x : ℝ × Ω => G x.1 x.2))
    (hGb : ∀ q ω, |G q ω| ≤ C) :
    ∫ p, (∫ q in s..r, G q p) ∂μ = ∫ q in s..r, ∫ p, G q p ∂μ := by
  simp_rw [intervalIntegral.integral_of_le hsr]
  exact integral_integral_swap (f := fun p q => G q p) (trkH2f_swap_int μ G hG hGb)

/-- A clamped family with bounded live values is measurable and uniformly bounded. -/
lemma trkH2f_Gen_good {φ : Pos → ℝ} {m b M0 T : ℝ} {N n k : ℕ} {E : ℝ → Pos → Pos}
    {ν t α : ℝ} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos} (hφ : trkH2_Mollifier φ)
    (hN : 1 ≤ N) (hE : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × Pos => E p.1 p.2))
    (hN0 : 0 < N) (hn : 0 < n) (hν : 0 < ν) (hB : trkH2_Backward ν t E u Gfun)
    (ht : 0 < t) (htT : t ≤ T) (mfun : ℝ → ℝ)
    (μ : Measure (Config n)) [IsFiniteMeasure μ]
    (W : Measure C(ℝ≥0, Pos)) (hW : IsWienerMeasure W)
    (H : ℝ → (Fin n → Phase) → ℝ)
    (hHm : Measurable (fun x : ℝ × (Fin n → Phase) => H (trkH2f_cl t x.1) x.2))
    (hHb : ∃ CH : ℝ, ∀ r ∈ Icc (0 : ℝ) t, ∀ p : Config n × Noise n,
      ENNReal.ofReal r < trkH2a_zeta φ m N b M0 T E n hN0 hn ν hν p →
        |H r (trkH2a_R N n hN0 hn ν hν p r.toNNReal)| ≤ CH) :
    Measurable (fun x : ℝ × (Config n × Noise n) =>
        trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H x.1 x.2) ∧
      ∃ C : ℝ, ∀ q p, |trkH2f_Gen φ m N b M0 T E n hN0 hn ν hν Gfun α t k u mfun H q p| ≤ C := by
  refine ⟨trkH2f_Gen_meas hφ hN hE hN0 hn hν hB ht htT mfun μ W hW H hHm, ?_⟩
  exact trkH2f_Gen_bdd hφ hN hE hN0 hn hν hB ht htT mfun H hHb

/-- For a fixed time the clamped family is integrable on the sample space. -/
lemma trkH2f_Gen_int {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {F : ℝ → Ω → ℝ} {C : ℝ} (hF : Measurable (fun x : ℝ × Ω => F x.1 x.2))
    (hFb : ∀ q ω, |F q ω| ≤ C) (q : ℝ) :
    Integrable (fun p => F q p) μ := by
  refine (integrable_const C).mono' (hF.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun p => ?_)
  rw [Real.norm_eq_abs]
  exact hFb _ _

end VPFPChaos.Tracking.H2.Close
