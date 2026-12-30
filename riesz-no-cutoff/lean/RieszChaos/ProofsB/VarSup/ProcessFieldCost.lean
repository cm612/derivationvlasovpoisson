module

public import RieszChaos.ProofsB.VarSup.ProcessFieldEnvelope
public import RieszChaos.ProofsB.VarSup.ProcessFieldMax

/-! # Uniform control of the empirical error along the flow (TeX 648–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

/-- A backward solution for a single field component. The pair kernel and
the one-particle remainder are estimated before changing the product law. -/
def VarSupFieldEstimate (P : VarSupExperiment hf) {φ : ProcessTest f T}
    (ψ : AdjointRepresentative P.D φ) : Prop :=
  ∃ L C : ℝ, 0 ≤ L ∧ 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ A : VarSupSweep T n,
    (∀ z, IsCollisionFree z → ∀ t : processTimeInterval T,
      A.F t t z - A.F t 0 z =
        processFieldAt P.D (P.S n) t (φ.toFun t) z - varSupAdjointSample ψ z t) ∧
    ∀ s ∈ Ioo (0 : ℝ) T, ∃ H : ℝ → Phase → Phase → ℝ,
      VarSupFieldFamily (vlasovMeasure f s) T H L ∧
      ∀ z, IsCollisionFree z → ∀ t : processTimeInterval T, s < (t : ℝ) →
        |A.G t s z| ≤ |(n:ℝ)^(-(3/2:ℝ)) * pairSumFin (H t) (P.S n s z)| +
          (n:ℝ)^(-(1/2:ℝ)) * C

theorem varSup_field_cost (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (ha : ∀ i, VarSupFieldEstimate P (ψ i)) :
    VarSupStoppedField P ψ X := by
  apply varSup_field_max P ψ hx
  intro i η hη
  obtain ⟨L,C,hL,hC,h⟩ := ha i
  let a (n : ℕ) := 16 * (n : ℝ)^(-(1/14 : ℝ)) * L
  let b (n : ℕ) := (n : ℝ)^(-(1/2 : ℝ)) * C
  have h₁ : Tendsto a atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/14:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/14)).comp tendsto_natCast_atTop_atTop
    simpa only [a,mul_zero,zero_mul] using (hh.const_mul 16).mul_const L
  have h₂ : Tendsto b atTop (𝓝 0) := by
    have hh : Tendsto (fun n : ℕ => (n:ℝ)^(-(1/2:ℝ))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp tendsto_natCast_atTop_atTop
    simpa only [b,zero_mul] using hh.mul_const C
  have hlim : Tendsto (fun n => a n + a n * T + b n) atTop (𝓝 0) := by
    simpa using (h₁.add (h₁.mul_const T)).add h₂
  filter_upwards [hlim.eventually_lt_const hη,eventually_gt_atTop 0] with n hη' hn
  obtain ⟨A,hF,hG⟩ := h n hn
  refine ⟨A,fun z hz t => ?_,fun s hs => ?_⟩
  · rw [hF z hz t,(hx n z).1 hz t]
  have hT := hf.hT
  letI : IsProbabilityMeasure (vlasovMeasure f s) :=
    hf.isProbabilityMeasure_vlasovMeasure P.D.frame
      (mem_profileTimeInterval_of_mem_processTimeInterval ⟨hs.1.le,hs.2.le⟩)
  letI : IsProbabilityMeasure (productLaw f s n) :=
    inferInstanceAs (IsProbabilityMeasure (Measure.pi fun _ : Fin n => vlasovMeasure f s))
  obtain ⟨H,hH,hb⟩ := hG s hs
  obtain ⟨e,hme,he,hd⟩ := varSup_field_envelope hT hL hH hn
  have hb0 : 0 ≤ b n := by unfold b; positivity
  refine ⟨fun y => e y + ENNReal.ofReal (b n),?_,?_⟩
  · rw [lintegral_add_left hme, lintegral_const, measure_univ, mul_one]
    refine (add_le_add_left he _).trans ?_
    change ENNReal.ofReal (a n) + ENNReal.ofReal (a n * T) +
      ENNReal.ofReal (b n) ≤ ENNReal.ofReal η
    have ha0 : 0 ≤ a n := by unfold a; positivity
    rw [← ENNReal.ofReal_add ha0 (by positivity),← ENNReal.ofReal_add (by positivity) hb0]
    exact ENNReal.ofReal_le_ofReal hη'.le
  · intro z hz t ht
    refine (ENNReal.ofReal_le_ofReal (hb z hz t ht)).trans ?_
    rw [ENNReal.ofReal_add (abs_nonneg _) hb0]
    exact add_le_add_left (hd _ t t.2) _

end RieszChaos.ProofsB
