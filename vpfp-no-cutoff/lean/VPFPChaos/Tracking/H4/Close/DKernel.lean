module

public import Mathlib.Probability.Kernel.RadonNikodym
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Measure.GiryMonad

/-!
# Jointly measurable densities of a time-indexed family of measures

Abstract lemma behind the joint densities `g(s,z)` of the weighted marginals `h_k(s)`.
Let `μ s` be a family of measures on `V`, measurable in `s` on sets, with `μ s ≤ D • ρ` and
`μ s` concentrated on a measurable set `K` of finite `ρ`-measure, for `s ∈ [0,t]`.  Then there is
a jointly measurable `g` with `0 ≤ g ≤ D.toReal`, `g = 0` off `ℝ × K`, and
`μ s = ρ.withDensity (ofReal (g s ·))` for every `s ∈ [0,t]`.
The density is the Radon-Nikodym derivative of the kernel `s ↦ μ s` with respect to the constant
kernel `ρ|K`, so no choice is made for each `s` separately.

Main declarations: `trkH4d_density`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal NNReal

variable {V : Type*} [MeasurableSpace V]

/-- The kernel `s ↦ μ s` on `[0,t]`, and `0` outside. -/
noncomputable def trkH4d_kern (μ : ℝ → Measure V) (t : ℝ)
    (hμA : ∀ A : Set V, MeasurableSet A → Measurable (fun s => μ s A)) : Kernel ℝ V :=
  ⟨fun s => if s ∈ Icc (0 : ℝ) t then μ s else 0, by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have : (fun s => (if s ∈ Icc (0 : ℝ) t then μ s else 0) A)
        = (Icc (0 : ℝ) t).indicator (fun s => μ s A) := by
      funext s
      by_cases hs : s ∈ Icc (0 : ℝ) t <;> simp [hs]
    rw [this]
    exact (hμA A hA).indicator measurableSet_Icc⟩

lemma trkH4d_kern_apply (μ : ℝ → Measure V) (t : ℝ)
    (hμA : ∀ A : Set V, MeasurableSet A → Measurable (fun s => μ s A)) (s : ℝ)
    (hs : s ∈ Icc (0 : ℝ) t) : trkH4d_kern μ t hμA s = μ s := by
  show (if s ∈ Icc (0 : ℝ) t then μ s else 0) = μ s
  rw [if_pos hs]

/-- A measure `μ ≤ D • ρ` concentrated on `K` is absolutely continuous with respect to `ρ|K`. -/
lemma trkH4d_ac {ρ : Measure V} {K : Set V} (hK : MeasurableSet K) {μ : Measure V} {D : ℝ≥0∞}
    (hle : μ ≤ D • ρ) (hc : μ Kᶜ = 0) : μ ≪ ρ.restrict K := by
  intro A hA
  rw [Measure.restrict_apply' hK] at hA
  have hsub : A ⊆ (A ∩ K) ∪ Kᶜ := fun x hx => by
    by_cases h : x ∈ K
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h2 : μ (A ∩ K) ≤ 0 := by
    have := Measure.le_iff'.1 hle (A ∩ K)
    rwa [smul_apply, smul_eq_mul, hA, mul_zero] at this
  have h1 : μ A ≤ 0 := by
    calc μ A ≤ μ (A ∩ K) + μ Kᶜ := (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 0 := by rw [hc, add_zero]; exact h2
  exact nonpos_iff_eq_zero.1 h1


/-- The mass of a set `C` under `μ ≤ D • ρ` concentrated on `K`. -/
lemma trkH4d_mass_le {ρ : Measure V} {K : Set V} (hK : MeasurableSet K) {μ : Measure V}
    {D : ℝ≥0∞} (hle : μ ≤ D • ρ) (hc : μ Kᶜ = 0) (C : Set V) :
    μ C ≤ D * ρ (C ∩ K) := by
  have hsub : C ⊆ (C ∩ K) ∪ Kᶜ := fun x hx => by
    by_cases h : x ∈ K
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr h
  have h2 : μ (C ∩ K) ≤ (D • ρ) (C ∩ K) := Measure.le_iff'.1 hle _
  calc μ C ≤ μ (C ∩ K) + μ Kᶜ := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ D * ρ (C ∩ K) := by rw [hc, add_zero]; exact h2.trans (le_of_eq (smul_apply _ _ _))

/-- The Radon-Nikodym derivative of `μ` with respect to `ρ|K` is at most `D` almost everywhere. -/
lemma trkH4d_rn_le {ρ : Measure V} {K : Set V} (hK : MeasurableSet K) (hKfin : ρ K ≠ ⊤)
    {μ : Measure V} [IsFiniteMeasure μ] {D : ℝ≥0∞} (hle : μ ≤ D • ρ) (hc : μ Kᶜ = 0) :
    ∀ᵐ z ∂(ρ.restrict K), μ.rnDeriv (ρ.restrict K) z ≤ D := by
  haveI : IsFiniteMeasure (ρ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hKfin⟩
  have hac := trkH4d_ac hK hle hc
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite (Measure.measurable_rnDeriv _ _)
    fun C hC _ => ?_
  rw [Measure.setLIntegral_rnDeriv' hac hC, setLIntegral_const, Measure.restrict_apply' hK]
  exact trkH4d_mass_le hK hle hc C


/-- **Joint densities.** For a family `μ s ≤ D • ρ`, concentrated on `K` for `s ∈ [0,t]`, there is a
jointly measurable `g` with `0 ≤ g ≤ D.toReal`, `g = 0` off `K`, and `μ s = ρ.withDensity (ofReal (g s ·))`
for every `s ∈ [0,t]`. -/
theorem trkH4d_density [MeasurableSpace.CountablyGenerated V] {ρ : Measure V} {K : Set V} (hK : MeasurableSet K) (hKfin : ρ K ≠ ⊤)
    (t : ℝ) {D : ℝ≥0∞} (hD : D ≠ ⊤) (μ : ℝ → Measure V)
    (hμA : ∀ A : Set V, MeasurableSet A → Measurable (fun s => μ s A))
    (hfin : ∀ s ∈ Icc (0 : ℝ) t, IsFiniteMeasure (μ s))
    (hle : ∀ s ∈ Icc (0 : ℝ) t, μ s ≤ D • ρ) (hc : ∀ s ∈ Icc (0 : ℝ) t, μ s Kᶜ = 0) :
    ∃ g : ℝ → V → ℝ, Measurable (fun p : ℝ × V => g p.1 p.2) ∧
      (∀ s z, 0 ≤ g s z ∧ g s z ≤ D.toReal) ∧
      (∀ s z, z ∉ K → g s z = 0) ∧
      ∀ s ∈ Icc (0 : ℝ) t, μ s = ρ.withDensity (fun z => ENNReal.ofReal (g s z)) := by
  haveI : IsFiniteMeasure (ρ.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.2 hKfin⟩
  let κ : Kernel ℝ V := trkH4d_kern μ t hμA
  haveI hκfin : IsFiniteKernel κ := by
    refine ⟨⟨D * ρ K, ENNReal.mul_lt_top (lt_top_iff_ne_top.2 hD) (lt_top_iff_ne_top.2 hKfin), ?_⟩⟩
    intro a
    by_cases ha : a ∈ Icc (0 : ℝ) t
    · rw [trkH4d_kern_apply μ t hμA a ha]
      have := trkH4d_mass_le hK (hle a ha) (hc a ha) univ
      simpa [univ_inter] using this
    · have h0 : κ a = 0 := by
        show (if a ∈ Icc (0 : ℝ) t then μ a else 0) = 0
        rw [if_neg ha]
      rw [h0, Measure.coe_zero, Pi.zero_apply]
      exact zero_le
  have hac_all : ∀ s, κ s ≪ (Kernel.const ℝ (ρ.restrict K)) s := by
    intro s
    rw [Kernel.const_apply]
    by_cases hs : s ∈ Icc (0 : ℝ) t
    · rw [trkH4d_kern_apply μ t hμA s hs]
      exact trkH4d_ac hK (hle s hs) (hc s hs)
    · have h0 : κ s = 0 := by
        show (if s ∈ Icc (0 : ℝ) t then μ s else 0) = 0
        rw [if_neg hs]
      rw [h0]
      intro A _
      simp
  have hrep : ∀ s ∈ Icc (0 : ℝ) t,
      μ s = (ρ.restrict K).withDensity (κ.rnDeriv (Kernel.const ℝ (ρ.restrict K)) s) := by
    intro s hs
    have h := Kernel.withDensity_rnDeriv_eq (κ := κ) (η := Kernel.const ℝ (ρ.restrict K))
      (a := s) (hac_all s)
    rw [Kernel.withDensity_apply _ (Kernel.measurable_rnDeriv _ _), Kernel.const_apply,
      trkH4d_kern_apply μ t hμA s hs] at h
    exact h.symm
  have hae : ∀ s ∈ Icc (0 : ℝ) t,
      ∀ᵐ z ∂(ρ.restrict K), κ.rnDeriv (Kernel.const ℝ (ρ.restrict K)) s z ≤ D := by
    intro s hs
    have h0 := Kernel.rnDeriv_eq_rnDeriv_measure (κ := κ)
      (η := Kernel.const ℝ (ρ.restrict K)) (a := s)
    rw [Kernel.const_apply] at h0
    haveI := hfin s hs
    have h1 := trkH4d_rn_le hK hKfin (hle s hs) (hc s hs)
    rw [trkH4d_kern_apply μ t hμA s hs] at h0
    filter_upwards [h0, h1] with z hz1 hz2
    rw [hz1]
    exact hz2
  refine ⟨fun s z => (Icc (0 : ℝ) t ×ˢ K).indicator
      (fun p : ℝ × V => (min (κ.rnDeriv (Kernel.const ℝ (ρ.restrict K)) p.1 p.2) D).toReal) (s, z),
    ?_, ?_, ?_, ?_⟩
  · refine Measurable.indicator ?_ (measurableSet_Icc.prod hK)
    exact ENNReal.measurable_toReal.comp (Measurable.min (Kernel.measurable_rnDeriv _ _) measurable_const)
  · intro s z
    beta_reduce
    by_cases hm : (s, z) ∈ Icc (0 : ℝ) t ×ˢ K
    · rw [Set.indicator_of_mem hm]
      exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hD (min_le_right _ _)⟩
    · rw [Set.indicator_of_notMem hm]
      exact ⟨le_rfl, ENNReal.toReal_nonneg⟩
  · intro s z hz
    beta_reduce
    have hnot : (s, z) ∉ Icc (0 : ℝ) t ×ˢ K := fun h => hz h.2
    rw [Set.indicator_of_notMem hnot]
  · intro s hs
    beta_reduce
    have hfun : (fun z => ENNReal.ofReal ((Icc (0 : ℝ) t ×ˢ K).indicator
        (fun p : ℝ × V => (min (κ.rnDeriv (Kernel.const ℝ (ρ.restrict K)) p.1 p.2) D).toReal) (s, z)))
        = K.indicator (fun z => min (κ.rnDeriv (Kernel.const ℝ (ρ.restrict K)) s z) D) := by
      funext z
      by_cases hz : z ∈ K
      · rw [Set.indicator_of_mem (show (s, z) ∈ Icc (0 : ℝ) t ×ˢ K from ⟨hs, hz⟩),
          Set.indicator_of_mem hz]
        exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top hD (min_le_right _ _))
      · have hnot : (s, z) ∉ Icc (0 : ℝ) t ×ˢ K := fun h => hz h.2
        rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
    rw [hfun, withDensity_indicator hK, hrep s hs]
    refine withDensity_congr_ae ?_
    filter_upwards [hae s hs] with z hz
    exact (min_eq_left hz).symm

end VPFPChaos.Tracking.H4.Close
