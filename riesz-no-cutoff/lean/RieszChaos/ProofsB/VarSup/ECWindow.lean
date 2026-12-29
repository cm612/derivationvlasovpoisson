module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Instances.Real.Lemmas

@[expose] public section

open MeasureTheory Set
open scoped ENNReal

namespace RieszChaos.ProofsB

/-- A continuous window supremum has a measurable representative if each fixed
time has a measurable representative on the corresponding initial window. -/
theorem varSup_window_sup {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (hT : 0 < T)
    (s : Ω → ℝ) (hs : Measurable s) (F : Ω → ℝ → ℝ)
    (hc : ∀ z, s z ∈ Ioc 0 T → ContinuousOn (F z) (Icc (s z) T))
    (hm : ∀ t ∈ Ioc 0 T, ∃ g : Ω → ℝ, Measurable g ∧
      ∀ z, s z ∈ Ioc 0 t → g z = F z t) :
    ∃ G : Ω → ℝ≥0∞, Measurable G ∧ ∀ z, s z ∈ Ioc 0 T →
      G z = sSup (range fun t : Icc (s z) T => ENNReal.ofReal |F z t.1|) := by
  classical
  choose g hgm hge using fun t : Ioc 0 T => hm t t.property
  let Q := {q : ℚ // (q : ℝ) ∈ Ioo 0 T}
  let qt (q : Q) : Ioc 0 T := ⟨q.val, q.property.1, q.property.2.le⟩
  let tT : Ioc 0 T := ⟨T, hT, le_rfl⟩
  let K (t : Ioc 0 T) (z : Ω) : ℝ≥0∞ :=
    if s z ≤ (t : ℝ) then ENNReal.ofReal |g t z| else 0
  have hK (t : Ioc 0 T) : Measurable (K t) :=
    ((ENNReal.continuous_ofReal.comp continuous_abs).measurable.comp (hgm t)).ite
      (measurableSet_le hs measurable_const) measurable_const
  have hKe (t : Ioc 0 T) (z : Ω) (hz : 0 < s z) (hle : s z ≤ (t : ℝ)) :
      K t z = ENNReal.ofReal |F z t| := by
    simp only [K, ite_eq_left hle, hge t z ⟨hz, hle⟩]
  let G (z : Ω) := max (K tT z) (⨆ q : Q, K (qt q) z)
  refine ⟨G, (hK tT).max (Measurable.iSup fun q => hK (qt q)), ?_⟩
  intro z hz
  let R := sSup (range fun t : Icc (s z) T => ENNReal.ofReal |F z t.1|)
  have hKR (t : Ioc 0 T) : K t z ≤ R := by
    by_cases hle : s z ≤ (t : ℝ)
    · rw [hKe t z hz.1 hle]
      exact le_sSup ⟨⟨t, hle, t.property.2⟩, rfl⟩
    · simp [K, hle]
  refine le_antisymm (max_le (hKR tT) (iSup_le fun q => hKR (qt q))) ?_
  apply sSup_le
  rintro _ ⟨t, rfl⟩
  change ENNReal.ofReal |F z (t : ℝ)| ≤ G z
  by_cases htop : (t : ℝ) = T
  · rw [htop, ← hKe tT z hz.1 hz.2]
    exact le_max_left _ _
  let D := {x : ℝ | ∃ q : Q, x = (q.val : ℝ) ∧ s z ≤ x}
  have hD : D ⊆ Icc (s z) T := by
    rintro x ⟨q, rfl, hq⟩
    exact ⟨hq, q.property.2.le⟩
  have hclose : (t : ℝ) ∈ closure D := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have htlt : (t : ℝ) < T := lt_of_le_of_ne t.property.2 htop
    obtain ⟨q, htq, hq⟩ := exists_rat_btwn (lt_min htlt (lt_add_of_pos_right _ hε))
    have hqT := hq.trans_le (min_le_left _ _)
    have hqε := hq.trans_le (min_le_right _ _)
    have hqt : 0 < (q : ℝ) := hz.1.trans (t.property.1.trans_lt htq)
    refine ⟨q, ⟨⟨q, hqt, hqT⟩, rfl, t.property.1.trans htq.le⟩, ?_⟩
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htq)]
    linarith
  have hcont : ContinuousWithinAt (fun u => ENNReal.ofReal |F z u|) D t :=
    (ENNReal.continuous_ofReal.continuousAt.comp_continuousWithinAt
      ((hc z hz) t t.property).abs).mono hD
  refine ContinuousWithinAt.closure_le hclose hcont continuousWithinAt_const ?_
  rintro u ⟨q, rfl, hq⟩
  rw [← hKe (qt q) z hz.1 hq]
  exact (le_iSup (fun q : Q => K (qt q) z) q).trans (le_max_right _ _)

end RieszChaos.ProofsB
