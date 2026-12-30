module

public import RieszChaos.ProofsB.VarSup.ProcessEvents
public import RieszChaos.ProofsB.VarSup.ProcessTube
public import RieszChaos.ProofsB.VarSup.ProcessBarrier

/-! # Localization of the joint law before removal of the stop (TeX 605–647) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {T : ℝ} {E : Type} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] {Ω : Type} [MeasurableSpace Ω]
  {μ : (n : ℕ) → Measure (Config n)} [∀ n, IsProbabilityMeasure (μ n)]
  {ν : Measure Ω} [IsProbabilityMeasure ν] {l : E → ℝ}
  {X : (n : ℕ) → Config n → C(Icc (0 : ℝ) T, E)} {Y : Ω → C(Icc (0 : ℝ) T, E)}

/-- A compact family of limit paths can be detected by an open condition on
a fixed grid. On this event a sufficiently high barrier is never reached,
except on a set of arbitrarily small probability. -/
theorem varSup_process_localize (hT : 0 < T) (hl : LipschitzWith 1 l)
    (hm : VarSupStoppedModulus l μ X) (hg : VarSupStoppedGrid l μ ν X Y)
    {K U : Set C(Icc (0 : ℝ) T, E)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ M : ℝ, 0 < M ∧ ∀ᶠ n in atTop,
      ν (Y ⁻¹' K) ≤ μ n {z | X n z ∈ U ∧ ∀ t, l (X n z t) < M} + δ := by
  obtain ⟨M,hM,ε,hε,hbar⟩ := varSup_process_barrier hT l hl hK hU hKU
  refine ⟨M,hM,?_⟩
  let a := δ / 2 / 2
  have ha : 0 < a := ENNReal.half_pos (ENNReal.half_pos hδ.ne').ne'
  obtain ⟨r,hr,hmod⟩ := hm M hM ε hε a ha
  obtain ⟨q,hq,hKmod⟩ := varSup_process_compact_modulus K hK hε
  obtain ⟨d,g,hgrid⟩ := varSup_process_grid hT (lt_min hr hq)
  obtain ⟨F,G,hFG,hG,hF⟩ := hg M hM d g ε hε a ha
  let V := varSupGridTube K g ε
  have hlim : ν (Y ⁻¹' K) ≤ ν (G ⁻¹' V) + a := by
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans (add_le_add le_rfl hG))
    intro z hz
    by_cases hb : ∃ i, ε < dist (G z i) (Y z (g i))
    · exact Or.inr hb
    push Not at hb
    exact Or.inl ⟨Y z,hz,fun i => by linarith [hb i]⟩
  filter_upwards [hmod,hF,varSup_process_open hFG (varSup_grid_tube_open K g ε) ha]
    with n hn hf hv
  let B := {z | X n z ∈ U ∧ ∀ t, l (X n z t) < M}
  have hsample : μ n (F n ⁻¹' V) ≤ μ n B + (a + a) := by
    refine le_trans (measure_mono ?_) ((measure_union_le _ _).trans
      (add_le_add le_rfl ((measure_union_le _ _).trans (add_le_add hn hf))))
    intro z hz
    apply or_iff_not_imp_right.mpr
    intro hbad
    have h₁ : ∀ s t, s ≤ t → VarSupPrefix l M (X n z) t →
        dist s t < min r q → dist (X n z s) (X n z t) ≤ ε := by
      intro s t hst ht hd
      exact le_of_not_gt fun h => hbad (Or.inl ⟨s,t,hst,ht,lt_of_lt_of_le hd (min_le_left _ _),h⟩)
    have h₂ : ∀ i, VarSupPrefix l M (X n z) (g i) → dist (F n z i) (X n z (g i)) ≤ ε := by
      intro i hi
      exact le_of_not_gt fun h => hbad (Or.inr ⟨i,hi,h⟩)
    obtain ⟨y,hy,hclose⟩ := varSup_grid_tube_compare hgrid
      (fun y hy s t hd => hKmod y hy s t (lt_of_lt_of_le hd (min_le_right _ _))) hz h₁ h₂
    exact hbar _ y hy hclose
  calc
    _ ≤ ν (G ⁻¹' V) + a := hlim
    _ ≤ μ n (F n ⁻¹' V) + a + a := add_le_add hv le_rfl
    _ ≤ μ n B + (a + a) + a + a := add_le_add (add_le_add hsample le_rfl) le_rfl
    _ = μ n B + δ := by
      rw [add_assoc _ a a,add_assoc]
      simp only [a,ENNReal.add_halves]

end RieszChaos.ProofsB
