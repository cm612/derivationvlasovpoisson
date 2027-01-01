module

public import VPFPChaos.Tracking.X2.X2MeshCondAux
public import VPFPChaos.Tracking.X2.X2MeshLocalizeGen

/-!
# X2: path facts on the increasing good events

This module records that a point of the good event lies in the closed separated
box at every time of `[0,T]`, that the canonical path equals the regularised
solution there, and that the exit time of the regularised process is not reached.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Tracking VPFPChaos.Tracking.S1 CoulombCutoff
  MeasureTheory ProbabilityTheory Filter Topology Set Classical
open scoped NNReal ENNReal

/-- A sample in the good event over `[0,T]` has its canonical path in the closed
separated good box at every time of `[0,T]`. -/
lemma trkX2_canZ_goodBox_of_goodEvent {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} {n : ℕ} {ω : Config N × Noise N}
    (hg : ω ∈ trkX2_goodEvent N
      (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) 0 T n) :
    ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n)
        (trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener ω u) := by
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let Zcan : ℝ → Config N := fun t =>
    trkX2_canZ I T hT μ (by infer_instance) W hData.wiener ω t
  intro u hu
  have hcontU : ContinuousOn (fun v : ℝ => Zcan v) (Icc (0 : ℝ) T) :=
    trkX2_canZ_continuous I T hT μ (by infer_instance) W hData.wiener ω
  by_cases hu0 : u = 0
  · subst hu0
    simpa [Zcan, I] using hg.1
  by_cases huT : u = T
  · rw [huT]
    have hTto : ((Real.toNNReal T : ℝ≥0) : ℝ) = T := Real.coe_toNNReal T hT.le
    simpa [Zcan, I, hTto] using hg.2.1
  let S : Set ℝ := {v : ℝ | v ∈ Icc (0 : ℝ) T ∧
    trkX2_GoodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n) (Zcan v)}
  have hSclosed : IsClosed S :=
    hcontU.preimage_isClosed_of_isClosed isClosed_Icc
      (trkX2_isClosed_goodBox N (trkX2_evR n) (trkX2_evM n) (trkX2_evρ n))
  have hmem : u ∈ closure S := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    have hlt' : max (0 : ℝ) (u - ε) < min T (u + ε) := by
      have h0u : 0 ≤ u := hu.1
      have huT0 : u ≤ T := hu.2
      refine max_lt (lt_min hT (by linarith)) (lt_min (by linarith) (by linarith))
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt'
    have hqI : (q : ℝ) ∈ Icc (0 : ℝ) T := by
      constructor
      · exact le_of_lt (lt_of_le_of_lt (le_max_left _ _) hq1)
      · exact le_of_lt (lt_of_lt_of_le hq2 (min_le_left _ _))
    refine ⟨(q : ℝ), ?_, ?_⟩
    · refine ⟨hqI, ?_⟩
      have hqb := hg.2.2 q hqI.1 hqI.2
      have hqto : ((Real.toNNReal (q : ℝ) : ℝ≥0) : ℝ) = (q : ℝ) :=
        Real.coe_toNNReal (q : ℝ) hqI.1
      simpa [Zcan, I, hqto] using hqb
    · rw [Real.dist_eq]
      have h1 : u - ε < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
      have h2 : (q : ℝ) < u + ε := lt_of_lt_of_le hq2 (min_le_right _ _)
      rw [abs_lt]
      constructor <;> linarith
  have hmemS : u ∈ S := by
    rw [← hSclosed.closure_eq]
    exact hmem
  exact hmemS.2

/-- A point of the good event lies in the open cutoff box at every time of `[0,T]`. -/
lemma trkX2_canZ_openBox_of_goodEvent {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} {n : ℕ} {ω : Config N × Noise N}
    (hg : ω ∈ trkX2_goodEvent N
      (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) 0 T n) :
    ∀ u ∈ Icc (0 : ℝ) T,
      trkX2_OpenBox N (trkX2_cutR n) (trkX2_cutM n) (trkX2_cutρ n)
        (trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener ω u) := by
  intro u hu
  have hgood := trkX2_canZ_goodBox_of_goodEvent hT hν hData (N := N) (n := n) (ω := ω) hg
    u hu
  exact trkX2_eventBox_subset_openBox hgood

/-- Almost every sample of the canonical solution eventually lies in the increasing
good events on `[0,T]`. -/
lemma trkX2_canZ_goodEvent_cover_ae {T C0 m κ ν : ℝ} (hT : 0 < T) (hm : 3 < m)
    (hκ : 0 < κ) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} (hN : 1 ≤ N) :
    ∀ᵐ ω ∂(sampleLaw N fIn W), ∃ n0 : ℕ, ∀ n ≥ n0, ω ∈ trkX2_goodEvent N
      (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) 0 T n := by
  let I : Interaction := wholeI ν hν
  let μ : Measure (Config N) := Measure.pi fun _ : Fin N => initialMeasure fIn
  let hμ : IsProbabilityMeasure μ := inferInstance
  let Zcan : ℝ → Config N × Noise N → Config N :=
    fun u ω => trkX2_canZ I T hT μ hμ W hData.wiener ω u
  let ZcanN : ℝ≥0 → Config N × Noise N → Fin N → Phase :=
    fun u ω => Zcan (u : ℝ) ω
  have hSol := trkX2_canZ_solves (N := N) hT hm hκ hν hData hN
  filter_upwards [hSol] with ω hIsSol
  have hcont0 : ContinuousOn (fun u : ℝ => ZcanN (Real.toNNReal u) ω) (Icc 0 T) := by
    have hc := trkX2_canZ_continuous I T hT μ hμ W hData.wiener ω
    refine ContinuousOn.congr hc fun u hu => ?_
    simp only [ZcanN, Zcan]
    rw [Real.coe_toNNReal u hu.1]
  have hsep0 : ∀ u ∈ Icc (0 : ℝ) T, ∀ i j : Fin N, i ≠ j →
      (ZcanN (Real.toNNReal u) ω i).1 ≠ (ZcanN (Real.toNNReal u) ω j).1 := by
    intro u hu i j hij
    have hsol := hIsSol.noCollision u hu i j hij
    have hcoe : ((Real.toNNReal u : ℝ≥0) : ℝ) = u := Real.coe_toNNReal u hu.1
    have hZu : ∀ i : Fin N, ZcanN (Real.toNNReal u) ω i = Zcan u ω i := by
      intro i
      simp only [ZcanN]
      rw [hcoe]
    intro heq
    apply hsol
    simpa [hZu] using heq
  exact trkX2_goodEvent_exists_of_continuous (N := N) (Z := ZcanN)
    (by omega) (le_of_lt hT) hcont0 hsep0

/-- On the good event the exit time of the regularised process is strictly after
every time of `[0,T]`. -/
lemma trkX2_live_exitTime_of_goodEvent {T C0 m κ ν : ℝ} (hT : 0 < T) (hν : 0 < ν)
    {fIn : Phase → ℝ} {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hData : IsData T C0 m κ ν fIn W E γ)
    [IsProbabilityMeasure (initialMeasure fIn)]
    {N : ℕ} {n : ℕ} {ω : Config N × Noise N}
    {Zr : ℝ≥0 → Config N × Noise N → Config N}
    (hZr_ad : ∀ t, Measurable[filt (U := Config N) (N := N) t] (Zr t))
    (hZr_cont : ∀ p, Continuous fun t : ℝ≥0 => Zr t p)
    (hEq : ∀ u ∈ Icc (0 : ℝ) T,
      Zr (Real.toNNReal u) ω =
        trkX2_canZ (wholeI ν hν) T hT
          (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
          hData.wiener ω u)
    (hg : ω ∈ trkX2_goodEvent N
      (fun u ω' => trkX2_canZ (wholeI ν hν) T hT
        (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
        hData.wiener ω' (u : ℝ)) 0 T n) :
    ∀ u ∈ Icc (0 : ℝ) T,
      live (trkX2_exitTime (wholeI ν hν) N (trkX2_cutρ n) (trkX2_cutM n) Zr ω) u := by
  let I : Interaction := wholeI ν hν
  let Zcan : ℝ → Config N := fun t =>
    trkX2_canZ I T hT
      (Measure.pi fun _ : Fin N => initialMeasure fIn) (by infer_instance) W
      hData.wiener ω t
  have hgood := trkX2_canZ_goodBox_of_goodEvent hT hν hData (N := N) (n := n) (ω := ω) hg
  intro u hu
  have hu0 : 0 ≤ u := hu.1
  have hto : Real.toNNReal u = (⟨u, hu0⟩ : ℝ≥0) := by
    ext
    rw [Real.coe_toNNReal]
    · rfl
    · exact hu0
  by_contra hlive
  unfold live at hlive
  have hle : trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) Zr ω ≤
      ((Real.toNNReal u : ℝ≥0) : ℝ≥0∞) := by
    simpa only [Real.toNNReal_coe] using
      (le_of_not_gt hlive : trkX2_exitTime I N (trkX2_cutρ n) (trkX2_cutM n) Zr ω ≤
        (Real.toNNReal u : ℝ≥0∞))
  obtain ⟨w, hwu, hwbad⟩ := (trkX2_exitTime_le_iff I N (trkX2_cutρ n) (trkX2_cutM n)
    Zr hZr_ad hZr_cont ω (Real.toNNReal u)).1 hle
  have hw0 : (0 : ℝ) ≤ (w : ℝ) := w.2
  have hwT : (w : ℝ) ≤ T := by
    have : (w : ℝ) ≤ (Real.toNNReal u : ℝ) := by exact_mod_cast hwu
    have hto' : (Real.toNNReal u : ℝ) = u := Real.coe_toNNReal u hu0
    linarith [hu.2]
  have hZr_eq : Zr w ω = Zcan (w : ℝ) := by
    have h := hEq (w : ℝ) ⟨hw0, hwT⟩
    have hwto : Real.toNNReal (w : ℝ) = w := Real.toNNReal_coe
    simpa [hwto] using h
  have hbox := hgood (w : ℝ) ⟨hw0, hwT⟩
  exact trkX2_notMem_badSet_of_goodEvent (ν := ν) hν hbox
    (by simpa [hZr_eq] using hwbad)

end VPFPChaos.Tracking.X2
