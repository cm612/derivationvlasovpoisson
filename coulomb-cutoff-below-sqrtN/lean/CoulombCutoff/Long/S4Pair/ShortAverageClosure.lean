module

public import CoulombCutoff.Long.S4Pair.ShortAverage
public import CoulombCutoff.Long.S4Pair.ShortAveragePrefactor
public import CoulombCutoff.Long.S2Law.DeductionAux

/-! A proof of the large-N stopped event, with its threshold allowed to
depend on B, Cs and D, suffices for the exact rev3 statement. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- One instance of the deterministic solution and the associated flow. -/
structure ShortAvgSetup (ω T β c C₀ κ Cb cc c₁ σ : ℝ) (χ : ℝ → ℝ) (W : Phase → ℝ)
    (fin ϕ : Phase → ℝ) (Cg : ℝ) (N : ℕ) where
  f : ℝ → Phase → ℝ
  φ : ℝ → ℝ → Phase → Phase
  Kε : Pos → Pos
  ob : PairObs
  sol : PairSolObs ω T β c C₀ fin f φ N Kε ob
  tl : ℝ → Config N → Config N
  shift : (⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ :
    PairEnv).IsShiftMap Cb cc c₁ T N tl
  good : ℝ → Config N → Finset (Fin N)
  maximal : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z, IsMaximalRowGood
    ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩ N t Z σ (good t Z)
  good_measurable : ∀ i, MeasurableSet {q : ℝ × Config N | i ∈ good q.1 q.2}
  Φ : ℝ → Config N → Config N
  flow : IsParticleFlow Kε Φ

/-- The stopped event in ShortAverageStatement written once. This is an
outer-measure event and requires no countability of the stopping times. -/
noncomputable def shortAvgBadEvent {ω T β c C₀ κ Cb cc c₁ σ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} {N : ℕ}
    (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N)
    (B Cs a C : ℝ) : Set (Config N) :=
  let e : PairEnv := ⟨ω, β, κ, χ, q.f, referenceDensity ϕ Cg W fin q.φ N, q.φ, q.Kε, q.ob⟩
  {Z₀ | ∃ ts ∈ Icc (0 : ℝ) T,
    (∀ t ∈ Icc (0 : ℝ) ts, logRatio q.Φ e.g fin t Z₀ ≤ B * pLong β κ N ∧
      ∀ i, phaseDist (q.Φ t Z₀ i) (q.φ t 0 (Z₀ i)) ≤ Cs * etaScale β N) ∧
    ENNReal.ofReal (C * lScale N ^ (-a) * pLong β κ N) <
      ∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (e.Rlong Cb N t
        (q.tl t (q.Φ t Z₀)) (fun i => e.eVelPath (fun s => q.tl s (q.Φ s Z₀)) t i)
        (q.good t (q.tl t (q.Φ t Z₀))))}

def ShortAverageEventually : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin ϕ : Phase → ℝ,
  ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Cb : ℝ, 0 < Cb → ∃ c₁₀ θ : ℝ, 0 < c₁₀ ∧ 0 < θ ∧
  ∀ c₁ : ℝ, 0 < c₁ → c₁ ≤ c₁₀ → ∀ cc : ℝ, 0 < cc → cc ≤ θ*c₁ →
  ∀ σ : ℝ, 0 < σ →
  ∀ B Cs D : ℝ, 0 < B → 0 < Cs → 0 < D →
    ∃ a C : ℝ, 0 < a ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N,
      initialLaw fin N (shortAvgBadEvent q B Cs a C) ≤ ENNReal.ofReal (C * (N : ℝ)^(-D))

theorem shortAvg_of_eventually (H : ShortAverageEventually) : ShortAverageStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  obtain ⟨c₁₀, θ, hc₁₀, hθ, h⟩ := H ω T β c C₀ κ χ W n fin ϕ Cg hP Cb hCb
  refine ⟨c₁₀, θ, hc₁₀, hθ, ?_⟩
  intro c₁ hc₁ hc₁le cc hcc hccle σ hσ
  have hh : ∀ B Cs D : ℝ, ∃ a C : ℝ, 0 < a ∧
      (0 < B → 0 < Cs → 0 < D → ∀ N, 1 ≤ N →
        ∀ q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N,
        initialLaw fin N (shortAvgBadEvent q B Cs a C) ≤ ENNReal.ofReal (C * (N : ℝ)^(-D))) := by
    intro B Cs D
    by_cases hpos : 0 < B ∧ 0 < Cs ∧ 0 < D
    · obtain ⟨a, C, ha, N₀, hlarge⟩ :=
        h c₁ hc₁ hc₁le cc hcc hccle σ hσ B Cs D hpos.1 hpos.2.1 hpos.2.2
      have hμ : ∀ (N : ℕ) (_ : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N),
          initialLaw fin N univ ≤ 1 := by
        intro N _
        let := isProbabilityMeasure_initialLaw_of_isLongDatum hP.datum N
        rw [measure_univ]
      have hanti : ∀ (N : ℕ) (q : ShortAvgSetup ω T β c C₀ κ Cb cc c₁ σ χ W fin ϕ Cg N),
          Antitone (shortAvgBadEvent q B Cs a) := by
        intro N q C₁ C₂ hC Z₀
        unfold shortAvgBadEvent
        rintro ⟨ts, ht, hstop, hb⟩
        have hL : 0 ≤ lScale N ^ (-a) := Real.rpow_nonneg (by unfold lScale; positivity) _
        have hp : 0 ≤ pLong β κ N := by unfold pLong lScale; positivity
        exact ⟨ts, ht, hstop, lt_of_le_of_lt (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hL) hp)) hb⟩
      obtain ⟨C', _, hC'⟩ := shortAvg_uniform_prefactor
        (fun N _ => initialLaw fin N) hμ (fun _ q => shortAvgBadEvent q B Cs a) hanti hpos.2.2 hlarge
      exact ⟨a, C', ha, fun _ _ _ => hC'⟩
    · exact ⟨1, 1, one_pos, fun hB hCs hD => (hpos ⟨hB,hCs,hD⟩).elim⟩
  choose a C ha hC using hh
  refine ⟨a, C, ha, 1, ?_⟩
  intro f φ N Kε ob hS hN tl htl G hmax hmeas B Cs D hB hCs hD Φ hΦ
  exact hC B Cs D hB hCs hD N hN ⟨f, φ, Kε, ob, hS, tl, htl, G, hmax, hmeas, Φ, hΦ⟩

end CoulombCutoff
