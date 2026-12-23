module

public import CoulombCutoff.Long.S5Paths.ThirdParticle
public import CoulombCutoff.Long.S5Paths.Connectivity
public import CoulombCutoff.Long.S5Paths.PathcountCore
public import CoulombCutoff.Long.S5Paths.ProofPathsAux
public import CoulombCutoff.Long.S5Paths.SecondTransferAux
public import CoulombCutoff.Long.S5Paths.PartnerGridAux
public import CoulombCutoff.Long.S5Paths.PartnerBandAux
public import CoulombCutoff.Long.S5Paths.PartnerOmittedAux
public import CoulombCutoff.Long.S5Paths.PartnerLowAux
public import CoulombCutoff.Long.S5Paths.PartnerSplitAux
public import CoulombCutoff.Long.S5Paths.PartnerTailAux
public import CoulombCutoff.Long.S5Paths.FarImpulseRegularAux
public import CoulombCutoff.Long.S5Paths.FarImpulseMidAux
public import CoulombCutoff.Long.S5Paths.FarImpulseScaleAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapLocalAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapFieldAux
public import CoulombCutoff.Long.S5Paths.PathsBootstrapTimeAux

/-!
# rev3 §5.6-5.7: deterministic cores of three leaves of `ProofPaths` (node B.5.11)

The leaves `partner_impulse_of_estimates`, `paths_far_impulse` and `paths_stopped_of_impulse` of
`Long/S5Paths/ProofPaths.lean` are probabilistic statements whose proofs in the paper are a
deterministic argument outside the union of the exceptional events of their inputs.  Each is split
here into
* a deterministic core statement (`PartnerImpulseDetStatement`, `PathsFarImpulseDetStatement`,
  `PathsBootstrapDetStatement`): for `N ≥ N₀`, up to the stops and on the good events of the inputs
  (written out as hypotheses), the conclusion holds;
* the union bound (proved in `ProofPaths.lean` with `leafProb_union2/3/4` and `leafProb_small_N`
  of this file).
The deterministic cores are the declarations `partner_impulse_det`, `paths_far_impulse_det`,
`paths_bootstrap_det` (the estimates are summarized in their docstrings).

`leafGImpulse` is the absolute impulse of `G/N` (the body of `gImpulseFrom` of `ProofPaths.lean`,
which is not visible here; the two agree by `rfl`).

Differs from the paper: none in substance; the deterministic cores make explicit the good events
used ("outside probability `O(N^{-D})`").

Main declarations: `leafGImpulse`, `PartnerImpulseDetStatement`, `PathsFarImpulseDetStatement`,
`PathsBootstrapDetStatement`, `leafProb_union4`, `leafProb_small_N`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory
open Classical

/-- Absolute impulse of `G/N`, `G = K_ε - farKernelLong`, received by `i` on `[t₀, t₁]` from the
labels `j ∈ P`, `j ≠ i` (the body of `gImpulseFrom`, rev3 L1586-1589, L1773, L1920-1924). -/
noncomputable def leafGImpulse {N : ℕ} (χ : ℝ → ℝ) (Kε : Pos → Pos) (b : ℝ)
    (Φ : ℝ → Config N → Config N) (Z₀ : Config N) (i : Fin N) (P : Finset (Fin N))
    (t₀ t₁ : ℝ) : ℝ :=
  ∫ t in t₀..t₁, ∑ j ∈ P.erase i, (N : ℝ)⁻¹ *
    ‖Kε ((Φ t Z₀ i).1 - (Φ t Z₀ j).1) - farKernelLong χ Kε b ((Φ t Z₀ i).1 - (Φ t Z₀ j).1)‖

/-! ### Union bounds -/

/-- Union bound for four events with bounds `C_k x`. -/
theorem leafProb_union4 {α : Type*} [MeasurableSpace α] (μ : Measure α) {S S₁ S₂ S₃ S₄ : Set α}
    {C₁ C₂ C₃ C₄ x : ℝ} (hx : 0 ≤ x)
    (h₁ : μ S₁ ≤ ENNReal.ofReal (C₁ * x)) (h₂ : μ S₂ ≤ ENNReal.ofReal (C₂ * x))
    (h₃ : μ S₃ ≤ ENNReal.ofReal (C₃ * x)) (h₄ : μ S₄ ≤ ENNReal.ofReal (C₄ * x))
    (hS : S ⊆ S₁ ∪ S₂ ∪ S₃ ∪ S₄) :
    μ S ≤ ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0) * x) := by
  have m : ∀ {C : ℝ} {T : Set α}, μ T ≤ ENNReal.ofReal (C * x) →
      μ T ≤ ENNReal.ofReal (max C 0 * x) := fun h =>
    h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) hx))
  have p : ∀ C : ℝ, 0 ≤ max C 0 * x := fun C => mul_nonneg (le_max_right _ _) hx
  calc μ S ≤ μ (S₁ ∪ S₂ ∪ S₃ ∪ S₄) := measure_mono hS
    _ ≤ μ S₁ + μ S₂ + μ S₃ + μ S₄ :=
        (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans
          (add_le_add (measure_union_le _ _) le_rfl)) le_rfl)
    _ ≤ ENNReal.ofReal (max C₁ 0 * x) + ENNReal.ofReal (max C₂ 0 * x) +
          ENNReal.ofReal (max C₃ 0 * x) + ENNReal.ofReal (max C₄ 0 * x) :=
        add_le_add (add_le_add (add_le_add (m h₁) (m h₂)) (m h₃)) (m h₄)
    _ = ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0 + max C₄ 0) * x) := by
        rw [← ENNReal.ofReal_add (p C₁) (p C₂), ← ENNReal.ofReal_add (by linarith [p C₁, p C₂])
          (p C₃), ← ENNReal.ofReal_add (by linarith [p C₁, p C₂, p C₃]) (p C₄)]
        congr 1; ring

/-- Union bound for three events (`leafProb_union4` with an empty fourth event). -/
theorem leafProb_union3 {α : Type*} [MeasurableSpace α] (μ : Measure α) {S S₁ S₂ S₃ : Set α}
    {C₁ C₂ C₃ x : ℝ} (hx : 0 ≤ x)
    (h₁ : μ S₁ ≤ ENNReal.ofReal (C₁ * x)) (h₂ : μ S₂ ≤ ENNReal.ofReal (C₂ * x))
    (h₃ : μ S₃ ≤ ENNReal.ofReal (C₃ * x)) (hS : S ⊆ S₁ ∪ S₂ ∪ S₃) :
    μ S ≤ ENNReal.ofReal ((max C₁ 0 + max C₂ 0 + max C₃ 0) * x) := by
  have h := leafProb_union4 μ (S₄ := ∅) (C₄ := 0) hx h₁ h₂ h₃ (by simp)
    (fun z hz => Or.inl (hS hz))
  simpa using h

/-- Union bound for two events. -/
theorem leafProb_union2 {α : Type*} [MeasurableSpace α] (μ : Measure α) {S S₁ S₂ : Set α}
    {C₁ C₂ x : ℝ} (hx : 0 ≤ x)
    (h₁ : μ S₁ ≤ ENNReal.ofReal (C₁ * x)) (h₂ : μ S₂ ≤ ENNReal.ofReal (C₂ * x))
    (hS : S ⊆ S₁ ∪ S₂) :
    μ S ≤ ENNReal.ofReal ((max C₁ 0 + max C₂ 0) * x) := by
  have h := leafProb_union3 μ (S₃ := ∅) (C₃ := 0) hx h₁ h₂ (by simp)
    (fun z hz => Or.inl (hS hz))
  simpa using h

/-- Small `N`: a probability is `≤ C N^{-D}` when `N < N₀` and `C ≥ (N₀ + 1)^D`. -/
theorem leafProb_small_N {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (S : Set α) {N N₀ : ℕ} {D C : ℝ} (hD : 0 < D) (hN : ¬ N₀ ≤ N) (hN1 : 1 ≤ N)
    (hC : ((N₀ : ℝ) + 1) ^ D ≤ C) : μ S ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  refine prob_le_one.trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlt : (N : ℝ) ≤ (N₀ : ℝ) + 1 := by
    have : N < N₀ := not_le.1 hN
    have : (N : ℝ) ≤ N₀ := by exact_mod_cast this.le
    linarith
  have hge : 1 ≤ ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) := by
    have h := Real.rpow_le_rpow hNpos.le hlt hD.le
    have e : ((N₀ : ℝ) + 1) ^ D * (N : ℝ) ^ (-D) = ((N₀ : ℝ) + 1) ^ D / (N : ℝ) ^ D := by
      rw [Real.rpow_neg hNpos.le]; ring
    rw [e, le_div_iff₀ (Real.rpow_pos_of_pos hNpos _)]
    linarith
  have hNr : 0 ≤ (N : ℝ) ^ (-D) := (Real.rpow_pos_of_pos hNpos _).le
  nlinarith

/-! ### `partner_impulse_of_estimates`: the deterministic core -/

/-- **Deterministic core of `PartnerImpulseStatement`** (rev3 L1790-1798, L1884-1912,
L1976-1980; B.5.8): for the datum, `B, C_s, Δ, C_c` and the constant `C_n` of the near-label
count there are `C'` and `N₀` such that for `N ≥ N₀`, up to the stops at `ts`, on the good events
of `SlowPartnersStatement` (`¬ slowEvent`), `ImpulseBelowVStatement` (`¬ impulseEvent`),
`ThirdParticleConclusionStatement` (an omitted set for every test) and `NearLabelsStatement`
(with constant `C_n`), at every path scale with `a ≤ ts` at most `C' ℳ log² N` possible partners
`j` of `i` receive on some `[a, a + s]` reached before their individual stop an absolute impulse
of `G/N` above `L^{-δ/8} ξ`. -/
def PartnerImpulseDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → ∀ Cn : ℝ, ∃ C' : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ¬ slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
        Cc U H a LJ Z₀ i) →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ¬ impulseEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
        PathData N) Cc U H a LJ ts Z₀ i) →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ∀ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      l ≤ (rangeOf β).bsc N → ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
        ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).partners Z₀ Cc U H a LJ i \ 𝒪).filter (fun j =>
          lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U <
            (indivEncounterCount
              (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N) Z₀
              a ((rangeOf β).xi β N H U) j
              ((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
                PathData N).countedThird Z₀ a i)
              (min LJ (ts - a)) l (lScale N ^ (-w)) : ℝ))).card : ℝ) <
          (rangeOf β).nSet N H U) →
    (67 / 120 < β → ∀ a ∈ Set.Icc (0 : ℝ) ts, ∀ i : Fin N,
      (((Finset.univ.erase i).filter (fun k =>
        phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ) ≤
        Cn * lScale N ^ (3.9 : ℝ)) →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
          PathData N).partners Z₀ Cc U H a LJ i).filter (fun j =>
        ∃ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
          (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).BeforeIndivStop Z₀ a ((rangeOf β).xi β N H U) j s ∧
          lScale N ^ (-(deltaPath / 8)) * (rangeOf β).xi β N H U <
            leafGImpulse χ Kε ((rangeOf β).bsc N) Φ Z₀ j Finset.univ a (a + s))).card : ℝ) ≤
        C' * (rangeOf β).Mcal N H U * Real.log N ^ 2

/-- **The excluded partners** (rev3 L1752-1798, L1884-1912; B.5.8, sub-lemma of
`partner_impulse_det`): on the good events of `SlowPartnersStatement`, `ImpulseBelowVStatement`
and `ThirdParticleConclusionStatement`, at every scale with `a ≤ ts` and every `i` there is a set
`E` of `≤ C' ℳ log² N` labels outside which every possible partner `j` has no very slow encounter,
impulse at speeds `< V` at most `C_c L^{-δ/4} ξ`, and at most `L^{-0.005} N l W ξ` counted
encounters at every grid test (`m, p ≤ partnerGrid N`). -/
def PartnerExcludedStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ Δ Cc : ℝ, 0 < Δ → 1 ≤ Cc → ∃ C' : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → ∀ Φ : ℝ → Config N → Config N, ∀ Z₀ : Config N,
    ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ¬ slowEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N)
        Cc U H a LJ Z₀ i) →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ¬ impulseEvent (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
        PathData N) Cc U H a LJ ts Z₀ i) →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ∀ w l : ℝ, (rangeOf β).Vcut N H U ≤ lScale N ^ (-w) → cutoffScale β N ≤ l →
      l ≤ (rangeOf β).bsc N → ∃ 𝒪 : Finset (Fin N), (𝒪.card : ℝ) ≤ Cc * (rangeOf β).Mcal N H U ∧
        ((((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
            PathData N).partners Z₀ Cc U H a LJ i \ 𝒪).filter (fun j =>
          lScale N ^ (-(0.005 : ℝ)) * N * l * lScale N ^ (-w) * (rangeOf β).xi β N H U <
            (indivEncounterCount
              (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N) Z₀
              a ((rangeOf β).xi β N H U) j
              ((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
                PathData N).countedThird Z₀ a i)
              (min LJ (ts - a)) l (lScale N ^ (-w)) : ℝ))).card : ℝ) <
          (rangeOf β).nSet N H U) →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
    ∃ E : Finset (Fin N), (E.card : ℝ) ≤ C' * (rangeOf β).Mcal N H U * Real.log N ^ 2 ∧
      ∀ j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
          PathData N).partners Z₀ Cc U H a LJ i, j ∉ E →
        (¬ ∃ k, k ≠ j ∧ phaseDist (Φ a Z₀ j) (Φ a Z₀ k) ≤ Cc * (rangeOf β).Sslow β N H U ∧
          ∃ s ∈ Set.Icc (0 : ℝ) LJ,
            ‖refPos φ a s (Φ a Z₀ j) - refPos φ a s (Φ a Z₀ k)‖ ≤ Cc * H * etaScale β N) ∧
        (∑ k ∈ Finset.univ.erase j,
            ∫ s in a..(min (a + LJ) ts),
              if ‖(Φ s Z₀ j).2 - (Φ s Z₀ k).2‖ < (rangeOf β).Vcut N H U then
                (N : ℝ)⁻¹ * ‖Kε ((Φ s Z₀ j).1 - (Φ s Z₀ k).1) -
                  farKernelLong χ Kε ((rangeOf β).bsc N) ((Φ s Z₀ j).1 - (Φ s Z₀ k).1)‖
              else 0) ≤
          Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U ∧
        ∀ m p : ℕ, m ≤ partnerGrid N → p ≤ partnerGrid N →
          (indivEncounterCount
              (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N) Z₀
              a ((rangeOf β).xi β N H U) j
              ((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
                PathData N).countedThird Z₀ a i)
              (min LJ (ts - a)) (lGrid β N p) (lScale N ^ (-wGrid β N H U m)) : ℝ) ≤
            lScale N ^ (-(0.005 : ℝ)) * N * lGrid β N p * lScale N ^ (-wGrid β N H U m) *
              (rangeOf β).xi β N H U

set_option maxHeartbeats 600000 in
/-- rev3 L1752-1798, L1884-1912 (B.5.8).  Informal proof: `E = O_slow ∪ O_V ∪ ⋃_{m,p} (𝒪_{m,p} ∪
Bad_{m,p})`, where `O_slow`, `O_V` are the filters of `slowEvent`, `impulseEvent` (each of card
`≤ C_c ℳ` by the good events) and for the grid test `(w, l) = (wGrid m, lGrid p)`
(`L^{-wGrid m} = V 2^m ≥ V`; `lGrid p ∈ [ε, b]` as `ε ≤ b`) `𝒪_{m,p}` is the omitted set of the
third-particle good event and `Bad_{m,p}` its `< n` remaining bad partners.  Card:
`2 C_c ℳ + (partnerGrid N + 1)² (C_c ℳ + n)`, with `n ≤ L^{eN - z_*} + 1 ≤ 2ℳ` (`eN ≤ eP`,
`ℳ ≥ L^{eP - z_*} ≥ 1`) and `(partnerGrid N + 1)² ≤ C log² N` (`log N ≥ log 2`).  A partner
`j ∉ E` is in none of the filters, which gives the three properties.  Risk: M (finite unions of
finsets, `Finset.card_biUnion_le`, the logarithm bound). -/
theorem partner_excluded : PartnerExcludedStatement := by
  classical
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  refine ⟨(2 * Cc + 49 * (Cc + 2)) / Real.log 2 ^ 2, ?_⟩
  intro f φ N Kε hS Φ Z₀ ts hts hslow himp hthird U H a LJ hscale hats i
  let pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
  let P := pd.partners Z₀ Cc U H a LJ i
  let M := (rangeOf β).Mcal N H U
  let th := Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U
  let Slow (j : Fin N) := ∃ k, k ≠ j ∧
    phaseDist (Φ a Z₀ j) (Φ a Z₀ k) ≤ Cc * (rangeOf β).Sslow β N H U ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ a s (Φ a Z₀ j) - refPos φ a s (Φ a Z₀ k)‖ ≤ Cc * H * etaScale β N
  let Imp (j : Fin N) := ∑ k ∈ Finset.univ.erase j,
    ∫ s in a..(min (a + LJ) ts),
      if ‖(Φ s Z₀ j).2 - (Φ s Z₀ k).2‖ < (rangeOf β).Vcut N H U then
        (N : ℝ)⁻¹ * ‖Kε ((Φ s Z₀ j).1 - (Φ s Z₀ k).1) -
          farKernelLong χ Kε ((rangeOf β).bsc N) ((Φ s Z₀ j).1 - (Φ s Z₀ k).1)‖
      else 0
  let Bad (mp : ℕ × ℕ) (j : Fin N) :=
    lScale N ^ (-(0.005 : ℝ)) * N * lGrid β N mp.2 * lScale N ^ (-wGrid β N H U mp.1) *
      (rangeOf β).xi β N H U <
    (indivEncounterCount pd Z₀ a ((rangeOf β).xi β N H U) j (pd.countedThird Z₀ a i)
      (min LJ (ts - a)) (lGrid β N mp.2) (lScale N ^ (-wGrid β N H U mp.1)) : ℝ)
  let A := P.filter Slow
  let I := P.filter (fun j => th < Imp j)
  have hA : (A.card : ℝ) ≤ Cc * M := le_of_not_gt (hslow U H a LJ hscale hats i)
  have hI : (I.card : ℝ) ≤ Cc * M := le_of_not_gt (himp U H a LJ hscale hats i)
  have hN := hS.two_le
  have hL := one_lt_lScale hN
  have hL0 : 0 < lScale N := by linarith
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  obtain ⟨hH, -, -, -, -, -, -, -⟩ := scale_exponents hr hN hscale
  have hV : 0 < (rangeOf β).Vcut N H U := by
    unfold PathRange.Vcut
    positivity
  have hε : 0 < cutoffScale β N := by unfold cutoffScale; positivity
  have hεb : cutoffScale β N ≤ (rangeOf β).bsc N := by
    unfold cutoffScale PathRange.bsc lScale
    rw [← Real.rpow_mul (by positivity)]
    apply Real.rpow_le_rpow_of_exponent_le hNr
    have := hD.β_mem.1
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange] <;> linarith
  have hgrid : ∀ mp : ℕ × ℕ, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Cc * M ∧
      (((P \ O).filter (Bad mp)).card : ℝ) < (rangeOf β).nSet N H U := by
    intro mp
    apply hthird U H a LJ hscale hats i (wGrid β N H U mp.1) (lGrid β N mp.2)
    · unfold wGrid
      rw [neg_neg, Real.rpow_logb hL0 hL.ne' (by positivity)]
      exact le_mul_of_one_le_right hV.le (one_le_pow₀ (by norm_num))
    · unfold lGrid
      exact le_min (le_mul_of_one_le_right hε.le (one_le_pow₀ (by norm_num))) hεb
    · exact min_le_right _ _
  choose O hO hB using hgrid
  have hM : 1 ≤ M := by
    exact (Real.one_le_rpow hL.le (by norm_num : (0 : ℝ) ≤ 4)).trans (Mcal_ge_four hN hscale)
  have hn : ((rangeOf β).nSet N H U : ℝ) ≤ 2 * M := by
    let x := lScale N ^ ((rangeOf β).eN - (rangeOf β).zStar N H U)
    have hx : x ≤ M := by
      unfold x M PathRange.Mcal PathRange.Pcal
      rw [← Real.rpow_add hL0]
      refine (Real.rpow_le_rpow_of_exponent_le hL.le ?_).trans
        (le_mul_of_one_le_right (by positivity) (le_max_right _ _))
      rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange] <;> linarith
    have hc := Nat.ceil_lt_add_one (show 0 ≤ x by dsimp [x]; positivity)
    change ((⌈x⌉₊ : ℕ) : ℝ) ≤ 2 * M
    linarith
  let G := (Finset.range (partnerGrid N + 1)).product (Finset.range (partnerGrid N + 1))
  let J (mp : ℕ × ℕ) := O mp ∪ (P \ O mp).filter (Bad mp)
  have hJ (mp : ℕ × ℕ) : ((J mp).card : ℝ) ≤ (Cc + 2) * M := by
    have hc : ((J mp).card : ℝ) ≤ (O mp).card + (((P \ O mp).filter (Bad mp)).card : ℝ) := by
      exact_mod_cast Finset.card_union_le (O mp) ((P \ O mp).filter (Bad mp))
    linarith [hO mp, hB mp, hn]
  have hGc : ((G.biUnion J).card : ℝ) ≤ (partnerGrid N + 1 : ℝ) ^ 2 * ((Cc + 2) * M) := by
    calc
      _ ≤ ∑ mp ∈ G, ((J mp).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ ∑ _mp ∈ G, (Cc + 2) * M := Finset.sum_le_sum (fun mp _ => hJ mp)
      _ = _ := by simp [G, pow_two]
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by exact_mod_cast hN)
  have hLdiv : 1 ≤ Real.log N / Real.log 2 := (le_div_iff₀ hlog2).2 (by simpa using hlog)
  have hGlog := partnerGrid_count_le hN
  have hsq : 1 ≤ (Real.log N / Real.log 2) ^ 2 := by nlinarith
  have hGsq : (partnerGrid N + 1 : ℝ) ^ 2 ≤ 49 * (Real.log N / Real.log 2) ^ 2 := by
    calc
      _ ≤ (7 * (Real.log N / Real.log 2)) ^ 2 := by gcongr
      _ = _ := by ring
  refine ⟨A ∪ I ∪ G.biUnion J, ?_, ?_⟩
  · have hc : (((A ∪ I) ∪ G.biUnion J).card : ℝ) ≤
        (A.card : ℝ) + I.card + (G.biUnion J).card := by
      exact_mod_cast (Finset.card_union_le (A ∪ I) (G.biUnion J)).trans
        (Nat.add_le_add_right (Finset.card_union_le A I) _)
    have h₁ := mul_le_mul_of_nonneg_right hsq
      (show 0 ≤ 2 * Cc * M by positivity)
    have h₂ := mul_le_mul_of_nonneg_right hGsq
      (show 0 ≤ (Cc + 2) * M by positivity)
    calc
      _ ≤ 2 * Cc * M + (partnerGrid N + 1 : ℝ) ^ 2 * ((Cc + 2) * M) := by
        linarith only [hc, hA, hI, hGc]
      _ ≤ (Real.log N / Real.log 2) ^ 2 * (2 * Cc * M) +
          (49 * (Real.log N / Real.log 2) ^ 2) * ((Cc + 2) * M) :=
        add_le_add (by simpa only [one_mul] using h₁) h₂
      _ = _ := by rw [div_pow]; ring
  · intro j hj hjE
    have hjP : j ∈ P := hj
    refine ⟨?_, ?_, ?_⟩
    · change ¬ Slow j
      intro h
      exact hjE (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hjP, h⟩)))
    · change Imp j ≤ th
      apply le_of_not_gt
      intro h
      exact hjE (Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hjP, h⟩)))
    · intro m p hm hp
      apply le_of_not_gt
      change ¬ Bad (m, p) j
      intro hb
      have hG : (m, p) ∈ G := Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
      have hJ' : j ∉ J (m, p) := fun h =>
        hjE (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨(m, p), hG, h⟩))
      have hno : j ∉ O (m, p) := fun h => hJ' (Finset.mem_union_left _ h)
      exact hJ' (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hjP, hno⟩, hb⟩))

/-- **The impulse on one good partner** (rev3 L1790-1798, L1884-1912, L1976-1980; B.5.8,
sub-lemma of `partner_impulse_det`): for `N ≥ N₀`, up to the stops at `ts`, on the near-label
good event, a possible partner `j` of `i` without very slow encounter, with impulse `≤ C_c L^{-δ/4}
ξ` at speeds `< V` and with at most `L^{-0.005} N l W ξ` counted encounters at every grid test
receives on every `[a, a + s]` reached before its individual stop an absolute impulse of `G/N` at
most `L^{-δ/8} ξ`. -/
def PartnerImpulseOneStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ Cc : ℝ, 0 < B → 0 < Cs → 0 < Δ → 1 ≤ Cc → ∀ Cn : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    (67 / 120 < β → ∀ a ∈ Set.Icc (0 : ℝ) ts, ∀ i : Fin N,
      (((Finset.univ.erase i).filter (fun k =>
        phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)))).card : ℝ) ≤
        Cn * lScale N ^ (3.9 : ℝ)) →
    ∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
    ∀ j ∈ (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
        PathData N).partners Z₀ Cc U H a LJ i,
      (¬ ∃ k, k ≠ j ∧ phaseDist (Φ a Z₀ j) (Φ a Z₀ k) ≤ Cc * (rangeOf β).Sslow β N H U ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ,
          ‖refPos φ a s (Φ a Z₀ j) - refPos φ a s (Φ a Z₀ k)‖ ≤ Cc * H * etaScale β N) →
      (∑ k ∈ Finset.univ.erase j,
          ∫ s in a..(min (a + LJ) ts),
            if ‖(Φ s Z₀ j).2 - (Φ s Z₀ k).2‖ < (rangeOf β).Vcut N H U then
              (N : ℝ)⁻¹ * ‖Kε ((Φ s Z₀ j).1 - (Φ s Z₀ k).1) -
                farKernelLong χ Kε ((rangeOf β).bsc N) ((Φ s Z₀ j).1 - (Φ s Z₀ k).1)‖
            else 0) ≤
        Cc * lScale N ^ (-(deltaPath / 4)) * (rangeOf β).xi β N H U →
      (∀ m p : ℕ, m ≤ partnerGrid N → p ≤ partnerGrid N →
        (indivEncounterCount
            (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N) Z₀
            a ((rangeOf β).xi β N H U) j
            ((⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
              PathData N).countedThird Z₀ a i)
            (min LJ (ts - a)) (lGrid β N p) (lScale N ^ (-wGrid β N H U m)) : ℝ) ≤
          lScale N ^ (-(0.005 : ℝ)) * N * lGrid β N p * lScale N ^ (-wGrid β N H U m) *
            (rangeOf β).xi β N H U) →
      ∀ s ∈ Set.Icc (0 : ℝ) (min LJ (ts - a)),
        (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ :
          PathData N).BeforeIndivStop Z₀ a ((rangeOf β).xi β N H U) j s →
        leafGImpulse χ Kε ((rangeOf β).bsc N) Φ Z₀ j Finset.univ a (a + s) ≤
          lScale N ^ (-(deltaPath / 8)) * (rangeOf β).xi β N H U

set_option maxHeartbeats 1500000 in
/-- The sub-cutoff impulse is bounded by the stated prefix estimate. For speeds at least
the cutoff, the stopped flow gives one reference projection on each short contact window.
The counted middle band is bounded by the dyadic tests, fast contacts by the total number of
labels, and omitted middle-band contacts by their distance in phase space from the partner.
The given low-speed bound means that the very-slow exclusion need not be used a second time. -/
theorem partner_impulse_one : PartnerImpulseOneStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc _hB hCs hΔ hCc Cn
  have hT := hD.T_pos
  have hCc0 : 0 < Cc := by linarith
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨Lf, α, hBounds⟩ := vp_bounds_long ω hD.ω_mem T hT W n fin hD.datum
  let Λ := |Lf|
  let Lip := max Λ 1
  have hLip0 : 0 < Lip := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let E := (1 + 2 * Lip) * Cs
  have hE : 0 ≤ E := by dsimp [E]; positivity
  let D := max (2 * Cc) (max (8 * Cc * Lip * (2 * E + 1)) (128 * Cc * Lip * (Cs + 1)))
  let C := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let Cgrid := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)
  let Cnear := C * (max Cn 0 + 1) * (8 * Cc * Lip)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hCnear : 0 ≤ Cnear := by dsimp [Cnear]; positivity
  obtain ⟨Nv, hNv⟩ := partner_speed_eventually hD.β_mem (16 * (Cs + 1))
  obtain ⟨No, hNo⟩ := partner_omitted_margins hD.β_mem D
  obtain ⟨Nb, hNb⟩ := partner_impulse_budget_eventually Cc Cgrid C Cnear
  refine ⟨max Nv (max No (max Nb ⌈16 * (Cs + 1)⌉₊)), ?_⟩
  intro f φ N Kε hS hN₀ Φ hΦ Z₀ ts hts hstop hnear U H a LJ hsc haTs i j hj _hslow hlo hc s hs hind
  let pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
  let b := (rangeOf β).bsc N
  let V := (rangeOf β).Vcut N H U
  let ξ := (rangeOf β).xi β N H U
  let η := etaScale β N
  let gain := lScale N ^ (-(0.005 : ℝ))
  have hN := hS.two_le
  have hNpos : 0 < N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNr : (0 : ℝ) < N := by linarith
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf
    split_ifs <;> simp
  obtain ⟨hH, hU, -, -, -, -, -, -⟩ := scale_exponents hr hN hsc
  have ha := (secAux_scale_basic hsc hH hΔ hT).1
  have hprefix : a + s ≤ min (a + LJ) ts := by
    exact le_min (by linarith [hs.2.trans (min_le_left _ _)])
      (by linarith [hs.2.trans (min_le_right _ _)])
  have hat : a ≤ a + s := le_add_of_nonneg_right hs.1
  have hwin : Set.Icc a (a + s) ⊆ Set.Icc 0 ts :=
    Set.Icc_subset_Icc ha (hprefix.trans (min_le_right _ _))
  have ⟨hbη, hηL, _, hV⟩ := partner_speed_scale_bounds hD.β_mem hN hsc
  have ⟨_, _, _, _, _, _, _, _, hη, hξ, _, hb1⟩ := multArith_scale hD.β_mem hN hsc
  have hε : 0 < cutoffScale β N := Real.rpow_pos_of_pos hNr _
  have hεN : (N : ℝ)⁻¹ ≤ cutoffScale β N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith [hD.β_mem.2])
  have hεb : cutoffScale β N ≤ b := by
    unfold b cutoffScale PathRange.bsc lScale
    rw [← Real.rpow_mul hNr.le]
    apply Real.rpow_le_rpow_of_exponent_le hN1
    have := hD.β_mem.1
    rcases hr with h | h <;> rw [h] <;> norm_num [stdRange, extRange] <;> linarith
  have hb : 0 < b := hε.trans_le hεb
  have hη1 : η ≤ 1 := hηL.trans
    (Real.rpow_le_one_of_one_le_of_nonpos (one_lt_lScale hN).le (by norm_num))
  have hVB := hBounds f hS.sol hS.init φ hS.char
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ t u z - φ t u z'‖ ≤ Lip * ‖z - z'‖ := by
    intro t ht u hu z z'
    have hfl := hVB.flow_bounds t ht u hu
    have hd : Differentiable ℝ (φ t u) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ t u) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right ((le_abs_self Lf).trans (le_max_left _ _)) (norm_nonneg _)
  have hfield : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : Differentiable ℝ (selfField ω f t) :=
      (hVB.field_contDiff t hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f t)
      (s := Set.univ) (C := Λ) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le t hmem x).trans (le_abs_self Lf))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  have hΛ : 0 ≤ Λ := abs_nonneg _
  let A := Finset.univ.erase j
  let K := pd.countedThird Z₀ a i
  let X (k : Fin N) (t : ℝ) := (Φ t Z₀ j).1 - (Φ t Z₀ k).1
  let v (k : Fin N) (t : ℝ) := ‖(Φ t Z₀ j).2 - (Φ t Z₀ k).2‖
  let F (k : Fin N) (t : ℝ) := (N : ℝ)⁻¹ * ‖Kε (X k t) - farKernelLong χ Kε b (X k t)‖
  let Band (k : Fin N) : Set ℝ := {t | v k t ∈ Set.Icc V ((N : ℝ) ^ 2)}
  let Fast (k : Fin N) : Set ℝ := {t | (N : ℝ) ^ 2 ≤ v k t}
  let J (q : ℕ) (k : Fin N) := ∫ t in a..(a+s),
    (partnerSpeedMask (k ∈ K) V ((N : ℝ) ^ 2) (v k) q).indicator (F k) t
  have hcΦ (k : Fin N) : Continuous (fun t => Φ t Z₀ k) :=
    continuous_iff_continuousAt.2 (fun t => (hasDerivAt_pi.mp (hΦ.deriv Z₀ t) k).continuousAt)
  have hv (k : Fin N) : Continuous (v k) :=
    ((continuous_snd.comp (hcΦ j)).sub (continuous_snd.comp (hcΦ k))).norm
  have hF (k : Fin N) : Continuous (F k) := by
    have hx : Continuous (X k) := (continuous_fst.comp (hcΦ j)).sub (continuous_fst.comp (hcΦ k))
    have hcK := hS.kernel.continuous.comp hx
    have hcχ := hD.profile.contDiff.continuous.comp
      (((continuous_const.mul hx.norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
    unfold F farKernelLong
    exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
  have hF0 (k : Fin N) (t : ℝ) : 0 ≤ F k t := by dsimp [F]; positivity
  have hl : (∑ k ∈ A, J 0 k) ≤ Cc * lScale N ^ (-(deltaPath / 4)) * ξ := by
    have h := partner_low_prefix_le pd Z₀ hΦ hD.profile hS.kernel j
      (U := U) (H := H) hs.1 hprefix
    rw [PathData.impulseBelowV_eq_sum] at h
    exact h.trans hlo
  have hm : (∑ k ∈ A, J 1 k) ≤ Cgrid * (partnerGrid N + 1 : ℝ)^2 * gain * ξ := by
    have hsum : (∑ k ∈ K.erase j, J 1 k) = ∑ k ∈ A, J 1 k := by
      apply Finset.sum_subset (Finset.erase_subset_erase j (Finset.subset_univ K))
      intro k hk hk'
      have hnK : k ∉ K := fun h => hk' (Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1, h⟩)
      simp [J, partnerSpeedMask, hnK]
    rw [← hsum]
    have hmid := partner_counted_band_le hN pd Z₀ hS.sol hω hS.char hΦ hD.profile
      hΛ hLip0.le hCs.le hLip hfield hstop hwin hts.2 hs.1 hs.2 hS.kernel
      hV hεN hεb hb1 hbη (hNv N (by omega) T Δ U H a LJ hsc) j K hind
      (gain := gain) (fun m p hm hp => by
        convert hc m p hm hp using 1 <;> dsimp [pd, K, gain, ξ] <;> ring)
    rw [show (∑ k ∈ K.erase j, J 1 k) =
        ∑ k ∈ K.erase j, ∫ t in a..(a+s), (Band k).indicator (F k) t by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [J, partnerSpeedMask, Finset.mem_of_mem_erase hk, true_and, Band]]
    exact hmid.trans_eq (by dsimp [pd, Cgrid, gain, ξ]; ring)
  have hf : (∑ k ∈ A, J 2 k) ≤ C * lScale N ^ (-(1 : ℝ)) * ξ := by
    have hnceil : ⌈16 * (Cs + 1)⌉₊ ≤ N := by omega
    have hfast : 16 * (Cs + 1) * η ≤ (N : ℝ) ^ 2 := by
      calc
        _ ≤ 16 * (Cs + 1) := mul_le_of_le_one_right (by positivity) hη1
        _ ≤ (⌈16 * (Cs + 1)⌉₊ : ℝ) := Nat.le_ceil _
        _ ≤ (N : ℝ) := by exact_mod_cast hnceil
        _ ≤ _ := by simpa [pow_two] using le_mul_of_one_le_right hNr.le hN1
    have hcard : (A.card : ℝ) ≤ N := by
      exact_mod_cast ((Finset.card_le_card (Finset.erase_subset j Finset.univ)).trans_eq (by simp))
    have hh := partner_tail_sum_le pd Z₀ hS.sol hω hS.char hΦ hD.profile hΛ hLip0.le hCs.le
      hLip hfield hstop hwin hts.2 hat hS.kernel hb (pow_pos hNr _) hNpos
      hfast hbη j A Fast hcard (fun k _ => measurableSet_le measurable_const (hv k).measurable)
      (fun k _ t _ ht _ => ht)
    rw [mul_assoc]
    refine hh.trans ?_
    change C * ((N : ℝ) * η ^ 2 / (N : ℝ)^2) ≤ C * (lScale N ^ (-(1 : ℝ)) * ξ)
    rw [show (N : ℝ) * η ^ 2 / (N : ℝ)^2 = η ^ 2 / (N : ℝ) by field_simp [hNr.ne'] <;> ring]
    exact mul_le_mul_of_nonneg_left (partner_fast_cost hD.β_mem hN hsc) hC
  have ho : (∑ k ∈ A, J 3 k) ≤ Cnear * lScale N ^ (-(0.19 : ℝ)) * ξ := by
    by_cases hstd : β ≤ 67 / 120
    · have hzero : (∑ k ∈ A, J 3 k) = 0 := Finset.sum_eq_zero (fun k _ => by
        simp [J, partnerSpeedMask, K, pd, PathData.countedThird, hstd])
      rw [hzero]
      exact mul_nonneg (mul_nonneg hCnear (Real.rpow_nonneg (by linarith [one_lt_lScale hN]) _)) hξ.le
    have hext := lt_of_not_ge hstd
    have hsize := partner_omitted_card pd Z₀ a i j Cn hext (hnear hext a ⟨ha, haTs⟩ i)
      (one_lt_lScale hN).le
    have hsums : (∑ k ∈ A \ K, J 3 k) = ∑ k ∈ A, J 3 k := by
      refine Finset.sum_subset Finset.sdiff_subset ?_
      intro k hk hn
      have hkK : k ∈ K := by by_contra h; exact hn (Finset.mem_sdiff.mpr ⟨hk, h⟩)
      simp [J, partnerSpeedMask, hkK]
    rw [← hsums, show (∑ k ∈ A \ K, J 3 k) =
        ∑ k ∈ A \ K, ∫ t in a..(a+s), (Band k).indicator (F k) t by
      apply Finset.sum_congr rfl
      intro k hk
      simp only [J, partnerSpeedMask, (Finset.mem_sdiff.mp hk).2, not_false_eq_true, true_and, Band]]
    let w := U / (8 * Cc * Lip)
    have hw : 0 < w := by dsimp [w]; positivity
    obtain ⟨hmη, hmL⟩ := hNo N (by omega) T Δ U H a LJ hsc
    have hcD : 2 * Cc ≤ D := le_max_left _ _
    have hsD : 8 * Cc * Lip * (2 * E + 1) ≤ D := (le_max_left _ _).trans (le_max_right _ _)
    have hwD : 128 * Cc * Lip * (Cs + 1) ≤ D := (le_max_right _ _).trans (le_max_right _ _)
    have hwBig : 16 * (Cs + 1) * η ≤ w := by
      dsimp [w]
      rw [le_div_iff₀ (by positivity)]
      calc
        _ = (128 * Cc * Lip * (Cs + 1)) * η := by ring
        _ ≤ D * η := mul_le_mul_of_nonneg_right hwD hη.le
        _ ≤ U := hmη
    have hsmall : 2 * Lip * (2 * (E * η) + b) ≤ U / (4 * Cc) := by
      rw [le_div_iff₀ (by positivity)]
      calc
        _ ≤ (2 * Lip * (2 * (E * η) + η)) * (4 * Cc) := by gcongr
        _ = (8 * Cc * Lip * (2 * E + 1)) * η := by ring
        _ ≤ D * η := mul_le_mul_of_nonneg_right hsD hη.le
        _ ≤ U := hmη
    have hcomp : ∀ t u r z, φ t u (φ u r z) = φ t r z :=
      IsVlasovCharacteristic.comp hω hS.sol hS.char
    have hsep : U / Cc ≤ phaseDist (Φ a Z₀ i) (Φ a Z₀ j) :=
      (Finset.mem_filter.mp hj).2.2.1
    have hh := partner_tail_sum_le pd Z₀ hS.sol hω hS.char hΦ hD.profile hΛ hLip0.le hCs.le
      hLip hfield hstop hwin hts.2 hat hS.kernel hb hw hNpos hwBig hbη
      j (A \ K) Band hsize (fun k _ => (hv k).measurable measurableSet_Icc) (by
        intro k hk t ht _ hcontact
        have hclose : phaseDist (Φ a Z₀ i) (Φ a Z₀ k) ≤ U / (2 * Cc) := by
          have hmem := (Finset.mem_sdiff.mp hk).2
          have h' : phaseDist (Φ a Z₀ i) (Φ a Z₀ k) < lScale N ^ (-(6.35 : ℝ)) :=
            lt_of_not_ge fun h => hmem (by simp [K, pd, PathData.countedThird, hstd, h])
          apply h'.le.trans
          rw [le_div_iff₀ (by positivity)]
          rw [mul_comm]
          exact (mul_le_mul_of_nonneg_right hcD (Real.rpow_nonneg (by linarith [one_lt_lScale hN]) _)).trans hmL
        have hta := hwin ht
        have hstab (k : Fin N) : phaseDist (Φ t Z₀ k) (φ t a (Φ a Z₀ k)) ≤ E * η := by
          have h := multAux_stab hLip hLip0.le hcomp (fun r hr k => (hstop r hr).2 k)
            hts.2 ha ht.1 hta.2 k
          exact h.trans_eq (by dsimp [E]; ring)
        exact partner_omitted_contact_speed hLip hLip0 hcomp hS.char.self
          ⟨ha, haTs.trans hts.2⟩ ⟨hta.1, hta.2.trans hts.2⟩ hCc0
          (hstab j) (hstab k) hclose hsep hcontact hsmall)
    refine hh.trans ?_
    change C * ((max Cn 0 + 1) * lScale N ^ (3.9 : ℝ) * η ^ 2 / w) ≤ _
    rw [show C * ((max Cn 0 + 1) * lScale N ^ (3.9 : ℝ) * η ^ 2 / w) =
        Cnear * (lScale N ^ (3.9 : ℝ) * η ^ 2 / U) by
      dsimp [Cnear, w]
      field_simp [hU.ne', hCc0.ne', hLip0.ne']
      <;> ring]
    calc
      _ ≤ Cnear * (lScale N ^ (-(0.19 : ℝ)) * ξ) :=
        mul_le_mul_of_nonneg_left (partner_omitted_cost hD.β_mem hext hN hsc) hCnear
      _ = _ := (mul_assoc _ _ _).symm
  have hsplit := partner_impulse_fourway A (fun k => k ∈ K) hat F v
    (fun k _ => hF k) (fun k _ => hv k) (fun k _ t _ => hF0 k t) (V := V) (M := (N : ℝ)^2)
  change (∑ k ∈ A, ∫ t in a..(a+s), F k t) ≤ ∑ q ∈ Finset.range 4, ∑ k ∈ A, J q k at hsplit
  unfold leafGImpulse
  change (∫ t in a..(a+s), ∑ k ∈ A, F k t) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hF k).intervalIntegrable _ _)]
  refine hsplit.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  have hbounds := add_le_add (add_le_add (add_le_add hl hm) hf) ho
  refine hbounds.trans ?_
  calc
    _ = (Cc * lScale N ^ (-(deltaPath / 4)) + Cgrid * (partnerGrid N + 1 : ℝ)^2 * gain +
        C * lScale N ^ (-(1 : ℝ)) + Cnear * lScale N ^ (-(0.19 : ℝ))) * ξ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hNb N (by omega)) hξ.le

/-- rev3 L1790-1798, L1884-1912, L1976-1980 (B.5.8): `partner_excluded` gives the set `E` of
`≤ C' ℳ log² N` labels, and `partner_impulse_one` shows that every possible partner outside `E`
receives at most `L^{-δ/8} ξ`; so the bad partners lie in `E`. -/
theorem partner_impulse_det_of (hE : PartnerExcludedStatement) (h1 : PartnerImpulseOneStatement) :
    PartnerImpulseDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc hB hCs hΔ hCc Cn
  obtain ⟨C', hC'⟩ := hE ω T β c C₀ κ χ W n fin ϕ Cg hD Δ Cc hΔ hCc
  obtain ⟨N₀, hN₀⟩ := h1 ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ Cc hB hCs hΔ hCc Cn
  refine ⟨C', N₀, fun f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs hslow hV hthird hnear U H a LJ hsc
    hat i => ?_⟩
  obtain ⟨E, hEc, hEj⟩ := hC' f φ N Kε hsol Φ Z₀ ts hts hslow hV hthird U H a LJ hsc hat i
  refine le_trans ?_ hEc
  refine Nat.cast_le.2 (Finset.card_le_card fun j hj => ?_)
  obtain ⟨hjP, s, hs, hstop, hbig⟩ := Finset.mem_filter.1 hj
  by_contra hjE
  obtain ⟨h1', h2', h3'⟩ := hEj j hjP hjE
  exact absurd (hN₀ f φ N Kε hsol hN Φ hΦ Z₀ ts hts hbs hnear U H a LJ hsc hat i j hjP h1' h2' h3'
    s hs hstop) (not_le.2 hbig)

/-- rev3 L1790-1798, L1884-1912, L1976-1980 (B.5.8); see `PartnerImpulseDetStatement`.  Route:
`partner_impulse_det_of partner_excluded partner_impulse_one`. -/
theorem partner_impulse_det : PartnerImpulseDetStatement :=
  partner_impulse_det_of partner_excluded partner_impulse_one

/-! ### `paths_far_impulse`: the deterministic core -/

/-- **Deterministic core of `PathsFarImpulseStatement`** (rev3 L1613-1641, L1656-1669,
L1688-1696; B.5.11): for the datum and `B, C_s, Δ` there is a comparison constant `C_m ≥ 1`
(stability of the reference flow with the stop level `C_s`) such that for every constant `C_D` of
the mid-speed count and `N ≥ N₀`, up to the stops at `ts`, on the good events of
`PathCountStatement` (every scale, centre, `l ∈ [ε, b]`) and of `MidSpeedCountStatement` (with
comparison constant `C_m` and count constant `C_D`), every `i` receives on `[0, ts]` an absolute
impulse of `G/N` at most `L^{-δ/8} η` from the labels outside its component of
`initialGraph Z₀ N^{-1/5}`. -/
def PathsFarImpulseDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B Cs Δ : ℝ, 0 < B → 0 < Cs → 0 < Δ → ∃ Cm : ℝ, 1 ≤ Cm ∧ ∀ CD : ℝ, ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    (∀ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ → a ≤ ts → ∀ i : Fin N,
      ∀ l : ℝ, cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
        (encounterCountLong Φ Z₀ i a (min (a + LJ) ts) l U : ℝ) ≤
          lScale N ^ (-deltaPath) * N * l * U * H * etaScale β N) →
    (∀ i : Fin N, ∀ k : ℕ,
      lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ Cm * lScale N ^ (-(rangeOf β).eSlow) →
        (Set.ncard {j : Fin N | j ≠ i ∧
          lScale N ^ deltaPath * etaScale β N * 2 ^ k ≤ phaseDist (Z₀ i) (Z₀ j) ∧
          phaseDist (Z₀ i) (Z₀ j) ≤ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ∧
          ∃ s ∈ Set.Icc (0 : ℝ) T,
            ‖refPos φ 0 s (Z₀ i) - refPos φ 0 s (Z₀ j)‖ ≤ Cm * etaScale β N} : ℝ) ≤
          CD * ((N : ℝ) * etaScale β N ^ 2 * (lScale N ^ deltaPath * etaScale β N * 2 ^ k) ^ 4 +
            Real.log N)) →
    ∀ i : Fin N,
      leafGImpulse χ Kε ((rangeOf β).bsc N) Φ Z₀ i
        (Finset.univ.filter fun j =>
          ¬ (initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).Reachable i j) 0 ts ≤
        lScale N ^ (-(deltaPath / 8)) * etaScale β N

set_option maxHeartbeats 1500000 in
/-- The stopped impulse from outside the initial component splits into three speed bands.
Below the regular-speed threshold, the initial phase-distance count controls the dyadic
sum. The regular band uses the pathcount tests on their actual global and local windows.
Above the upper grid endpoint, the uniform pair bound and the number of labels suffice. -/
theorem paths_far_impulse_det : PathsFarImpulseDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B Cs Δ _hB hCs hΔ
  have hT := hD.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨Lf, α, hBounds⟩ := vp_bounds_long ω hD.ω_mem T hT W n fin hD.datum
  let Λ := |Lf|
  let Lip := max Λ 1
  have hL : 1 ≤ Lip := le_max_right _ _
  have hL0 : 0 ≤ Lip := zero_le_one.trans hL
  let Cm := max (4 * Lip) (max (1 + 2 * Cs) 1)
  have hCm : 1 ≤ Cm := (le_max_right _ _).trans (le_max_right _ _)
  have hCm₁ : 4 * Lip ≤ Cm := le_max_left _ _
  have hCm₂ : 1 + 2 * Cs ≤ Cm := (le_max_left _ _).trans (le_max_right _ _)
  refine ⟨Cm, hCm, fun CD => ?_⟩
  let K := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let Kreg := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (256 * max 1 |C₀|)
  let Cmid := K * (4 * Lip) * max CD 0
  let M := (T / Δ + 1) * (Δ + 1) + 1
  let Cgrid := 2 * M * Kreg
  have hCmid : 0 ≤ Cmid := by dsimp [Cmid, K]; positivity
  have hK0 : 0 ≤ K := by dsimp [K]; positivity
  obtain ⟨N₁, hn₁⟩ := farImpulse_graph_margin hD.β_mem (max (4 * Lip * (2 * Cs + 1)) 1)
  obtain ⟨N₂, hn₂⟩ := lScale_rpow_eventually (e := deltaPath) (by norm_num [deltaPath])
    (64 * Lip * (Cs + 1))
  obtain ⟨N₃, hn₃⟩ := lScale_rpow_eventually (e := 4) (by norm_num) (16 * (Cs + 1))
  obtain ⟨N₄, hn₄⟩ := farImpulse_budget_eventually Cgrid (2 * Cmid * Cm^3) (2 * Cmid) K (by positivity)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), ?_⟩
  intro f φ N Kε hS hN₀ Φ hΦ Z₀ ts hts hstop hcount hmid i
  let pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
  let L := lScale N
  let b := (rangeOf β).bsc N
  let V₀ := L ^ (-(rangeOf β).eSlow)
  let R := (rangeOf β).Rsc N
  let η := etaScale β N
  let ε := cutoffScale β N
  let E := L ^ (-deltaPath) * η
  let ρ := (N : ℝ) ^ (-(1 / 5 : ℝ))
  have hN := hS.two_le
  have hNpos : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hLl : 1 < L := one_lt_lScale hN
  have hLpos : 0 < L := by linarith
  obtain ⟨hεN, hεb, hbη, hηL, hL91, hNV, hVlow, hVR, hR1, hρV, hNL⟩ :=
    farImpulse_scale_data hD.β_mem hN
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  have hη1 : η ≤ 1 := hηL.trans hL91
  have hε : 0 < ε := Real.rpow_pos_of_pos hNr _
  have hb : 0 < b := hε.trans_le hεb
  have hb1 : b ≤ 1 := hbη.trans hη1
  have hV0 : 0 < V₀ := Real.rpow_pos_of_pos hLpos _
  have hR0 : 0 < R := hV0.trans_le hVR
  have hV1 : V₀ ≤ 1 := hVR.trans hR1
  have hVBig : 16 * (Cs + 1) * η ≤ V₀ := by
    calc
      _ ≤ L ^ (4 : ℝ) * L ^ (-(9 : ℝ)) :=
        mul_le_mul (hn₃ N (by omega)) hηL hη.le (by positivity)
      _ = L ^ (-(5 : ℝ)) := by rw [← Real.rpow_add hLpos]; norm_num
      _ ≤ _ := hVlow
  have hρ := hn₁ N (by omega)
  have hW0 : L ^ deltaPath * η ≤ ρ := by
    exact (le_mul_of_one_le_left (by positivity : 0 ≤ L ^ deltaPath * η) (le_max_right _ _)).trans hρ
  have hsep : 4 * Lip * (2 * (Cs * η) + b) ≤ ρ := by
    have hδ : 1 ≤ L ^ deltaPath := Real.one_le_rpow hLl.le (by norm_num [deltaPath])
    calc
      _ ≤ 4 * Lip * (2 * (Cs * η) + η) := by gcongr
      _ = (4 * Lip * (2 * Cs + 1)) * η := by ring
      _ ≤ max (4 * Lip * (2 * Cs + 1)) 1 * (L ^ deltaPath * η) :=
        mul_le_mul (le_max_left _ _) (le_mul_of_one_le_left hη.le hδ) hη.le (by positivity)
      _ ≤ _ := hρ
  have hVB := hBounds f hS.sol hS.init φ hS.char
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ t u z - φ t u z'‖ ≤ Lip * ‖z - z'‖ := by
    intro t ht u hu z z'
    have hfl := hVB.flow_bounds t ht u hu
    have hd : Differentiable ℝ (φ t u) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ t u) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right ((le_abs_self Lf).trans (le_max_left _ _)) (norm_nonneg _)
  have hΛ : 0 ≤ Λ := abs_nonneg _
  have hfield : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : Differentiable ℝ (selfField ω f t) :=
      (hVB.field_contDiff t hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f t)
      (s := Set.univ) (C := Λ) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le t hmem x).trans (le_abs_self Lf))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  let P := Finset.univ.filter (fun j => ¬ (initialGraph Z₀ ρ).Reachable i j)
  let A := P.erase i
  let X (k : Fin N) (r : ℝ) := (Φ r Z₀ i).1 - (Φ r Z₀ k).1
  let v (k : Fin N) (r : ℝ) := ‖(Φ r Z₀ i).2 - (Φ r Z₀ k).2‖
  let F (k : Fin N) (r : ℝ) := (N : ℝ)⁻¹ * ‖Kε (X k r) - farKernelLong χ Kε b (X k r)‖
  let J (q : ℕ) (k : Fin N) := ∫ r in (0 : ℝ)..ts,
    (partnerSpeedMask True V₀ ((N : ℝ)^2) (v k) q).indicator (F k) r
  let Qfast (k : Fin N) : Set ℝ := {r | (N : ℝ)^2 ≤ v k r}
  have hc (j : Fin N) : Continuous (fun r => Φ r Z₀ j) :=
    continuous_iff_continuousAt.2 (fun r => (hasDerivAt_pi.mp (hΦ.deriv Z₀ r) j).continuousAt)
  have hv (k : Fin N) : Continuous (v k) :=
    ((continuous_snd.comp (hc i)).sub (continuous_snd.comp (hc k))).norm
  have hf (k : Fin N) : Continuous (F k) := by
    have hx : Continuous (X k) := (continuous_fst.comp (hc i)).sub (continuous_fst.comp (hc k))
    have hcK := hS.kernel.continuous.comp hx
    have hcχ := hD.profile.contDiff.continuous.comp
      (((continuous_const.mul hx.norm).div_const b) : Continuous (fun r => 2 * ‖X k r‖ / b))
    unfold F farKernelLong
    exact continuous_const.mul (hcK.sub (hcK.sub (hcχ.smul hcK))).norm
  have hf0 (k : Fin N) (r : ℝ) : 0 ≤ F k r := by dsimp [F]; positivity
  have hmid' : (∑ k ∈ A, J 0 k) ≤ 2 * Cmid * Cm^3 * L ^ (-(0.015 : ℝ)) * η +
      2 * Cmid * L ^ (-deltaPath) * Real.log N * η := by
    have hh := farImpulse_mid_actual pd Z₀ hS.sol hω hS.char hΦ hD.profile (CD := CD) hΛ hL hCs.le hLip
      hfield hstop hts hS.kernel hD.β_mem hN hb hbη hCm₁ hCm₂ (hn₂ N (by omega))
      (hW0.trans (hρV.trans (le_mul_of_one_le_left hV0.le hCm))) i A (by
        intro k hk
        have hdist := farImpulse_outside_distance Z₀ ρ i k
          ((Finset.mem_filter.mp (Finset.mem_of_mem_erase hk)).2)
        exact ⟨(Finset.mem_erase.mp hk).1, hsep.trans hdist.le, hW0.trans hdist.le⟩) (by
        intro m
        dsimp only
        simpa only [pd, Set.mem_Icc, and_assoc] using hmid i m)
    change (∑ k ∈ A, J 0 k) ≤ Cmid * (2 * η *
      (Cm^3 * L ^ (-(0.015 : ℝ)) + L ^ (-deltaPath) * Real.log N)) at hh
    exact hh.trans_eq (by ring)
  have hreg : (∑ k ∈ A, J 1 k) ≤ Cgrid * (partnerGrid N + 1 : ℝ)^2 * L ^ (-deltaPath) * η := by
    have hnon : 0 ≤ M * ((partnerGrid N + 1 : ℝ) * (Kreg * E)) := by
      have hE : 0 ≤ E := mul_nonneg (Real.rpow_nonneg hLpos.le _) hη.le
      dsimp [M, Kreg]; positivity
    have hh := farImpulse_regular_grid_sum hN (hNV.trans hVlow) hVR hts.1 hnon A v F
      (fun k _ => hv k) (fun k _ => hf k) (fun k _ r _ => hf0 k r) (by
        intro U hU
        have hVU : V₀ ≤ U := by
          rcases hU with ⟨m, hm, _⟩ | ⟨m, hm, _⟩
          · rw [hm]; exact le_mul_of_one_le_right hV0.le (one_le_pow₀ (by norm_num))
          · rw [hm]; exact hVR.trans (le_mul_of_one_le_right hR0.le (one_le_pow₀ (by norm_num)))
        have hU0 : 0 < U := hV0.trans_le hVU
        have hh := farImpulse_regular_single_speed pd Z₀ hS.sol hω hS.char hΦ hD.profile
          hΛ hL0 hCs.le hLip hfield hstop hts.2 hS.kernel hε hb hU0 hNpos (hVBig.trans hVU)
          hbη i hN hεN hεb hb1 hts.1 hΔ (fun u h a lj hs ha l hl => hcount u h a lj hs ha i l hl.1 hl.2)
          hU hR0 hR1
        refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase i (Finset.subset_univ P)) ?_).trans hh
        intro k _ _
        exact intervalIntegral.integral_nonneg hts.1 (fun _ _ =>
          Set.indicator_nonneg (fun _ _ => hf0 k _) _))
    have hJ (k : Fin N) : J 1 k = ∫ t in (0 : ℝ)..ts,
        ({t | v k t ∈ Set.Icc V₀ ((N : ℝ)^2)} : Set ℝ).indicator (F k) t := by
      simp only [J, partnerSpeedMask, true_and]
    simp_rw [hJ]
    exact hh.trans_eq (by dsimp [Cgrid, E]; ring)
  have hfast : (∑ k ∈ A, J 2 k) ≤ K * L ^ (-(1 : ℝ)) * η := by
    have hcard : (A.card : ℝ) ≤ N := by
      exact_mod_cast ((Finset.card_le_card ((Finset.erase_subset i P).trans (Finset.subset_univ P))).trans_eq (by simp))
    have hVFast : V₀ ≤ (N : ℝ)^2 := hV1.trans (one_le_pow₀ hN1)
    have hh := partner_tail_sum_le pd Z₀ hS.sol hω hS.char hΦ hD.profile hΛ hL0 hCs.le
      hLip hfield hstop (Set.Subset.rfl) hts.2 hts.1 hS.kernel hb (pow_pos hNr _) hNpos
      (hVBig.trans hVFast) hbη i A Qfast hcard
      (fun k _ => measurableSet_le measurable_const (hv k).measurable)
      (fun _ _ _ _ hr _ => hr)
    change (∑ k ∈ A, J 2 k) ≤ K * L ^ (-(1 : ℝ)) * η
    refine hh.trans ?_
    change K * ((N : ℝ) * η^2 / (N : ℝ)^2) ≤ K * L ^ (-(1 : ℝ)) * η
    rw [show (N : ℝ) * η^2 / (N : ℝ)^2 = (N : ℝ)⁻¹ * η * η by field_simp [hNr.ne']]
    calc
      _ ≤ K * ((L ^ (-(1 : ℝ)) * 1) * η) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (mul_le_mul hNL hη1 hη.le (Real.rpow_nonneg hLpos.le _)) hη.le) hK0
      _ = _ := by ring
  have hz : (∑ k ∈ A, J 3 k) = 0 := by
    apply Finset.sum_eq_zero
    intro k _
    simp [J, partnerSpeedMask]
  have hsplit := partner_impulse_fourway A (fun _ => True) hts.1 F v (fun k _ => hf k)
    (fun k _ => hv k) (fun k _ r _ => hf0 k r) (V := V₀) (M := (N : ℝ)^2)
  change (∑ k ∈ A, ∫ r in (0 : ℝ)..ts, F k r) ≤ ∑ q ∈ Finset.range 4, ∑ k ∈ A, J q k at hsplit
  unfold leafGImpulse
  change (∫ r in (0 : ℝ)..ts, ∑ k ∈ A, F k r) ≤ _
  rw [intervalIntegral.integral_finsetSum (fun k _ => (hf k).intervalIntegrable _ _)]
  refine hsplit.trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, hz, add_zero]
  refine (add_le_add (add_le_add hmid' hreg) hfast).trans ?_
  calc
    _ = (Cgrid * (partnerGrid N + 1 : ℝ)^2 * L ^ (-deltaPath) +
        (2 * Cmid * Cm^3) * L ^ (-(0.015 : ℝ)) +
        (2 * Cmid) * L ^ (-deltaPath) * Real.log N + K * L ^ (-(1 : ℝ))) * η := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hn₄ N (by omega)) hη.le

/-! ### `paths_stopped_of_impulse`: the deterministic bootstrap -/

/-- **Deterministic bootstrap of `PathsStoppedStatement`** (rev3 L1610-1626, L1920-1940;
B.5.11): for the datum, `B` and a component bound `m_D` there is a stop level `C_s > 0` such that
for all far-field time constants `c', C', C_F` and `N ≥ N₀`, if up to `ts` the logarithmic ratio is
`≤ B p` and the errors are `≤ C_s η`, every component of `initialGraph Z₀ N^{-1/5}` has at most
`m_D` members, the far-field error exceeds `C_F L^{-eFar}` only on a time set of length
`≤ C' e^{-c'𝒫}`, and every `i` receives at most `L^{-δ/8} η` of impulse of `G/N` on `[0, ts]` from
outside its component, then all errors at `ts` are `≤ C_s η / 2`. -/
def PathsBootstrapDetStatement : Prop :=
  ∀ ω T β c C₀ κ : ℝ, ∀ χ : ℝ → ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
  ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ, PairDatum ω T β c C₀ κ χ W n fin ϕ Cg →
  ∀ B : ℝ, 0 < B → ∀ mD : ℕ, ∃ Cs : ℝ, 0 < Cs ∧ ∀ c' C' CF : ℝ, 0 < c' → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ, ∀ Kε : Pos → Pos,
    PairSol ω T β c C₀ fin f φ N Kε → N₀ ≤ N → ∀ Φ : ℝ → Config N → Config N,
    IsParticleFlow Kε Φ → ∀ Z₀ : Config N, ∀ ts ∈ Set.Icc (0 : ℝ) T,
    (⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩ : PathData N).BeforeStop
      B Cs ts Z₀ →
    (∀ i : Fin N, Set.ncard (SimpleGraph.ConnectedComponent.supp
        ((initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).connectedComponentMk i)) ≤ mD) →
    (volume {t ∈ Set.Icc (0 : ℝ) ts | ∃ i,
        CF * lScale N ^ (-(rangeOf β).eFar) <
          farError ω f χ Kε ((rangeOf β).bsc N) t (Φ t Z₀) i}).toReal ≤
      C' * Real.exp (-(c' * (rangeOf β).Pcal N)) →
    (∀ i : Fin N, leafGImpulse χ Kε ((rangeOf β).bsc N) Φ Z₀ i
        (Finset.univ.filter fun j =>
          ¬ (initialGraph Z₀ ((N : ℝ) ^ (-(1 / 5 : ℝ)))).Reachable i j) 0 ts ≤
        lScale N ^ (-(deltaPath / 8)) * etaScale β N) →
    ∀ i : Fin N, phaseDist (Φ ts Z₀ i) (φ ts 0 (Z₀ i)) ≤ Cs / 2 * etaScale β N

set_option maxHeartbeats 1500000 in
/-- On each clipped time window, small groups at the current error scale obey the
group motion estimate. The far-field error and exterior near-force impulses have small
integrals. A local first-hitting argument gives a strict improvement, and the doubling
schedule propagates that improvement to the final stopped time. -/
theorem paths_bootstrap_det (hg : GroupMotionStatement) (hfk : FarFieldKernelStatement) :
    PathsBootstrapDetStatement := by
  intro ω T β c C₀ κ χ W n fin ϕ Cg hD B _hB m
  have hT := hD.T_pos
  have hω : ω = 1 ∨ ω = -1 := by simpa using hD.ω_mem
  obtain ⟨Lf, α, hBounds⟩ := vp_bounds_long ω hD.ω_mem T hT W n fin hD.datum
  obtain ⟨Kfar, Nf, hKfar⟩ := hfk ω T β c C₀ κ χ W n fin ϕ Cg hD 1 zero_lt_one
  obtain ⟨K, hK0, hGroup⟩ := pathsBootstrap_group_uniform hg (4 * max 1 |C₀|) m
  let Λ := |Lf|
  let Lip := max Λ 1
  have hL : 1 ≤ Lip := le_max_right _ _
  have hΛ : 0 ≤ Λ := abs_nonneg _
  let M := (m : ℝ)
  let Kimp := (⌈T / partnerWindowLength Λ Lip⌉₊ : ℝ) * (16 * max 1 |C₀|)
  let K₀ := K + (2 * K + 1) * M * (2 + M * Kimp)
  let K₁ := 1 + (2 * K + 1) * M * (Λ * (1 + 256 * Lip^2 * M))
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀, M, Kimp]; positivity
  have hK₁ : 0 < K₁ := by dsimp [K₁, M]; positivity
  let A₀ := 8 * K₀ + 1
  let Δ := 1 / (8 * K₁)
  have hA₀ : 0 < A₀ := by dsimp [A₀]; positivity
  have hA₁ : 1 ≤ A₀ := by dsimp [A₀]; linarith
  have hΔ : 0 < Δ := by dsimp [Δ]; positivity
  let nT := ⌈T / Δ⌉₊
  let Cs := 2 * A₀ * (2 : ℝ)^nT
  have hCs : 0 < Cs := by dsimp [Cs]; positivity
  refine ⟨Cs, hCs, fun c' C' CF hc' => ?_⟩
  let Dfar := T * max CF 0
  let Efar := (|Kfar| + Λ) * max C' 0
  obtain ⟨N₁, hn₁⟩ := pathsBootstrap_field_budget hD.β_mem Dfar Efar
    (by dsimp [Dfar]; positivity) (by dsimp [Efar]; positivity) hc'
  obtain ⟨N₂, hn₂⟩ := farImpulse_graph_margin hD.β_mem (128 * Lip * (A₀ * (2 : ℝ)^nT))
  refine ⟨max Nf (max N₁ N₂), ?_⟩
  intro f φ N Kε hS hN₀ Φ hΦ Z₀ ts hts _hstop hcap hbad hout
  let pd : PathData N := ⟨β, κ, T, fin, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, χ, Φ⟩
  let L := lScale N
  let η := etaScale β N
  let b := (rangeOf β).bsc N
  let ρ := (N : ℝ) ^ (-(1 / 5 : ℝ))
  have hN := hS.two_le
  have hNp : 0 < N := by omega
  have hn : (0 : ℝ) < N := by exact_mod_cast hNp
  have hLl : 1 < L := one_lt_lScale hN
  have hL0 : 0 < L := by linarith
  have hη : 0 < η := by dsimp [η, etaScale, cutoffScale]; positivity
  obtain ⟨_, hεb, hbη, _, _, _, _, _, _, _, _⟩ := farImpulse_scale_data hD.β_mem hN
  have hb : 0 < b := (Real.rpow_pos_of_pos hn (-β)).trans_le hεb
  have hbd : b = L ^ (-(12.5 : ℝ)) := by
    have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
      unfold rangeOf
      split_ifs <;> simp
    rcases hr with h | h <;> unfold b PathRange.bsc <;> rw [h] <;> rfl
  have hbInv : (b^2)⁻¹ = L ^ (25 : ℝ) := by
    rw [hbd, ← Real.rpow_mul_natCast hL0.le, ← Real.rpow_neg hL0.le]
    congr 1 <;> norm_num
  have hVB := hBounds f hS.sol hS.init φ hS.char
  have hLip : ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ u ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ t u z - φ t u z'‖ ≤ Lip * ‖z - z'‖ := by
    intro t ht u hu z z'
    have hfl := hVB.flow_bounds t ht u hu
    have hd : Differentiable ℝ (φ t u) := hfl.1.differentiable (by norm_num)
    have h := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := φ t u) (s := Set.univ)
      (x := z') (y := z) (fun x _ => hd x) (fun x _ => (hfl.2 x).1) convex_univ
      (Set.mem_univ _) (Set.mem_univ _)
    refine h.trans ?_
    rw [norm_sub_rev z z']
    exact mul_le_mul_of_nonneg_right ((le_abs_self Lf).trans (le_max_left _ _)) (norm_nonneg _)
  have hfield : ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ x y : Pos,
      ‖selfField ω f t x - selfField ω f t y‖ ≤ Λ * ‖x - y‖ := by
    intro t ht x y
    have hmem : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hd : Differentiable ℝ (selfField ω f t) :=
      (hVB.field_contDiff t hmem).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f t)
      (s := Set.univ) (C := Λ) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le t hmem x).trans (le_abs_self Lf))
      convex_univ (Set.mem_univ _) (Set.mem_univ _)
  let d := max CF 0 * L ^ (-(rangeOf β).eFar)
  let Bad := {s ∈ Set.Icc (0 : ℝ) ts | ∃ j, d < farError ω f χ Kε b s (Φ s Z₀) j}
  let Ubad := (|Kfar| + Λ) * L ^ (25 : ℝ)
  have hd : 0 ≤ d := by dsimp [d]; exact mul_nonneg (le_max_right _ _) (Real.rpow_nonneg hL0.le _)
  have hUbad : 0 ≤ Ubad := by dsimp [Ubad]; positivity
  have hbad' : (volume Bad).toReal ≤ max C' 0 * Real.exp (-(c' * (rangeOf β).Pcal N)) := by
    let B₀ := {s ∈ Set.Icc (0 : ℝ) ts | ∃ j,
      CF * L ^ (-(rangeOf β).eFar) < farError ω f χ Kε b s (Φ s Z₀) j}
    have hs : Bad ⊆ B₀ := by
      intro r hr
      obtain ⟨htr, j, hj⟩ := hr
      exact ⟨htr, j, lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _)
        (Real.rpow_nonneg hL0.le _)) hj⟩
    have hBvol : volume B₀ ≠ ⊤ := ne_of_lt
      ((measure_mono (show B₀ ⊆ Set.Icc (0 : ℝ) ts from fun _ hs => hs.1)).trans_lt measure_Icc_lt_top)
    exact (measureReal_mono hs hBvol).trans (hbad.trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  have hFarPoint (j : Fin N) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) ts) :
      farError ω f χ Kε b s (Φ s Z₀) j ≤ Ubad := by
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans hts.2⟩
    have hkernel (x : Pos) : ‖farKernelLong χ Kε b x‖ ≤ |Kfar| / b^2 :=
      ((hKfar f φ N Kε .score hS.toObs (by omega) s hsT).1 x).trans
        (div_le_div_of_nonneg_right (le_abs_self _) (sq_nonneg _))
    have hfieldB : ‖selfField ω f s (Φ s Z₀ j).1‖ ≤ Λ :=
      (hVB.field_le s ⟨by linarith [hs.1], by linarith [hsT.2]⟩ _).trans (le_abs_self _)
    have hh := pathsBootstrap_far_error_bound hNp (Φ s Z₀) ω f χ Kε b s j
      (div_nonneg (abs_nonneg _) (sq_nonneg _)) hkernel hfieldB
    refine hh.trans ?_
    dsimp [Ubad]
    rw [div_eq_mul_inv, hbInv, add_mul]
    exact add_le_add le_rfl (le_mul_of_one_le_right hΛ (Real.one_le_rpow hLl.le (by norm_num)))
  have hfar (a t : ℝ) (ha : 0 ≤ a) (hat : a ≤ t) (ht : t ≤ ts) (j : Fin N) :
      (∫ s in a..t, farError ω f χ Kε b s (Φ s Z₀) j) ≤ η := by
    have hh := pathsBootstrap_far_integral hS.sol hD.profile hS.kernel hΦ Z₀ b
      ha hat ht hd hUbad j (hFarPoint j)
    change _ ≤ (t-a)*d + Ubad * (volume Bad).toReal at hh
    refine hh.trans ?_
    calc
      _ ≤ T * d + Ubad * (max C' 0 * Real.exp (-(c' * (rangeOf β).Pcal N))) :=
        add_le_add (mul_le_mul_of_nonneg_right (by linarith [hts.2]) hd)
          (mul_le_mul_of_nonneg_left hbad' hUbad)
      _ = Dfar * L ^ (-(rangeOf β).eFar) +
          Efar * L ^ (25 : ℝ) * Real.exp (-(c' * (rangeOf β).Pcal N)) := by
        dsimp only [d, Ubad, Dfar, Efar]
        ring
      _ ≤ _ := hn₁ N (by omega)
  have hout' (j : Fin N) :
      (∫ s in (0 : ℝ)..ts, ∑ k ∈ Finset.univ.filter (fun k => ¬ (initialGraph Z₀ ρ).Reachable j k),
        pathsBootstrapAbsNear χ Kε b (Φ s Z₀) j k) ≤ η := by
    let D := Finset.univ.filter (fun k => ¬ (initialGraph Z₀ ρ).Reachable j k)
    have hD₀ : j ∉ D := by
      intro hj
      exact ((Finset.mem_filter.mp hj).2) (by rfl)
    have he : D.erase j = D := Finset.erase_eq_of_notMem hD₀
    have hh := hout j
    change (∫ s in (0 : ℝ)..ts, ∑ k ∈ D.erase j, pathsBootstrapAbsNear χ Kε b (Φ s Z₀) j k) ≤
      L ^ (-(deltaPath / 8)) * η at hh
    rw [he] at hh
    exact hh.trans (mul_le_of_le_one_left hη.le
      (Real.rpow_le_one_of_one_le_of_nonpos hLl.le (by norm_num [deltaPath])))
  let err (i : Fin N) (s : ℝ) := phaseDist (Φ s Z₀ i) (φ s 0 (Z₀ i))
  have hem : (Finset.univ : Finset (Fin N)).Nonempty :=
    ⟨⟨0, hNp⟩, Finset.mem_univ _⟩
  let g (s : ℝ) := Finset.univ.sup' hem (fun i : Fin N => err i s)
  have hcont (i : Fin N) : Continuous (err i) := by
    have h₁ : Continuous (fun s => Φ s Z₀ i) :=
      continuous_iff_continuousAt.2 (fun s => (hasDerivAt_pi.mp (hΦ.deriv Z₀ s) i).continuousAt)
    have h₂ : Continuous (fun s => φ s 0 (Z₀ i)) :=
      continuous_iff_continuousAt.2 (fun s => (hS.char.deriv 0 (Z₀ i) s).continuousAt)
    unfold err phaseDist
    exact ((continuous_fst.comp h₁).sub (continuous_fst.comp h₂)).norm.add
      (((continuous_snd.comp h₁).sub (continuous_snd.comp h₂)).norm)
  have hg : Continuous g := Continuous.finset_sup'_apply hem (fun i _ => hcont i)
  have hlg (i : Fin N) (s : ℝ) : err i s ≤ g s := Finset.le_sup' (fun j => err j s) (Finset.mem_univ _)
  have hg0 : g 0 ≤ (A₀ * η) / 2 := by
    apply Finset.sup'_le
    intro i _
    simp only [err, hΦ.zero, hS.char.self, phaseDist, sub_self, norm_zero, add_zero]
    positivity
  have hboot :
      g ts ≤ (A₀ * η) * (2 : ℝ)^⌈T / Δ⌉₊ / 2 := by
    refine pathsBootstrap_doubling hΔ (mul_pos hA₀ hη) hts hg.continuousOn hg0 ?_
    intro k
    dsimp only
    intro hstart t ht hpref
    let a := min ((k : ℝ) * Δ) ts
    let b' := min (((k : ℝ) + 1) * Δ) ts
    let E := (A₀ * η) * (2 : ℝ)^k
    change g a ≤ E/2 at hstart
    change t ∈ Set.Icc a b' at ht
    change ∀ s ∈ Set.Icc a t, g s ≤ E at hpref
    change g t < E
    have hE : 0 < E := by dsimp [E]; positivity
    by_cases hk : k ≤ nT
    · have hEmin : A₀ * η ≤ E := le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))
      have hηE : η ≤ E := (le_mul_of_one_le_left hη.le hA₁).trans hEmin
      have ha : 0 ≤ a := le_min (by positivity) hts.1
      have htts : t ≤ ts := ht.2.trans (min_le_right _ _)
      have hwidth : t - a ≤ Δ := by
        by_cases hh : (k : ℝ)*Δ ≤ ts
        · have hh' := ht.2.trans (min_le_left _ _)
          dsimp [a]
          rw [min_eq_left hh]
          linarith only [hh']
        · dsimp [a]
          rw [min_eq_right (le_of_not_ge hh)]
          linarith only [htts, hΔ.le]
      have hR : 128 * Lip * E ≤ ρ := by
        have hδ : 1 ≤ L ^ deltaPath := Real.one_le_rpow hLl.le (by norm_num [deltaPath])
        calc
          _ ≤ 128 * Lip * ((A₀ * η) * (2 : ℝ)^nT) := by
            dsimp only [E]
            exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hk) (by positivity)) (by positivity)
          _ = (128 * Lip * (A₀ * (2 : ℝ)^nT)) * η := by ring
          _ ≤ (128 * Lip * (A₀ * (2 : ℝ)^nT)) * (L ^ deltaPath * η) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hη.le hδ) (by positivity)
          _ ≤ _ := hn₂ N (by omega)
      change Finset.univ.sup' hem (fun i => err i t) < E
      rw [Finset.sup'_lt_iff]
      intro i _
      have hh := pathsBootstrap_local_step pd Z₀ hS.sol hω hS.char hΦ hD.profile hΛ hL hK0 hLip hfield
        (fun s hs j => (hlg j s).trans (hpref s hs)) ha ht.1 htts hts.2 hwidth hS.kernel hNp
        hb hbη hηE hR hcap hout' (hfar a t ha ht.1 htts) hGroup i ((hlg i a).trans hstart)
      change err i t ≤ E / 2 + K₀ * η + K₁ * (Δ * E) at hh
      have h₀ : K₀ * η ≤ E / 8 := by
        have hh₀ := mul_le_mul_of_nonneg_right (show 8 * K₀ ≤ A₀ by dsimp [A₀]; linarith) hη.le
        linarith only [hh₀, hEmin]
      have h₁ : K₁ * (Δ * E) = E / 8 := by dsimp [Δ]; field_simp [hK₁.ne']
      linarith only [hh, h₀, h₁, hE]
    · have hnk : nT ≤ k := by omega
      have hnT : T ≤ (nT : ℝ) * Δ := by
        exact (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
      have hclamp : a = ts := min_eq_right (hts.2.trans (hnT.trans
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hnk) hΔ.le)))
      have ht' : t = ts := le_antisymm (ht.2.trans (min_le_right _ _)) (by simpa only [hclamp] using ht.1)
      rw [hclamp] at hstart
      rw [ht']
      linarith only [hstart, hE]
  intro i
  exact (hlg i ts).trans (hboot.trans (by
    change A₀ * η * (2 : ℝ)^nT / 2 ≤ Cs / 2 * η
    dsimp [Cs]
    nlinarith only [show 0 ≤ A₀ * η * (2 : ℝ)^nT by positivity]))

end CoulombCutoff
