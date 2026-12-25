module

public import ChaosF.Final.Proofs.SmcL4

/-! # Part F, `main_smooth_core` by coupling: L5 (`smc_traj`, `smc_weak`): transfer of the two black boxes to `K`.

`main_trajectories` (Statement.lean:55) and `main_weak` (Extras.lean:185) are not imported (they lie behind `Final/Statement` and
`Final/Extras`); they enter as the explicit hypotheses `smc_MainTraj` and `smc_MainWeak`, copied verbatim for the core force
(`WeakTest` is replaced by a predicate `Wt`, to be instantiated by `WeakTest T pad K₀`). On `smc_G` the two flows agree on `[0,T]`
(`smc_flow_eq`), so the good events agree; the constants are monotone (`*_mono`). -/

@[expose] public section

namespace ChaosF

open MeasureTheory InformationTheory Set Filter
open scoped ENNReal ContDiff Topology

/-- The content of `main_trajectories` for the given data (core force). -/
def smc_MainTraj (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f →
    ∀ N : ℕ, 2 ≤ N → TrajectoryConclusion ζ β T pad C c f N

/-- The content of `main_weak` for the given data (core force, written with `General.WeakGood` at `coreForce`, which is
`WeakGood` by `rfl`); `Wt` is the admissibility predicate of the test functions (`WeakTest`). -/
def smc_MainWeak (ζ : ℝ → ℝ) (β T pad C₀ c₀ : ℝ) (Wt : (ℝ → Phase → ℝ) → Prop) : Prop :=
  ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ φ : ℝ → Phase → ℝ, Wt φ →
    ∀ N : ℕ, 2 ≤ N → (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood (coreForce ζ (coreRadius β N)) T C f φ Z₀} ≤
      ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N))

/-- Two tails with constants `C₁, C₂` add up to one tail with the doubled constant and the smaller exponent. -/
theorem smc_sum_tail (C₁ c₁ C₂ c₂ p : ℝ) (h1 : 0 ≤ C₁) (h2 : 0 ≤ C₂) (hp : 0 ≤ p) :
    ENNReal.ofReal (C₁ * Real.exp (-c₁ * p)) + ENNReal.ofReal (C₂ * Real.exp (-c₂ * p)) ≤
      ENNReal.ofReal (2 * (C₁ + C₂) * Real.exp (-min c₁ c₂ * p)) := by
  have hE : 0 ≤ Real.exp (-min c₁ c₂ * p) := (Real.exp_pos _).le
  have hA : ENNReal.ofReal (C₁ * Real.exp (-c₁ * p)) ≤ ENNReal.ofReal ((C₁ + C₂) * Real.exp (-min c₁ c₂ * p)) := by
    apply ENNReal.ofReal_le_ofReal
    have e : Real.exp (-c₁ * p) ≤ Real.exp (-min c₁ c₂ * p) := Real.exp_le_exp.2 (by nlinarith [min_le_left c₁ c₂])
    nlinarith
  have hB : ENNReal.ofReal (C₂ * Real.exp (-c₂ * p)) ≤ ENNReal.ofReal ((C₁ + C₂) * Real.exp (-min c₁ c₂ * p)) := by
    apply ENNReal.ofReal_le_ofReal
    have e : Real.exp (-c₂ * p) ≤ Real.exp (-min c₁ c₂ * p) := Real.exp_le_exp.2 (by nlinarith [min_le_right c₁ c₂])
    nlinarith
  refine (add_le_add hA hB).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

/-- The trajectory good event is monotone in its constant. -/
theorem smc_TG_mono {N : ℕ} (ζ : ℝ → ℝ) (β T : ℝ) (φ : ℝ → ℝ → Phase → Phase) {C C' : ℝ} (hC : 0 ≤ C) (h : C ≤ C')
    (Z : Config N) (hZ : TrajectoryGood ζ β T C φ Z) : TrajectoryGood ζ β T C' φ Z := by
  obtain ⟨⟨s, hs, hsum⟩, hr⟩ := hZ
  refine ⟨⟨s, hs, hsum.trans (mul_le_mul_of_nonneg_right h (by positivity))⟩, fun r hr0 => (hr r hr0).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (by positivity)) (by positivity)

/-- The coupling identifies the encounter pairs and the trajectory good events on `smc_G`. -/
theorem smc_TG_iff {N : ℕ} (K : Pos → Pos) (ζ : ℝ → ℝ) (β T C : ℝ) (φ : ℝ → ℝ → Phase → Phase) (Z : Config N)
    (hflow : ∀ t ∈ Icc 0 T, General.flow K t Z = particleFlow ζ β t Z) :
    General.TrajectoryGood K β T C φ Z ↔ TrajectoryGood ζ β T C φ Z := by
  have henc : ∀ r : ℝ, General.encounterPairs K T r Z = encounterPairs ζ β T r Z := by
    intro r
    unfold General.encounterPairs encounterPairs
    ext ij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, t, ht, h2⟩
      exact ⟨h1, t, ht, by rwa [hflow t ht] at h2⟩
    · rintro ⟨h1, t, ht, h2⟩
      exact ⟨h1, t, ht, by rwa [← hflow t ht] at h2⟩
  constructor
  · rintro ⟨⟨s, hs, hsum⟩, hr⟩
    refine ⟨⟨s, fun i t ht => ?_, hsum⟩, fun r hr0 => ?_⟩
    · rw [← hflow t ht]
      exact hs i t ht
    · have := hr r hr0
      rw [henc r] at this
      exact this
  · rintro ⟨⟨s, hs, hsum⟩, hr⟩
    refine ⟨⟨s, fun i t ht => ?_, hsum⟩, fun r hr0 => ?_⟩
    · rw [hflow t ht]
      exact hs i t ht
    · have := hr r hr0
      rw [← henc r] at this
      exact this

/-- The weak good event for two force fields which have the same flow on `[0,T]`. -/
theorem smc_genWeak_iff {N : ℕ} (K K' : Pos → Pos) (T C : ℝ) (f φ : ℝ → Phase → ℝ) (Z : Config N)
    (hEq : ∀ t ∈ Icc 0 T, General.flow K t Z = General.flow K' t Z) :
    General.WeakGood K T C f φ Z ↔ General.WeakGood K' T C f φ Z := by
  have hint : ∀ t ∈ Icc 0 T, ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (General.flow K u Z) =
      ∫ u in (0 : ℝ)..t, fluctuationPairing f u (linearisedGenerator f φ u) (General.flow K' u Z) := by
    intro t ht
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    rw [Set.uIcc_of_le ht.1] at hu
    show fluctuationPairing f u (linearisedGenerator f φ u) (General.flow K u Z) =
      fluctuationPairing f u (linearisedGenerator f φ u) (General.flow K' u Z)
    rw [hEq u ⟨hu.1, hu.2.trans ht.2⟩]
  unfold General.WeakGood
  constructor
  · intro h t ht
    have := h t ht
    rw [hEq t ht, hint t ht] at this
    exact this
  · intro h t ht
    have := h t ht
    rw [← hEq t ht, ← hint t ht] at this
    exact this

/-- The weak good event is monotone in its constant. -/
theorem smc_genWeak_mono {N : ℕ} {K : Pos → Pos} {T C C' : ℝ} {f φ : ℝ → Phase → ℝ} (Z : Config N) (h1 : C ≤ C')
    (h : General.WeakGood K T C f φ Z) : General.WeakGood K T C' f φ Z := by
  intro t ht
  refine (h t ht).trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h1
    (Real.rpow_nonneg (Nat.cast_nonneg N) _)) (Nat.cast_nonneg N))

/-- L5 (`smc_traj`): the trajectory conclusion for every smooth core `K`. -/
theorem smc_traj (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (hTr : smc_MainTraj ζ β T pad C₀ c₀) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ N : ℕ, 2 ≤ N →
      ∀ K : Pos → Pos, smc_Core ζ β C₁ N K → General.TrajectoryConclusion K β T pad C c f N := by
  obtain ⟨Cc, cc, hCc, hcc, hT'⟩ := hTr
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := smc_G_compl ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hMR
  refine ⟨2 * (Cc + CG), min cc cG, by positivity, lt_min hcc hcG, fun f hf N hN K hK φ hφ => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hcore := hT' f hf N hN φ hφ
  have hsub : {Z : Config N | ¬ General.TrajectoryGood K β T (2 * (Cc + CG)) φ Z} ⊆
      {Z : Config N | ¬ TrajectoryGood ζ β T Cc φ Z} ∪ (smc_G (N := N) ζ β T K)ᶜ := by
    intro Z hZ
    by_cases hG' : Z ∈ smc_G (N := N) ζ β T K
    · left
      intro hc'
      apply hZ
      refine (smc_TG_iff K ζ β T _ φ Z (fun t ht => smc_flow_eq ζ hζ β C₁ T N hN1 K hK Z hG' t ht)).2 ?_
      exact smc_TG_mono ζ β T φ hCc.le (by linarith) Z hc'
    · exact Or.inr hG'
  calc productLaw f 0 N {Z : Config N | ¬ General.TrajectoryGood K β T (2 * (Cc + CG)) φ Z}
      ≤ productLaw f 0 N ({Z : Config N | ¬ TrajectoryGood ζ β T Cc φ Z} ∪ (smc_G (N := N) ζ β T K)ᶜ) :=
        measure_mono hsub
    _ ≤ productLaw f 0 N {Z : Config N | ¬ TrajectoryGood ζ β T Cc φ Z} +
        productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cc * Real.exp (-cc * likelihoodScale N)) +
        ENNReal.ofReal (CG * Real.exp (-cG * likelihoodScale N)) := add_le_add hcore (hG f hf N hN K hK)
    _ ≤ _ := smc_sum_tail Cc cc CG cG (likelihoodScale N) hCc.le hCG.le hp

/-- L5 (`smc_weak`): the weak conclusion for every smooth core `K`, for every admissible test function (predicate `Wt`). -/
theorem smc_weak_gen (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad C₀ c₀ C₁ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hC₁ : 1 ≤ C₁)
    (hMR : smc_MainResult ζ β T pad C₀ c₀) (Wt : (ℝ → Phase → ℝ) → Prop) (hWk : smc_MainWeak ζ β T pad C₀ c₀ Wt) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ChaosData T pad C₀ c₀ f → ∀ φ : ℝ → Phase → ℝ, Wt φ →
      ∀ N : ℕ, 2 ≤ N → ∀ K : Pos → Pos, smc_Core ζ β C₁ N K →
      (productLaw f 0 N) {Z₀ : Config N | ¬ General.WeakGood K T C f φ Z₀} ≤
        ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  obtain ⟨Cw, cw, hCw, hcw, hW⟩ := hWk
  obtain ⟨CG, cG, hCG, hcG, hG⟩ := smc_G_compl ζ hζ β hβ T pad C₀ c₀ C₁ hT hpad hC hc hMR
  refine ⟨2 * (Cw + CG), min cw cG, by positivity, lt_min hcw hcG, fun f hf φ hφ N hN K hK => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hp : 0 ≤ likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hcore := hW f hf φ hφ N hN
  have hsub : {Z₀ : Config N | ¬ General.WeakGood K T (2 * (Cw + CG)) f φ Z₀} ⊆
      {Z₀ : Config N | ¬ General.WeakGood (coreForce ζ (coreRadius β N)) T Cw f φ Z₀} ∪ (smc_G (N := N) ζ β T K)ᶜ := by
    intro Z hZ
    by_cases hG' : Z ∈ smc_G (N := N) ζ β T K
    · left
      intro hc'
      apply hZ
      have hEq : ∀ t ∈ Icc 0 T, General.flow K t Z = General.flow (coreForce ζ (coreRadius β N)) t Z :=
        fun t ht => (smc_flow_eq ζ hζ β C₁ T N hN1 K hK Z hG' t ht)
      refine (smc_genWeak_iff K _ T _ f φ Z hEq).2 ?_
      exact smc_genWeak_mono Z (by linarith) hc'
    · exact Or.inr hG'
  calc productLaw f 0 N {Z₀ : Config N | ¬ General.WeakGood K T (2 * (Cw + CG)) f φ Z₀}
      ≤ productLaw f 0 N ({Z₀ : Config N | ¬ General.WeakGood (coreForce ζ (coreRadius β N)) T Cw f φ Z₀} ∪
          (smc_G (N := N) ζ β T K)ᶜ) := measure_mono hsub
    _ ≤ productLaw f 0 N {Z₀ : Config N | ¬ General.WeakGood (coreForce ζ (coreRadius β N)) T Cw f φ Z₀} +
        productLaw f 0 N (smc_G (N := N) ζ β T K)ᶜ := measure_union_le _ _
    _ ≤ ENNReal.ofReal (Cw * Real.exp (-cw * likelihoodScale N)) +
        ENNReal.ofReal (CG * Real.exp (-cG * likelihoodScale N)) := add_le_add hcore (hG f hf N hN K hK)
    _ ≤ _ := smc_sum_tail Cw cw CG cG (likelihoodScale N) hCw.le hCG.le hp

end ChaosF
