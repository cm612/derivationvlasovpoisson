module

public import ChaosF.Final.Proofs.ThfB
public import ChaosF.Final.Proofs.ThfC

/-! # Thermal data, part D: the main theorem for thermal data (prefix `thf_`, `thm_`).

`thf_main_thermal` is the conclusion of `main_thermal` (`MainConclusion ∧ TrajectoryConclusion` with one pair of constants),
from the work bound `ThcWork` and the class forms of the small and near estimates.  The two parts come with their own
constants (`thf_mainG`, `trt_main_ofG`); they are combined by taking the larger `C` and the smaller `c`, which is legitimate
because `C e^{-c p}` is increasing in `C` and in `-c`, and the events are monotone in `C`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- The bound `C e^{-c p}` is monotone: larger `C`, smaller `c`. -/
theorem thf_bound_mono {C₁ c₁ C c p : ℝ} (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hc : c ≤ c₁) (hp : 0 ≤ p) :
    C₁ * Real.exp (-c₁ * p) ≤ C * Real.exp (-c * p) := by
  have h1 : Real.exp (-c₁ * p) ≤ Real.exp (-c * p) :=
    Real.exp_le_exp.2 (by nlinarith [mul_le_mul_of_nonneg_right hc hp])
  calc C₁ * Real.exp (-c₁ * p) ≤ C₁ * Real.exp (-c * p) := mul_le_mul_of_nonneg_left h1 hC₁
    _ ≤ C * Real.exp (-c * p) := mul_le_mul_of_nonneg_right hC (Real.exp_nonneg _)

theorem thf_likScale_nonneg (N : ℕ) : 0 ≤ likelihoodScale N :=
  Real.rpow_nonneg (Nat.cast_nonneg N) _

/-- The likelihood bad set shrinks when `C` grows. -/
theorem thf_bad_anti {N : ℕ} (ζ : ℝ → ℝ) (β T C₁ C : ℝ) (f : ℝ → Phase → ℝ) (hC : C₁ ≤ C) :
    likelihoodBad (N := N) ζ β T C f ⊆ likelihoodBad (N := N) ζ β T C₁ f := by
  rintro Z ⟨t, ht, hlt⟩
  exact ⟨t, ht, lt_of_le_of_lt (mul_le_mul_of_nonneg_right hC (thf_likScale_nonneg N)) hlt⟩

/-- `MainConclusion` is monotone in the constants (larger `C`, smaller `c`). -/
theorem thf_main_mono {ζ : ℝ → ℝ} {β T C₁ c₁ C c : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (h : MainConclusion ζ β T C₁ c₁ f N) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hc : c ≤ c₁) :
    MainConclusion ζ β T C c f N := by
  obtain ⟨hD, hB, hK, hTV⟩ := h
  refine ⟨hD, ?_, ?_, ?_⟩
  · calc productLaw f 0 N (likelihoodBad ζ β T C f)
        ≤ productLaw f 0 N (likelihoodBad ζ β T C₁ f) := measure_mono (thf_bad_anti ζ β T C₁ C f hC)
      _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * likelihoodScale N)) := hB
      _ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
          ENNReal.ofReal_le_ofReal (thf_bound_mono hC₁ hC hc (thf_likScale_nonneg N))
  · intro t ht
    exact (hK t ht).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (thf_likScale_nonneg N)))
  · intro m hm₁ hm t ht
    exact (hTV m hm₁ hm t ht).trans (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

/-- `TrajectoryGood` is monotone in the constant `C`. -/
theorem thf_good_mono {N : ℕ} {ζ : ℝ → ℝ} {β T C₁ C : ℝ} {φ : ℝ → ℝ → Phase → Phase} {Z : Config N}
    (h : TrajectoryGood ζ β T C₁ φ Z) (hC : C₁ ≤ C) : TrajectoryGood ζ β T C φ Z := by
  obtain ⟨⟨s, hs1, hs2⟩, hr⟩ := h
  refine ⟨⟨s, hs1, hs2.trans (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg (Nat.cast_nonneg N) _))⟩, ?_⟩
  intro r hr0
  exact (hr r hr0).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC (by positivity)) (sq_nonneg _))

/-- `TrajectoryConclusion` is monotone in the constants (larger `C`, smaller `c`). -/
theorem thf_traj_mono {ζ : ℝ → ℝ} {β T pad C₁ c₁ C c : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    (h : TrajectoryConclusion ζ β T pad C₁ c₁ f N) (hC₁ : 0 ≤ C₁) (hC : C₁ ≤ C) (hc : c ≤ c₁) :
    TrajectoryConclusion ζ β T pad C c f N := by
  intro φ hφ
  calc productLaw f 0 N {Z : Config N | ¬ TrajectoryGood ζ β T C φ Z}
      ≤ productLaw f 0 N {Z : Config N | ¬ TrajectoryGood ζ β T C₁ φ Z} := by
        apply measure_mono
        intro Z hZ hG
        exact hZ (thf_good_mono hG hC)
    _ ≤ ENNReal.ofReal (C₁ * Real.exp (-c₁ * likelihoodScale N)) := h φ hφ
    _ ≤ ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) :=
        ENNReal.ofReal_le_ofReal (thf_bound_mono hC₁ hC hc (thf_likScale_nonneg N))

/-- **thf_main_thermal**: the conclusion of `main_thermal` (`MainConclusion` and `TrajectoryConclusion` with the same
constants) for thermal data, from the work bound `ThcWork` and the class forms of the small and near estimates. -/
theorem thf_main_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hW : ThcWork ζ γ T pad C₀ c₀)
    (hsmall : ∀ a : ℝ, 0 < a → gcl_SmallStmt ζ β T (ThermalData γ T pad C₀ c₀) a)
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T (ThermalData γ T pad C₀ c₀) a) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ N : ℕ, 2 ≤ N → MainConclusion ζ β T C c f N ∧ TrajectoryConclusion ζ β T pad C c f N := by
  have hC' : 0 < C₀ + |γ| := by linarith [abs_nonneg γ]
  have hCls : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f → BaseData T pad (C₀ + |γ|) c₀ f :=
    fun f hf => hf.toBaseData
  obtain ⟨C1, c1, hC1, hc1, hM⟩ := thf_mainG ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW
  obtain ⟨C2, c2, hC2, hc2, hTr⟩ :=
    trt_main_ofG ζ hζ β hβ T pad (C₀ + |γ|) c₀ hT hpad hC' hc (ThermalData γ T pad C₀ c₀) hCls
      (thf_stop ζ hζ γ T pad C₀ c₀ hγ hT hpad hC hc hW) hsmall hnear
  refine ⟨max C1 C2, min c1 c2, lt_of_lt_of_le hC1 (le_max_left _ _), lt_min hc1 hc2, fun f hf N hN => ⟨?_, ?_⟩⟩
  · exact thf_main_mono (hM f hf N hN) hC1.le (le_max_left _ _) (min_le_left _ _)
  · exact thf_traj_mono (hTr f hf N hN) hC2.le (le_max_right _ _) (min_le_right _ _)

end ChaosF.Proofs
