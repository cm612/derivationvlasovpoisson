module

public import ChaosF.Section7.Proofs.ArrDirectSum
public import ChaosF.Section7.Proofs.ArrRepeatFubini

/-! # Independent matrix factor at a boundary pair -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal

def arr_DFactor {n : ℕ} (N : ℕ) (μ : Measure Phase) (X : (Fin (n+2) → Phase) → ℝ)
    (M : ℝ) : Prop :=
  0 ≤ M ∧ ∀ t : ℝ, 0 < t → MeasurableSet {w | t ≤ X w} ∧
    (∀ w (ξ : Pos), t ≤ X w →
      t ≤ X (Function.update w 1 ((w 1).1 + scRf N • ξ,(w 1).2))) ∧
    ∀ V : Set (Fin 2 → Phase), MeasurableSet V →
      (N : ℝ≥0∞)^(n+2) * (Measure.pi fun _ : Fin (n+2) => μ)
        {w | ![w 0,w 1] ∈ V ∧ t ≤ X w} ≤
        ENNReal.ofReal (M/t) * ((N : ℝ≥0∞)^2 * (Measure.pi fun _ : Fin 2 => μ) V)

theorem arr_direct_one (N : ℕ) (μ : Measure Phase) :
    arr_DFactor N μ (n:=0) (fun _ => 1) 1 := by
  refine ⟨zero_le_one,fun t ht => ⟨measurableSet_le measurable_const measurable_const,
    fun _ _ h => h,?_⟩⟩
  intro V _
  by_cases h : t ≤ 1
  · have h₁ : 1 ≤ ENNReal.ofReal (1/t) := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal ((le_div_iff₀ ht).mpr (by simpa using h))
    refine le_trans ?_ (le_mul_of_one_le_left bot_le h₁)
    apply mul_le_mul_of_nonneg_left _ bot_le
    apply measure_mono
    intro w hw
    have he : (![w 0,w 1] : Fin 2 → Phase) = w := by
      funext i
      fin_cases i <;> rfl
    exact he ▸ hw.1
  · simp [h]

def arr_DHit {n N : ℕ} (F : Pred) (L : Restart N) (b : Bool) (κ : ℝ)
    (X : (Fin (n+2) → Phase) → ℝ) (p : arr_Scales)
    (e : Fin (n+2) → Fin N) (Z : Config N) : Prop :=
  Fine F L b Z (ypos F L b Z) κ p.1.1 (Icc L.I.b L.T') (e 0) (e 1) ∧
  spd F L b Z (e 0) (e 1) ∈ Icc p.1.2 (2*p.1.2) ∧
  L.I.pr F.E b (Z (e 0)) (Z (e 1)) ≤ p.2.1 ∧ p.2.2 ≤ X fun i => Z (e i)

end ChaosF.Proofs
