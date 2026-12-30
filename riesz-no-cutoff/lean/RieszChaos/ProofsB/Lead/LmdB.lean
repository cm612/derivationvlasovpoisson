module

public import RieszChaos.ProofsB.Lead.LmdA
public import RieszChaos.Setting.Measures

@[expose] public section
open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal
namespace RieszChaos.ProofsB

/-- Continuous-path extension: `lmdZ h g x = g (projIcc x)`. -/
noncomputable def lmdZ {T : ℝ} (h : 0 ≤ T) (g : Set.Icc (0:ℝ) T → ℝ) (x : ℝ) : ℝ :=
  g (Set.projIcc 0 T h x)

lemma lmdZ_cont {T : ℝ} (h : 0 ≤ T) (g : Set.Icc (0:ℝ) T → ℝ) (hg : Continuous g) :
    Continuous (lmdZ h g) :=
  hg.comp continuous_projIcc

lemma lmd_gp_mem {T : ℝ} (h : 0 ≤ T) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    lmdGp T k j ∈ Set.Icc (0:ℝ) T := by
  have hj' : (j : ℝ) ≤ 2 ^ k := by exact_mod_cast hj
  have hp : (0:ℝ) < 2 ^ k := pow_pos (by norm_num) k
  refine ⟨div_nonneg (mul_nonneg (Nat.cast_nonneg _) h) hp.le, ?_⟩
  unfold lmdGp
  rw [div_le_iff₀ hp]
  nlinarith

lemma lmdZ_grid {T : ℝ} (h : 0 ≤ T) (g : Set.Icc (0:ℝ) T → ℝ) {k j : ℕ} (hj : j ≤ 2 ^ k) :
    lmdZ h g (lmdGp T k j) = g ⟨lmdGp T k j, lmd_gp_mem h hj⟩ := by
  unfold lmdZ
  rw [Set.projIcc_of_mem h (lmd_gp_mem h hj)]

lemma lmdZ_self {T : ℝ} (h : 0 ≤ T) (g : Set.Icc (0:ℝ) T → ℝ) (t : Set.Icc (0:ℝ) T) :
    lmdZ h g (t : ℝ) = g t := by
  unfold lmdZ
  rw [Set.projIcc_of_mem h t.2]

/-- Markov's inequality in the form used for the fourth moment. -/
lemma lmd_markov {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {g : Ω → ℝ} (hg0 : ∀ ω, 0 ≤ g ω) (hint : Integrable g μ) {a : ℝ} (ha : 0 < a) :
    μ {ω | a ≤ g ω} ≤ ENNReal.ofReal ((∫ ω, g ω ∂μ) / a) := by
  have h := mul_meas_ge_le_integral_of_nonneg (μ := μ) (Filter.Eventually.of_forall hg0) hint a
  have hreal : μ.real {ω | a ≤ g ω} ≤ (∫ ω, g ω ∂μ) / a := by
    rw [le_div_iff₀ ha]; linarith [mul_comm a (μ.real {ω | a ≤ g ω})]
  calc μ {ω | a ≤ g ω} = ENNReal.ofReal (μ.real {ω | a ≤ g ω}) := by
        rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
    _ ≤ ENNReal.ofReal ((∫ ω, g ω ∂μ) / a) := ENNReal.ofReal_le_ofReal hreal

/-- Probability of a large fourth-moment increment. -/
lemma lmd_pair_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Δ : Ω → ℝ} (hint : Integrable (fun ω => (Δ ω) ^ 4) μ) {a c : ℝ} (ha : 0 < a)
    (hc : ∫ ω, (Δ ω) ^ 4 ∂μ ≤ c) :
    μ {ω | a < |Δ ω|} ≤ ENNReal.ofReal (c / a ^ 4) := by
  have hsub : {ω | a < |Δ ω|} ⊆ {ω | a ^ 4 ≤ (fun ω => (Δ ω) ^ 4) ω} := by
    intro ω hω
    have h1 : a ^ 4 ≤ |Δ ω| ^ 4 := pow_le_pow_left₀ ha.le (le_of_lt hω) 4
    have h2 : |Δ ω| ^ 4 = (Δ ω) ^ 4 := by
      rw [show (4:ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
    show a ^ 4 ≤ (Δ ω) ^ 4
    rw [← h2]; exact h1
  calc μ {ω | a < |Δ ω|} ≤ μ {ω | a ^ 4 ≤ (fun ω => (Δ ω) ^ 4) ω} := measure_mono hsub
    _ ≤ ENNReal.ofReal ((∫ ω, (Δ ω) ^ 4 ∂μ) / a ^ 4) :=
        lmd_markov (fun ω => by positivity) hint (pow_pos ha 4)
    _ ≤ ENNReal.ofReal (c / a ^ 4) :=
        ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right hc (by positivity))

/-- The level-`k` bad set: some adjacent dyadic increment exceeds `c k`. -/
def lmdLevel {Ω : Type*} {T : ℝ} (h : 0 ≤ T) (Y : Ω → Set.Icc (0:ℝ) T → ℝ) (c : ℕ → ℝ)
    (k : ℕ) : Set Ω :=
  ⋃ j ∈ Finset.range (2 ^ k),
    {ω | c k < |lmdZ h (Y ω) (lmdGp T k (j + 1)) - lmdZ h (Y ω) (lmdGp T k j)|}

lemma lmdLevel_meas {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : ℝ} (h : 0 ≤ T) (Y : Ω → Set.Icc (0:ℝ) T → ℝ) (c : ℕ → ℝ) {L : ℝ} (k : ℕ)
    (hc : 0 < c k)
    (hmom : ∀ j, j < 2 ^ k →
      Integrable (fun ω => (lmdZ h (Y ω) (lmdGp T k (j + 1)) - lmdZ h (Y ω) (lmdGp T k j)) ^ 4) μ ∧
      ∫ ω, (lmdZ h (Y ω) (lmdGp T k (j + 1)) - lmdZ h (Y ω) (lmdGp T k j)) ^ 4 ∂μ
        ≤ L * (T / 2 ^ k) ^ 2) :
    μ (lmdLevel h Y c k) ≤ ENNReal.ofReal (2 ^ k * (L * (T / 2 ^ k) ^ 2 / (c k) ^ 4)) := by
  unfold lmdLevel
  refine (measure_biUnion_finset_le _ _).trans ?_
  have hterm : ∀ j ∈ Finset.range (2 ^ k),
      μ {ω | c k < |lmdZ h (Y ω) (lmdGp T k (j + 1)) - lmdZ h (Y ω) (lmdGp T k j)|} ≤
        ENNReal.ofReal (L * (T / 2 ^ k) ^ 2 / (c k) ^ 4) := by
    intro j hj
    have hj' : j < 2 ^ k := Finset.mem_range.mp hj
    obtain ⟨hi, hm⟩ := hmom j hj'
    exact lmd_pair_meas hi hc hm
  refine (Finset.sum_le_sum hterm).trans ?_
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact le_of_eq (by norm_num)

end RieszChaos.ProofsB
