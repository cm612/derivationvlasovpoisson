module

public import VPFPChaos.Tracking.R2.R2Basic
public import VPFPChaos.Tracking.R2.R2Kernel
public import VPFPChaos.Tracking.Interface.H3

/-!
# Block R2: identification of the R2 stopping objects with the H4 stopping objects

Using the equality of the R1 and H4 mollified kernels from `R2Kernel`, this file
identifies `trkR2D`, `trkR2C`, `trkR2B`, `trkR2J`, `trkR2Bad`, `trkR2Tau` with
their H4 counterparts, and shows that on the R2 good event the H4 indicator
`trkH4_chi` equals one on `[0,T]`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.R2

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal BigOperators

open VPFPChaos.Tracking.Interface

/-- The R2 scale `a` equals the H4 scale `a`. -/
lemma trkR2_littleA_eq_trkH4_a (N : ℕ) : trkR1LittleA N = trkH4_a N := rfl

/-- The R2 stopping level `B` equals the H4 level `B`. -/
lemma trkR2B_eq_trkH4_B (b : ℝ) (N : ℕ) : trkR2B b N = trkH4_B b N := by
  unfold trkR2B trkH4_B
  rw [trkR2_littleA_eq_trkH4_a]
  congr 2

/-- The R2 spatial exponent `J` equals the H4 exponent `J`. -/
lemma trkR2J_eq_trkH4_J (m : ℝ) : trkR2J m = trkH4_J m := rfl

/-- The R2 initial restriction equals the H4 initial restriction. -/
lemma trkR2_initOK_eq_trkH4 (N : ℕ) (M0 : ℝ) (X : Fin N → Pos) :
    trkR2InitOK N M0 X = trkH4_initOK N M0 X := rfl

/-- Positivity of the R2 mollification scale for `N ≥ 1`. -/
lemma trkR2_littleA_pos {N : ℕ} (hN : 1 ≤ N) : 0 < trkR1LittleA N := by
  unfold trkR1LittleA
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hL : 0 < trkR1LogN N := by
    unfold trkR1LogN
    have harg : (1 : ℝ) < Real.exp 1 + (N : ℝ) := by
      have hE : (1 : ℝ) < Real.exp 1 := by
        simp
      have hN0 : (0 : ℝ) ≤ (N : ℝ) := by positivity
      linarith
    exact Real.log_pos harg
  have hnum : 0 < (trkR1LogN N) ^ 2 := by positivity
  have hfrac : 0 < (trkR1LogN N) ^ 2 / (N : ℝ) := div_pos hnum hNpos
  exact Real.rpow_pos_of_pos hfrac (1 / 3 : ℝ)

/-- The R2 stopped field `D_t` equals the H4 field `D_t`. -/
lemma trkR2D_eq_trkH4_D {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {E : ℝ → Pos → Pos} {Z : ℝ → Config N} {t : ℝ} {x : Pos} :
    trkR2D φ N E Z t x =
      trkH4_D φ (trkR1LittleA N) N E Z t x := by
  unfold trkR2D trkH4_D
  simp only [trkR2Ka_eq_trkH4Ka hφ (trkR2_littleA_pos hN)]

/-- The R2 stopped field evaluated at particle `i` equals the H4 field. -/
lemma trkR2C_eq_trkH4_c {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {N : ℕ} (hN : 1 ≤ N)
    {E : ℝ → Pos → Pos} {Z : ℝ → Config N} {t : ℝ} (i : Fin N) :
    trkR2C φ N E Z t i =
      trkH4_c φ (trkR1LittleA N) N E Z t i := by
  unfold trkR2C trkH4_c
  exact trkR2D_eq_trkH4_D hφ hN

/-- The R2 stopping predicate equals the H4 stopping predicate. -/
lemma trkR2Bad_eq_trkH4_bad {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {m : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {b : ℝ} {E : ℝ → Pos → Pos} {Z : ℝ → Config N} {t : ℝ} :
    trkR2Bad φ m N b E Z t ↔ trkH4_bad φ m N b E Z t := by
  unfold trkR2Bad trkH4_bad
  simp only [trkR2B_eq_trkH4_B, trkR2J_eq_trkH4_J,
    trkR2C_eq_trkH4_c hφ hN, trkR2_littleA_eq_trkH4_a]

/-- The R2 stopping time equals the H4 stopping time. -/
lemma trkR2Tau_eq_trkH4_tau {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {m : ℝ} {N : ℕ}
    (hN : 1 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos} {Z : ℝ → Config N} :
    trkR2Tau φ m N b M0 T E Z = trkH4_tau φ m N b M0 T E Z := by
  unfold trkR2Tau trkH4_tau
  simp only [trkR2_initOK_eq_trkH4, trkR2Bad_eq_trkH4_bad hφ hN]

/-- On the R2 good event, the H4 indicator `trkH4_chi` is one on `[0,T]`. -/
lemma trkR2_good_trkH4_chi_eq_one {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {m : ℝ}
    {N : ℕ} (hN : 1 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N}
    (hgood : trkR2Good φ m N b M0 T E Z ω) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    trkH4_chi φ m N b M0 T E (Z ω) t = 1 := by
  have htau := trkR2Tau_eq_trkH4_tau (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (Z := Z ω) hφ hN
  have hgood' : T < trkH4_tau φ m N b M0 T E (Z ω) := by
    rw [← htau]
    exact (trkR2_good_iff ω).mp hgood
  have hlt : t < trkH4_tau φ m N b M0 T E (Z ω) := by
    have htT : t ≤ T := ht.2
    linarith
  unfold trkH4_chi
  exact ite_eq_left hlt

/-- The R2 good event is equivalent to the H4 indicator at time `T` being one. -/
lemma trkR2_good_iff_trkH4_chi_T {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {m : ℝ}
    {N : ℕ} (hN : 1 ≤ N) {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {Z : Config N × Noise N → ℝ → Config N} {ω : Config N × Noise N} :
    trkR2Good φ m N b M0 T E Z ω ↔
      trkH4_chi φ m N b M0 T E (Z ω) T = 1 := by
  have htau := trkR2Tau_eq_trkH4_tau (φ := φ) (m := m) (N := N) (b := b) (M0 := M0)
    (T := T) (E := E) (Z := Z ω) hφ hN
  unfold trkH4_chi
  rw [← htau]
  constructor
  · intro hgood
    exact ite_eq_left hgood
  · intro h
    by_contra hgood
    rw [trkR2_good_iff] at hgood
    rw [ite_eq_right hgood] at h
    norm_num at h



/-- An R1 mollifier is an H4 mollifier. -/
lemma trkR2_isMollifier_to_H4 {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    trkH4_Mollifier φ where
  nonneg := hφ.2.1
  radial := hφ.2.2.2.2
  contDiff := hφ.1.of_le le_top
  support := by
    intro x hx
    by_contra h
    exact hx (hφ.2.2.2.1 x (by linarith [not_le.mp h]))
  integral := hφ.2.2.1

/-- An R1 mollifier is an H3 mollifier. -/
lemma trkR2_isMollifier_to_H3 {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) :
    trkH3_Mollifier φ where
  nonneg := hφ.2.1
  radial := hφ.2.2.2.2
  contDiff := hφ.1.of_le le_top
  support := by
    intro x hx
    by_contra h
    exact hx (hφ.2.2.2.1 x (by linarith [not_le.mp h]))
  integral := hφ.2.2.1

/-- The H4 and H3 mollified kernels coincide definitionally. -/
lemma trkR2_H4Ka_eq_H3Ka (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkH4_Ka φ a x = trkH3_Ka φ a x := rfl

/-- The R1 and H3 mollified kernels coincide. -/
lemma trkR2Ka_eq_trkH3Ka {φ : Pos → ℝ} (hφ : trkR1IsMollifier φ) {a : ℝ} (ha : 0 < a)
    (x : Pos) : trkR1Ka φ a x = trkH3_Ka φ a x := by
  rw [trkR2Ka_eq_trkH4Ka hφ ha x, trkR2_H4Ka_eq_H3Ka]

end VPFPChaos.Tracking.R2
