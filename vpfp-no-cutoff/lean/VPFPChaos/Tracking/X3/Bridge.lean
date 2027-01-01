module

public import VPFPChaos.Tracking.Interface.X3
public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.F1.Canonical
public import VPFPChaos.Tracking.F1.ScaledBasic
public import VPFPChaos.Tracking.X2.DstarQuantifiers

/-!
# X3 support: bridges between the X1, F1 and F3 definitions

The block X3 statements use their own copies `trkX1_*` of the F1 stopping data,
while the F3 stopping estimate is stated for `trkF1_*`.  This file identifies the
two copies, proves monotonicity of the stopping time in the initial threshold `M0`
and in the drift level `b`, and extracts the `eq:stop` estimate from `trkF3All`.

Main declarations: `trkX3_mollifier_toF1`, `trkX3_tau_eq_F1`,
`trkX3_tau_nonneg`, `trkX3_tau_le_T_add_one`, `trkX3_tau_mono_M0`,
`trkX3_tau_mono_b`, `trkX3_stop_bound_of_F3`, `trkX3_omega_measurable`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X3

open CoulombCutoff MeasureTheory Set Classical
open scoped NNReal ENNReal

/-- The X1 mollifier predicate is the F1 mollifier predicate. -/
theorem trkX3_mollifier_toF1 (φ : Pos → ℝ) (h : Interface.trkX1_Mollifier φ) :
    Interface.trkF1_Mollifier φ where
  nonneg := h.nonneg
  radial := h.radial
  contDiff := h.contDiff
  support := h.support
  integral := h.integral

/-- The X1 stopping time is the F1 stopping time. -/
theorem trkX3_tau_eq_F1 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) :
    Interface.trkX1_tau φ m N b M0 T E Z = Interface.trkF1_tau φ m N b M0 T E Z := by
  rfl

/-- `trkX1_initOK` is monotone in `M0`. -/
lemma trkX3_initOK_mono {N : ℕ} {M0 M0' : ℝ} (hMM : M0 ≤ M0') {n : ℕ} (X : Fin n → Pos)
    (h : Interface.trkX1_initOK N M0 X) : Interface.trkX1_initOK N M0' X := by
  intro i
  exact le_trans (h i) (ENNReal.ofReal_le_ofReal hMM)

/-- `trkX1_L N ≥ 1` for `N ≥ 0`. -/
lemma trkX3_L_ge_one (N : ℕ) : 1 ≤ Interface.trkX1_L N := by
  unfold Interface.trkX1_L
  have h1 : Real.exp 1 ≤ Real.exp 1 + (N : ℝ) := by
    have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    linarith [Real.exp_pos 1]
  have h2 := Real.log_le_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

/-- The X1 stopping time is nonnegative for `0 ≤ T`. -/
lemma trkX3_tau_nonneg (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (hT : 0 ≤ T) :
    0 ≤ Interface.trkX1_tau φ m N b M0 T E Z := by
  classical
  by_cases hOK : Interface.trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · rw [Interface.trkX1_tau]
    simp only [hOK, not_true, if_false]
    by_cases h2 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t}.Nonempty
    · simp only [dif_pos h2]
      exact Real.sInf_nonneg (fun t ht => ht.1)
    · simp only [dif_neg h2]
      linarith
  · rw [Interface.trkX1_tau]
    simp only [hOK, not_false_eq_true, if_true]
    exact le_rfl

/-- The X1 stopping time is at most `T + 1` whenever `0 ≤ T`. -/
lemma trkX3_tau_le_T_add_one (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (hT : 0 ≤ T) :
    Interface.trkX1_tau φ m N b M0 T E Z ≤ T + 1 := by
  classical
  by_cases hOK : Interface.trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · rw [Interface.trkX1_tau]
    simp only [hOK, not_true, if_false]
    by_cases h2 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t}.Nonempty
    · simp only [dif_pos h2]
      obtain ⟨t0, ht0⟩ := h2
      have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
          Interface.trkX1_bad φ m N b E Z t} := ⟨0, fun t ht => ht.1⟩
      have hle : sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
          Interface.trkX1_bad φ m N b E Z t} ≤ T :=
        le_trans (csInf_le hbdd ht0) ht0.2.1
      linarith
    · simp only [dif_neg h2]
      linarith
  · rw [Interface.trkX1_tau]
    simp only [hOK, not_false_eq_true, if_true]
    linarith

/-- The X1 stopping time is monotone in the initial threshold `M0` for `0 ≤ T`. -/
lemma trkX3_tau_mono_M0 (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b M0 M0' T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (hMM : M0 ≤ M0') (hT : 0 ≤ T) :
    Interface.trkX1_tau φ m N b M0 T E Z ≤ Interface.trkX1_tau φ m N b M0' T E Z := by
  classical
  by_cases hOK' : Interface.trkX1_initOK N M0' (fun i : Fin n => (Z 0 i).1)
  · by_cases hOK : Interface.trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
    · rw [Interface.trkX1_tau, Interface.trkX1_tau]
      simp only [hOK, hOK', not_true, if_false]
      exact le_rfl
    · rw [Interface.trkX1_tau, Interface.trkX1_tau]
      simp only [hOK, hOK', not_true, not_false_eq_true, if_false, if_true]
      by_cases h2 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t}.Nonempty
      · simp only [dif_pos h2]
        exact Real.sInf_nonneg (fun t ht => ht.1)
      · simp only [dif_neg h2]
        linarith
  · have hOK : ¬ Interface.trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1) :=
      fun h => hOK' (trkX3_initOK_mono hMM _ h)
    rw [Interface.trkX1_tau, Interface.trkX1_tau]
    simp only [hOK, hOK', not_false_eq_true, if_true]
    exact le_rfl

/-- `trkX1_B` is monotone in `b` for `0 ≤ b`. -/
lemma trkX3_B_mono {N : ℕ} {b b' : ℝ} (hbb : b ≤ b') :
    Interface.trkX1_B b N ≤ Interface.trkX1_B b' N := by
  unfold Interface.trkX1_B
  have hL : 0 ≤ (Interface.trkX1_L N) ^ (1 / 3 : ℝ) :=
    Real.rpow_nonneg (by linarith [trkX3_L_ge_one N]) _
  have hexp : Real.exp (b * (Interface.trkX1_L N) ^ (1 / 3 : ℝ)) ≤
      Real.exp (b' * (Interface.trkX1_L N) ^ (1 / 3 : ℝ)) := by
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hbb hL)
  have ha : 0 ≤ Interface.trkX1_a N := by
    unfold Interface.trkX1_a
    apply Real.rpow_nonneg
    have hLpos : 0 < Interface.trkX1_L N := by linarith [trkX3_L_ge_one N]
    positivity
  exact mul_le_mul_of_nonneg_left hexp ha

/-- The X1 stopping time is monotone in the drift level `b` for `0 ≤ T`. -/
lemma trkX3_tau_mono_b (φ : Pos → ℝ) (m : ℝ) (N : ℕ) (b b' M0 T : ℝ)
    (E : ℝ → Pos → Pos) {n : ℕ} (Z : ℝ → Config n) (hbb : b ≤ b') (hT : 0 ≤ T) :
    Interface.trkX1_tau φ m N b M0 T E Z ≤ Interface.trkX1_tau φ m N b' M0 T E Z := by
  classical
  have hB : Interface.trkX1_B b N ≤ Interface.trkX1_B b' N := trkX3_B_mono hbb
  have hbad : ∀ t, Interface.trkX1_bad φ m N b' E Z t → Interface.trkX1_bad φ m N b E Z t := by
    intro t ht
    unfold Interface.trkX1_bad at ht ⊢
    rcases ht with ⟨i, hi⟩ | hlast
    · exact Or.inl ⟨i, le_trans hB hi⟩
    · exact Or.inr hlast
  have hsub : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b' E Z t} ⊆
      {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t} := by
    intro t ht
    exact ⟨ht.1, ht.2.1, hbad t ht.2.2⟩
  by_cases hOK : Interface.trkX1_initOK N M0 (fun i : Fin n => (Z 0 i).1)
  · rw [Interface.trkX1_tau, Interface.trkX1_tau]
    simp only [hOK, not_true, if_false]
    by_cases h2 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b' E Z t}.Nonempty
    · have h1 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t}.Nonempty :=
        h2.imp hsub
      simp only [dif_pos h2, dif_pos h1]
      have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
          Interface.trkX1_bad φ m N b E Z t} := ⟨0, fun t ht => ht.1⟩
      exact csInf_le_csInf hbdd h2 hsub
    · simp only [dif_neg h2]
      by_cases h1 : {t : ℝ | 0 ≤ t ∧ t ≤ T ∧ Interface.trkX1_bad φ m N b E Z t}.Nonempty
      · simp only [dif_pos h1]
        obtain ⟨t0, ht0⟩ := h1
        have hbdd : BddBelow {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
            Interface.trkX1_bad φ m N b E Z t} := ⟨0, fun t ht => ht.1⟩
        have hle : sInf {t : ℝ | 0 ≤ t ∧ t ≤ T ∧
            Interface.trkX1_bad φ m N b E Z t} ≤ T :=
          le_trans (csInf_le hbdd ht0) ht0.2.1
        linarith
      · simp only [dif_neg h1]
        exact le_rfl
  · rw [Interface.trkX1_tau, Interface.trkX1_tau]
    simp only [hOK, not_false_eq_true, if_true]
    exact le_rfl

/-- A solution of the frozen `IsSol` is a solution of `trkF1_IsSolN` on `n = N` particles. -/
theorem trkX3_isSol_iff_isSolN {N : ℕ} {ν T : ℝ} {z0 : Config N} {w : Noise N}
    {Z : ℝ → Config N} :
    IsSol ν T z0 w Z ↔ Interface.trkF1_IsSolN N ν T z0 w Z := by
  constructor
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => by
      simpa [forceC, Interface.trkF1_forceN] using h.velocity t ht i⟩
  · intro h
    exact ⟨h.continuousOn, h.noCollision, h.position, fun t ht i => by
      simpa [forceC, Interface.trkF1_forceN] using h.velocity t ht i⟩

/-- **Extraction of `eq:stop` from `trkF3All`.**  The `F3` stopping estimate is stated
for `trkF1_tau` and `trkF1_IsSolN`; here it is transported to the X1 stopping time and
to the frozen `Solves` predicate, with the slope constraint `2 b + 1 < L0` restored by
raising `L0` (which only strengthens `InRange`). -/
theorem trkX3_stop_bound_of_F3 (hF3 : Interface.trkF3All) :
    ∀ (T C0 m κ : ℝ), 0 < T → 3 < m → 0 < κ →
      ∀ (φ : Pos → ℝ), Interface.trkX1_Mollifier φ →
        ∀ (CS : ℝ), 0 ≤ CS → ∀ (C₀' : ℝ), 0 < C₀' →
        ∃ M0 C b L0 : ℝ,
          0 < M0 ∧ 0 < C ∧ 0 < b ∧ 0 < L0 ∧ 2 * b + 1 < L0 ∧
            ∀ (N : ℕ) (ν : ℝ), 2 ≤ N → InRange L0 ν N →
              ∀ (fIn : Phase → ℝ) (W : Measure C(ℝ≥0, Pos)) (E : ℝ → Pos → Pos)
                (γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase),
                  Interface.trkP3_RefData T C0 m κ ν C₀' N fIn W E γ →
                  (∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T, ∀ x : Pos,
                    ‖E s x - E t x‖ ≤ CS * |s - t| ^ (1 / 4 : ℝ)) →
                ∀ Z : Config N × Noise N → ℝ → Config N,
                  Solves T ν fIn W Z →
                    (sampleLaw N fIn W) {ω | Interface.trkX1_tau φ m N b M0 T E (Z ω) ≤ T}
                      ≤ ENNReal.ofReal (C / (N : ℝ)) := by
  intro T C0 m κ hT hm hκ φ hφ
  obtain ⟨M0, hM0, hF3rest⟩ :=
    hF3 T C0 m κ hT hm hκ φ (trkX3_mollifier_toF1 φ hφ)
  intro CS hCS C₀' hC₀'
  obtain ⟨C, hC, _c, _hc, _CT, _hCT, b, hb, L0, hL0, hrest⟩ :=
    hF3rest CS hCS C₀' hC₀'
  let L0' : ℝ := max L0 (2 * b + 2)
  have hL0' : 0 < L0' := lt_of_lt_of_le hL0 (le_max_left _ _)
  have h2b : 2 * b + 1 < L0' := by
    have : 2 * b + 2 ≤ L0' := le_max_right _ _
    linarith
  refine ⟨M0, C, b, L0', hM0, hC, hb, hL0', h2b, ?_⟩
  intro N ν hN hRange fIn W E γ hData hTime Z hSol
  have hRange0 : InRange L0 ν N :=
    VPFPChaos.Tracking.X2.trkX2_InRange_mono (le_max_left L0 (2 * b + 2)) hRange
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hn : (N : ℝ) - (N : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) := by
    have hnonneg : 0 ≤ (N : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hNpos.le _
    linarith
  obtain ⟨_G, _hflow, hZall⟩ :=
    hrest N ν hN hRange0 fIn W E γ hData hTime N hn le_rfl
  have hIsSolN : ∀ᵐ ω ∂(sampleLaw N fIn W),
      Interface.trkF1_IsSolN N ν T ω.1 ω.2 (Z ω) :=
    hSol.mono fun ω hω => (trkX3_isSol_iff_isSolN).mp hω
  have hconj := hZall Z hIsSolN
  rcases hconj with ⟨_hM, _hdens, _hvol, _hiter, _hsurv, _hmod, hstop⟩
  have hset : {ω : Config N × Noise N |
      Interface.trkX1_tau φ m N b M0 T E (Z ω) ≤ T} =
      {ω : Config N × Noise N |
        Interface.trkF1_tau φ m N b M0 T E (Z ω) ≤ T} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    rw [trkX3_tau_eq_F1]
  rw [hset]
  exact hstop

/-- Measurability of the initial-close-pair variable `trkX2_omega`. -/
lemma trkX3_measurable_omega {N : ℕ} :
    Measurable (fun X : Fin N → Pos => Interface.trkX2_omega X) := by
  classical
  unfold Interface.trkX2_omega
  refine Measurable.max measurable_const ?_
  refine Measurable.iSup fun i => Measurable.iSup fun j => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    have hd : Measurable fun X : Fin N → Pos => Interface.trkX2_dist X i j := by
      unfold Interface.trkX2_dist
      exact (continuous_norm.comp
        ((continuous_apply i).sub (continuous_apply j))).measurable
    have hset : MeasurableSet {X : Fin N → Pos | Interface.trkX2_dist X i j = 0} :=
      hd (measurableSet_singleton 0)
    refine Measurable.ite hset measurable_const ?_
    have hdist : Measurable fun X : Fin N → Pos =>
        ((N : ℝ) * Interface.trkX2_dist X i j)⁻¹ :=
      (measurable_const.mul hd).inv
    exact ENNReal.measurable_ofReal.comp hdist
  · simp only [hij, if_false]
    exact measurable_const

end VPFPChaos.Tracking.X3
