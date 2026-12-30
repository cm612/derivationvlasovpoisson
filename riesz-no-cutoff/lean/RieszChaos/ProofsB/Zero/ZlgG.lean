module

public import RieszChaos.ProofsB.Zero.ZlgSetup

/-! # Facts about the transported envelope `zlgG t z = g0 (Φ 0 t z)` (PLAN-ZERO Z3 (i)). -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace ENNReal

namespace RieszChaos

open RieszChaos.ProofsB
open RieszChaos.Proofs
open RepulsiveChaos.ExampleSplit

/-- The transported envelope `G_t = g0 ∘ Φ_{0,t}` with the fixed flow `zlgPhi`. -/
noncomputable def zlgG {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) (g0 : Phase → ℝ) (t : ℝ) (z : Phase) : ℝ :=
  g0 (zlgPhi hα h 0 t z)

theorem zlgG_pos {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) (t : ℝ) (z : Phase) :
    0 < zlgG hα h g0 t z :=
  hE.pos _

theorem zlgG_contDiff {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    ContDiff ℝ (⊤ : ℕ∞) (zlgG hα h g0 t) := by
  obtain ⟨-, hφflow⟩ := zlgPhi_spec hα h
  rw [contDiff_infty]
  intro n
  have hflow := (zlg_flow_bound hα h hφflow (j := n + 1) (Nat.le_add_left 1 n)).1 t ht
  have hg : ContDiff ℝ ((n + 1 : ℕ) : WithTop ℕ∞) g0 :=
    hE.smooth.of_le (by exact_mod_cast le_top)
  exact ((hg.comp hflow).of_le (by exact_mod_cast Nat.le_succ n))

/-- Measurability of `g0` (it is continuous). -/
theorem zlgG_measurable {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Measurable (zlgG hα h g0 t) := by
  have hc : Continuous g0 := hE.smooth.continuous
  have hφc : Continuous (fun z : Phase => zlgPhi hα h 0 t z) :=
    ((zlg_flow_bound hα h (zlgPhi_spec hα h).2 (j := 1) le_rfl).1 t ht).continuous
  exact hc.measurable.comp hφc.measurable

theorem zlgG_integral {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) {t : ℝ}
    (ht : t ∈ profileTimeInterval T) :
    Integrable (zlgG hα h g0 t) ∧ ∫ z, zlgG hα h g0 t z = 1 := by
  obtain ⟨-, hφflow⟩ := zlgPhi_spec hα h
  have hmp : MeasurePreserving (zlgPhi hα h 0 t) (volume : Measure Phase) volume :=
    RieszChaos.FlatM4.pr_flow_measurePreserving hα h hφflow 0 t
  have hm := hE.smooth.continuous.measurable
  have e : ∫⁻ z, ENNReal.ofReal (g0 (zlgPhi hα h 0 t z)) = ∫⁻ w, ENNReal.ofReal (g0 w) := by
    have := lintegral_map (μ := (volume : Measure Phase)) (ENNReal.measurable_ofReal.comp hm)
      hmp.measurable
    rw [hmp.map_eq] at this
    exact this.symm
  have hl : ∫⁻ z, ENNReal.ofReal (zlgG hα h g0 t z) = 1 := by
    show ∫⁻ z, ENNReal.ofReal (g0 (zlgPhi hα h 0 t z)) = 1
    rw [e, ← ofReal_integral_eq_lintegral_ofReal hE.integrable
      (Eventually.of_forall fun z => (hE.pos z).le), hE.mass]
    simp
  have hnn : 0 ≤ᵐ[volume] zlgG hα h g0 t :=
    Eventually.of_forall fun z => (zlgG_pos hα h hE t z).le
  have hint : Integrable (zlgG hα h g0 t) := by
    refine ⟨(zlgG_measurable hα h hE ht).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    rw [hl]
    exact ENNReal.one_lt_top
  refine ⟨hint, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae hnn (zlgG_measurable hα h hE ht).aestronglyMeasurable, hl]
  simp

/-- Domination `f t ≤ C G_t²` uniformly in `t ∈ [0,T+1]`. -/
theorem zlgG_dom {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z ≤ C * zlgG hα h g0 t z ^ 2 := by
  obtain ⟨-, hφflow⟩ := zlgPhi_spec hα h
  obtain ⟨C, hC⟩ := hE.dom
  refine ⟨max C 0, le_max_right _ _, fun t ht z => ?_⟩
  have hd := zfl_density_flow hα h (zlgPhi_spec hα h).1 hφflow ht z
  have hC' : f 0 (zlgPhi hα h 0 t z) ≤ max C 0 * g0 (zlgPhi hα h 0 t z) ^ 2 :=
    (hC _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  show f t z ≤ max C 0 * g0 (zlgPhi hα h 0 t z) ^ 2
  rw [hd]
  exact hC'

/-- Uniform bounds on all derivatives of `G_t` with the weight `G_t` (PLAN-ZERO Z3 (i)). -/
theorem zlgG_iter {α T : ℝ} {f : ℝ → Phase → ℝ} (hα : IsRieszExponent α)
    (h : FlatProfile α T f) {g0 : Phase → ℝ} (hE : ZlgEnvelope f g0) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (zlgG hα h g0 t) z‖ ≤ C * zlgG hα h g0 t z := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, zero_le_one, fun t _ z => ?_⟩
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (zlgG_pos hα h hE t z).le, one_mul]
  have hn1 : 1 ≤ n := hn
  obtain ⟨-, hφflow⟩ := zlgPhi_spec hα h
  have hCgex : ∀ k : ℕ, ∃ Ck : ℝ, 0 ≤ Ck ∧ ∀ w : Phase,
      ‖iteratedFDeriv ℝ k g0 w‖ ≤ Ck * g0 w := by
    intro k
    obtain ⟨C, hC⟩ := hE.logDeriv k
    exact ⟨max C 0, le_max_right _ _, fun w =>
      (hC w).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hE.pos w).le)⟩
  choose Cg hCg0 hCg using hCgex
  let Cmax : ℝ := ∑ k ∈ Finset.range (n + 1), Cg k
  have hCmax0 : 0 ≤ Cmax := Finset.sum_nonneg (fun k _ => hCg0 k)
  have hCle : ∀ k, k ≤ n → Cg k ≤ Cmax := by
    intro k hk
    exact Finset.single_le_sum (f := Cg) (fun k _ => hCg0 k)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))
  have hg : ContDiff ℝ (n : WithTop ℕ∞) g0 :=
    hE.smooth.of_le (by exact_mod_cast le_top)
  obtain ⟨hcdΦ, K, hK0, hK⟩ := zlg_flow_bound hα h hφflow (j := n) hn1
  let D : ℝ := K + 1
  have hD1 : 1 ≤ D := by
    dsimp [D]
    linarith
  refine ⟨(Nat.factorial n : ℝ) * Cmax * D ^ n, ?_, fun t ht z => ?_⟩
  · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCmax0) (pow_nonneg (by linarith) _)
  have hnn : 0 ≤ g0 (zlgPhi hα h 0 t z) := (hE.pos _).le
  have hCi : ∀ i : ℕ, 1 ≤ i → i ≤ n →
      ‖iteratedFDeriv ℝ i g0 (zlgPhi hα h 0 t z)‖ ≤ Cmax * g0 (zlgPhi hα h 0 t z) :=
    fun i hi hin => (hCg i (zlgPhi hα h 0 t z)).trans
      (mul_le_mul_of_nonneg_right (hCle i hin) hnn)
  have hDi : ∀ i : ℕ, 1 ≤ i → i ≤ n → ‖iteratedFDeriv ℝ i (fun w => zlgPhi hα h 0 t w) z‖ ≤ D ^ i :=
    fun i hi hin => (hK t ht z i hi hin).trans ((show K ≤ D by dsimp [D]; linarith).trans
      (le_self_pow₀ hD1 (by omega)))
  have hmain := zfl_faa_weighted (g := g0) (Φ := fun w => zlgPhi hα h 0 t w) (n := n) hg
    (hcdΦ t ht) z (C := Cmax * g0 (zlgPhi hα h 0 t z)) (D := D)
    (mul_nonneg hCmax0 hnn) hn1 hCi hDi
  show ‖iteratedFDeriv ℝ n (fun w => g0 (zlgPhi hα h 0 t w)) z‖ ≤
    (Nat.factorial n : ℝ) * Cmax * D ^ n * g0 (zlgPhi hα h 0 t z)
  calc ‖iteratedFDeriv ℝ n (fun w => g0 (zlgPhi hα h 0 t w)) z‖
      ≤ (Nat.factorial n : ℝ) * (Cmax * g0 (zlgPhi hα h 0 t z)) * D ^ n := hmain
    _ = (Nat.factorial n : ℝ) * Cmax * D ^ n * g0 (zlgPhi hα h 0 t z) := by ring

end RieszChaos
