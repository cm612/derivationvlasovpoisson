module

public import VPFPChaos.Tracking.Interface.H3
public import VPFPChaos.Tracking.H3.ANorm
public import VPFPChaos.Hierarchy.InitialDens
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Function.AEEqOfLIntegral

/-!
# Auxiliary estimates for the `α = 0` initial bound of block H3

This module prepares the measure-theoretic and elementary pointwise ingredients used for the
special case `α = 0` of the H3 initial bound.  It proves that the mollified Newton potential
defect `g` is dominated by `|x|⁻¹`, that the retained inverse-distance stopping set is
measurable, that on it the interaction potential in `𝔥_k` is bounded by `M₀ k`, and that the
first `k` initial product marginal has the expected product density.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H3

open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The rescaled mollifier `φ_a` is nonnegative. -/
lemma trkH3_init0_phiA_nonneg (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 ≤ a) (x : Pos) : 0 ≤ Interface.trkH3_phiA φ a x := by
  unfold Interface.trkH3_phiA
  have hpow : 0 ≤ (a ^ 3)⁻¹ := inv_nonneg.mpr (pow_nonneg ha 3)
  exact mul_nonneg hpow (hφ.nonneg _)

/-- The two-fold mollifier `φ_a * φ_a` is nonnegative. -/
lemma trkH3_init0_phi2_nonneg (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 ≤ a) (y : Pos) : 0 ≤ Interface.trkH3_phi2 φ a y := by
  unfold Interface.trkH3_phi2
  refine integral_nonneg ?_
  intro z
  exact mul_nonneg (trkH3_init0_phiA_nonneg φ hφ ha _) (trkH3_init0_phiA_nonneg φ hφ ha _)

/-- The Newton potential defect `g` is at most `|x|⁻¹`. -/
lemma trkH3_init0_g_le_inv (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {a : ℝ} (ha : 0 ≤ a) (x : Pos) : Interface.trkH3_g φ a x ≤ ‖x‖⁻¹ := by
  unfold Interface.trkH3_g
  have hint : 0 ≤ ∫ y : Pos, ‖x - y‖⁻¹ * Interface.trkH3_phi2 φ a y := by
    refine integral_nonneg ?_
    intro y
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _))
      (trkH3_init0_phi2_nonneg φ hφ ha y)
  linarith

/-- `trkH3_invLen` is measurable. -/
lemma trkH3_init0_invLen_measurable :
    Measurable (Interface.trkH3_invLen : Pos → ℝ≥0∞) := by
  have hset : MeasurableSet {x : Pos | ‖x‖ = 0} := by
    have h : {x : Pos | ‖x‖ = 0} = ({0} : Set Pos) := by
      ext x
      simp [norm_eq_zero]
    rw [h]
    exact measurableSet_singleton (0 : Pos)
  have hcont : Measurable (fun x : Pos => ENNReal.ofReal ‖x‖⁻¹) := by
    exact ENNReal.measurable_ofReal.comp (continuous_norm.measurable.inv)
  classical
  have hfun : (Interface.trkH3_invLen : Pos → ℝ≥0∞) =
      fun x => if ‖x‖ = 0 then (⊤ : ℝ≥0∞) else ENNReal.ofReal ‖x‖⁻¹ := by
    funext x
    unfold Interface.trkH3_invLen
    split_ifs <;> rfl
  rw [hfun]
  exact Measurable.ite hset measurable_const hcont

/-- The retained initial inverse-distance restriction on `k` particles. -/
noncomputable def trkH3_init0_retainedOK (N : ℕ) (M0 : ℝ) {k : ℕ}
    (X : Fin k → Pos) : Prop :=
  ∀ i : Fin k, (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
    Interface.trkH3_invLen (X i - X j) ≤ ENNReal.ofReal M0

/-- The retained initial restriction is measurable. -/
lemma trkH3_init0_retainedOK_measurable (N : ℕ) (M0 : ℝ) (k : ℕ) :
    MeasurableSet {X : Fin k → Pos | trkH3_init0_retainedOK N M0 X} := by
  unfold trkH3_init0_retainedOK
  rw [show {X : Fin k → Pos | ∀ i : Fin k,
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        Interface.trkH3_invLen (X i - X j) ≤ ENNReal.ofReal M0} =
      ⋂ i : Fin k, {X : Fin k → Pos |
        (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          Interface.trkH3_invLen (X i - X j) ≤ ENNReal.ofReal M0} by
    ext X
    simp]
  refine MeasurableSet.iInter fun i => ?_
  have hmeas : Measurable (fun X : Fin k → Pos =>
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        Interface.trkH3_invLen (X i - X j)) := by
    refine measurable_const.mul (Finset.measurable_sum _ fun j _ => ?_)
    exact trkH3_init0_invLen_measurable.comp
      ((measurable_pi_apply i).sub (measurable_pi_apply j))
  exact measurableSet_le hmeas measurable_const

/-- The `toReal` of a finite `trkH3_invLen` is the inverse distance. -/
lemma trkH3_init0_invLen_toReal_of_ne_top {x : Pos}
    (hx : Interface.trkH3_invLen x ≠ ⊤) :
    (Interface.trkH3_invLen x).toReal = ‖x‖⁻¹ := by
  by_cases h : ‖x‖ = 0
  · exfalso
    apply hx
    unfold Interface.trkH3_invLen
    simp [h]
  · unfold Interface.trkH3_invLen
    rw [if_neg h]
    exact ENNReal.toReal_ofReal (inv_nonneg.mpr (norm_nonneg x))

/-- Pointwise real form of the retained inverse-distance restriction. -/
lemma trkH3_init0_real_row_le {N : ℕ} (hN : 2 ≤ N) {M0 : ℝ} (hM0 : 0 < M0) {k : ℕ}
    {X : Fin k → Pos} (hX : trkH3_init0_retainedOK N M0 X) (i : Fin k) :
    (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖X i - X j‖⁻¹ ≤ M0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hNne_enn : (N : ℝ≥0∞) ≠ 0 := by
    exact_mod_cast (by omega : N ≠ 0)
  have hNne_top : (N : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top N
  have hinv0 : (N : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hNne_top
  set S : ℝ≥0∞ := ∑ j ∈ Finset.univ.erase i,
    Interface.trkH3_invLen (X i - X j) with hSdef
  have hineq : (N : ℝ≥0∞)⁻¹ * S ≤ ENNReal.ofReal M0 := hX i
  have hA_ne_top : (N : ℝ≥0∞)⁻¹ * S ≠ ⊤ := by
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hineq
  have hS_ne_top : S ≠ ⊤ := by
    intro hS
    rw [hS, ENNReal.mul_top hinv0] at hA_ne_top
    exact hA_ne_top rfl
  have hterm_ne_top : ∀ j ∈ Finset.univ.erase i,
      Interface.trkH3_invLen (X i - X j) ≠ ⊤ := by
    intro j hj
    have hle : Interface.trkH3_invLen (X i - X j) ≤ S := by
      refine Finset.single_le_sum (s := Finset.univ.erase i)
        (f := fun l => Interface.trkH3_invLen (X i - X l))
        (fun _ _ => bot_le) hj
    exact ne_top_of_le_ne_top hS_ne_top hle
  have hSreal : S.toReal = ∑ j ∈ Finset.univ.erase i, ‖X i - X j‖⁻¹ := by
    rw [hSdef, ENNReal.toReal_sum hterm_ne_top]
    refine Finset.sum_congr rfl fun j hj => ?_
    exact trkH3_init0_invLen_toReal_of_ne_top (hterm_ne_top j hj)
  have hto : ((N : ℝ≥0∞)⁻¹ * S).toReal ≤ (ENNReal.ofReal M0).toReal :=
    (ENNReal.toReal_le_toReal hA_ne_top ENNReal.ofReal_ne_top).mpr hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    hSreal, ENNReal.toReal_ofReal hM0.le] at hto
  exact hto

/-- An initial restriction on `n` particles implies the retained restriction on the first `k`. -/
lemma trkH3_init0_retainedOK_of_initOK {N : ℕ} {M0 : ℝ} {n k : ℕ} (hk : k ≤ n)
    {X : Fin n → Pos} (hX : Interface.trkH3_initOK N M0 X) :
    trkH3_init0_retainedOK N M0 (fun i : Fin k => X (Fin.castLE hk i)) := by
  intro i
  simp only
  have hi := hX (Fin.castLE hk i)
  let s : Finset (Fin n) := (Finset.univ.erase i).image (Fin.castLE hk)
  have hinj : Set.InjOn (Fin.castLE hk : Fin k → Fin n) (↑(Finset.univ.erase i) : Set (Fin k)) := by
    intro a _ b _ hab
    exact Fin.castLE_injective hk hab
  have hsum_eq : ∑ j ∈ s, Interface.trkH3_invLen (X (Fin.castLE hk i) - X j) =
      ∑ j ∈ Finset.univ.erase i,
        Interface.trkH3_invLen (X (Fin.castLE hk i) - X (Fin.castLE hk j)) := by
    rw [Finset.sum_image (fun a _ b _ hab => Fin.castLE_injective hk hab)]
  have hsub : s ⊆ Finset.univ.erase (Fin.castLE hk i) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨j, hj, rfl⟩ := hx
    rw [Finset.mem_erase] at hj ⊢
    exact ⟨fun h => hj.1 (Fin.castLE_injective hk h), Finset.mem_univ _⟩
  have hle : ∑ j ∈ s, Interface.trkH3_invLen (X (Fin.castLE hk i) - X j) ≤
      ∑ j ∈ Finset.univ.erase (Fin.castLE hk i),
        Interface.trkH3_invLen (X (Fin.castLE hk i) - X j) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (by intro x _ _; positivity)
  have h1 : (N : ℝ≥0∞)⁻¹ *
      ∑ j ∈ s, Interface.trkH3_invLen (X (Fin.castLE hk i) - X j) ≤
      (N : ℝ≥0∞)⁻¹ * ∑ j ∈ Finset.univ.erase (Fin.castLE hk i),
        Interface.trkH3_invLen (X (Fin.castLE hk i) - X j) :=
    mul_le_mul_of_nonneg_left hle (by positivity)
  rw [← hsum_eq]
  exact h1.trans hi

/-- On the retained set, the interaction potential in `𝔥_k` is at most `2 M₀ k`. -/
lemma trkH3_init0_potential_le (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 2 ≤ N) {M0 : ℝ} (hM0 : 0 < M0) {k : ℕ}
    {z : Fin k → Phase}
    (hz : trkH3_init0_retainedOK N M0 (fun i => (z i).1)) :
    (2 / (N : ℝ)) * (∑ i : Fin k, ∑ j : Fin k,
      if i < j then Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) else 0)
      ≤ 2 * (k : ℝ) * M0 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have ha : 0 ≤ Interface.trkH3_a N := (trkH3_a_pos hN).le
  have hrow : ∀ i : Fin k,
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹ ≤ M0 :=
    fun i => trkH3_init0_real_row_le hN hM0 hz i
  have hrowN : ∀ i : Fin k,
      ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹ ≤ (N : ℝ) * M0 := by
    intro i
    have h := mul_le_mul_of_nonneg_left (hrow i) hNpos.le
    have hNinv : (N : ℝ) * (N : ℝ)⁻¹ = 1 := by field_simp
    calc ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹
        = (N : ℝ) * ((N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹) := by
            rw [← mul_assoc, hNinv, one_mul]
      _ ≤ (N : ℝ) * M0 := mul_le_mul_of_nonneg_left (hrow i) hNpos.le
  have hinner : ∀ i : Fin k,
      (∑ j : Fin k, if i < j then Interface.trkH3_g φ (Interface.trkH3_a N)
          ((z i).1 - (z j).1) else 0) ≤
        ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹ := by
    intro i
    let s : Finset (Fin k) := Finset.univ.filter (fun j => i < j)
    have hsum_if : (∑ j : Fin k, if i < j then Interface.trkH3_g φ (Interface.trkH3_a N)
          ((z i).1 - (z j).1) else 0) =
        ∑ j ∈ s, Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) := by
      simp [s, Finset.sum_filter]
    rw [hsum_if]
    have h1 : ∑ j ∈ s, Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) ≤
        ∑ j ∈ s, ‖(z i).1 - (z j).1‖⁻¹ := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact trkH3_init0_g_le_inv φ hφ ha ((z i).1 - (z j).1)
    have hsub : s ⊆ Finset.univ.erase i := by
      intro j hj
      rw [Finset.mem_filter] at hj
      rw [Finset.mem_erase]
      exact ⟨ne_of_gt hj.2, Finset.mem_univ _⟩
    have h2 : ∑ j ∈ s, ‖(z i).1 - (z j).1‖⁻¹ ≤
        ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹ :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (by intro j _ _; exact inv_nonneg.mpr (norm_nonneg _))
    exact h1.trans h2
  have hsum_le : (∑ i : Fin k, ∑ j : Fin k,
      if i < j then Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) else 0)
      ≤ ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹ :=
    Finset.sum_le_sum fun i _ => hinner i
  have hsum_leN : (∑ i : Fin k, ∑ j ∈ Finset.univ.erase i,
      ‖(z i).1 - (z j).1‖⁻¹) ≤ (k : ℝ) * ((N : ℝ) * M0) := by
    calc ∑ i : Fin k, ∑ j ∈ Finset.univ.erase i, ‖(z i).1 - (z j).1‖⁻¹
        ≤ ∑ i : Fin k, ((N : ℝ) * M0) := Finset.sum_le_sum fun i _ => hrowN i
      _ = (k : ℝ) * ((N : ℝ) * M0) := by simp
  have hsum_total : (∑ i : Fin k, ∑ j : Fin k,
      if i < j then Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) else 0)
      ≤ (k : ℝ) * ((N : ℝ) * M0) := hsum_le.trans hsum_leN
  calc (2 / (N : ℝ)) * (∑ i : Fin k, ∑ j : Fin k,
        if i < j then Interface.trkH3_g φ (Interface.trkH3_a N) ((z i).1 - (z j).1) else 0)
      ≤ (2 / (N : ℝ)) * ((k : ℝ) * ((N : ℝ) * M0)) :=
        mul_le_mul_of_nonneg_left hsum_total (by positivity)
    _ = 2 * (k : ℝ) * M0 := by
        field_simp [hNpos.ne']

/-- The weighted energy `𝔥_k` is bounded by kinetic energy plus `2 M₀ k` on the retained set. -/
lemma trkH3_init0_Hk_le (φ : Pos → ℝ) (hφ : Interface.trkH3_Mollifier φ)
    {N : ℕ} (hN : 2 ≤ N) {M0 : ℝ} (hM0 : 0 < M0) {k : ℕ}
    {z : Fin k → Phase}
    (hz : trkH3_init0_retainedOK N M0 (fun i => (z i).1)) :
    Interface.trkH3_Hk φ N k z ≤ (∑ i : Fin k, ‖(z i).2‖ ^ 2) + 2 * (k : ℝ) * M0 := by
  unfold Interface.trkH3_Hk
  have hpot := trkH3_init0_potential_le φ hφ hN hM0 hz
  linarith

/-- Product `lintegral` over a finite product of Lebesgue measures. -/
lemma trkH3_init0_lintegral_pi_prod (k : ℕ) (h : Fin k → Phase → ℝ≥0∞)
    (hh : ∀ i, Measurable (h i)) :
    (∫⁻ z : Fin k → Phase, (∏ i : Fin k, h i (z i))
        ∂(volume : Measure (Fin k → Phase)))
      = ∏ i : Fin k, ∫⁻ x : Phase, h i x ∂(volume : Measure Phase) := by
  induction k with
  | zero =>
      simp [volume_pi]
  | succ k ih =>
      rw [volume_pi]
      have hG : Measurable (fun z : Fin (k + 1) → Phase =>
          ∏ i : Fin (k + 1), h i (z i)) :=
        Finset.measurable_prod _ fun i _ =>
          (hh i).comp (measurable_pi_apply i)
      rw [VPFPChaos.Hierarchy.lintegral_pi_cons_phase (volume : Measure Phase) _ hG]
      have hinner : ∀ x0 : Phase,
          (∫⁻ w : Fin k → Phase,
              (∏ i : Fin (k + 1), h i ((Fin.cons x0 w : Fin (k + 1) → Phase) i))
              ∂(Measure.pi fun _ : Fin k => (volume : Measure Phase)))
            = h 0 x0 * ∏ i : Fin k,
                ∫⁻ x : Phase, h i.succ x ∂(volume : Measure Phase) := by
        intro x0
        have htail : Measurable (fun w : Fin k → Phase =>
            ∏ i : Fin k, h i.succ (w i)) :=
          Finset.measurable_prod _ fun i _ =>
            (hh i.succ).comp (measurable_pi_apply i)
        have hpt : (fun w : Fin k → Phase =>
            ∏ i : Fin (k + 1), h i ((Fin.cons x0 w : Fin (k + 1) → Phase) i)) =
            fun w => h 0 x0 * ∏ i : Fin k, h i.succ (w i) := by
          funext w
          rw [Fin.prod_univ_succ]
          simp [Fin.cons_zero, Fin.cons_succ]
        rw [hpt, lintegral_const_mul _ htail]
        have hih : (∫⁻ w : Fin k → Phase,
            (∏ i : Fin k, h i.succ (w i))
              ∂(Measure.pi fun _ : Fin k => (volume : Measure Phase)))
            = ∏ i : Fin k, ∫⁻ x : Phase, h i.succ x
                ∂(volume : Measure Phase) := by
          simpa [volume_pi] using ih (fun i => h i.succ) (fun i => hh i.succ)
        rw [hih]
      simp_rw [hinner]
      have h0m : Measurable (h 0) := hh 0
      rw [lintegral_mul_const _ h0m]
      rw [Fin.prod_univ_succ]

/-- The first `k` product of the initial probability measure has product density. -/
lemma trkH3_init0_pi_initialMeasure_eq (fIn : Phase → ℝ) (hfm : Measurable fIn)
    (hmass : ∫⁻ z : Phase, ENNReal.ofReal (fIn z) = 1) (k : ℕ) :
    (Measure.pi fun _ : Fin k => initialMeasure fIn) =
      (volume : Measure (Fin k → Phase)).withDensity
        (fun z => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) := by
  haveI : IsProbabilityMeasure (initialMeasure fIn) := by
    refine ⟨?_⟩
    unfold initialMeasure
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    exact hmass
  classical
  refine Measure.pi_eq (μ := fun _ : Fin k => initialMeasure fIn)
    (μ' := (volume : Measure (Fin k → Phase)).withDensity
      (fun z => ∏ i : Fin k, ENNReal.ofReal (fIn (z i)))) ?_
  intro s hs
  have hF : Measurable (fun z : Fin k → Phase =>
      ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) :=
    Finset.measurable_prod _ fun i _ =>
      (ENNReal.measurable_ofReal.comp hfm).comp (measurable_pi_apply i)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (fun z : Fin k → Phase =>
      (Set.univ.pi s).indicator (fun z => ∏ i : Fin k, ENNReal.ofReal (fIn (z i))) z)
      = fun z => ∏ i : Fin k,
          (s i).indicator (fun x : Phase => ENNReal.ofReal (fIn x)) (z i) := by
    funext z
    by_cases hz : z ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hz]
      symm
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Set.indicator_of_mem (hz i trivial)]
    · rw [Set.indicator_of_notMem hz]
      have hz' : ∃ i : Fin k, z i ∉ s i := by
        by_contra h
        apply hz
        intro i _
        by_contra hi
        exact h ⟨i, hi⟩
      obtain ⟨i0, hi0⟩ := hz'
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i0)
        (Set.indicator_of_notMem hi0 _)
  rw [← lintegral_indicator (MeasurableSet.univ_pi hs)]
  rw [hind]
  rw [trkH3_init0_lintegral_pi_prod k
    (fun i x => (s i).indicator (fun y : Phase => ENNReal.ofReal (fIn y)) x)
    (fun i => (ENNReal.measurable_ofReal.comp hfm).indicator (hs i))]
  have hrect : ∀ i : Fin k,
      (∫⁻ x : Phase, (s i).indicator (fun y : Phase => ENNReal.ofReal (fIn y)) x
        ∂(volume : Measure Phase)) =
      ∫⁻ x in s i, ENNReal.ofReal (fIn x) ∂(volume : Measure Phase) := by
    intro i
    exact lintegral_indicator (hs i) _
  simp_rw [hrect]
  refine Finset.prod_congr rfl fun i _ => ?_
  exact (withDensity_apply _ (hs i)).symm

/-- Monotonicity of Radon–Nikodym derivatives with respect to a fixed reference measure,
when the dominating measure is itself given by a density. -/
lemma trkH3_init0_rnDeriv_le_withDensity {α : Type*} [MeasurableSpace α]
    {μ0 : Measure α} [SigmaFinite μ0] {ν μ : Measure α} [IsFiniteMeasure ν]
    {F : α → ℝ≥0∞} (hF : Measurable F) (hμ : μ = μ0.withDensity F)
    (hνμ : ν ≤ μ) : ν.rnDeriv μ0 ≤ᵐ[μ0] F := by
  have hνμ' : ν ≤ μ0.withDensity F := by simpa [hμ] using hνμ
  have hνμ0 : ν ≪ μ0 :=
    (Measure.absolutelyContinuous_of_le hνμ').trans
      (MeasureTheory.withDensity_absolutelyContinuous μ0 F)
  have heq : μ0.withDensity (ν.rnDeriv μ0) = ν :=
    Measure.withDensity_rnDeriv_eq ν μ0 hνμ0
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite
    (Measure.measurable_rnDeriv ν μ0) ?_
  intro s hs hfinite
  have h1 : (∫⁻ x in s, ν.rnDeriv μ0 x ∂μ0) = ν s := by
    rw [← withDensity_apply _ hs, heq]
  have h2 : (∫⁻ x in s, F x ∂μ0) = (μ0.withDensity F) s :=
    (withDensity_apply _ hs).symm
  rw [h1, h2, ← hμ]
  exact hνμ s
