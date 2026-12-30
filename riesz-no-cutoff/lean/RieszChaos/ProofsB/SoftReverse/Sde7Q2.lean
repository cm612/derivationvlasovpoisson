module

public import RieszChaos.ProofsB.SoftReverse.Sde7Q1

/-! # M6c: measurability and sup bounds of `A`, `PKA`, `C`, `E` on the product space (prefix `sde7_`) -/

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped InnerProductSpace RealInnerProductSpace ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.E4Inc

/-- Integral of a uniformly bounded function over a probability measure (any space). -/
lemma sde7_abs_int_gen {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {f : X → ℝ} {M : ℝ} (hf : ∀ x, |f x| ≤ M) : |∫ x, f x ∂μ| ≤ M :=
  abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg (ae_of_all _ fun x => abs_nonneg _)
    (integrable_const M) (ae_of_all _ hf)).trans (by simp))

/-- The map `Z ↦ (Z i, Z j)` on configurations is measurable. -/
lemma sde7_pair_meas {N : ℕ} (i j : Fin N) :
    Measurable (fun Z : Fin N → Phase => ((Z i, Z j) : Phase × Phase)) :=
  (measurable_pi_apply i).prodMk (measurable_pi_apply j)

/-- `indeA` is measurable on the product space for a measurable triple kernel. -/
lemma sde7_indeA_meas {ν : Measure Phase} [SFinite ν] {γ L : Phase → Phase → Pos} (N : ℕ)
    (hγm : Measurable (Function.uncurry γ)) (hLm : Measurable (Function.uncurry L)) :
    Measurable (fun z : Fin N → Phase => indeA (fun x y w => ⟪γ x y, L x w⟫_ℝ
      - ∫ x', ⟪γ x' y, L x' w⟫_ℝ ∂ν) N z) := by
  have hq := sde7_q_meas (ν := ν) hγm hLm
  have hG1 : Measurable (fun p : Phase × Phase × Phase => ⟪γ p.1 p.2.1, L p.1 p.2.2⟫_ℝ) :=
    (hγm.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).inner
      (hLm.comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hG2 : Measurable (fun p : Phase × Phase × Phase => ∫ x', ⟪γ x' p.2.1, L x' p.2.2⟫_ℝ ∂ν) :=
    hq.comp measurable_snd
  exact inde_meas_indeA (hG1.sub hG2)

/-- Sup bound for `indeA` (triple sum, prefactor `N⁻²`). -/
lemma sde7_indeA_bdd {X : Type*} {N : ℕ} (hN : 1 ≤ N) (g : X → X → X → ℝ) {M : ℝ}
    (hM : 0 ≤ M) (hg : ∀ x y w, |g x y w| ≤ M) (z : Fin N → X) :
    |indeA g N z| ≤ (N : ℝ) * M := by
  have hite : ∀ i j k : Fin N, |if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (z i) (z j) (z k) else 0| ≤ M := by
    intro i j k
    split_ifs
    · exact hg _ _ _
    · simp [hM]
  have hk : ∀ i j : Fin N, |∑ k : Fin N, (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (z i) (z j) (z k) else 0)|
      ≤ (N : ℝ) * M := fun i j => by
    refine (sde7_sum_le univ _ (M := M) (fun k => hite i j k)).trans ?_
    simp [Finset.card_univ, Fintype.card_fin]
  have hj : ∀ i : Fin N, |∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (z i) (z j) (z k) else 0)| ≤ (N : ℝ) * ((N : ℝ) * M) :=
    fun i => (sde7_sum_le univ _ (M := (N : ℝ) * M) (fun j => hk i j)).trans (by
      simp [Finset.card_univ, Fintype.card_fin])
  have hS : |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
      (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (z i) (z j) (z k) else 0)|
      ≤ (N : ℝ) * ((N : ℝ) * ((N : ℝ) * M)) :=
    (sde7_sum_le univ _ (M := (N : ℝ) * ((N : ℝ) * M)) hj).trans (by
      simp [Finset.card_univ, Fintype.card_fin])
  unfold indeA
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  calc ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        (if i ≠ j ∧ j ≠ k ∧ i ≠ k then g (z i) (z j) (z k) else 0)|
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ((N : ℝ) * ((N : ℝ) * M))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (N : ℝ) * M := by field_simp

/-- Sup bound for the pair average `pairKernelAverage`. -/
lemma sde7_pkA_bdd {N : ℕ} (hN : 1 ≤ N) (P : Phase → Phase → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hP : ∀ a b, |P a b| ≤ M) (Z : Fin N → Phase) :
    |pairKernelAverage P Z| ≤ (N : ℝ) * M := by
  have hite : ∀ i j : Fin N, |if i < j then P (Z i) (Z j) else 0| ≤ M := by
    intro i j
    split_ifs
    · exact hP _ _
    · simp [hM]
  have hj : ∀ i : Fin N, |∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)| ≤ (N : ℝ) * M :=
    fun i => (sde7_sum_le univ _ (M := M) (fun j => hite i j)).trans (by
      simp [Finset.card_univ, Fintype.card_fin])
  have hS : |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ (N : ℝ) * ((N : ℝ) * M) :=
    (sde7_sum_le univ _ (M := (N : ℝ) * M) hj).trans (by
      simp [Finset.card_univ, Fintype.card_fin])
  unfold pairKernelAverage
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ))⁻¹)]
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  calc ((N : ℝ))⁻¹ * |∑ i : Fin N, ∑ j : Fin N, (if i < j then P (Z i) (Z j) else 0)|
      ≤ ((N : ℝ))⁻¹ * ((N : ℝ) * ((N : ℝ) * M)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = (N : ℝ) * M := by field_simp

/-- Measurability of `pairKernelAverage P` on the product space. -/
lemma sde7_pkA_meas {N : ℕ} {P : Phase → Phase → ℝ}
    (hP : Measurable (fun p : Phase × Phase => P p.1 p.2)) :
    Measurable (fun Z : Fin N → Phase => pairKernelAverage P Z) := by
  have hterm : ∀ i j : Fin N, Measurable (fun Z : Fin N → Phase =>
      if i < j then P (Z i) (Z j) else 0) := by
    intro i j
    by_cases h : i < j
    · simp only [h, ite_true]
      exact hP.comp (sde7_pair_meas i j)
    · simp only [h, ite_false]
      exact measurable_const
  unfold pairKernelAverage
  exact Measurable.const_mul
    (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ => hterm i j) _

/-- Measurability of the centred pair average `sde6G`. -/
lemma sde7_C_meas {N : ℕ} {ν : Measure Phase} [IsProbabilityMeasure ν] {h : Phase → Phase → ℝ}
    (hh : Measurable (fun p : Phase × Phase => h p.1 p.2)) :
    Measurable (fun z : Fin N → Phase => sde6G N ν h z) := by
  unfold sde6G
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact Finset.measurable_sum _ fun j _ =>
    Measurable.sub (hh.comp (sde7_pair_meas i j)) measurable_const

/-- Sup bound for the centred pair average `sde6G`. -/
lemma sde7_C_bdd {N : ℕ} (hN : 1 ≤ N) {ν : Measure Phase} [IsProbabilityMeasure ν]
    {h : Phase → Phase → ℝ} {Mh : ℝ} (hMh : 0 ≤ Mh) (hh : ∀ x y, |h x y| ≤ Mh)
    (z : Fin N → Phase) : |sde6G N ν h z| ≤ 2 * Mh := by
  have hI : |∫ p : Phase × Phase, h p.1 p.2 ∂(ν.prod ν)| ≤ Mh :=
    sde7_abs_int_gen (μ := ν.prod ν) (fun p => hh p.1 p.2)
  have hf : ∀ i j : Fin N, |h (z i) (z j) - ∫ p : Phase × Phase, h p.1 p.2 ∂(ν.prod ν)| ≤ 2 * Mh :=
    fun i j => by
      have := abs_sub (h (z i) (z j)) (∫ p : Phase × Phase, h p.1 p.2 ∂(ν.prod ν))
      linarith [hh (z i) (z j), hI, abs_le.mp hI]
  unfold sde6G
  have hS := sde7_double_erase_le (fun i j => h (z i) (z j)
      - ∫ p : Phase × Phase, h p.1 p.2 ∂(ν.prod ν)) (by linarith) hf
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
  calc ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
        (h (z i) (z j) - ∫ p : Phase × Phase, h p.1 p.2 ∂(ν.prod ν))|
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ((N : ℝ) * (2 * Mh))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * Mh := by field_simp

/-- Measurability of the field term `z ↦ ((N)⁻¹)² ∑∑ ⟪γ(z_i,z_j), E(z_i)⟫`. -/
lemma sde7_E_form_meas {N : ℕ} {γ : Phase → Phase → Pos} {E : Phase → Pos}
    (hγm : Measurable (Function.uncurry γ)) (hE : Measurable E) :
    Measurable (fun z : Fin N → Phase => ((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ⟪γ (z i) (z j), E (z i)⟫_ℝ) := by
  have hh : Measurable (fun p : Phase × Phase => ⟪γ p.1 p.2, E p.1⟫_ℝ) :=
    (hγm).inner (hE.comp measurable_fst)
  refine Measurable.const_mul (Finset.measurable_sum _ fun i _ => ?_) _
  exact Finset.measurable_sum _ fun j _ =>
    hh.comp (sde7_pair_meas i j)

/-- Sup bound for the field term. -/
lemma sde7_E_form_bdd {N : ℕ} (hN : 1 ≤ N) {γ : Phase → Phase → Pos} {E : Phase → Pos}
    {Mg c₀ : ℝ} (hMg : 0 ≤ Mg) (hγb : ∀ x y, ‖γ x y‖ ≤ Mg) (hc : 0 ≤ c₀)
    (hE : ∀ x, ‖E x‖ ≤ c₀) (z : Fin N → Phase) :
    |((N : ℝ)⁻¹) ^ 2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.erase i,
      ⟪γ (z i) (z j), E (z i)⟫_ℝ| ≤ Mg * c₀ := by
  have hf : ∀ i j : Fin N, |⟪γ (z i) (z j), E (z i)⟫_ℝ| ≤ Mg * c₀ := fun i j => by
    refine (abs_real_inner_le_norm _ _).trans ?_
    exact mul_le_mul (hγb _ _) (hE _) (norm_nonneg _) hMg
  have hS := sde7_double_erase_le (fun i j => ⟪γ (z i) (z j), E (z i)⟫_ℝ) (by positivity) hf
  have hN0 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNp : (0 : ℝ) < N := by linarith
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((N : ℝ)⁻¹) ^ 2)]
  calc ((N : ℝ)⁻¹) ^ 2 * |∑ i : Fin N, ∑ j ∈ Finset.univ.erase i, ⟪γ (z i) (z j), E (z i)⟫_ℝ|
      ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ((N : ℝ) * (Mg * c₀))) :=
        mul_le_mul_of_nonneg_left hS (by positivity)
    _ = Mg * c₀ := by field_simp

end RieszChaos.ProofsB
