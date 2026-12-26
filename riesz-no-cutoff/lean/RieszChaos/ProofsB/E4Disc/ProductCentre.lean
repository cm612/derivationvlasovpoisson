module

public import RieszChaos.ProofsB.E4Disc.ProductBase

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators
namespace RieszChaos.ProofsB.E4Disc

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal NNReal BigOperators

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {X : Type*} [MeasurableSpace X]

lemma norm_finset_sum_sq_expand {ι : Type*} (s : Finset ι) (v : ι → Pos) :
    ‖∑ j ∈ s, v j‖ ^ 2 = ∑ j ∈ s, ∑ j' ∈ s, inner ℝ (v j) (v j') := by
  rw [← real_inner_self_eq_norm_sq]
  rw [sum_inner]
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_sum]

/-- **Weighted second moment identity for a centred sum.** -/
theorem weighted_centred_sum_sq_eq {N : ℕ} (hN : 3 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : X → X → Pos) (hA : Measurable (Function.uncurry A))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hA_bd : ∀ x y, ‖A x y‖ ≤ MA)
    (hcent : ∀ x, ∫ y, A x y ∂μ = 0)
    (h : X → X → ℝ) (hh : Measurable (Function.uncurry h))
    {Mh : ℝ} (hh_bd : ∀ x y, |h x y| ≤ Mh)
    {i k : Fin N} (hik : i ≠ k) :
    ∫ W : Fin N → X,
        ‖∑ j ∈ (Finset.univ.erase i).erase k, A (W i) (W j)‖ ^ 2 * h (W i) (W k)
        ∂(Measure.pi fun _ : Fin N => μ) =
      ((N : ℝ) - 2) *
        ∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ := by
  classical
  let ν : Measure (Fin N → X) := Measure.pi fun _ : Fin N => μ
  haveI hν : IsProbabilityMeasure ν := by infer_instance
  let S : Finset (Fin N) := (Finset.univ.erase i).erase k
  have hS_ne_i : ∀ j ∈ S, j ≠ i := by
    intro j hj
    exact Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
  have hS_ne_k : ∀ j ∈ S, j ≠ k := by
    intro j hj
    exact Finset.ne_of_mem_erase hj
  have hmeasA : ∀ a b : Fin N,
      Measurable (fun W : Fin N → X => A (W a) (W b)) := by
    intro a b
    have hp : Measurable (fun W : Fin N → X => (W a, W b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact hA.comp hp
  have hmeash : ∀ a b : Fin N,
      Measurable (fun W : Fin N → X => h (W a) (W b)) := by
    intro a b
    have hp : Measurable (fun W : Fin N → X => (W a, W b)) :=
      (measurable_pi_apply a).prodMk (measurable_pi_apply b)
    exact hh.comp hp
  have hinner_meas : ∀ j j' : Fin N,
      Measurable (fun W : Fin N → X =>
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k)) := by
    intro j j'
    exact (continuous_inner.measurable.comp
      ((hmeasA i j).prodMk (hmeasA i j'))).mul (hmeash i k)
  have hinner_bd : ∀ j j' : Fin N, ∀ W : Fin N → X,
      |inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k)| ≤ MA ^ 2 * |Mh| := by
    intro j j' W
    rw [abs_mul]
    have h1 : |inner ℝ (A (W i) (W j)) (A (W i) (W j'))| ≤ MA ^ 2 := by
      calc |inner ℝ (A (W i) (W j)) (A (W i) (W j'))|
          ≤ ‖A (W i) (W j)‖ * ‖A (W i) (W j')‖ := abs_real_inner_le_norm _ _
        _ ≤ MA * MA := mul_le_mul (hA_bd _ _) (hA_bd _ _) (norm_nonneg _) hMA0
        _ = MA ^ 2 := by ring
    exact mul_le_mul h1 ((hh_bd _ _).trans (le_abs_self Mh)) (abs_nonneg _) (sq_nonneg MA)
  have hint_term : ∀ j j' : Fin N,
      Integrable (fun W : Fin N → X =>
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k)) ν := by
    intro j j'
    exact integrable_bdd_prob (hinner_meas j j') (hinner_bd j j')
  have hexp : ∀ W : Fin N → X,
      ‖∑ j ∈ S, A (W i) (W j)‖ ^ 2 * h (W i) (W k) =
        ∑ j ∈ S, ∑ j' ∈ S,
          inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) := by
    intro W
    rw [norm_finset_sum_sq_expand S (fun j => A (W i) (W j))]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
  have hoff : ∀ j ∈ S, ∀ j' ∈ S, j ≠ j' →
      ∫ W : Fin N → X,
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) ∂ν = 0 := by
    intro j hj j' hj' hjj'
    have hji : j ≠ i := hS_ne_i j hj
    have hjk : j ≠ k := hS_ne_k j hj
    refine inda_pi_integral_zero μ j (hinner_meas j j') (hint_term j j') ?_
    intro W
    have e1 : ∀ y : X,
        inner ℝ (A (Function.update W j y i) (Function.update W j y j))
            (A (Function.update W j y i) (Function.update W j y j')) *
          h (Function.update W j y i) (Function.update W j y k) =
        inner ℝ (A (W i) y) (A (W i) (W j')) * h (W i) (W k) := by
      intro y
      simp only [Function.update_of_ne hji.symm, Function.update_self,
        Function.update_of_ne (Ne.symm hjj'), Function.update_of_ne hjk.symm]
    simp only [e1]
    have hslice_int : Integrable (fun y : X => A (W i) y) μ := by
      have hm : Measurable (fun y : X => A (W i) y) := by
        have hp : Measurable (fun y : X => ((W i, y) : X × X)) :=
          measurable_const.prodMk measurable_id
        exact hA.comp hp
      exact integrable_pos_bdd hm (fun y => hA_bd _ _)
    have hinner_int : ∫ y : X, inner ℝ (A (W i) y) (A (W i) (W j')) ∂μ =
        inner ℝ (∫ y : X, A (W i) y ∂μ) (A (W i) (W j')) := by
      have hconj : ∀ y : X, inner ℝ (A (W i) y) (A (W i) (W j')) =
          inner ℝ (A (W i) (W j')) (A (W i) y) := fun y => real_inner_comm _ _
      simp_rw [hconj]
      rw [integral_inner hslice_int (A (W i) (W j')), real_inner_comm]
    rw [integral_mul_const, hinner_int, hcent (W i), inner_zero_left, zero_mul]
  have hdiag : ∀ j ∈ S,
      ∫ W : Fin N → X,
        inner ℝ (A (W i) (W j)) (A (W i) (W j)) * h (W i) (W k) ∂ν =
      ∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ := by
    intro j hj
    have hji : j ≠ i := hS_ne_i j hj
    have hjk : j ≠ k := hS_ne_k j hj
    let g : Fin 3 → Fin N := ![i, j, k]
    have hg : Function.Injective g := by
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp [g] at hab ⊢
      all_goals first
        | exact hji hab
        | exact hji hab.symm
        | exact hjk hab
        | exact hjk hab.symm
        | exact hik hab
        | exact hik hab.symm
    let F3 : (Fin 3 → X) → ℝ := fun x =>
      inner ℝ (A (x 0) (x 1)) (A (x 0) (x 1)) * h (x 0) (x 2)
    have hF3m : Measurable F3 := by
      have h1 : Measurable (fun x : Fin 3 → X => A (x 0) (x 1)) := by
        have hp : Measurable (fun x : Fin 3 → X => ((x 0, x 1) : X × X)) :=
          (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
        exact hA.comp hp
      have h3 : Measurable (fun x : Fin 3 → X => h (x 0) (x 2)) := by
        have hp : Measurable (fun x : Fin 3 → X => ((x 0, x 2) : X × X)) :=
          (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
        exact hh.comp hp
      exact (continuous_inner.measurable.comp (h1.prodMk h1)).mul h3
    have hfun : (fun W : Fin N → X =>
        inner ℝ (A (W i) (W j)) (A (W i) (W j)) * h (W i) (W k)) =
        fun W : Fin N → X => F3 (fun t : Fin 3 => W (g t)) := by
      funext W
      simp [F3, g]
    rw [hfun, inda_integral_marginal μ g hg F3 hF3m]
    have hF3eq : F3 = fun x : Fin 3 → X =>
        inner ℝ (A (x 0) (x 1)) (A (x 0) (x 1)) * h (x 0) (x 2) := rfl
    rw [hF3eq,
      inda_three_integral μ (fun a b c => inner ℝ (A a b) (A a b) * h a c)]
    have hnorm : ∀ a b c : X,
        inner ℝ (A a b) (A a b) * h a c = ‖A a b‖ ^ 2 * h a c := by
      intro a b c
      rw [real_inner_self_eq_norm_sq]
    simp_rw [hnorm]
    have hint_prod : Integrable
        (fun p : X × (X × X) => ‖A p.1 p.2.1‖ ^ 2 * h p.1 p.2.2)
        (μ.prod (μ.prod μ)) := by
      have hm : Measurable
          (fun p : X × (X × X) => ‖A p.1 p.2.1‖ ^ 2 * h p.1 p.2.2) := by
        have hp1 : Measurable (fun p : X × (X × X) => ((p.1, p.2.1) : X × X)) :=
          measurable_fst.prodMk (measurable_fst.comp measurable_snd)
        have hp2 : Measurable (fun p : X × (X × X) => ((p.1, p.2.2) : X × X)) :=
          measurable_fst.prodMk (measurable_snd.comp measurable_snd)
        have h1 : Measurable (fun p : X × (X × X) => A p.1 p.2.1) := hA.comp hp1
        have h2 : Measurable (fun p : X × (X × X) => h p.1 p.2.2) := hh.comp hp2
        exact ((h1.norm).pow_const 2).mul h2
      refine integrable_bdd_prob hm (C := MA ^ 2 * |Mh|) (fun p => ?_)
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have h1 : ‖A p.1 p.2.1‖ ^ 2 ≤ MA ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hA_bd _ _) 2
      exact mul_le_mul h1 ((hh_bd _ _).trans (le_abs_self Mh)) (abs_nonneg _) (sq_nonneg MA)
    rw [integral_prod _ hint_prod]
    congr 1
    funext x
    rw [integral_prod_mul (fun y : X => ‖A x y‖ ^ 2) (fun z : X => h x z)]
  -- assemble
  have hexp_int : ∫ W : Fin N → X,
        ‖∑ j ∈ S, A (W i) (W j)‖ ^ 2 * h (W i) (W k) ∂ν =
      ∑ j ∈ S, ∑ j' ∈ S, ∫ W : Fin N → X,
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) ∂ν := by
    rw [show (fun W : Fin N → X =>
        ‖∑ j ∈ S, A (W i) (W j)‖ ^ 2 * h (W i) (W k)) =
      fun W => ∑ j ∈ S, ∑ j' ∈ S,
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) from funext hexp]
    have h1 : ∀ j ∈ S, Integrable
        (fun W : Fin N → X => ∑ j' ∈ S,
          inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k)) ν :=
      fun j _ => integrable_finsetSum _ (fun j' _ => hint_term j j')
    rw [integral_finsetSum _ h1]
    apply Finset.sum_congr rfl
    intro j hj
    exact integral_finsetSum _ (fun j' _ => hint_term j j')
  rw [hexp_int]
  have hsum_diag : ∀ j ∈ S,
      (∑ j' ∈ S, ∫ W : Fin N → X,
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) ∂ν) =
      ∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, h x z ∂μ) ∂μ := by
    intro j hj
    rw [← Finset.add_sum_erase S _ hj]
    have hzero : (∑ j' ∈ S.erase j, ∫ W : Fin N → X,
        inner ℝ (A (W i) (W j)) (A (W i) (W j')) * h (W i) (W k) ∂ν) = 0 := by
      apply Finset.sum_eq_zero
      intro j' hj'
      exact hoff j hj j' (Finset.mem_of_mem_erase hj') (Finset.ne_of_mem_erase hj').symm
    rw [hzero, add_zero]
    exact hdiag j hj
  rw [Finset.sum_congr rfl hsum_diag]
  rw [Finset.sum_const, nsmul_eq_mul]
  have hcard : (S.card : ℝ) = (N : ℝ) - 2 := by
    have hk_mem : k ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hik, Finset.mem_univ k⟩
    have h1 : S.card = (Finset.univ.erase i).card - 1 :=
      Finset.card_erase_of_mem hk_mem
    have h2 : (Finset.univ.erase i).card = N - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    have h3 : N - 1 - 1 = N - 2 := by omega
    rw [h1, h2, h3]
    rw [Nat.cast_sub (by omega : 2 ≤ N)]
    norm_num
  rw [hcard]

/-- Unweighted second moment of the centred sum (`h ≡ 1`). -/
theorem centred_sum_sq_le {N : ℕ} (hN : 3 ≤ N)
    {μ : Measure X} [IsProbabilityMeasure μ]
    (A : X → X → Pos) (hA : Measurable (Function.uncurry A))
    {MA : ℝ} (hMA0 : 0 ≤ MA) (hA_bd : ∀ x y, ‖A x y‖ ≤ MA)
    (hcent : ∀ x, ∫ y, A x y ∂μ = 0)
    {i k : Fin N} (hik : i ≠ k) :
    ∫ W : Fin N → X,
        ‖∑ j ∈ (Finset.univ.erase i).erase k, A (W i) (W j)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) ≤
      (N : ℝ) * ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by
  have h1 := weighted_centred_sum_sq_eq (N := N) hN (μ := μ) A hA hMA0 hA_bd hcent
    (fun _ _ => (1 : ℝ)) measurable_const (Mh := 1) (fun _ _ => by norm_num) hik
  have hconst : (∫ W : Fin N → X,
        ‖∑ j ∈ (Finset.univ.erase i).erase k, A (W i) (W j)‖ ^ 2 * (1 : ℝ)
        ∂(Measure.pi fun _ : Fin N => μ)) =
      ∫ W : Fin N → X,
        ‖∑ j ∈ (Finset.univ.erase i).erase k, A (W i) (W j)‖ ^ 2
        ∂(Measure.pi fun _ : Fin N => μ) := by
    congr 1; funext W; rw [mul_one]
  rw [hconst] at h1
  rw [h1]
  have hN2 : (0 : ℝ) ≤ (N : ℝ) - 2 := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
    linarith
  have hint_le : (∫ x : X, (∫ y : X, ‖A x y‖ ^ 2 ∂μ) * (∫ z : X, (1 : ℝ) ∂μ) ∂μ) =
      ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ := by
    congr 1; funext x
    simp
  rw [hint_le]
  have hnonneg : 0 ≤ ∫ x : X, ∫ y : X, ‖A x y‖ ^ 2 ∂μ ∂μ :=
    integral_nonneg fun x => integral_nonneg fun y => sq_nonneg _
  nlinarith


end RieszChaos.ProofsB.E4Disc
