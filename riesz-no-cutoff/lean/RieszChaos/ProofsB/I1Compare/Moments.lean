module

public import RieszChaos.ProofsB.I1Compare.Gaussian

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

attribute [local instance] Classical.propDecidable

open RieszChaos
open RieszChaos.ProofsB

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
variable {Ω : Type v} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {W : H → Ω → ℝ}
lemma Sfun_moments (m : ℕ) :
    ∀ ν : Fin m → ℝ,
      (∀ k : ℕ, 1 ≤ k → k ≤ 4 →
        Integrable (fun x : Fin m → ℝ => (Sfun ν x) ^ k) (unitGaussPi m)) ∧
      (∫ x : Fin m → ℝ, Sfun ν x ∂(unitGaussPi m)) = 0 ∧
      (∫ x : Fin m → ℝ, (Sfun ν x) ^ 2 ∂(unitGaussPi m)) =
        unitSecondChaosSecondMoment * ∑ i : Fin m, (ν i) ^ 2 ∧
      (∫ x : Fin m → ℝ, (Sfun ν x) ^ 4 ∂(unitGaussPi m)) ≤
        secondChaosFourthConst * (∑ i : Fin m, (ν i) ^ 2) ^ 2 := by
  induction m with
  | zero =>
      intro ν
      have hzero : ∀ x : Fin 0 → ℝ, Sfun ν x = 0 := by
        intro x
        simp [Sfun]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro k hk1 hk4
        have hfun : (fun x : Fin 0 → ℝ => (Sfun ν x) ^ k) = fun _ => (0 : ℝ) := by
          funext x
          rw [hzero x]
          exact zero_pow (by omega)
        rw [hfun]
        exact integrable_const 0
      · simp [Sfun]
      · simp [Sfun]
      · simp [Sfun]
  | succ m ih =>
      intro ν
      let νt : Fin m → ℝ := fun j => ν j.succ
      have hih := ih νt
      let a : ℝ → ℝ := fun x => ν 0 * Zfun x
      let b : (Fin m → ℝ) → ℝ := fun y => Sfun νt y
      have hsplit : ∀ z : ℝ × (Fin m → ℝ),
          Sfun ν ((piSplit m).symm z) = a z.1 + b z.2 := by
        intro z
        exact Sfun_piSplit_symm ν z
      have ha_pow : ∀ j : ℕ, Integrable (fun x : ℝ => (a x) ^ j)
          (gaussianReal 0 1) := by
        intro j
        rcases Nat.eq_zero_or_pos j with rfl | hj
        · have hfun : (fun x : ℝ => (a x) ^ 0) = fun _ => (1 : ℝ) := by
            funext x; rw [pow_zero]
          rw [hfun]
          exact integrable_const 1
        · have hfun : (fun x : ℝ => (a x) ^ j) =
              fun x => (ν 0) ^ j * (Zfun x) ^ j := by
            funext x
            simp only [a]
            rw [mul_pow]
          rw [hfun]
          exact (integrable_Zfun_pow j).const_mul _
      have hb_pow : ∀ j : ℕ, j ≤ 4 →
          Integrable (fun y : Fin m → ℝ => (b y) ^ j) (unitGaussPi m) := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · have hfun : (fun y : Fin m → ℝ => (b y) ^ 0) = fun _ => (1 : ℝ) := by
            funext y; rw [pow_zero]
          rw [hfun]
          exact integrable_const 1
        · exact hih.1 j (by omega) hj
      have ha1 : Integrable a (gaussianReal 0 1) := by simpa using ha_pow 1
      have ha2 : Integrable (fun x : ℝ => (a x) ^ 2) (gaussianReal 0 1) := ha_pow 2
      have ha3 : Integrable (fun x : ℝ => (a x) ^ 3) (gaussianReal 0 1) := ha_pow 3
      have ha4 : Integrable (fun x : ℝ => (a x) ^ 4) (gaussianReal 0 1) := ha_pow 4
      have hb1 : Integrable b (unitGaussPi m) := by
        simpa using hb_pow 1 (by norm_num)
      have hb2 : Integrable (fun y : Fin m → ℝ => (b y) ^ 2) (unitGaussPi m) :=
        hb_pow 2 (by norm_num)
      have hb3 : Integrable (fun y : Fin m → ℝ => (b y) ^ 3) (unitGaussPi m) :=
        hb_pow 3 (by norm_num)
      have hb4 : Integrable (fun y : Fin m → ℝ => (b y) ^ 4) (unitGaussPi m) :=
        hb_pow 4 le_rfl
      have hsplit_int : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          Integrable (fun z : ℝ × (Fin m → ℝ) => (a z.1 + b z.2) ^ k)
            ((gaussianReal 0 1).prod (unitGaussPi m)) := by
        intro k hk1 hk4
        have hterm_int : ∀ j ∈ Finset.range (k + 1),
            Integrable (fun z : ℝ × (Fin m → ℝ) =>
              ((Nat.choose k j : ℝ) * ((a z.1) ^ j * (b z.2) ^ (k - j))))
              ((gaussianReal 0 1).prod (unitGaussPi m)) := by
          intro j hj
          have hjle : j ≤ k := by
            rw [Finset.mem_range] at hj
            omega
          have hpair : Integrable (fun z : ℝ × (Fin m → ℝ) =>
              (a z.1) ^ j * (b z.2) ^ (k - j))
              ((gaussianReal 0 1).prod (unitGaussPi m)) :=
            Integrable.mul_prod (ha_pow j) (hb_pow (k - j) (by omega))
          exact hpair.const_mul _
        have hsum := integrable_finsetSum (Finset.range (k + 1)) hterm_int
        have hfun : (fun z : ℝ × (Fin m → ℝ) => (a z.1 + b z.2) ^ k) =
            fun z => ∑ j ∈ Finset.range (k + 1),
              (Nat.choose k j : ℝ) * ((a z.1) ^ j * (b z.2) ^ (k - j)) := by
          funext z
          rw [add_pow]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
        rwa [hfun]
      have hconv_int : ∀ k : ℕ, 1 ≤ k → k ≤ 4 →
          Integrable (fun x : Fin (m + 1) → ℝ => (Sfun ν x) ^ k)
            (unitGaussPi (m + 1)) := by
        intro k hk1 hk4
        have hg : Integrable
            (fun z : ℝ × (Fin m → ℝ) =>
              (Sfun ν ((piSplit m).symm z)) ^ k)
            ((gaussianReal 0 1).prod (unitGaussPi m)) := by
          have hfun : (fun z : ℝ × (Fin m → ℝ) =>
              (Sfun ν ((piSplit m).symm z)) ^ k) =
              fun z => (a z.1 + b z.2) ^ k := by
            funext z
            rw [hsplit z]
          rw [hfun]
          exact hsplit_int k hk1 hk4
        have hb := (integrable_piSplit_iff m
          (fun z : ℝ × (Fin m → ℝ) => (Sfun ν ((piSplit m).symm z)) ^ k)).2 hg
        have hfun2 : (fun x : Fin (m + 1) → ℝ =>
            (Sfun ν ((piSplit m).symm (piSplit m x))) ^ k) =
            fun x => (Sfun ν x) ^ k := by
          funext x
          simp
        rwa [hfun2] at hb
      have hconv_eq : ∀ k : ℕ,
          (∫ x : Fin (m + 1) → ℝ, (Sfun ν x) ^ k ∂(unitGaussPi (m + 1))) =
            ∫ z : ℝ × (Fin m → ℝ), (a z.1 + b z.2) ^ k
              ∂((gaussianReal 0 1).prod (unitGaussPi m)) := by
        intro k
        rw [integral_piSplit m (fun x => (Sfun ν x) ^ k)]
        refine integral_congr_ae ?_
        filter_upwards with z
        rw [hsplit z]
      have ha_int : ∀ j : ℕ,
          (∫ x : ℝ, (a x) ^ j ∂(gaussianReal 0 1)) =
            (ν 0) ^ j * ∫ x : ℝ, (Zfun x) ^ j ∂(gaussianReal 0 1) := by
        intro j
        have hfun : (fun x : ℝ => (a x) ^ j) =
            fun x => (ν 0) ^ j * (Zfun x) ^ j := by
          funext x
          simp only [a]
          rw [mul_pow]
        rw [hfun, integral_const_mul]
      have ha_mean : ∫ x : ℝ, a x ∂(gaussianReal 0 1) = 0 := by
        have h := ha_int 1
        simp only [pow_one] at h
        rw [integral_Zfun] at h
        simpa using h
      refine ⟨hconv_int, ?_, ?_, ?_⟩
      · -- mean zero
        have hpow1 : (fun x : Fin (m + 1) → ℝ => Sfun ν x) =
            fun x => (Sfun ν x) ^ 1 := by
          funext x; rw [pow_one]
        rw [hpow1, hconv_eq 1]
        have hfun : (fun z : ℝ × (Fin m → ℝ) => (a z.1 + b z.2) ^ 1) =
            fun z => a z.1 + b z.2 := by
          funext z; rw [pow_one]
        rw [hfun]
        have hint_a : Integrable (fun z : ℝ × (Fin m → ℝ) => a z.1)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_fst ha1
        have hint_b : Integrable (fun z : ℝ × (Fin m → ℝ) => b z.2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_snd hb1
        have hsum := integral_add (f := fun z : ℝ × (Fin m → ℝ) => a z.1)
          (g := fun z => b z.2) hint_a hint_b
        rw [hsum]
        have hTa : ∫ z : ℝ × (Fin m → ℝ), a z.1
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            ∫ x : ℝ, a x ∂(gaussianReal 0 1) := by
          simpa using integral_prod_fst (m := m) (fun x : ℝ => a x)
        have hTb : ∫ z : ℝ × (Fin m → ℝ), b z.2
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            ∫ y : Fin m → ℝ, b y ∂(unitGaussPi m) := by
          simpa using integral_prod_snd (m := m) (fun y : Fin m → ℝ => b y)
        rw [hTa, hTb, ha_mean, hih.2.1]
        simp
      · -- second moment
        rw [hconv_eq 2]
        have hint_a2 : Integrable (fun z : ℝ × (Fin m → ℝ) => (a z.1) ^ 2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_fst ha2
        have hint_b2 : Integrable (fun z : ℝ × (Fin m → ℝ) => (b z.2) ^ 2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_snd hb2
        have hint_ab : Integrable (fun z : ℝ × (Fin m → ℝ) => a z.1 * b z.2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          Integrable.mul_prod ha1 hb1
        have hfun : (fun z : ℝ × (Fin m → ℝ) => (a z.1 + b z.2) ^ 2) =
            fun z => (a z.1) ^ 2 + (2 : ℝ) * (a z.1 * b z.2) + (b z.2) ^ 2 := by
          funext z; ring
        rw [hfun]
        have hInt := integral_add3 hint_a2 (hint_ab.const_mul 2) hint_b2
        rw [show (∫ z : ℝ × (Fin m → ℝ),
            (a z.1) ^ 2 + (2 : ℝ) * (a z.1 * b z.2) + (b z.2) ^ 2
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) = _ from hInt]
        have hT1 : ∫ z : ℝ × (Fin m → ℝ), (a z.1) ^ 2
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            (ν 0) ^ 2 * unitSecondChaosSecondMoment := by
          have h := integral_prod_fst (m := m) (fun x : ℝ => (a x) ^ 2)
          rw [show (∫ z : ℝ × (Fin m → ℝ), (a z.1) ^ 2
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) =
              ∫ x : ℝ, (a x) ^ 2 ∂(gaussianReal 0 1) from by simpa using h]
          rw [ha_int 2, integral_Zfun_sq]
        have hT2 : ∫ z : ℝ × (Fin m → ℝ), (2 : ℝ) * (a z.1 * b z.2)
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) = 0 := by
          rw [show (∫ z : ℝ × (Fin m → ℝ), (2 : ℝ) * (a z.1 * b z.2)
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) =
              2 * ∫ z : ℝ × (Fin m → ℝ), a z.1 * b z.2
                ∂((gaussianReal 0 1).prod (unitGaussPi m)) from
            integral_const_mul 2 (fun z : ℝ × (Fin m → ℝ) => a z.1 * b z.2)]
          have hmul : ∫ z : ℝ × (Fin m → ℝ), a z.1 * b z.2
              ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
              (∫ x, a x ∂gaussianReal 0 1) * ∫ y, b y ∂unitGaussPi m :=
            integral_prod_mul a b
          rw [hmul, ha_mean, hih.2.1]
          ring
        have hT3 : ∫ z : ℝ × (Fin m → ℝ), (b z.2) ^ 2
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            unitSecondChaosSecondMoment * ∑ i : Fin m, (νt i) ^ 2 := by
          have h := integral_prod_snd (m := m) (fun y : Fin m → ℝ => (b y) ^ 2)
          rw [show (∫ z : ℝ × (Fin m → ℝ), (b z.2) ^ 2
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) =
              ∫ y : Fin m → ℝ, (b y) ^ 2 ∂(unitGaussPi m) from by simpa using h]
          exact hih.2.2.1
        rw [hT1, hT2, hT3]
        rw [Fin.sum_univ_succ]
        ring
      · -- fourth moment
        rw [hconv_eq 4]
        have hint_a4 : Integrable (fun z : ℝ × (Fin m → ℝ) => (a z.1) ^ 4)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_fst ha4
        have hint_b4 : Integrable (fun z : ℝ × (Fin m → ℝ) => (b z.2) ^ 4)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          integrable_prod_snd hb4
        have hint_a3b : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            (a z.1) ^ 3 * b z.2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          Integrable.mul_prod ha3 hb1
        have hint_a2b2 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            (a z.1) ^ 2 * (b z.2) ^ 2)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          Integrable.mul_prod ha2 hb2
        have hint_ab3 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            a z.1 * (b z.2) ^ 3)
            ((gaussianReal 0 1).prod (unitGaussPi m)) :=
          Integrable.mul_prod ha1 hb3
        have hfun : (fun z : ℝ × (Fin m → ℝ) => (a z.1 + b z.2) ^ 4) =
            fun z => (a z.1) ^ 4 + (4 : ℝ) * ((a z.1) ^ 3 * b z.2) +
              (6 : ℝ) * ((a z.1) ^ 2 * (b z.2) ^ 2) +
              (4 : ℝ) * (a z.1 * (b z.2) ^ 3) + (b z.2) ^ 4 := by
          funext z; ring
        rw [hfun]
        have hI1 : Integrable (fun z : ℝ × (Fin m → ℝ) => (a z.1) ^ 4)
            ((gaussianReal 0 1).prod (unitGaussPi m)) := hint_a4
        have hI2 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            (4 : ℝ) * ((a z.1) ^ 3 * b z.2))
            ((gaussianReal 0 1).prod (unitGaussPi m)) := hint_a3b.const_mul 4
        have hI3 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            (6 : ℝ) * ((a z.1) ^ 2 * (b z.2) ^ 2))
            ((gaussianReal 0 1).prod (unitGaussPi m)) := hint_a2b2.const_mul 6
        have hI4 : Integrable (fun z : ℝ × (Fin m → ℝ) =>
            (4 : ℝ) * (a z.1 * (b z.2) ^ 3))
            ((gaussianReal 0 1).prod (unitGaussPi m)) := hint_ab3.const_mul 4
        have hI5 : Integrable (fun z : ℝ × (Fin m → ℝ) => (b z.2) ^ 4)
            ((gaussianReal 0 1).prod (unitGaussPi m)) := hint_b4
        have hInt := integral_add5 hI1 hI2 hI3 hI4 hI5
        rw [show (∫ z : ℝ × (Fin m → ℝ),
            (a z.1) ^ 4 + (4 : ℝ) * ((a z.1) ^ 3 * b z.2) +
              (6 : ℝ) * ((a z.1) ^ 2 * (b z.2) ^ 2) +
              (4 : ℝ) * (a z.1 * (b z.2) ^ 3) + (b z.2) ^ 4
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) = _ from hInt]
        have ht1 : ∫ z : ℝ × (Fin m → ℝ), (a z.1) ^ 4
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            (ν 0) ^ 4 * unitSecondChaosFourthMoment := by
          rw [show (∫ z : ℝ × (Fin m → ℝ), (a z.1) ^ 4
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) =
              ∫ x : ℝ, (a x) ^ 4 ∂(gaussianReal 0 1) from
            integral_prod_fst (fun x => (a x) ^ 4)]
          rw [ha_int 4, integral_Zfun_pow_four]
        have ht2 : ∫ z : ℝ × (Fin m → ℝ),
            (4 : ℝ) * ((a z.1) ^ 3 * b z.2)
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) = 0 := by
          rw [show (∫ z : ℝ × (Fin m → ℝ),
              (4 : ℝ) * ((a z.1) ^ 3 * b z.2)
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) = _ from
            integral_const_mul 4 (fun z : ℝ × (Fin m → ℝ) =>
              (a z.1) ^ 3 * b z.2)]
          have hmul : ∫ z : ℝ × (Fin m → ℝ), (a z.1) ^ 3 * b z.2
              ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
              (∫ x, (a x) ^ 3 ∂gaussianReal 0 1) * ∫ y, b y ∂unitGaussPi m :=
            integral_prod_mul (fun x => (a x) ^ 3) b
          rw [hmul, hih.2.1]
          ring
        have ht3 : ∫ z : ℝ × (Fin m → ℝ),
            (6 : ℝ) * ((a z.1) ^ 2 * (b z.2) ^ 2)
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            (6 : ℝ) * (((ν 0) ^ 2 * unitSecondChaosSecondMoment) *
              (unitSecondChaosSecondMoment * ∑ i : Fin m, (νt i) ^ 2)) := by
          rw [show (∫ z : ℝ × (Fin m → ℝ),
              (6 : ℝ) * ((a z.1) ^ 2 * (b z.2) ^ 2)
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) = _ from
            integral_const_mul 6 (fun z : ℝ × (Fin m → ℝ) =>
              (a z.1) ^ 2 * (b z.2) ^ 2)]
          have hmul : ∫ z : ℝ × (Fin m → ℝ),
              (a z.1) ^ 2 * (b z.2) ^ 2
              ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
              (∫ x, (a x) ^ 2 ∂gaussianReal 0 1) *
                ∫ y, (b y) ^ 2 ∂unitGaussPi m :=
            integral_prod_mul (fun x => (a x) ^ 2) (fun y => (b y) ^ 2)
          rw [hmul, ha_int 2, integral_Zfun_sq, hih.2.2.1]
        have ht4 : ∫ z : ℝ × (Fin m → ℝ),
            (4 : ℝ) * (a z.1 * (b z.2) ^ 3)
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) = 0 := by
          rw [show (∫ z : ℝ × (Fin m → ℝ),
              (4 : ℝ) * (a z.1 * (b z.2) ^ 3)
              ∂((gaussianReal 0 1).prod (unitGaussPi m))) = _ from
            integral_const_mul 4 (fun z : ℝ × (Fin m → ℝ) =>
              a z.1 * (b z.2) ^ 3)]
          have hmul : ∫ z : ℝ × (Fin m → ℝ), a z.1 * (b z.2) ^ 3
              ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
              (∫ x, a x ∂gaussianReal 0 1) *
                ∫ y, (b y) ^ 3 ∂unitGaussPi m :=
            integral_prod_mul a (fun y => (b y) ^ 3)
          rw [hmul, ha_mean]
          ring
        have ht5 : ∫ z : ℝ × (Fin m → ℝ), (b z.2) ^ 4
            ∂((gaussianReal 0 1).prod (unitGaussPi m)) =
            ∫ y : Fin m → ℝ, (b y) ^ 4 ∂(unitGaussPi m) := by
          exact integral_prod_snd (fun y => (b y) ^ 4)
        rw [ht1, ht2, ht3, ht4, ht5]
        set S : ℝ := ∑ i : Fin m, (νt i) ^ 2 with hS
        have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
        have hK1 : unitSecondChaosFourthMoment ≤ secondChaosFourthConst := le_max_left _ _
        have hK2 : 3 * unitSecondChaosSecondMoment ^ 2 ≤ secondChaosFourthConst :=
          le_max_right _ _
        have hν0sq : 0 ≤ (ν 0) ^ 2 := sq_nonneg _
        have hb4le : (∫ y : Fin m → ℝ, (b y) ^ 4 ∂(unitGaussPi m)) ≤
            secondChaosFourthConst * S ^ 2 := hih.2.2.2
        have hfirst : (ν 0) ^ 4 * unitSecondChaosFourthMoment ≤
            secondChaosFourthConst * ((ν 0) ^ 2) ^ 2 := by
          calc (ν 0) ^ 4 * unitSecondChaosFourthMoment
              = ((ν 0) ^ 2) ^ 2 * unitSecondChaosFourthMoment := by ring
            _ ≤ ((ν 0) ^ 2) ^ 2 * secondChaosFourthConst :=
                mul_le_mul_of_nonneg_left hK1 (sq_nonneg _)
            _ = secondChaosFourthConst * ((ν 0) ^ 2) ^ 2 := by ring
        have hcross : (6 : ℝ) * (((ν 0) ^ 2 * unitSecondChaosSecondMoment) *
            (unitSecondChaosSecondMoment * S)) ≤
            secondChaosFourthConst * (2 * ((ν 0) ^ 2 * S)) := by
          have hcoef : 6 * unitSecondChaosSecondMoment ^ 2 ≤
              2 * secondChaosFourthConst := by linarith
          have hrew : (6 : ℝ) * (((ν 0) ^ 2 * unitSecondChaosSecondMoment) *
              (unitSecondChaosSecondMoment * S)) =
              6 * unitSecondChaosSecondMoment ^ 2 * ((ν 0) ^ 2 * S) := by ring
          rw [hrew]
          have hprod := mul_le_mul_of_nonneg_right hcoef (mul_nonneg hν0sq hS0)
          nlinarith
        have hsq : secondChaosFourthConst * (((ν 0) ^ 2) + S) ^ 2 =
            secondChaosFourthConst * ((ν 0) ^ 2) ^ 2 +
            secondChaosFourthConst * (2 * ((ν 0) ^ 2 * S)) +
            secondChaosFourthConst * S ^ 2 := by ring
        have hzero : (ν 0) ^ 4 * unitSecondChaosFourthMoment + 0 +
            (6 : ℝ) * (((ν 0) ^ 2 * unitSecondChaosSecondMoment) *
              (unitSecondChaosSecondMoment * S)) + 0 +
            (∫ y : Fin m → ℝ, (b y) ^ 4 ∂(unitGaussPi m)) ≤
            secondChaosFourthConst * (((ν 0) ^ 2) + S) ^ 2 := by
          rw [hsq]
          linarith
        rw [Fin.sum_univ_succ]
        show (ν 0) ^ 4 * unitSecondChaosFourthMoment + 0 +
            (6 : ℝ) * (((ν 0) ^ 2 * unitSecondChaosSecondMoment) *
              (unitSecondChaosSecondMoment * S)) + 0 +
            (∫ y : Fin m → ℝ, (b y) ^ 4 ∂(unitGaussPi m)) ≤
            secondChaosFourthConst * (((ν 0) ^ 2) + S) ^ 2
        exact hzero


end RieszChaos.I1
