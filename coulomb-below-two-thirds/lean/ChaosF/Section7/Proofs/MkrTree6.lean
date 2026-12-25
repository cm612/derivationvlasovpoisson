module

public import ChaosF.Section7.Proofs.MkrTree6A

/-! # Mkr tree6: the tuple bound for the marker matchings (J4-II, abstract)

Given kernels `kv`, `ke`, `kB` on a probability space (`kv`, `ke` symmetric resp. not, all with
values in `[0,1]` and bounded means), there is a set `G` of configurations of probability at
least `1 - 8 e^{-n}` on which the weighted count of six-label tuples, built from a finset `P` of
pairs with coarse classes `c`, witnesses `wit` and a weight `b ≤ kB` with bounded row and column
sums over the labels of `P`, is bounded by `C (N^6 M_v^2 M_e^2 M_B + n Λ^4)`. -/

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set Finset
open scoped ENNReal

variable {α : Type*} {N : ℕ}

/-- The summand of the weighted count for a fixed tree (`a`, `j`, `e`) and label choice `bl`. -/
noncomputable def mkr6F (ke : α → α → ℝ) (Z : Fin N → α) (wit : Fin N × Fin N → Fin N)
    (b : Fin N → Fin N → ℝ) (c : Fin N → Fin N) (a j e bl : Bool)
    (p q : Fin N × Fin N) : ℝ :=
  if c q.1 ≠ c p.1 then b (mkr6pick j p) (mkr6pick bl q) *
    (ke (Z (mkr6pick a p)) (Z (wit p)) * ke (Z (mkr6pick (if e then !bl else bl) q)) (Z (wit q)))
  else 0

theorem mkr6_pointwise (kv ke kB : α → α → ℝ) (Z : Fin N → α) (c : Fin N → Fin N)
    (wit : Fin N × Fin N → Fin N) (b : Fin N → Fin N → ℝ)
    (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1)
    (hb : ∀ x y, 0 ≤ b x y ∧ b x y ≤ kB (Z x) (Z y))
    (p q : Fin N × Fin N) (hp : mkr6Pair kv ke Z c wit p) (hq : mkr6Pair kv ke Z c wit q) :
    (if c q.1 ≠ c p.1 then b p.1 q.1 + b p.2 q.1 + (b p.1 q.2 + b p.2 q.2) else 0) ≤
      ∑ a : Bool, ∑ j : Bool, ∑ e : Bool, ∑ bl : Bool, mkr6F ke Z wit b c a j e bl p q := by
  by_cases hc : c q.1 ≠ c p.1
  · have hA : 1 ≤ ke (Z p.1) (Z (wit p)) + ke (Z p.2) (Z (wit p)) := by
      rcases hp.2.2.2.2.2.2 with h | h
      · linarith [(hke01 (Z p.2) (Z (wit p))).1]
      · linarith [(hke01 (Z p.1) (Z (wit p))).1]
    have hB : 1 ≤ ke (Z q.1) (Z (wit q)) + ke (Z q.2) (Z (wit q)) := by
      rcases hq.2.2.2.2.2.2 with h | h
      · linarith [(hke01 (Z q.2) (Z (wit q))).1]
      · linarith [(hke01 (Z q.1) (Z (wit q))).1]
    have hAB : 1 ≤ (ke (Z p.1) (Z (wit p)) + ke (Z p.2) (Z (wit p))) *
        (ke (Z q.1) (Z (wit q)) + ke (Z q.2) (Z (wit q))) := one_le_mul_of_one_le_of_one_le hA hB
    have hBnn : 0 ≤ b p.1 q.1 + b p.2 q.1 + (b p.1 q.2 + b p.2 q.2) := by
      linarith [(hb p.1 q.1).1, (hb p.2 q.1).1, (hb p.1 q.2).1, (hb p.2 q.2).1]
    rw [if_pos hc]
    simp only [Fintype.sum_bool, mkr6F, if_pos hc]
    simp only [mkr6pick, if_true, if_false, Bool.false_eq_true, Bool.not_true, Bool.not_false]
    nlinarith [mul_nonneg hBnn (sub_nonneg.2 hAB)]
  · rw [if_neg hc]
    apply Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun j _ => Finset.sum_nonneg
      (fun e _ => Finset.sum_nonneg (fun bl _ => ?_))))
    unfold mkr6F
    rw [if_neg hc]

/-- Main theorem `mkr_tree6`: the weighted six-label tuple count is bounded off a set of
probability at least `1 - 8 e^{-n}`. -/
theorem mkr_tree6 [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (kv ke kB : α → α → ℝ)
    (hkv : Measurable (Function.uncurry kv)) (hke : Measurable (Function.uncurry ke))
    (hkB : Measurable (Function.uncurry kB))
    (hkv01 : ∀ x y, 0 ≤ kv x y ∧ kv x y ≤ 1) (hke01 : ∀ x y, 0 ≤ ke x y ∧ ke x y ≤ 1)
    (hkB01 : ∀ x y, 0 ≤ kB x y ∧ kB x y ≤ 1)
    (hkvs : ∀ x y, kv x y = kv y x)
    (Mv Me MB : ℝ) (hMv : 0 ≤ Mv) (hMe : 0 ≤ Me) (hMB : 0 ≤ MB)
    (hmv : ∀ x, ∫⁻ y, ENNReal.ofReal (kv x y) ∂μ ≤ ENNReal.ofReal Mv)
    (hme : ∀ x, ∫⁻ y, ENNReal.ofReal (ke x y) ∂μ ≤ ENNReal.ofReal Me)
    (hmB : ∀ x, ∫⁻ y, ENNReal.ofReal (kB x y) ∂μ ≤ ENNReal.ofReal MB)
    (N n : ℕ) (hn : 1 ≤ n) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N => μ) Gᶜ ≤ 8 * ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z ∈ G, ∀ (P : Finset (Fin N × Fin N)) (c : Fin N → Fin N)
        (wit : Fin N × Fin N → Fin N) (b : Fin N → Fin N → ℝ) (Λ : ℝ), 1 ≤ Λ →
        (∀ p ∈ P, mkr6Pair kv ke Z c wit p) → (∀ p ∈ P, (mkr6Class c p.1).card ≤ Λ) →
        (∀ x y, 0 ≤ b x y ∧ b x y ≤ kB (Z x) (Z y)) →
        (∀ i ∈ mkr6End P, ∑ l ∈ Finset.univ.filter (fun l => c l ≠ c i), b i l ≤ Λ) →
        (∀ l, ∑ i ∈ (mkr6End P).filter (fun i => c i ≠ c l), b i l ≤ Λ) →
        ∑ p ∈ P, ∑ q ∈ P.filter (fun q => c q.1 ≠ c p.1),
          (b p.1 q.1 + b p.2 q.1 + (b p.1 q.2 + b p.2 q.2))
          ≤ 32 * Real.exp 1 * ((N:ℝ) ^ 6 * (Mv * Me * MB * Mv * Me)) + 384 * n * Λ ^ 4 := by
  classical
  choose G hGm hGp hGgood using fun τ : Bool × Bool × Bool =>
    mkr6_tree μ kv ke kB hkv hke hkB hkv01 hke01 hkB01 hkvs Mv Me MB hMv hMe hMB hmv hme hmB
      N n hn τ.1 τ.2.1 τ.2.2
  refine ⟨⋂ τ, G τ, MeasurableSet.iInter hGm, ?_, ?_⟩
  · rw [Set.compl_iInter]
    calc _ ≤ ∑ τ : Bool × Bool × Bool, (Measure.pi fun _ : Fin N => μ) (G τ)ᶜ :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _τ : Bool × Bool × Bool, ENNReal.ofReal (Real.exp (-(n:ℝ))) :=
          Finset.sum_le_sum fun τ _ => hGp τ
      _ = 8 * ENNReal.ofReal (Real.exp (-(n:ℝ))) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool,
            nsmul_eq_mul]
  · intro Z hZ P c wit b Λ hΛ hP hcls hb hc1 hc2
    have hZG : ∀ τ : Bool × Bool × Bool, Z ∈ G τ := fun τ => Set.mem_iInter.mp hZ τ
    have hK : ∀ a j e bl : Bool, ∑ p ∈ P, ∑ q ∈ P, mkr6F ke Z wit b c a j e bl p q ≤
        2 * Real.exp 1 * ((N:ℝ) ^ 6 * (Mv * Me * MB * Mv * Me)) + 24 * n * Λ ^ 4 :=
      fun a j e bl => hGgood (a, j, e) Z (hZG (a, j, e)) P c wit b Λ hΛ hP hcls hb hc1 hc2 bl
    have main : ∑ p ∈ P, ∑ q ∈ P, (if c q.1 ≠ c p.1 then b p.1 q.1 + b p.2 q.1 + (b p.1 q.2 + b p.2 q.2)
        else 0) ≤ ∑ p ∈ P, ∑ q ∈ P, ∑ a : Bool, ∑ j : Bool, ∑ e : Bool, ∑ bl : Bool,
          mkr6F ke Z wit b c a j e bl p q :=
      Finset.sum_le_sum fun p hp => Finset.sum_le_sum fun q hq =>
        mkr6_pointwise kv ke kB Z c wit b hke01 hb p q (hP p hp) (hP q hq)
    simp only [Fintype.sum_bool, Finset.sum_add_distrib] at main
    simp only [Finset.sum_filter]
    linarith [hK false false false false, hK false false false true, hK false false true false,
      hK false false true true, hK false true false false, hK false true false true,
      hK false true true false, hK false true true true, hK true false false false,
      hK true false false true, hK true false true false, hK true false true true,
      hK true true false false, hK true true false true, hK true true true false,
      hK true true true true]

end ChaosF.S7
