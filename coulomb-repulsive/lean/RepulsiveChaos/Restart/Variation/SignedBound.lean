module
public import RepulsiveChaos.Restart.Variation.SignedFibre
public import RepulsiveChaos.Infra.Product

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical
open scoped ENNReal

/-- (VT5-6) Fibre bound: for fixed `Y`, the fibre of the signed event is a conditional P5 event. -/
theorem signed_fibre_bound (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (a γ : ℝ) (ha : 0 < a) (hγ : 0 < γ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ (μ : Measure Phase) [IsProbabilityMeasure μ] (g : Phase → Phase → Phase →L[ℝ] ℝ),
    Measurable (Function.uncurry g) → (∃ M : ℝ, ∀ z z', ‖g z z'‖ ≤ M) →
    (∀ z, (∫ z', g z z' ∂μ) = 0) →
    ∀ (I J S : Finset (Fin N)), Disjoint I J → ∀ (c : Config N → Fin N → Phase),
    (∀ Z Z' i, (∀ k ∈ I, Z k = Z' k) → c Z i = c Z' i) → ∀ Y : Config N,
      (Measure.pi (fun _ : Fin N => μ))
        {Z' | (∀ j ∈ J ∩ S, |∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i)| ≤
            spacingD N*(N:ℝ)^(-γ)) ∧
          (∑ i ∈ I ∩ S, ‖c (mixCopies I Y Z') i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (mixCopies I Y Z' i) (mixCopies I Y Z' i')) ≤
            (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2 ∧
          spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
            |∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i)|} ≤
        ENNReal.ofReal (Real.exp (-a*(N:ℝ)^((1/6-δ/8)+η))) := by
  have hθ : (0:ℝ) < 1/6 - δ/8 := by linarith
  obtain ⟨η, hη, N₀, hN₀⟩ := conditional_signed_test a γ (1/6-δ/8) hγ hθ ha
  refine ⟨η, hη, max N₀ 1, fun N hN μ _ g hg hgb hcen I J S hdisj c hc Y => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hb : 0 < spacingD N := Real.rpow_pos_of_pos hNpos _
  -- mixing identities
  have hmixI : ∀ Z' k, k ∈ I → mixCopies I Y Z' k = Y k := fun Z' k hk => by
    show (if k ∈ I then Y k else Z' k) = Y k
    rw [if_pos hk]
  have hmixN : ∀ Z' k, k ∉ I → mixCopies I Y Z' k = Z' k := fun Z' k hk => by
    show (if k ∈ I then Y k else Z' k) = Z' k
    rw [if_neg hk]
  have hcY : ∀ Z' i, i ∈ I → c (mixCopies I Y Z') i = c Y i := fun Z' i hi =>
    hc _ _ i (fun k hk => hmixI Z' k hk)
  -- the conditional variance of the fibre equals the variance of `Y`
  have hRHS : ∀ Z' : Config N, (∑ i ∈ I ∩ S, ‖c (mixCopies I Y Z') i‖^2 *
      ∑ i' ∈ I ∩ S, gradGram N μ g (mixCopies I Y Z' i) (mixCopies I Y Z' i')) =
      ∑ i ∈ I ∩ S, ‖c Y i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Y i) (Y i') := by
    intro Z'
    refine Finset.sum_congr rfl fun i hi => ?_
    have hiI : i ∈ I := (Finset.mem_inter.mp hi).1
    rw [hcY Z' i hiI]
    congr 1
    refine Finset.sum_congr rfl fun i' hi' => ?_
    rw [hmixI Z' i hiI, hmixI Z' i' (Finset.mem_inter.mp hi').1]
  have hvar5 := signed_fibre_variance hN1 μ g hg hgb I J S Y (c Y)
  by_cases hvarY : (∑ i ∈ I ∩ S, ‖c Y i‖^2*∑ i' ∈ I ∩ S, gradGram N μ g (Y i) (Y i')) ≤
      (N:ℝ)^((1/6-δ/8)-γ)*(spacingD N)^2
  · have hX := fun j : Fin N => signed_fibre_variable μ g hg hgb hcen I J S Y (c Y) j
    have hcs := hN₀ N hN0 Phase (fun _ => μ)
      (fun j w => if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) w (c Y i) else 0) (spacingD N) hb hX
      (le_trans hvar5 hvarY)
    refine le_trans (measure_mono ?_) hcs
    intro Z' hZ'
    obtain ⟨h1, _, h3⟩ := hZ'
    have hXeq : ∀ j ∈ J ∩ S, (∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i)) =
        ∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i) := by
      intro j hj
      have hjI : j ∉ I := fun hjI => Finset.disjoint_left.mp hdisj hjI (Finset.mem_inter.mp hj).1
      refine Finset.sum_congr rfl fun i hi => ?_
      have hiI : i ∈ I := (Finset.mem_inter.mp hi).1
      rw [hmixI Z' i hiI, hmixN Z' j hjI, hcY Z' i hiI]
    refine ⟨fun j => ?_, ?_⟩
    · by_cases hj : j ∈ J ∩ S
      · show |(if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i) else 0)| ≤ _
        rw [if_pos hj, hXeq j hj]
        exact h1 j hj
      · show |(if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i) else 0)| ≤ _
        rw [if_neg hj, abs_zero]
        exact mul_nonneg hb.le (Real.rpow_nonneg hNpos.le _)
    · have hsum : ∑ j : Fin N, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i) else 0) =
          ∑ j ∈ J ∩ S, ∑ i ∈ I ∩ S, g (mixCopies I Y Z' i) (mixCopies I Y Z' j) (c (mixCopies I Y Z') i) := by
        rw [Finset.sum_ite_mem, Finset.univ_inter]
        exact Finset.sum_congr rfl hXeq
      show spacingD N*(N:ℝ)^((1/6-δ/8)-η) ≤
        |∑ j : Fin N, (if j ∈ J ∩ S then ∑ i ∈ I ∩ S, g (Y i) (Z' j) (c Y i) else 0)|
      rw [hsum]
      exact h3
  · refine (le_of_eq (measure_mono_null (t := (∅ : Set (Config N)))
      (fun Z' hZ' => ?_) measure_empty)).trans zero_le
    have h := hZ'.2.1
    rw [hRHS Z'] at h
    exact absurd h hvarY

end RepulsiveChaos
