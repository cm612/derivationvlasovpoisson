module

public import ChaosF.Final.Proofs.CrwVir
public import ChaosF.Final.Proofs.TrjDefs

/-! # Part F, `crw_step_ret` (K2): the retained pairs of one inner step (prefix `crt_`).

The close pairs of the retained list `S` lie in the physical components (`I.comp`) of the contact graph; a component
with a close pair is separated from its complement by more than `I.d`, so `crw_virial` (K1) applies to it. The number of
components with a close pair is at most `trjPairCount Z I.a I.b ε`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset
open ChaosF

/-- The summand of the pair sums: `F_ij min(1, r_ij + w_ij)`. -/
noncomputable def crvF {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : ℝ → Config N) (u : ℝ) (i j : Fin N) : ℝ :=
  charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
    min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)

lemma crvF_nonneg {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (Z : ℝ → Config N) (u : ℝ) (i j : Fin N) (hq : 0 ≤ charge N) :
    0 ≤ crvF ζ ε Z u i j :=
  mul_nonneg (mul_nonneg hq (norm_nonneg _)) (le_min zero_le_one (add_nonneg (norm_nonneg _) (norm_nonneg _)))

theorem crw_step_ret : ∃ Cs : ℝ, 0 < Cs ∧ ∀ (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 < ε) (N : ℕ)
    (hN : 1 ≤ N) (Z : ℝ → Config N)
    (hZ : ∀ t, HasDerivAt Z (CoulombCutoff.particleField (coreForce ζ ε) (Z t)) t)
    (hdist : ∀ t, ∀ i j : Fin N, i ≠ j → (Z t i).1 ≠ (Z t j).1)
    (I : ChaosF.Step N) (hab : I.a ≤ I.b) (S : Finset (Fin N)) (Λ : ℝ) (m₁ : ℕ) (hL : I.IsList Z Λ m₁ S)
    (hεd : ε ≤ I.d) (hqe : charge N ≤ ε) (Cf : ℝ) (hCf : 0 ≤ Cf)
    (hfar : ∀ u ∈ Icc I.a I.b, ∀ l : Fin N, ∑ j ∈ univ.erase l, charge N / max I.d ‖(Z u l).1 - (Z u j).1‖ ^ 2 ≤ Cf)
    (m : ℕ) (hm : 1 ≤ m) (hKm : (m₁ : ℝ) ≤ m),
    (∫ u in I.a..I.b, ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
        charge N * ‖coreForce ζ ε ((Z u i).1 - (Z u j).1)‖ *
          min 1 (‖(Z u i).1 - (Z u j).1‖ + ‖(Z u i).2 - (Z u j).2‖)) ≤
      Cs * ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * Cf) * (trjPairCount Z I.a I.b ε : ℝ) *
        (charge N / ε + Real.sqrt (charge N / ε) * (I.b - I.a)) := by
  obtain ⟨Cv, hCv, hV⟩ := crw_virial
  refine ⟨Cv, hCv, ?_⟩
  intro ζ hζ ε hε N hN Z hZ hdist I hab S Λ m₁ hL hεd hqe Cf hCf hfar m hm hKm
  have hq : 0 < charge N := sv_charge_pos hN
  have hq0 : 0 ≤ charge N := hq.le
  have hp0 : 0 ≤ charge N / ε := (div_pos hq hε).le
  have hs : 0 < Real.sqrt (charge N / ε) := Real.sqrt_pos.2 (div_pos hq hε)
  have hs2 : Real.sqrt (charge N / ε) * Real.sqrt (charge N / ε) = charge N / ε :=
    Real.mul_self_sqrt hp0
  have hpl : charge N / ε ≤ 1 := (div_le_one hε).2 hqe
  have hs1 : Real.sqrt (charge N / ε) ≤ 1 := by nlinarith
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hKm' : m₁ ≤ m := by exact_mod_cast hKm
  have hab' : 0 ≤ I.b - I.a := sub_nonneg.2 hab
  -- the components of the contact graph with a close pair
  obtain ⟨𝒦, h𝒦⟩ : ∃ 𝒦 : Finset (Finset (Fin N)), 𝒦 =
      (((univ : Finset (Fin N × Fin N)).filter fun p => p.1 < p.2 ∧
        ∃ u ∈ Icc I.a I.b, ‖(Z u p.1).1 - (Z u p.2).1‖ ≤ ε).filter fun p => p.1 ∈ S).image
        (fun p => I.comp Z p.1) := ⟨_, rfl⟩
  have hmem𝒦 : ∀ K ∈ 𝒦, ∃ i ∈ S, I.comp Z i = K := by
    intro K hK
    rw [h𝒦, Finset.mem_image] at hK
    obtain ⟨p, hp, rfl⟩ := hK
    exact ⟨p.1, (Finset.mem_filter.1 hp).2, rfl⟩
  have hcard𝒦 : (𝒦.card : ℝ) ≤ (trjPairCount Z I.a I.b ε : ℝ) := by
    rw [h𝒦]
    unfold trjPairCount
    exact_mod_cast Finset.card_image_le.trans (Finset.card_filter_le _ _)
  -- adjacency and components
  have hadj : ∀ u ∈ Icc I.a I.b, ∀ i j : Fin N, i ≠ j → ‖(Z u i).1 - (Z u j).1‖ ≤ I.d →
      (I.graph Z).Reachable i j := by
    intro u hu i j hij hle
    apply SimpleGraph.Adj.reachable
    rw [Step.graph, SimpleGraph.fromRel_adj]
    exact ⟨hij, Or.inl ⟨u, hu, hle⟩⟩
  have hcomp_mem : ∀ i j : Fin N, j ∈ I.comp Z i ↔ (I.graph Z).Reachable i j := by
    intro i j
    simp [Step.comp]
  have hsepK : ∀ i ∈ S, ∀ l ∈ I.comp Z i, ∀ j ∉ I.comp Z i, ∀ u ∈ Icc I.a I.b,
      I.d < ‖(Z u l).1 - (Z u j).1‖ := by
    intro i hi l hl j hj u hu
    by_contra hcon
    have hne : l ≠ j := fun e => hj (by rw [← e]; exact hl)
    have hr : (I.graph Z).Reachable l j := hadj u hu l j hne (not_lt.1 hcon)
    exact hj ((hcomp_mem i j).2 (((hcomp_mem i l).1 hl).trans hr))
  -- the pointwise bound by the components
  have hpt : ∀ u ∈ Icc I.a I.b, (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
        crvF ζ ε Z u i j) ≤ ∑ K ∈ 𝒦, crvW ζ ε Z K u := by
    intro u hu
    have hTi0 : ∀ i ∈ S, I.comp Z i ∉ 𝒦 → ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
        crvF ζ ε Z u i j = 0 := by
      intro i hi hni
      apply Finset.sum_eq_zero
      intro j hj
      exfalso
      apply hni
      rw [h𝒦]
      obtain ⟨hjS, hij, hle⟩ := (by simpa only [Finset.mem_filter] using hj : j ∈ S ∧ i < j ∧ _)
      exact Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_filter.2
        ⟨Finset.mem_univ _, hij, u, hu, hle⟩, hi⟩, rfl⟩
    have hmaps : ∀ i ∈ S.filter (fun i => I.comp Z i ∈ 𝒦), I.comp Z i ∈ 𝒦 :=
      fun i hi => (Finset.mem_filter.1 hi).2
    calc (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε), crvF ζ ε Z u i j)
        = ∑ i ∈ S.filter (fun i => I.comp Z i ∈ 𝒦),
            ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε), crvF ζ ε Z u i j :=
          (Finset.sum_filter_of_ne fun i hi hne => by
            by_contra hc
            exact hne (hTi0 i hi hc)).symm
      _ = ∑ K ∈ 𝒦, ∑ i ∈ (S.filter (fun i => I.comp Z i ∈ 𝒦)).filter (fun i => I.comp Z i = K),
            ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε), crvF ζ ε Z u i j :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ K ∈ 𝒦, ∑ i ∈ K, ∑ j ∈ K.filter (fun j => i < j), crvF ζ ε Z u i j := by
          refine Finset.sum_le_sum fun K hK => ?_
          obtain ⟨i0, hi0, rfl⟩ := hmem𝒦 _ hK
          calc ∑ i ∈ (S.filter (fun i => I.comp Z i ∈ 𝒦)).filter (fun i => I.comp Z i = I.comp Z i0),
                ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε), crvF ζ ε Z u i j
              ≤ ∑ i ∈ (S.filter (fun i => I.comp Z i ∈ 𝒦)).filter (fun i => I.comp Z i = I.comp Z i0),
                  ∑ j ∈ (I.comp Z i).filter (fun j => i < j), crvF ζ ε Z u i j := by
                refine Finset.sum_le_sum fun i hi => ?_
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun j _ _ => crvF_nonneg ζ ε Z u i j hq0
                intro j hj
                obtain ⟨hjS, hij, hle⟩ := (by simpa only [Finset.mem_filter] using hj : j ∈ S ∧ i < j ∧ _)
                exact Finset.mem_filter.2 ⟨(hcomp_mem i j).2 (hadj u hu i j (ne_of_lt hij) (hle.trans hεd)), hij⟩
            _ = ∑ i ∈ (S.filter (fun i => I.comp Z i ∈ 𝒦)).filter (fun i => I.comp Z i = I.comp Z i0),
                  ∑ j ∈ (I.comp Z i0).filter (fun j => i < j), crvF ζ ε Z u i j :=
                Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2]
            _ ≤ ∑ i ∈ I.comp Z i0, ∑ j ∈ (I.comp Z i0).filter (fun j => i < j), crvF ζ ε Z u i j := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun i _ _ =>
                  Finset.sum_nonneg fun j _ => crvF_nonneg ζ ε Z u i j hq0
                intro i hi
                have hii : i ∈ I.comp Z i := (hcomp_mem i i).2 (SimpleGraph.Reachable.refl i)
                rw [(Finset.mem_filter.1 hi).2] at hii
                exact hii
      _ = ∑ K ∈ 𝒦, crvW ζ ε Z K u := rfl
  have hWnn : ∀ (K : Finset (Fin N)) (u : ℝ), 0 ≤ crvW ζ ε Z K u := fun K u =>
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => crvF_nonneg ζ ε Z u i j hq0
  have hint : ∫ u in I.a..I.b, (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
        crvF ζ ε Z u i j) ≤ ∑ K ∈ 𝒦, ∫ u in I.a..I.b, crvW ζ ε Z K u := by
    rw [← intervalIntegral.integral_finsetSum fun K _ =>
      (crv_cont_all hζ hε Z hZ hdist K (Real.sqrt (charge N / ε))).1.intervalIntegrable _ _]
    by_cases hLi : IntervalIntegrable (fun u => ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧
        ‖(Z u i).1 - (Z u j).1‖ ≤ ε), crvF ζ ε Z u i j) MeasureTheory.volume I.a I.b
    · refine intervalIntegral.integral_mono_on hab hLi ?_ fun u hu => hpt u hu
      exact (continuous_finsetSum _ fun K _ =>
        (crv_cont_all hζ hε Z hZ hdist K (Real.sqrt (charge N / ε))).1).intervalIntegrable _ _
    · rw [intervalIntegral.integral_undef hLi]
      exact intervalIntegral.integral_nonneg hab fun u _ => Finset.sum_nonneg fun K _ => hWnn K u
  have hK : ∀ K ∈ 𝒦, ∫ u in I.a..I.b, crvW ζ ε Z K u ≤ Cv * ((m : ℝ) ^ 3 * (charge N / ε) +
      Real.sqrt (charge N / ε) * (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) +
      (m : ℝ) ^ 2 * (charge N / ε) * (I.b - I.a)) := by
    intro K hK
    obtain ⟨i0, hi0, rfl⟩ := hmem𝒦 K hK
    have hcard : (I.comp Z i0).card ≤ m := (hL.bounded i0 hi0).trans hKm'
    exact hV ζ hζ ε hε N hN Z hZ hdist (I.comp Z i0) m hm (by exact_mod_cast hcard) I.a I.b hab I.d Cf hCf
      hεd (hsepK i0 hi0) (fun u hu l _ => hfar u hu l)
  have hsum : ∑ K ∈ 𝒦, ∫ u in I.a..I.b, crvW ζ ε Z K u ≤ (𝒦.card : ℝ) * (Cv * ((m : ℝ) ^ 3 * (charge N / ε) +
      Real.sqrt (charge N / ε) * (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) +
      (m : ℝ) ^ 2 * (charge N / ε) * (I.b - I.a))) := by
    calc ∑ K ∈ 𝒦, ∫ u in I.a..I.b, crvW ζ ε Z K u
        ≤ ∑ K ∈ 𝒦, Cv * ((m : ℝ) ^ 3 * (charge N / ε) +
          Real.sqrt (charge N / ε) * (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) +
          (m : ℝ) ^ 2 * (charge N / ε) * (I.b - I.a)) := Finset.sum_le_sum hK
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  -- the algebra: the count of components and the step length
  have hps : charge N / ε ≤ Real.sqrt (charge N / ε) := by
    nlinarith [hs2, hs1, hs]
  have hsm : Real.sqrt (charge N / ε) ≤ Real.sqrt (charge N / ε) * m :=
    le_mul_of_one_le_right hs.le hm'
  have hXY : (m : ℝ) ^ 3 * (charge N / ε) + Real.sqrt (charge N / ε) * (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) +
      (m : ℝ) ^ 2 * (charge N / ε) * (I.b - I.a) ≤
      ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * Cf) * (charge N / ε + Real.sqrt (charge N / ε) * (I.b - I.a)) := by
    have h1 : 0 ≤ (m : ℝ) ^ 2 * (I.b - I.a) * (Real.sqrt (charge N / ε) * m - charge N / ε) :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hab') (by linarith)
    have h2 : 0 ≤ (m : ℝ) ^ 2 * Cf * (charge N / ε) := mul_nonneg (mul_nonneg (sq_nonneg _) hCf) hp0
    nlinarith [h1, h2]
  have hBnn : 0 ≤ Cv * ((m : ℝ) ^ 3 * (charge N / ε) +
      Real.sqrt (charge N / ε) * (m : ℝ) * ((m : ℝ) * Cf * (I.b - I.a)) +
      (m : ℝ) ^ 2 * (charge N / ε) * (I.b - I.a)) := by
    refine mul_nonneg hCv.le (add_nonneg (add_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) hp0)
      (mul_nonneg (mul_nonneg hs.le (Nat.cast_nonneg _)) (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hCf) hab')))
      (mul_nonneg (mul_nonneg (sq_nonneg _) hp0) hab'))
  have hfin1 := mul_le_mul_of_nonneg_right hcard𝒦 hBnn
  have hfin2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXY hCv.le)
    (Nat.cast_nonneg (trjPairCount Z I.a I.b ε) : (0 : ℝ) ≤ (trjPairCount Z I.a I.b ε : ℝ))
  have hfin3 : (trjPairCount Z I.a I.b ε : ℝ) * (Cv * ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * Cf) *
      (charge N / ε + Real.sqrt (charge N / ε) * (I.b - I.a))) =
      Cv * ((m : ℝ) ^ 3 + (m : ℝ) ^ 2 * Cf) * (trjPairCount Z I.a I.b ε : ℝ) *
        (charge N / ε + Real.sqrt (charge N / ε) * (I.b - I.a)) := by ring
  change (∫ u in I.a..I.b, (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j ∧ ‖(Z u i).1 - (Z u j).1‖ ≤ ε),
    crvF ζ ε Z u i j)) ≤ _
  linarith [hint, hsum, hfin1, hfin2, hfin3]

end ChaosF.Proofs
