module

public import ChaosF.Section4.Proofs.WtsTest

/-! The far-row test on every inner step of every observation time. -/

@[expose] public section

namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical RepulsiveChaos
open scoped ENNReal

set_option maxHeartbeats 600000 in
theorem wts_far_tests (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (y : ℕ → ℝ) (n₀ : ℕ)
    (hy : ∀ N ≥ n₀, 2 ≤ N → 0 < y N ∧ charge N * likelihoodScale N ≤ y N ^ 3) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N → Tested (N := N) E a 16 fun Z te =>
      ∀ (RunData : Run N) (j : ℕ), j < nSteps (innerLen T N) te → ∀ back, ∀ i,
        let I := RunData.inner E Z te j
        (∫ u in I.a..I.b, ‖wts_row E χ (y N) (I.from' back) u (Z (I.from' back)) i‖) ≤ C * (I.h * y N) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨C, hC, n₁, hrow⟩ := wts_far_step χ hχ pad Cf cf a ha
  obtain ⟨n₃, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₄, hn₄⟩ := exists_nat_ge T
  obtain ⟨n₅, hpow⟩ := fdiff_poly_times_exp 16
  refine ⟨C, hC, max 3 (max n₀ (max n₁ (max n₃ (max n₄ n₅)))), ?_⟩
  intro E hE hET N hN hN2
  have hN3 : 3 ≤ N := by omega
  have hTN : T ≤ (N:ℝ) := hn₄.trans (by exact_mod_cast (show n₄ ≤ N by omega))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hH : 0 < scH N := by unfold scH powScale; positivity
  have hlen0 : 0 < innerLen T N := (by positivity : 0 < scH N / 2).trans_le hlen.1
  obtain ⟨hy0, hqy⟩ := hy N (by omega) hN2
  let K := fdiffInnerGrid T N
  let J := fun k : (ℝ × ℕ) × Bool => fdiffCanon T N k.1.1 k.1.2
  let t := fun k : (ℝ × ℕ) × Bool => (J k).from' k.2
  have hJ (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : (J k).InTime T := by
    have hk' := mem_filter.mp hk
    have hte := fdiff_obs_inTime T hN2 hT k.1.1 (mem_product.mp (mem_product.mp hk'.1).1).1
    exact fdiff_canon_time T hlen0 hlen.2 _ hte _ hk'.2
  let Q := fun (k : (ℝ × ℕ) × Bool) (Z : Config N) => ∀ i,
    (∫ u in (J k).a..(J k).b, ‖wts_row E χ (y N) (t k) u Z i‖) ≤ C * ((J k).h * y N)
  have htest (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : ∃ G : Set (Config N),
      SampleGood (a + 1) 1 (productLaw E.f (t k) N) G ∧ ∀ Z ∈ G, Q k Z :=
    hrow E hE N (by omega) hN2 (J k) (hET.symm ▸ hJ k hk)
      ((hET.symm ▸ hJ k hk : (J k).InTime E.T).length) hH (y N) hy0 hqy k.2
  let G := fun k => if hk : k ∈ K then Classical.choose (htest k hk) else univ
  have hG (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : SampleGood (a + 1) 1 (productLaw E.f (t k) N) (G k) := by
    unfold G
    rw [dif_pos hk]
    exact (Classical.choose_spec (htest k hk)).1
  have hG' (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) (Z : Config N) (hZ : Z ∈ G k) : Q k Z := by
    unfold G at hZ
    rw [dif_pos hk] at hZ
    exact (Classical.choose_spec (htest k hk)).2 Z hZ
  have htK (k : (ℝ × ℕ) × Bool) (hk : k ∈ K) : t k ∈ Icc 0 E.T :=
    hET.symm ▸ (price_step_ends (hJ k hk) k.2).1
  obtain ⟨S, G', hS, hGtest, hall⟩ := fdiff_test_lift E a K t G 16 (fdiff_inner_grid_card T N hN3 hT hTN hlen.1)
    (hpow N (by omega) hN2) htK hG
  refine ⟨S, G', hS, hGtest, ?_⟩
  intro te hte Z hZ hpass RunData j hj back i I
  have hte' : te ∈ obsMesh T N := hET ▸ hte
  let k := ((te, j), back)
  have hk : k ∈ K := fdiff_inner_grid_mem T hN2 hT hlen0 te hte' j hj back
  have ht' : t k ≤ te := by
    have hb : (J k).b ≤ te := min_le_right _ _
    have ha : (J k).a ≤ (J k).b := (hJ k hk).order
    cases back <;> simp [t, k, Step.from'] <;> linarith
  have hpass' := hall te hte Z hZ hpass k hk ht'
  have hgood := hG' k hk (Z (t k)) hpass' i
  have heq : t k = I.from' back := by
    unfold t J k I
    rw [← hET]
    rfl
  have h1 : (J k).a = I.a := by unfold J k I; rw [← hET]; rfl
  have h2 : (J k).b = I.b := by unfold J k I; rw [← hET]; rfl
  have h3 : (J k).h = I.h := rfl
  rw [heq, h1, h2, h3] at hgood
  exact hgood

end ChaosF.Proofs
