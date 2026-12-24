module
public import ChaosF.Section2.Proofs.ImpDyad
public import ChaosF.Section4.Proofs.PriceImpulseUnion

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Classical Finset
set_option backward.isDefEq.respectTransparency false

/-! Explicit measurable envelope from the Section 2 dyadic impulse lemma. -/
noncomputable def priceDyadS {N : ℕ} (Y : ℝ → Fin N → Pos) (M a b : ℝ) (n : ℕ) (i : Fin N) : ℝ :=
  (∑ m∈range n, (range (2^(m+1))).sup' ⟨0,mem_range.mpr (by positivity)⟩
    (fun k => ‖id_int (fun u => Y u i) a b (m+1) k‖)) + M*(1/2:ℝ)^n*|b-a|

theorem price_dyad_nonneg {N : ℕ} (Y : ℝ → Fin N → Pos) (M a b : ℝ) (n : ℕ) (hM : 0≤M) (i : Fin N) :
    0≤priceDyadS Y M a b n i := by
  unfold priceDyadS
  apply add_nonneg _ (by positivity)
  apply sum_nonneg
  intro m hm
  have h := le_sup' (fun k => ‖id_int (fun u => Y u i) a b (m+1) k‖) (show 0∈range (2^(m+1)) by simp)
  exact (norm_nonneg _).trans h

set_option maxHeartbeats 600000 in
theorem price_dyad_s {N : ℕ} (Y : ℝ → Fin N → Pos) (hmeas : ∀ i, Measurable (fun u => Y u i))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ u i, ‖Y u i‖ ≤ M)
    (hint : ∀ i x y, IntervalIntegrable (fun u => Y u i) volume x y)
    (a b h : ℝ) (hh : 0 < h) (hab : |b - a| ≤ h) (n : ℕ) (c : Fin N → ℝ) (hc0 : ∀ i, 0 ≤ c i)
    {S2 : ℝ} (hS2 : 0 ≤ S2)
    (hlev : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m, ∀ i,
      ‖id_int (fun u => Y u i) a b m k‖ ≤ c i * ((1 / 2 : ℝ) ^ m * |b - a|))
    (hsq : ∀ m, 1 ≤ m → m ≤ n → ∀ k < 2 ^ m,
      ∑ i, ‖id_int (fun u => Y u i) a b m k‖ ^ 2 ≤ S2 * ((1 / 2 : ℝ) ^ m * |b - a|)) :
    let s := priceDyadS Y M a b n
    (∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Y u i)‖ ≤ s i) ∧
      (∀ i, s i ≤ c i * |b - a| + M * (1 / 2 : ℝ) ^ n * |b - a|) ∧
      ∑ i, s i ^ 2 ≤ 2 * (n : ℝ) ^ 2 * S2 * |b - a| + 2 * N * (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 := by
  classical
  let σ : ℕ → Fin N → ℝ := fun m i => (Finset.range (2 ^ m)).sup'
    ⟨0, Finset.mem_range.2 (by positivity)⟩ (fun k => ‖id_int (fun u => Y u i) a b m k‖)
  have hσ_ge : ∀ m k i, k < 2 ^ m → ‖id_int (fun u => Y u i) a b m k‖ ≤ σ m i := fun m k i hk =>
    Finset.le_sup' (fun k => ‖id_int (fun u => Y u i) a b m k‖) (Finset.mem_range.2 hk)
  have hσ_eq : ∀ m i, ∃ k < 2 ^ m, σ m i = ‖id_int (fun u => Y u i) a b m k‖ := by
    intro m i
    obtain ⟨k, hk, hkeq⟩ := Finset.exists_mem_eq_sup' (⟨0, Finset.mem_range.2 (by positivity)⟩ :
      (Finset.range (2 ^ m)).Nonempty) (fun k => ‖id_int (fun u => Y u i) a b m k‖)
    exact ⟨k, Finset.mem_range.1 hk, hkeq⟩
  have hσ_le : ∀ m, 1 ≤ m → m ≤ n → ∀ i, σ m i ≤ c i * ((1 / 2 : ℝ) ^ m * |b - a|) := by
    intro m hm1 hmn i
    exact Finset.sup'_le _ _ (fun k hk => hlev m hm1 hmn k (Finset.mem_range.1 hk) i)
  have hσ_sq : ∀ m, 1 ≤ m → m ≤ n → ∑ i, σ m i ^ 2 ≤ S2 * |b - a| := by
    intro m hm1 hmn
    have h1 : ∀ i, σ m i ^ 2 ≤ ∑ k ∈ Finset.range (2 ^ m), ‖id_int (fun u => Y u i) a b m k‖ ^ 2 := by
      intro i
      obtain ⟨k, hk, hkeq⟩ := hσ_eq m i
      rw [hkeq]
      exact Finset.single_le_sum (f := fun k => ‖id_int (fun u => Y u i) a b m k‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_range.2 hk)
    calc ∑ i, σ m i ^ 2 ≤ ∑ i, ∑ k ∈ Finset.range (2 ^ m), ‖id_int (fun u => Y u i) a b m k‖ ^ 2 :=
          Finset.sum_le_sum (fun i _ => h1 i)
      _ = ∑ k ∈ Finset.range (2 ^ m), ∑ i, ‖id_int (fun u => Y u i) a b m k‖ ^ 2 := Finset.sum_comm
      _ ≤ ∑ k ∈ Finset.range (2 ^ m), S2 * ((1 / 2 : ℝ) ^ m * |b - a|) :=
          Finset.sum_le_sum (fun k hk => hsq m hm1 hmn k (Finset.mem_range.1 hk))
      _ = S2 * |b - a| := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have key : (2 : ℝ) ^ m * (1 / 2 : ℝ) ^ m = 1 := by rw [← mul_pow]; norm_num
          push_cast
          linear_combination (S2 * |b - a|) * key
  set X : Fin N → ℝ := fun i => ∑ m ∈ Finset.range n, σ (m + 1) i with hX
  set R : ℝ := M * (1 / 2 : ℝ) ^ n * |b - a| with hR
  have hR0 : 0 ≤ R := by
    rw [hR]; exact mul_nonneg (mul_nonneg hM0 (pow_nonneg (by norm_num) _)) (abs_nonneg _)
  have hX0 : ∀ i, 0 ≤ X i := fun i =>
    Finset.sum_nonneg (fun m _ => by
      obtain ⟨k, _, hk⟩ := hσ_eq (m + 1) i
      rw [hk]; exact norm_nonneg _)
  have hpref : ∀ i, ∀ t ∈ uIcc a b, ‖∫ u in a..t, Y u i‖ ≤ X i + R := by
    intro i t ht
    exact id_prefix (fun u => Y u i) (fun u => hM u i) (fun x y => hint i x y) n a b
      (fun m => σ (m + 1) i) (fun m _ k hk => hσ_ge (m + 1) k i hk) t ht
  change (∀ i, ∀ t ∈ uIcc a b, ‖impulseVec h a t (fun u => Y u i)‖ ≤ X i+R) ∧
    (∀ i,X i+R≤c i*|b-a|+R) ∧ ∑ i,(X i+R)^2≤_
  refine ⟨?_, ?_, ?_⟩
  · intro i t ht
    have hΦ : ∀ s ∈ uIcc a t, ‖∫ u in a..s, Y u i‖ ≤ X i + R :=
      fun s hs => hpref i s (uIcc_subset_uIcc left_mem_uIcc ht hs)
    have hta : |t - a| ≤ h := le_trans (abs_sub_left_of_mem_uIcc ht) hab
    unfold impulseVec
    rw [Prod.norm_def]
    apply max_le
    · have e : ∫ u in a..t, ((t - u) / h) • Y u i = h⁻¹ • ∫ u in a..t, (t - u) • Y u i := by
        rw [← intervalIntegral.integral_smul]
        congr 1
        funext u
        simp only [smul_smul, div_eq_inv_mul]
      have hpos := id_pos_bound (hmeas i) (fun u => hM u i) a t (X i + R) hΦ
      rw [e, norm_smul, norm_inv, Real.norm_of_nonneg hh.le]
      have hB : 0 ≤ X i + R := add_nonneg (hX0 i) hR0
      calc h⁻¹ * ‖∫ u in a..t, (t - u) • Y u i‖ ≤ h⁻¹ * (|t - a| * (X i + R)) :=
            mul_le_mul_of_nonneg_left hpos (inv_nonneg.2 hh.le)
        _ ≤ h⁻¹ * (h * (X i + R)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hta hB) (inv_nonneg.2 hh.le)
        _ = X i + R := by field_simp
    · exact hpref i t ht
  · intro i
    have hgeo : ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) ≤ 1 := by
      rw [id_geom]; linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) n]
    have hXle : X i ≤ c i * |b - a| := by
      calc X i ≤ ∑ m ∈ Finset.range n, c i * ((1 / 2 : ℝ) ^ (m + 1) * |b - a|) :=
            Finset.sum_le_sum (fun m hm => hσ_le (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega) i)
        _ = c i * |b - a| * ∑ m ∈ Finset.range n, (1 / 2 : ℝ) ^ (m + 1) := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl (fun m _ => by ring)
        _ ≤ c i * |b - a| * 1 := mul_le_mul_of_nonneg_left hgeo
            (mul_nonneg (hc0 i) (abs_nonneg _))
        _ = c i * |b - a| := mul_one _
    show X i + R ≤ _
    linarith
  · have hXsq : ∑ i, X i ^ 2 ≤ (n : ℝ) ^ 2 * S2 * |b - a| := by
      calc ∑ i, X i ^ 2 ≤ ∑ i, (n : ℝ) * ∑ m ∈ Finset.range n, σ (m + 1) i ^ 2 := by
            refine Finset.sum_le_sum (fun i _ => ?_)
            have := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range n) (fun _ => (1 : ℝ))
              (fun m => σ (m + 1) i)
            simpa [Finset.card_range] using this
        _ = (n : ℝ) * ∑ m ∈ Finset.range n, ∑ i, σ (m + 1) i ^ 2 := by
            rw [← Finset.mul_sum, Finset.sum_comm]
        _ ≤ (n : ℝ) * ∑ m ∈ Finset.range n, S2 * |b - a| := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
            exact Finset.sum_le_sum (fun m hm => hσ_sq (m + 1) (by omega) (by have := Finset.mem_range.1 hm; omega))
        _ = (n : ℝ) ^ 2 * S2 * |b - a| := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have hsplit : ∀ i, (X i + R) ^ 2 ≤ 2 * X i ^ 2 + 2 * R ^ 2 := fun i => by
      nlinarith [sq_nonneg (X i - R)]
    calc ∑ i, (X i + R) ^ 2 ≤ ∑ i, (2 * X i ^ 2 + 2 * R ^ 2) := Finset.sum_le_sum (fun i _ => hsplit i)
      _ = 2 * ∑ i, X i ^ 2 + 2 * N * R ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
      _ ≤ 2 * ((n : ℝ) ^ 2 * S2 * |b - a|) + 2 * N * R ^ 2 := by linarith
      _ = 2 * (n : ℝ) ^ 2 * S2 * |b - a| + 2 * N * (M * (1 / 2 : ℝ) ^ n * |b - a|) ^ 2 := by
          rw [hR]; ring



/-- Every explicit dyadic envelope is measurable in the conditioned marks. -/
theorem price_dyad_meas {α : Type*} [MeasurableSpace α] {N : ℕ}
    (Y : α → ℝ → Fin N → Pos) (hY : ∀ i,Measurable (fun p : α × ℝ => Y p.1 p.2 i))
    (M a b : ℝ) (n : ℕ) (i : Fin N) : Measurable (fun z => priceDyadS (Y z) M a b n i) := by
  have hpiece (m k : ℕ) : Measurable (fun z : α => id_int (fun t => Y z t i) a b m k) := by
    unfold id_int
    let l := a+(k:ℝ)*(1/2:ℝ)^m*(b-a)
    let r := a+((k:ℝ)+1)*(1/2:ℝ)^m*(b-a)
    change Measurable (fun z => ∫ t in l..r,Y z t i)
    by_cases h : l≤r
    · simp_rw [intervalIntegral.integral_of_le h]
      exact (hY i).stronglyMeasurable.integral_prod_right'.measurable
    · simp_rw [intervalIntegral.integral_of_ge (le_of_not_ge h)]
      exact (hY i).stronglyMeasurable.integral_prod_right'.measurable.neg
  unfold priceDyadS
  apply Measurable.add _ measurable_const
  apply Finset.measurable_sum
  intro m hm
  have hm : (range (2^(m+1))).Nonempty := ⟨0,mem_range.mpr (by positivity)⟩
  have hm' : Measurable ((range (2^(m+1))).sup' hm (fun k z => ‖id_int (fun t => Y z t i) a b (m+1) k‖)) :=
    Finset.measurable_sup' hm (fun k _ => (hpiece (m+1) k).norm)
  convert hm' using 1
  ext z
  simp

end ChaosF.Proofs
