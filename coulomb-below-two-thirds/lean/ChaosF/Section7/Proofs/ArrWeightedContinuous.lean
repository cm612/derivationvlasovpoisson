module

public import ChaosF.Section7.Proofs.ArrWeightedMax

/-! # Extension of the expected dyadic envelope to continuous time -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

theorem arr_weighted_continuous {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (F : ℝ → Ω → Pos) (d : ℕ) {a b M V : ℝ}
    (hab : a ≤ b) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (hF : ∀ u ∈ Icc a b, Measurable (F u))
    (hlip : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, ∀ z, ‖F v z - F u z‖ ≤ M * (v-u))
    (h : ∀ u ∈ Icc a b, ∀ v ∈ Icc u b, (∫ z, ‖F v z - F u z‖ ^ 2 ∂μ) ≤ V * (v-u)) :
    ∃ G : Ω → ℝ, Integrable G μ ∧
      (∀ z t, t ∈ Icc a b → ‖F t z - F a z‖ ≤ G z) ∧
      (∫ z, G z ∂μ) ≤ (d+1 : ℝ) * Real.sqrt (V*(b-a)) + M * ((b-a)/2^d) := by
  rcases hab.eq_or_lt with rfl | hab
  · refine ⟨fun _ => 0, integrable_const _, ?_, by simp⟩
    intro z t ht
    obtain rfl : t = a := le_antisymm ht.2 ht.1
    simp
  let δ := (b-a)/(2:ℝ)^d
  have hδ : 0 < δ := div_pos (sub_pos.mpr hab) (by positivity)
  let t := fun k : ℕ => a + (k : ℝ)*δ
  have ht₀ : t 0 = a := by simp [t]
  have htlast : t (2^d) = b := by
    simp only [t, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [δ]
    rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
    ring
  have htmono : Monotone t := fun k l hkl =>
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hkl) hδ.le)
  have htmem (k : ℕ) (hk : k ≤ 2^d) : t k ∈ Icc a b := by
    rw [← ht₀, ← htlast]
    exact ⟨htmono (Nat.zero_le k), htmono hk⟩
  let K := fun k => F (t (min k (2^d)))
  have hKm (k : ℕ) : Measurable (K k) := hF _ (htmem _ (min_le_right _ _))
  have hcell (j : ℕ) (hj : j ≤ d) (i : ℕ) (hi : i < 2^(d-j)) :
      let l := i*2^j
      let r := (i+1)*2^j
      r ≤ 2^d ∧ t l ∈ Icc a b ∧ t r ∈ Icc (t l) b ∧
        t r - t l = (2:ℝ)^j*δ := by
    intro l r
    have hlr : l ≤ r := Nat.mul_le_mul_right _ (Nat.le_succ i)
    have hr : r ≤ 2^d := calc
      _ ≤ 2^(d-j)*2^j := Nat.mul_le_mul_right _ (by omega)
      _ = 2^d := by rw [← pow_add, Nat.sub_add_cancel hj]
    refine ⟨hr, htmem _ (hlr.trans hr), ⟨htmono hlr, (htmem _ hr).2⟩, ?_⟩
    simp only [t, l, r, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
    ring
  have hcellK (j : ℕ) (hj : j ≤ d) (i : ℕ) (hi : i < 2^(d-j)) :
      Integrable (fun z => ‖K ((i+1)*2^j) z - K (i*2^j) z‖ ^ 2) μ ∧
        (∫ z, ‖K ((i+1)*2^j) z - K (i*2^j) z‖ ^ 2 ∂μ) ≤ V*((2:ℝ)^j*δ) := by
    obtain ⟨hr, hl, htr, hlen⟩ := hcell j hj i hi
    have hl' : i*2^j ≤ 2^d := (Nat.mul_le_mul_right (2^j) (Nat.le_succ i)).trans hr
    simp only [K, min_eq_left hr, min_eq_left hl']
    refine ⟨?_, (h _ hl _ htr).trans_eq (by rw [hlen])⟩
    refine (integrable_const ((M*((2:ℝ)^j*δ))^2)).mono'
      (((hF _ ⟨hl.1.trans htr.1,htr.2⟩).sub (hF _ hl)).norm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) ((hlip _ hl _ htr z).trans_eq (by rw [hlen])) 2
  have hsum (j : ℕ) (hj : j ≤ d) :
      (∑ i ∈ Finset.range (2^(d-j)), ∫ z, ‖K ((i+1)*2^j) z - K (i*2^j) z‖ ^ 2 ∂μ)
        ≤ V*(b-a) := by
    calc
      _ ≤ ∑ _i ∈ Finset.range (2^(d-j)), V*((2:ℝ)^j*δ) :=
        Finset.sum_le_sum fun i hi => (hcellK j hj i (Finset.mem_range.mp hi)).2
      _ = _ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
        calc
          _ = V * (((2:ℝ)^(d-j) * 2^j) * δ) := by ring
          _ = _ := by
            rw [← pow_add, Nat.sub_add_cancel hj]
            dsimp [δ]
            rw [mul_div_cancel₀ _ (by positivity : (2:ℝ)^d ≠ 0)]
  obtain ⟨G, hGi, hG, hE⟩ := arr_weighted_max μ K d (V*(b-a))
    (mul_nonneg hV (sub_nonneg.mpr hab.le)) hKm
    (fun j hj i hi => (hcellK j hj i hi).1) hsum
  refine ⟨fun z => G z + M*δ, hGi.add (integrable_const _), ?_, ?_⟩
  · intro z v hv
    let k := ⌊(v-a)/δ⌋₊
    have hlo : (k:ℝ) ≤ (v-a)/δ := Nat.floor_le (div_nonneg (sub_nonneg.mpr hv.1) hδ.le)
    have hhi : (v-a)/δ < (k:ℝ)+1 := Nat.lt_floor_add_one _
    have hk : k ≤ 2^d := by
      have ht' : v ≤ t (2^d) := htlast ▸ hv.2
      have hlast : (v-a)/δ ≤ ((2^d : ℕ) : ℝ) :=
        (div_le_iff₀ hδ).mpr (by dsimp [t] at ht'; linarith)
      exact Nat.cast_le.mp (hlo.trans hlast)
    have htt : t k ≤ v := by
      have := (le_div_iff₀ hδ).mp hlo
      dsimp [t]
      linarith
    have hrem : v-t k ≤ δ := by
      have := (div_lt_iff₀ hδ).mp hhi
      dsimp [t]
      nlinarith
    have hGk := hG z k hk
    simp only [K, min_eq_left hk, Nat.zero_min, ht₀] at hGk
    calc
      ‖F v z - F a z‖ ≤ ‖F v z - F (t k) z‖ + ‖F (t k) z - F a z‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (F v z - F (t k) z) (F (t k) z - F a z)
      _ ≤ M*δ + G z := add_le_add
        ((hlip _ (htmem _ hk) _ ⟨htt,hv.2⟩ z).trans (mul_le_mul_of_nonneg_left hrem hM)) hGk
      _ = _ := add_comm _ _
  · rw [integral_add hGi (integrable_const _), integral_const, probReal_univ, one_smul]
    exact add_le_add hE le_rfl

end ChaosF.Proofs
