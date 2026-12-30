module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PrcProbA
public import ChaosF.Section4.Proofs.RatioGeometry

/-! # Part F, Section 4: the path difference of two marks (P1, helper)

The difference `t ↦ path t z - path t z'` of two Vlasov characteristics on the step is
continuous, its position has derivative the velocity difference, its velocity has derivative
bounded by `Cf` times the position difference, and it is `z - z'` at the start time. -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem prc_diff_deriv {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (back : Bool) (z z' : Phase) :
    ContinuousOn (fun t => I.path E back t z - I.path E back t z') (Icc I.a I.b) ∧
    (∀ t ∈ Icc I.a I.b, HasDerivWithinAt (fun t => (I.path E back t z - I.path E back t z').1)
        (I.path E back t z - I.path E back t z').2 (Icc I.a I.b) t) ∧
    (∀ t ∈ Icc I.a I.b, HasDerivWithinAt (fun t => (I.path E back t z - I.path E back t z').2)
        (RepulsiveChaos.E E.f t (I.path E back t z).1 - RepulsiveChaos.E E.f t (I.path E back t z').1)
        (Icc I.a I.b) t) ∧
    (∀ t ∈ Icc I.a I.b, ‖RepulsiveChaos.E E.f t (I.path E back t z).1 -
        RepulsiveChaos.E E.f t (I.path E back t z').1‖ ≤ Cf * ‖(I.path E back t z - I.path E back t z').1‖) := by
  have hwin := miss_padded hE ht
  have hs := miss_from_mem ht back
  have hd : ∀ t ∈ Icc I.a I.b, ∀ w : Phase, HasDerivAt (fun u => I.path E back u w)
      ((I.path E back t w).2, RepulsiveChaos.E E.f t (I.path E back t w).1) t :=
    fun t ht₁ w => hE.flow.deriv _ (hwin hs) t (hwin ht₁) w
  have hfst : ∀ t ∈ Icc I.a I.b, ∀ w : Phase, HasDerivAt (fun u => (I.path E back u w).1)
      (I.path E back t w).2 t := fun t ht₁ w =>
    (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hd t ht₁ w)
  have hsnd : ∀ t ∈ Icc I.a I.b, ∀ w : Phase, HasDerivAt (fun u => (I.path E back u w).2)
      (RepulsiveChaos.E E.f t (I.path E back t w).1) t := fun t ht₁ w =>
    (ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.comp_hasDerivAt t (hd t ht₁ w)
  refine ⟨(ratio_path_cont I E hE ht back z).sub (ratio_path_cont I E hE ht back z'), ?_, ?_, ?_⟩
  · intro t ht₁
    exact ((hfst t ht₁ z).sub (hfst t ht₁ z')).hasDerivWithinAt
  · intro t ht₁
    exact ((hsnd t ht₁ z).sub (hsnd t ht₁ z')).hasDerivWithinAt
  · intro t ht₁
    have hF := (dns_reference_field_lip hE.data t (hwin ht₁)).dist_le_mul
      (I.path E back t z).1 (I.path E back t z').1
    rw [dist_eq_norm, dist_eq_norm] at hF
    exact hF

theorem prc_diff_self {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (back : Bool) (z z' : Phase) :
    I.path E back (I.from' back) z - I.path E back (I.from' back) z' = z - z' := by
  have hwin := miss_padded hE ht
  have hs := miss_from_mem ht back
  unfold Step.path
  rw [hE.flow.self _ (hwin hs), hE.flow.self _ (hwin hs)]

/-- A mesh point of spacing `δ = r/(3u)` on the step, close to the minimiser of the position
distance, at which both differences are small. -/
theorem prc_mesh_point {N : ℕ} (I : Step N) (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf)
    (ht : I.InTime E.T) (hN : 2 ≤ N) (back : Bool) (z z' : Phase) (r u δ : ℝ)
    (hsmall : Cf * I.h ≤ 1 / 16) (hsmall2 : Cf * I.h ^ 2 ≤ 1 / 16) (hh0 : 0 < I.h) (hh1 : I.h ≤ 1)
    (hε : E.ε N ≤ r) (hru : r / I.h ≤ u) (hpr : I.pr E back z z' ≤ r) (hpu : I.pu E back z z' ≤ u)
    (hδdef : δ = r / (3 * u)) :
    ∃ k : ℕ, k ≤ ⌊3 * (u * I.h / r)⌋₊ ∧ I.a + k * δ ∈ Icc I.a I.b ∧
      ‖(I.path E back (I.a + k * δ) z).1 - (I.path E back (I.a + k * δ) z').1‖ ≤ 2 * r ∧
      ‖(I.path E back (I.a + k * δ) z).2 - (I.path E back (I.a + k * δ) z').2‖ ≤ 3 * u := by
  have he : 0 < E.ε N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have hr : 0 < r := lt_of_lt_of_le he hε
  have hu : 0 < u := lt_of_lt_of_le (div_pos hr hh0) hru
  have hr' : r ≠ 0 := hr.ne'
  have hu' : u ≠ 0 := hu.ne'
  have hrh : r ≤ I.h * u := by
    have := (div_le_iff₀ hh0).1 hru
    linarith [mul_comm u I.h]
  obtain ⟨-, -, -, s₀, hs₀, hpr₀⟩ := ratio_price_min I E hE ht hN back z z'
  have hX0 : ‖(I.path E back s₀ z).1 - (I.path E back s₀ z').1‖ ≤ r := by
    have h1 : ‖(I.path E back s₀ z).1 - (I.path E back s₀ z').1‖ ≤
        ratioRho I E back z z' s₀ := le_max_right _ _
    rw [← hpr₀] at h1
    linarith
  have hVt₀ : ‖(I.path E back (I.from' back) z - I.path E back (I.from' back) z').2‖ ≤ u := by
    rw [prc_diff_self I E hE ht back z z', Prod.snd_sub]
    have : ‖z.2 - z'.2‖ ≤ I.pu E back z z' := le_max_left _ _
    linarith
  have hcore := prc_core (fun t => I.path E back t z - I.path E back t z')
    (fun t => RepulsiveChaos.E E.f t (I.path E back t z).1 -
      RepulsiveChaos.E E.f t (I.path E back t z').1)
    I.a I.b I.h Cf r u s₀ (I.from' back) ht.order (by linarith [ht.length]) (prc_diff_deriv I E hE ht back z z').1
    (prc_diff_deriv I E hE ht back z z').2.1 (prc_diff_deriv I E hE ht back z z').2.2.1
    (prc_diff_deriv I E hE ht back z z').2.2.2 hE.data.C_pos.le hh0 hh1 hsmall hsmall2 hs₀
    hX0 hr.le hrh (miss_from_mem ht back) hVt₀
  obtain ⟨hVb, hPb⟩ := hcore
  have hδ : 0 < δ := by rw [hδdef]; exact div_pos hr (by linarith)
  have hkey : 3 * (u * I.h / r) * δ = I.h := by
    rw [hδdef]; field_simp
  have hq0 : 0 ≤ (s₀ - I.a) / δ := div_nonneg (by linarith [hs₀.1]) hδ.le
  have hq1 : (s₀ - I.a) / δ ≤ 3 * (u * I.h / r) := by
    rw [div_le_iff₀ hδ, hkey]
    linarith [hs₀.2, ht.length]
  set k := ⌊(s₀ - I.a) / δ⌋₊ with hkdef
  have hk1 : (k : ℝ) ≤ (s₀ - I.a) / δ := Nat.floor_le hq0
  have hk2 : (s₀ - I.a) / δ < k + 1 := Nat.lt_floor_add_one _
  have hk1' : (k : ℝ) * δ ≤ s₀ - I.a := (le_div_iff₀ hδ).1 hk1
  have hk2' : s₀ - I.a < (k + 1) * δ := (div_lt_iff₀ hδ).1 hk2
  have hkδ : 0 ≤ (k : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ.le
  have hmem : I.a + k * δ ∈ Icc I.a I.b :=
    ⟨by linarith, by linarith [hs₀.2]⟩
  have hdist : |I.a + k * δ - s₀| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have hA : ‖(I.path E back (I.a + k * δ) z).1 - (I.path E back (I.a + k * δ) z').1 -
      ((I.path E back s₀ z).1 - (I.path E back s₀ z').1)‖ ≤ 2 * u * |I.a + k * δ - s₀| :=
    hPb _ hmem
  have hB : 2 * u * |I.a + k * δ - s₀| ≤ 2 * u * δ :=
    mul_le_mul_of_nonneg_left hdist (by linarith)
  have h2uδ : 2 * u * δ = 2 * r / 3 := by
    rw [hδdef]; field_simp
  have htri := norm_sub_norm_le ((I.path E back (I.a + k * δ) z).1 - (I.path E back (I.a + k * δ) z').1)
    ((I.path E back s₀ z).1 - (I.path E back s₀ z').1)
  have hv : ‖(I.path E back (I.a + k * δ) z).2 - (I.path E back (I.a + k * δ) z').2‖ ≤ 2 * u :=
    hVb _ hmem
  refine ⟨k, Nat.floor_le_floor hq1, hmem, ?_, ?_⟩
  · linarith
  · linarith

end ChaosF.Proofs
