module

public import ChaosF.Section4.FrameDefs

/-! # Part F, Section 9: covering an interval by full blocks (L10168–10204) -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory

theorem lngB_ext_cover (H te a b C : ℝ) (hH : 0 < H) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ te) (F : ℝ → ℝ)
    (hf : ∀ u ∈ Icc 0 te, 0 ≤ F u) (hi : IntervalIntegrable F volume 0 te)
    (hblk : ∀ l < nSteps H te, (∫ u in startOf H l..endOf H te l, F u) ≤ C * H) :
    (∫ u in a..b, F u) ≤ C * (b - a + 2 * H) := by
  let m := ⌊a / H⌋₊
  let n := ⌈b / H⌉₊
  let σ := fun k : ℕ => min (startOf H k) te
  have hb₀ : 0 ≤ b := ha.trans hab
  have hte : 0 ≤ te := hb₀.trans hb
  have hleft : (m : ℝ) * H ≤ a :=
    (le_div_iff₀ hH).mp (Nat.floor_le (div_nonneg ha hH.le))
  have hright : b ≤ (n : ℝ) * H := (div_le_iff₀ hH).mp (Nat.le_ceil (b / H))
  have hmn : m ≤ n := by
    exact_mod_cast (le_of_mul_le_mul_right (hleft.trans (hab.trans hright)) hH)
  have hsteps : n ≤ nSteps H te :=
    Nat.ceil_mono (div_le_div_of_nonneg_right hb hH.le)
  have hσ₀ (k : ℕ) : 0 ≤ σ k :=
    le_min (mul_nonneg (Nat.cast_nonneg k) hH.le) hte
  have hσ₁ (k : ℕ) : σ k ≤ te := min_le_right _ _
  have hmono : Monotone σ := fun k l hkl =>
    min_le_min (mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hH.le) le_rfl
  have hiσ {k l : ℕ} (hkl : k ≤ l) : IntervalIntegrable F volume (σ k) (σ l) := by
    apply hi.mono_set
    rw [uIcc_of_le (hmono hkl), uIcc_of_le hte]
    exact Icc_subset_Icc (hσ₀ _) (hσ₁ _)
  have hm : σ m ≤ a := (min_le_left _ _).trans hleft
  have hn : b ≤ σ n := le_min hright hb
  have hfσ : 0 ≤ᵐ[volume.restrict (Ioc (σ m) (σ n))] F :=
    ae_restrict_of_forall_mem measurableSet_Ioc
      (fun u hu => hf u ⟨(hσ₀ m).trans hu.1.le, hu.2.trans (hσ₁ n)⟩)
  have hblocks : ∀ k ∈ Finset.Ico m n, (∫ u in σ k..σ (k + 1), F u) ≤ C * H := by
    intro k hk
    have hk' := (Finset.mem_Ico.mp hk).2.trans_le hsteps
    have hstart : startOf H k ≤ te :=
      (lt_div_iff₀ hH).mp ((Nat.lt_ceil).mp hk') |>.le
    have he : σ k = startOf H k := min_eq_left hstart
    rw [he]
    simpa only [σ, endOf, startOf, Nat.cast_add, Nat.cast_one] using hblk k hk'
  have hlength : ((n : ℝ) - (m : ℝ)) * H ≤ b - a + 2 * H := by
    have hm' := (div_lt_iff₀ hH).mp (Nat.lt_floor_add_one (a / H))
    have hn'' : (n : ℝ) * H < b + H := by
      have he : (b / H + 1) * H = b + H := by rw [add_mul, div_mul_cancel₀ _ hH.ne', one_mul]
      exact (mul_lt_mul_of_pos_right (Nat.ceil_lt_add_one (div_nonneg hb₀ hH.le)) hH).trans_le he.le
    linarith only [hm', hn'', show ((m : ℝ) + 1) * H = (m : ℝ) * H + H by ring,
      show ((n : ℝ) - (m : ℝ)) * H = (n : ℝ) * H - (m : ℝ) * H by ring]
  calc
    _ ≤ ∫ u in σ m..σ n, F u :=
      intervalIntegral.integral_mono_interval hm hab hn hfσ (hiσ hmn)
    _ = ∑ k ∈ Finset.Ico m n, ∫ u in σ k..σ (k + 1), F u :=
      (intervalIntegral.sum_integral_adjacent_intervals_Ico hmn (fun k _ => hiσ (Nat.le_succ k))).symm
    _ ≤ ∑ _k ∈ Finset.Ico m n, C * H := Finset.sum_le_sum hblocks
    _ = C * (((n : ℝ) - (m : ℝ)) * H) := by
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hmn]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hlength hC

#print axioms lngB_ext_cover

end ChaosF.Proofs
