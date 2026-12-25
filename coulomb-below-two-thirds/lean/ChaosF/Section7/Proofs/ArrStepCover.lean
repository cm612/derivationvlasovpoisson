module

public import ChaosF.MathlibImports
public import ChaosF.Setting.Basic

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- Two nonnegative quantities in the same floor cell differ by at most the cell width. -/
theorem arr_step_floor_diameter {A B h : ℝ} (hh : 0 < h) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (heq : ⌊A / h⌋₊ = ⌊B / h⌋₊) : |A - B| ≤ h := by
  have hAl := Nat.floor_le (div_nonneg hA hh.le)
  have hAu := Nat.lt_floor_add_one (A / h)
  have hBl := Nat.floor_le (div_nonneg hB hh.le)
  have hBu := Nat.lt_floor_add_one (B / h)
  rw [heq] at hAl hAu
  have hAB : (A - B) / h < 1 := by
    rw [sub_div]
    linarith only [hAu, hBl]
  have hBA : (B - A) / h < 1 := by
    rw [sub_div]
    linarith only [hBu, hAl]
  have hu := (div_lt_iff₀ hh).mp hAB
  have hl := (div_lt_iff₀ hh).mp hBA
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hu]⟩

/-- A path controlled by the increasing variation parameter `f` admits one
covering ball of radius `h` per occupied floor cell. -/
theorem arr_step_cover (x : ℝ → Pos) (a b h : ℝ) (hab : a ≤ b) (hh : 0 < h)
    (f : ℝ → ℝ) (_hf : ContinuousOn f (Icc a b))
    (hm : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v → ‖x v - x u‖ ≤ f v - f u) :
    ∃ C : Finset Pos, (C.card : ℝ) ≤ 1 + (f b - f a) / h ∧
      ∀ t ∈ Icc a b, ∃ c ∈ C, ‖x t - c‖ ≤ h := by
  classical
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hfmono : MonotoneOn f (Icc a b) := fun u hu v hv huv =>
    sub_nonneg.mp ((norm_nonneg _).trans (hm u hu v hv huv))
  let idx := fun t => ⌊(f t - f a) / h⌋₊
  let T := (Finset.range (idx b + 1)).filter (fun k => ∃ t ∈ Icc a b, idx t = k)
  have hex (k : T) : ∃ t ∈ Icc a b, idx t = (k : ℕ) := (Finset.mem_filter.mp k.property).2
  choose u hu hidx using hex
  let C := T.attach.image (fun k => x (u k))
  refine ⟨C, ?_, ?_⟩
  · have hcard : C.card ≤ idx b + 1 := calc
      _ ≤ T.attach.card := Finset.card_image_le
      _ = T.card := Finset.card_attach
      _ ≤ _ := (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)
    have hcardR : (C.card : ℝ) ≤ (idx b : ℝ) + 1 := by exact_mod_cast hcard
    have hfloor : (idx b : ℝ) ≤ (f b - f a) / h :=
      Nat.floor_le (div_nonneg (sub_nonneg.mpr (hfmono ha hb hab)) hh.le)
    linarith only [hcardR, hfloor]
  · intro t ht
    have hle : idx t ≤ idx b := Nat.floor_mono
      (div_le_div_of_nonneg_right (sub_le_sub_right (hfmono ht hb ht.2) _) hh.le)
    have hmem : idx t ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), t, ht, rfl⟩
    let k : T := ⟨idx t, hmem⟩
    refine ⟨x (u k), Finset.mem_image.mpr ⟨k, Finset.mem_attach _ _, rfl⟩, ?_⟩
    have heq : idx t = idx (u k) := (hidx k).symm
    have hdist := arr_step_floor_diameter hh
      (sub_nonneg.mpr (hfmono ha ht ht.1)) (sub_nonneg.mpr (hfmono ha (hu k) (hu k).1)) heq
    rw [sub_sub_sub_cancel_right] at hdist
    rcases le_total (u k) t with h₁ | h₂
    · exact (hm _ (hu k) _ ht h₁).trans ((le_abs_self _).trans hdist)
    · rw [norm_sub_rev]
      have hh' := hm _ ht _ (hu k) h₂
      linarith only [hh', (abs_le.mp hdist).1]

end ChaosF.Proofs
