module

public import ChaosF.Section7.Proofs.MkrGateLip
public import ChaosF.Section7.SignedDefs

/-! # Part F, marker block: change of the class of the other offsets (MkrRestore)

Pointwise reductions for the first clause of `marker_restore`:
* `mkr_xmk_eq_mul`: `Xmk` of a class is the common marker difference times `Xval` of the class (marker_factor);
* `mkr_abs_xmk_le`: hence `|Xmk C₁ - Xmk C₂| ≤ |Xval C₁ - Xval C₂|`;
* `mkr_split_abs`: the multiplier change `|Δc| |W₁| + c |W₁ - W₂|`;
* `mkr_mult_price_bound`: the multiplier of a pair changes only through the labels of the pairs moved from the frozen set to the offsets.
-/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory Classical
open ChaosF.Proofs
open scoped NNReal
open S6

theorem mkr_mark_mem {F : Pred} {N : ℕ} (s : ℝ) (Z : Config N) (hP : F.P.Ok) (E : ℝ → ℝ)
    (hE : ∀ t, E t ∈ Icc (0:ℝ) 1) (i j : Fin N) :
    F.mark s Z E i j ∈ Icc (0:ℝ) 1 := by
  have hw : ∀ l k, F.mw s Z E l k ∈ Icc (0:ℝ) 1 := fun l k =>
    pi_markerW_bounds E hE F.P.ωm (fun r => hP.ωm.2.1 r) F.P.ψm (fun x => hP.ψm.nonneg x) hP.ψm.one _ _ _ _
  have hf : ∀ l k, 1 - F.mw s Z E l k ∈ Icc (0:ℝ) 1 := fun l k =>
    ⟨by linarith [(hw l k).2], by linarith [(hw l k).1]⟩
  unfold Pred.mark
  refine ⟨Finset.prod_nonneg fun k _ => mul_nonneg (hf i k).1 (hf j k).1, ?_⟩
  apply Finset.prod_le_one₀
  · intro k _
    exact mul_nonneg (hf i k).1 (hf j k).1
  · intro k _
    exact mul_le_one₀ (hf i k).2 (hf j k).1 (hf j k).2

/-- The offsets of the matched pair and the other pairs: marker_factor identifies the marks of all classes. -/
theorem mkr_xmk_eq_mul {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (E₁ E₂ : ℝ → ℝ)
    (J : Set ℝ) (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (C : Finset (Fin n))
    (ω : Fin n → Pos × Pos) (e : Fin n)
    (hC : ∀ E ∈ ({E₁, E₂} : Set (ℝ → ℝ)),
      F.mark s (shift Zh (freeze M C e (glue M ξ ω))) E (M e).1 (M e).2 = F.mark s (shift Zh (glue M ξ ω)) E (M e).1 (M e).2) :
    Xmk F s E₁ E₂ Zh J M ξ C ω e =
      (F.mark s (shift Zh (glue M ξ ω)) E₁ (M e).1 (M e).2 - F.mark s (shift Zh (glue M ξ ω)) E₂ (M e).1 (M e).2) *
        F.Xval s Zh J M ξ C ω e := by
  unfold Xmk
  dsimp only
  rw [hC E₁ (by simp), hC E₂ (by simp)]

theorem mkr_abs_xmk_le (a b m : ℝ) (hm : |m| ≤ 1) : |m * a - m * b| ≤ |a - b| := by
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hm

/-- Splitting a product of a multiplier `a₂ ∈ [0,1]` and a change of the multiplier. -/
theorem mkr_split_abs (a₁ a₂ w₁ w₂ : ℝ) (h₂ : a₂ ∈ Icc (0:ℝ) 1) :
    |a₁ * w₁ - a₂ * w₂| ≤ |a₁ - a₂| * |w₁| + |w₁ - w₂| := by
  have e : a₁ * w₁ - a₂ * w₂ = (a₁ - a₂) * w₁ + a₂ * (w₁ - w₂) := by ring
  have ha : |a₂| ≤ 1 := by rw [abs_of_nonneg h₂.1]; exact h₂.2
  have hb : |a₂| * |w₁ - w₂| ≤ |w₁ - w₂| := mul_le_of_le_one_left (abs_nonneg _) ha
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  linarith

theorem mkr_matching_ne {N n : ℕ} {M : Fin n → Fin N × Fin N} (hM : IsMatching M) {e d : Fin n}
    (h : e ≠ d) : (M e).1 ≠ (M d).1 ∧ (M e).1 ≠ (M d).2 ∧ (M e).2 ≠ (M d).1 ∧ (M e).2 ≠ (M d).2 := by
  refine ⟨fun h' => h (Sum.inl_injective (hM (by simpa using h'))),
    fun h' => Sum.inl_ne_inr (hM (by simpa using h')),
    fun h' => Sum.inr_ne_inl (hM (by simpa using h')),
    fun h' => h (Sum.inr_injective (hM (by simpa using h')))⟩

theorem mkr_glue_unit {N n : ℕ} (M : Fin n → Fin N × Fin N) (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (l : Fin N) :
    ‖glue M ξ ω l‖ ≤ 1 := by
  unfold glue clip
  split_ifs <;> simp_all

/-- The labels of the pairs of `C₂` other than `e` that are not in `C₁`: the offsets that change between the two classes. -/
def mkrMoved {N n : ℕ} (M : Fin n → Fin N × Fin N) (C₁ C₂ : Finset (Fin n)) (e : Fin n) : Finset (Fin N) :=
  ((C₂.erase e).filter (fun d => d ∉ C₁)).biUnion fun d => {(M d).1, (M d).2}

theorem mkr_freeze_moved {N n : ℕ} (M : Fin n → Fin N × Fin N) (C₁ C₂ : Finset (Fin n))
    (hC : C₁ ⊆ C₂) (e : Fin n) (u : Fin N → Pos) (k : Fin N) (hk : k ∉ mkrMoved M C₁ C₂ e) :
    freeze M C₁ e u k = freeze M C₂ e u k := by
  have hiff : (∃ d ∈ C₁.erase e, k = (M d).1 ∨ k = (M d).2) ↔
      (∃ d ∈ C₂.erase e, k = (M d).1 ∨ k = (M d).2) := by
    constructor
    · rintro ⟨d, hd, hk'⟩
      exact ⟨d, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, hC (Finset.mem_erase.mp hd).2⟩, hk'⟩
    · rintro ⟨d, hd, hk'⟩
      by_cases hdC : d ∈ C₁
      · exact ⟨d, Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hd).1, hdC⟩, hk'⟩
      · exfalso
        apply hk
        unfold mkrMoved
        rw [Finset.mem_biUnion]
        exact ⟨d, Finset.mem_filter.mpr ⟨hd, hdC⟩, by simp [hk']⟩
  dsimp only [freeze]
  by_cases h1 : ∃ d ∈ C₁.erase e, k = (M d).1 ∨ k = (M d).2
  · rw [if_pos h1, if_pos (hiff.mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2))]

theorem mkr_freeze_self {N n : ℕ} {M : Fin n → Fin N × Fin N} (hM : IsMatching M) (C : Finset (Fin n))
    (e : Fin n) (u : Fin N → Pos) (l : Fin N) (hl : l = (M e).1 ∨ l = (M e).2) :
    freeze M C e u l = u l := by
  dsimp only [freeze]
  rw [if_neg]
  rintro ⟨d, hd, h⟩
  have hde : e ≠ d := Ne.symm (Finset.mem_erase.mp hd).1
  obtain ⟨a1, a2, a3, a4⟩ := mkr_matching_ne hM hde
  rcases hl with hl | hl <;> rcases h with h | h
  · exact a1 (hl.symm.trans h)
  · exact a2 (hl.symm.trans h)
  · exact a3 (hl.symm.trans h)
  · exact a4 (hl.symm.trans h)

theorem mkr_freeze_unit {N n : ℕ} (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n)
    (u : Fin N → Pos) (hu : ∀ l, ‖u l‖ ≤ 1) (l : Fin N) : ‖freeze M C e u l‖ ≤ 1 := by
  dsimp only [freeze]
  split_ifs
  · simp
  · exact hu l

/-- The change of the multiplier of the pair `e` between the classes `C₁ ⊆ C₂`: only the moved labels count. -/
theorem mkr_mult_price_bound {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) {Lφ Lχ : ℝ≥0} (hφ : LipschitzWith Lφ F.P.φ) (hχ : LipschitzWith Lχ F.P.χ)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hRf : scRf N ≤ scYf N) (hRv : scRf N ≤ scYv N) (hVU : scYv N ≤ scUv N)
    {n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M) (u : Fin N → Pos) (hu : ∀ l, ‖u l‖ ≤ 1)
    (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n) :
    |F.mult s (shift Zh (freeze M C₁ e u)) (M e).1 (M e).2 - F.mult s (shift Zh (freeze M C₂ e u)) (M e).1 (M e).2| ≤
      ((Lχ:ℝ)*(162000+8400*(Lφ:ℝ))*gz 2 N) * ∑ k ∈ mkrMoved M C₁ C₂ e, (F.Bw s Zh (Icc F.α F.θ) (M e).1 k + F.Bw s Zh (Icc F.α F.θ) (M e).2 k) :=
  restore_mult_price s Zh _ _ P Bs T pad Cf cf h hP hφ hχ hexp
    (fun l => mkr_freeze_unit M C₁ e u hu l) (fun l => mkr_freeze_unit M C₂ e u hu l) (M e).1 (M e).2
    (mkrMoved M C₁ C₂ e)
    (mkr_freeze_self hM C₁ e u _ (Or.inl rfl) |>.trans (mkr_freeze_self hM C₂ e u _ (Or.inl rfl)).symm)
    (mkr_freeze_self hM C₁ e u _ (Or.inr rfl) |>.trans (mkr_freeze_self hM C₂ e u _ (Or.inr rfl)).symm)
    (fun k hk => mkr_freeze_moved M C₁ C₂ hC e u k hk) hR hτ hRf hRv hVU

end ChaosF.S7
