module
public import RepulsiveChaos.Restart.Variation.Assembly.Defs

/-! Section D of the plan `VariationAssemblySplit.lean`: algebra of colour sums (pure, no probability). -/

@[expose] public section
namespace RepulsiveChaos.VariationAssembly
open MeasureTheory Set
open Classical

/-- A finite sum over `A` is the sum over all indices with an indicator of `A`. -/
theorem colourSum_mem_ite {N : ℕ} {M : Type*} [AddCommMonoid M] (A : Finset (Fin N)) (F : Fin N → M) :
    ∑ x ∈ A, F x = ∑ x, if x ∈ A then F x else 0 := by
  rw [← Finset.sum_filter]
  congr 1
  ext x
  simp

/-- Splitting off the index `j` from a sum over `k ≠ i` (for `i ≠ j`). -/
theorem colourSum_split_pt {N : ℕ} {M : Type*} [AddCommMonoid M] (i j : Fin N) (hij : i ≠ j) (F : Fin N → M) :
    ∑ k ∈ Finset.univ.filter (fun k => k ≠ i), F k = ∑ k, (if k ≠ i ∧ k ≠ j then F k else 0) + F j := by
  have h : ∀ k, (if k ≠ i then F k else 0) = (if k ≠ i ∧ k ≠ j then F k else 0) + (if j = k then F k else 0) := by
    intro k
    by_cases hkj : k = j
    · rw [hkj]
      simp [hij.symm]
    · by_cases hki : k = i
      · rw [hki]
        simp [hij.symm]
      · simp [hki, hkj, Ne.symm hkj]
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun k _ => h k), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

/-- An `if` around a sum pushed inside the sum. -/
theorem colour_ite_sum_zero {N : ℕ} {M : Type*} [AddCommMonoid M] (P : Prop) [Decidable P]
    (s : Finset (Fin N)) (f : Fin N → M) :
    (if P then ∑ x ∈ s, f x else 0) = ∑ x ∈ s, if P then f x else 0 := by
  split_ifs <;> simp

/-- (VD1) The colour sum of `signed_colour_average_sources` for the colouring `κ` and the list `S` is the VT5 sum. -/
theorem signed_colour_sum_eq {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) :
    ∑ i, ∑ j, ∑ k, (if κ i = true ∧ κ j = false ∧ κ k = true ∧ i ≠ j ∧ k ≠ i then
        (if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0) else 0) =
      ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1) := by
  have e1 : colourT κ ∩ S = Finset.univ.filter (fun i => κ i = true ∧ i ∈ S) := by
    ext i; simp [colourT]
  have e2 : colourF κ ∩ S = Finset.univ.filter (fun j => κ j = false ∧ j ∈ S) := by
    ext j; simp [colourF]
  have e3 : ∀ i, (colourT κ).filter (fun k => k ≠ i) = Finset.univ.filter (fun k => κ k = true ∧ k ≠ i) := by
    intro i; ext k; simp [colourT]
  simp only [e1, e2, e3, map_sum, Finset.sum_filter, colour_ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => Finset.sum_congr rfl (fun k _ => ?_)))
  split_ifs <;> simp_all

/-- (VD1') `classCoef` on the class `I_κ` is the sum over the other sources in `I_κ`. -/
theorem classCoef_eq {N : ℕ} (δ σ : ℝ) (back : Bool) (ell bound : ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (a b : ℝ) (κ : Fin N → Bool) (Z : Config N) (i : Fin N) (hi : κ i = true) :
    classCoef δ σ back ell bound f φ a b κ Z i =
      ∑ k ∈ (colourT κ).filter (fun k => k ≠ i),
        (clipImpulse ell bound (impulseAtEnd δ σ N back f φ a b (Z i) (Z k))).1 := by
  unfold classCoef
  rw [if_pos hi]
  unfold coefficient
  rw [Prod.fst_sum]

/-- (VD2) Splitting off the source `k = j` of the full coefficient. -/
theorem signed_full_split {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k).1 =
      (∑ i, ∑ j, ∑ k, (if i ≠ j ∧ k ≠ i ∧ k ≠ j then (if i ∈ S ∧ j ∈ S then G i j (Cv i k).1 else 0) else 0)) +
        ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (Cv i j).1 := by
  have hsplit : ∀ i j : Fin N, i ≠ j → G i j (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k).1 =
      ∑ k, (if k ≠ i ∧ k ≠ j then G i j (Cv i k).1 else 0) + G i j (Cv i j).1 := by
    intro i j hij
    rw [Prod.fst_sum, map_sum, colourSum_split_pt i j hij]
  have hL : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), G i j (∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k).1 =
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), ((∑ k, (if k ≠ i ∧ k ≠ j then G i j (Cv i k).1 else 0)) + G i j (Cv i j).1) :=
    Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j hj => hsplit i j (Finset.mem_filter.1 hj).2))
  rw [hL]
  simp only [Finset.sum_add_distrib]
  congr 1
  rw [colourSum_mem_ite S]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  by_cases hi : i ∈ S
  · simp only [if_pos hi]
    rw [Finset.sum_filter, colourSum_mem_ite S]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    by_cases hj : j ∈ S <;> by_cases hij : i ≠ j <;> simp [hi, hj, hij]
  · simp only [if_neg hi]
    symm
    exact Finset.sum_eq_zero (fun j _ => Finset.sum_eq_zero (fun k _ => by simp [hi]))

/-- The number of elements of a finset of `Fin N`, as a real number. -/
theorem colourSum_card_le {N : ℕ} (s : Finset (Fin N)) : (s.card : ℝ) ≤ N := by
  have h : s.card ≤ N := (Finset.card_le_univ s).trans (le_of_eq (Fintype.card_fin N))
  exact_mod_cast h

/-- (VD3) The positive colour sum of `positive_colour_average` is the VT6 sum. -/
theorem positive_colour_sum_eq {N : ℕ} (S : Finset (Fin N)) (M₀ : Fin N → Fin N → ℝ → ℝ) (K₂ : ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) :
    ∑ i, ∑ j, (if κ i = true ∧ κ j = false ∧ i ≠ j then
        (fun i j x => if i ∈ S ∧ j ∈ S then M₀ i j (K₂*x) else 0) i j
          (2*‖∑ k, (if κ k = true ∧ k ≠ i then Cv i k else 0)‖) else 0) =
      ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        M₀ i j (K₂*(2*‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cv i k‖)) := by
  have e1 : colourT κ ∩ S = Finset.univ.filter (fun i => κ i = true ∧ i ∈ S) := by
    ext i; simp [colourT]
  have e2 : colourF κ ∩ S = Finset.univ.filter (fun j => κ j = false ∧ j ∈ S) := by
    ext j; simp [colourF]
  have e3 : ∀ i, (colourT κ).filter (fun k => k ≠ i) = Finset.univ.filter (fun k => κ k = true ∧ k ≠ i) := by
    intro i; ext k; simp [colourT]
  simp only [e1, e2, e3, Finset.sum_filter, colour_ite_sum_zero]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  split_ifs <;> simp_all

/-- (VD4) `M(a+b) ≤ M(2a) + M(2b)` for monotone nonnegative `M`, pointwise form. -/
theorem colourSum_mono_split (M : ℝ → ℝ) (hmono : Monotone M) (hnn : ∀ x, 0 ≤ M x) (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (x a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ≤ a + b) :
    M (K₁*x) ≤ M ((2*K₁)*a) + M ((2*K₁)*b) := by
  rcases le_total a b with hab | hab
  · have h1 : K₁*x ≤ (2*K₁)*b := by nlinarith
    have := hmono h1
    linarith [hnn ((2*K₁)*a)]
  · have h1 : K₁*x ≤ (2*K₁)*a := by nlinarith
    have := hmono h1
    linarith [hnn ((2*K₁)*b)]

/-- (VD4) The split of the source `k = j` in the positive sum. -/
theorem positive_full_split {N : ℕ} (S : Finset (Fin N)) (M₀ : Fin N → Fin N → ℝ → ℝ)
    (hmono : ∀ i j, Monotone (M₀ i j)) (hnn : ∀ i j x, 0 ≤ M₀ i j x) (K₁ : ℝ) (hK₁ : 0 ≤ K₁)
    (Cv : Fin N → Fin N → Phase × ℝ) :
    ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j (K₁*‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖) ≤
      (∑ i, ∑ j, (if i ≠ j then (fun i j x => if i ∈ S ∧ j ∈ S then M₀ i j ((2*K₁)*x) else 0) i j
        ‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖ else 0)) +
      ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j ((2*K₁)*‖Cv i j‖) := by
  -- the pointwise split, and the step to the full sums
  set F : Fin N → Fin N → ℝ := fun i j => if i ≠ j then (fun i j x => if i ∈ S ∧ j ∈ S then M₀ i j ((2*K₁)*x) else 0) i j
    ‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖ else 0 with hF
  have hF0 : ∀ i j, 0 ≤ F i j := by
    intro i j
    simp only [hF]
    split_ifs <;> first | exact hnn _ _ _ | exact le_rfl
  have hstep : ∀ i ∈ S, ∀ j ∈ S.filter (fun j => i ≠ j),
      M₀ i j (K₁*‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖) ≤
        F i j + M₀ i j ((2*K₁)*‖Cv i j‖) := by
    intro i hi j hj
    have hij : i ≠ j := (Finset.mem_filter.1 hj).2
    have hjS : j ∈ S := (Finset.mem_filter.1 hj).1
    have hsplit := colourSum_split_pt (M := Phase × ℝ) i j hij (Cv i)
    have hnorm : ‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖ ≤
        ‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖ + ‖Cv i j‖ := by
      rw [hsplit]
      exact norm_add_le _ _
    have hkey := colourSum_mono_split (M₀ i j) (hmono i j) (hnn i j) K₁ hK₁
      (‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖) (‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖)
      (‖Cv i j‖) (norm_nonneg _) (norm_nonneg _) hnorm
    have hFij : F i j = M₀ i j ((2*K₁)*‖∑ k, (if k ≠ i ∧ k ≠ j then Cv i k else 0)‖) := by
      rw [hF]
      simp [hij, hi, hjS]
    rw [hFij]
    exact hkey
  have hA : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j ≤ ∑ i, ∑ j, F i j := by
    have hsub : ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j ≤ ∑ i ∈ S, ∑ j, F i j :=
      Finset.sum_le_sum (fun i _ => Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun j _ _ => hF0 i j))
    exact hsub.trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun i _ _ => Finset.sum_nonneg (fun j _ => hF0 i j)))
  calc ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j (K₁*‖∑ k ∈ Finset.univ.filter (fun k => k ≠ i), Cv i k‖)
      ≤ ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), (F i j + M₀ i j ((2*K₁)*‖Cv i j‖)) :=
        Finset.sum_le_sum (fun i hi => Finset.sum_le_sum (fun j hj => hstep i hi j hj))
    _ = (∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), F i j) +
          ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j ((2*K₁)*‖Cv i j‖) := by
        simp only [Finset.sum_add_distrib]
    _ ≤ (∑ i, ∑ j, F i j) + ∑ i ∈ S, ∑ j ∈ S.filter (fun j => i ≠ j), M₀ i j ((2*K₁)*‖Cv i j‖) :=
        add_le_add hA le_rfl
    _ = _ := rfl

/-- (VD5) Crude bound of a signed colour sum. -/
theorem signed_sum_crude {N : ℕ} (S : Finset (Fin N)) (G : Fin N → Fin N → Phase →L[ℝ] ℝ)
    (Cv : Fin N → Fin N → Phase × ℝ) (κ : Fin N → Bool) (Cg Cc : ℝ) (hCg : 0 ≤ Cg) (hCc : 0 ≤ Cc)
    (hG : ∀ i j, ‖G i j‖ ≤ Cg) (hC : ∀ i k, ‖(Cv i k).1‖ ≤ Cc) :
    |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)| ≤ (N:ℝ)^3*Cg*Cc := by
  have hsumb : ∀ i, ‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1‖ ≤ (N:ℝ)*Cc := by
    intro i
    calc ‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1‖
        ≤ ∑ k ∈ (colourT κ).filter (fun k => k ≠ i), ‖(Cv i k).1‖ := norm_sum_le _ _
      _ ≤ ∑ k ∈ (colourT κ).filter (fun k => k ≠ i), Cc := Finset.sum_le_sum (fun k _ => hC i k)
      _ = ((colourT κ).filter (fun k => k ≠ i)).card • Cc := Finset.sum_const _
      _ = (((colourT κ).filter (fun k => k ≠ i)).card : ℝ) * Cc := nsmul_eq_mul _ _
      _ ≤ (N:ℝ) * Cc := mul_le_mul_of_nonneg_right
          (colourSum_card_le _) hCc
  have hterm : ∀ i j, |G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)| ≤ Cg*((N:ℝ)*Cc) := by
    intro i j
    rw [← Real.norm_eq_abs]
    calc ‖G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)‖
        ≤ ‖G i j‖ * ‖∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1‖ := (G i j).le_opNorm _
      _ ≤ Cg * ((N:ℝ)*Cc) := mul_le_mul (hG i j) (hsumb i) (norm_nonneg _) hCg
  have hX : 0 ≤ Cg*((N:ℝ)*Cc) := mul_nonneg hCg (mul_nonneg (Nat.cast_nonneg _) hCc)
  calc |∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)|
      ≤ ∑ j ∈ colourF κ ∩ S, |∑ i ∈ colourT κ ∩ S,
        G i j (∑ k ∈ (colourT κ).filter (fun k => k ≠ i), (Cv i k).1)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, Cg*((N:ℝ)*Cc) :=
        Finset.sum_le_sum (fun j _ => (Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum (fun i _ => hterm i j)))
    _ = ((colourF κ ∩ S).card : ℝ) * (((colourT κ ∩ S).card : ℝ) * (Cg*((N:ℝ)*Cc))) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N:ℝ) * ((N:ℝ) * (Cg*((N:ℝ)*Cc))) :=
        mul_le_mul (colourSum_card_le _) (mul_le_mul (colourSum_card_le _) le_rfl hX (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hX) (Nat.cast_nonneg _)
    _ = (N:ℝ)^3*Cg*Cc := by ring

/-- (VD6) Crude bound of a positive colour sum. -/
theorem positive_sum_crude {N : ℕ} (S : Finset (Fin N)) (κ : Fin N → Bool) (T : Fin N → Fin N → ℝ) (Y : ℝ)
    (hY : ∀ i j, T i j ≤ Y) (hT : ∀ i j, 0 ≤ T i j) (hY0 : 0 ≤ Y) :
    ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, T i j ≤ (N:ℝ)^2*Y := by
  calc ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, T i j
      ≤ ∑ j ∈ colourF κ ∩ S, ∑ i ∈ colourT κ ∩ S, Y :=
        Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ => hY i j))
    _ = ((colourF κ ∩ S).card : ℝ) * (((colourT κ ∩ S).card : ℝ) * Y) := by
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (N:ℝ) * ((N:ℝ) * Y) :=
        mul_le_mul (colourSum_card_le _) (mul_le_mul (colourSum_card_le _) le_rfl hY0 (Nat.cast_nonneg _))
          (mul_nonneg (Nat.cast_nonneg _) hY0) (Nat.cast_nonneg _)
    _ = (N:ℝ)^2*Y := by ring

end RepulsiveChaos.VariationAssembly
