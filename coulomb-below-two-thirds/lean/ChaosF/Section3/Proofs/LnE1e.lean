module

public import ChaosF.Section3.Proofs.LnE1d

/-! # Part F, Section 3: the bound `Σ_i η_i ≤ 400 b` on `LineAction` pieces (prefix `e_`, file LnE1e)

`e_core`: integrating the derivative of `Σ_i η_i` (monotonicity of `Φ = F - ∫R` with `F' ≤ R`);
`e_m1`: under `Setup(m)` the sum `Σ_{i∈A} η_i(t)` is at most `400 b`, `b = budget 1 ζ ε A H a V c γ f t₁ t₂`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse Real MeasureTheory Set Filter Topology

variable {N : ℕ}

lemma e_core {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε H V a t₁ t₂ : ℝ} (hε : 0 < ε) (hH : 0 < H) (hV : 0 < V)
    (ha : a ≤ t₁) (hab : t₁ ≤ t₂) (hκ : t₂ ≤ a + 3 * H) (c : Phase) (A : Finset (Fin N)) {γ : ℝ → Config N}
    {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A t₁ t₂ γ f) {t : ℝ} (ht : t ∈ Icc t₁ t₂) :
    ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) ≤
      ∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i) +
        ∫ s in t₁..t₂, (21 / V * e_Dsum ζ ε H V a c A γ s + 2 / V * e_Esum H V a c A γ f s) := by
  have hV0 : (0 : ℝ) ≤ 21 / V := div_nonneg (by norm_num) hV.le
  have hV2 : (0 : ℝ) ≤ 2 / V := div_nonneg (by norm_num) hV.le
  have hR_cont : ContinuousOn (fun s => 21 / V * e_Dsum ζ ε H V a c A γ s + 2 / V * e_Esum H V a c A γ f s)
      (Icc t₁ t₂) :=
    (continuousOn_const.mul (e_Dsum_contOn hζ hε hH hV c A hsys)).add
      (continuousOn_const.mul (e_Esum_contOn hH hV c A hsys))
  have hR_nonneg : ∀ s, 0 ≤ 21 / V * e_Dsum ζ ε H V a c A γ s + 2 / V * e_Esum H V a c A γ f s :=
    fun s => add_nonneg (mul_nonneg hV0 (e_Dsum_nonneg hH hV c A γ s))
      (mul_nonneg hV2 (e_Esum_nonneg H V a c A γ f s))
  set R : ℝ → ℝ := fun s => 21 / V * e_Dsum ζ ε H V a c A γ s + 2 / V * e_Esum H V a c A γ f s with hR
  set F : ℝ → ℝ := fun u => ∑ i ∈ A, la_chi (1 / 2) H V a c u (γ u i) with hF
  set Ψ : ℝ → ℝ := fun u => ∫ s in t₁..u, R s with hΨ
  have hint : ∀ x ∈ Icc t₁ t₂, ∀ y ∈ Icc t₁ t₂, IntervalIntegrable R volume x y :=
    fun x hx y hy => (hR_cont.mono (uIcc_subset_Icc hx hy)).intervalIntegrable
  have hΨ_cont : ContinuousOn Ψ (Icc t₁ t₂) := sci_prim_cont hR_cont.integrableOn_Icc hab
  have hF_cont : ContinuousOn F (Icc t₁ t₂) := fun s hs => (e_deriv_F hH hV c A hsys hs).continuousWithinAt
  have hD : ∀ s ∈ Icc t₁ t₂, (∑ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c s (γ s i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ s i).1 - (γ s j).1) + f s i)) ≤ R s := by
    intro s hs
    have hκs : |s - a| ≤ 3 * H := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
    exact e_pointwise hH hV c A s hκs
  have hanti : AntitoneOn (fun u => F u - Ψ u) (Icc t₁ t₂) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun x => (∑ i ∈ A, inner ℝ
        (la_grad (1 / 2) H V a c x (γ x i))
        (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ x i).1 - (γ x j).1) + f x i)) - R x)
      (convex_Icc t₁ t₂)
    · exact hF_cont.sub hΨ_cont
    · intro x hx
      rw [interior_Icc] at hx ⊢
      have hxI : x ∈ Icc t₁ t₂ := Ioo_subset_Icc_self hx
      have hF' : HasDerivWithinAt (fun u => ∑ i ∈ A, la_chi (1 / 2) H V a c u (γ u i))
        (∑ i ∈ A, inner ℝ (la_grad (1 / 2) H V a c x (γ x i))
          (charge N • ∑ j ∈ A.erase i, coreForce ζ ε ((γ x i).1 - (γ x j).1) + f x i))
        (Ioo t₁ t₂) x :=
      (e_deriv_F hH hV c A hsys hxI).mono Ioo_subset_Icc_self
      have hmeas : StronglyMeasurableAtFilter R (𝓝 x) volume :=
        (hR_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx
      have hcont : ContinuousAt R x := hR_cont.continuousAt (Icc_mem_nhds hx.1 hx.2)
      have hΨ' : HasDerivAt Ψ (R x) x :=
        intervalIntegral.integral_hasDerivAt_right (hint t₁ ⟨le_rfl, hab⟩ x hxI) hmeas hcont
      exact hF'.sub hΨ'.hasDerivWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      have h1 := hD x (Ioo_subset_Icc_self hx)
      linarith
  have hfin := hanti (left_mem_Icc.2 hab) ht ht.1
  simp only [hΨ, intervalIntegral.integral_same, sub_zero] at hfin
  have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint t₁ ⟨le_rfl, hab⟩ t ht) (hint t ht t₂ ⟨hab, le_rfl⟩)
  have hnn : 0 ≤ ∫ s in t..t₂, R s := intervalIntegral.integral_nonneg ht.2 (fun s _ => hR_nonneg s)
  have hF_eq : F t = ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) := rfl
  have hF1 : F t₁ = ∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i) := rfl
  rw [← hF_eq, ← hF1]
  change F t ≤ F t₁ + ∫ s in t₁..t₂, R s
  linarith [hfin, hsplit, hnn]

theorem e_m1 {ζ : ℝ → ℝ} (hζ : Cutoff ζ) (m : ℕ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ (ε H V a t₁ t₂ : ℝ), (∀ x ∈ ({ε, H, V} : Set ℝ), (N : ℝ) ^ (-(m : ℝ)) ≤ x ∧ x ≤ (N : ℝ) ^ (m : ℝ)) →
    H ≤ 1 → a ≤ t₁ → t₁ < t₂ → t₂ ≤ a + 3 * H →
    ∀ (A : Finset (Fin N)) (γ : ℝ → Config N) (f : ℝ → Fin N → Pos), IsSystem ζ ε A t₁ t₂ γ f →
    (∀ i ∈ A, ∀ t ∈ Icc t₁ t₂, ‖γ t i‖ ≤ (N : ℝ) ^ (m : ℝ)) →
    (∫ t in t₁..t₂, ∑ i ∈ A, ‖f t i‖) ≤ (N : ℝ) ^ (m : ℝ) →
    ∀ c : Phase, ∀ t ∈ Icc t₁ t₂,
      ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) ≤ 400 * budget 1 ζ ε A H a V c γ f t₁ t₂ := by
  obtain ⟨N₀, hN₀⟩ := e_setup_tail m
  refine ⟨N₀, fun N hN hN2 ε H V a t₁ t₂ hbd hH1 ha ht12 hκ A γ f hsys _hγ hM c t ht => ?_⟩
  have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hpos : ∀ x ∈ ({ε, H, V} : Set ℝ), 0 < x := fun x hx =>
    lt_of_lt_of_le (Real.rpow_pos_of_pos hNpos _) (hbd x hx).1
  have hε : 0 < ε := hpos ε (by simp)
  have hH : 0 < H := hpos H (by simp)
  have hV : 0 < V := hpos V (by simp)
  obtain ⟨hA1, hA2, hA3⟩ := hN₀ N hN hN2 ε V (hbd ε (by simp)).1 (hbd V (by simp)).1
  have hab : t₁ ≤ t₂ := ht12.le
  have hlen : t₂ - t₁ ≤ 3 := by linarith
  have hV0 : V ≠ 0 := hV.ne'
  -- integrability of the budget integrands
  have hDint : IntervalIntegrable (e_Dsum ζ ε H V a c A γ) volume t₁ t₂ :=
    (e_Dsum_contOn hζ hε hH hV c A hsys).intervalIntegrable_of_Icc hab
  have hDint2 : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧
      (i ∈ near A H a t (bigRadius N V) c (γ t) ∨ j ∈ near A H a t (bigRadius N V) c (γ t))),
        pairF ζ ε (γ t) i j * min (relSize H (γ t i) (γ t j)) V / V ^ 2) volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2
      (sci_D_int hζ.smooth.continuousOn hε hsys H a V (bigRadius N V) c)
  have hEint : IntervalIntegrable (e_Esum H V a c A γ f) volume t₁ t₂ :=
    (e_Esum_contOn hH hV c A hsys).intervalIntegrable_of_Icc hab
  have hLint : IntervalIntegrable (fun t => ∑ i ∈ near A H a t (bigRadius N V) c (γ t), ‖f t i‖ / V)
      volume t₁ t₂ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).2 (sci_E_int hsys H a V (bigRadius N V) c)
  have hSint : IntervalIntegrable (fun t => ∑ i ∈ A, ‖f t i‖) volume t₁ t₂ :=
    (continuousOn_finsetSum A (fun i hi => (hsys.exterior i hi).norm)).intervalIntegrable_of_Icc hab
  -- the two integrated budget bounds
  have hMn : (N : ℝ) ^ (m : ℝ) = (N : ℝ) ^ m := Real.rpow_natCast _ _
  rw [hMn] at hM
  have hD := e_D hζ hε hH hV c A hab hlen γ hDint hDint2 hA1
  have hF := e_F hV c A hab γ f ((N : ℝ) ^ m) hEint hLint hSint hM hA2
  have hm0 : ∑ i ∈ A, la_chi (1 / 2) H V a c t₁ (γ t₁ i) ≤
      ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) + N * Real.exp (-50 * logScale N ^ 2) :=
    e_m0 hV c A t₁ γ
  have hcore := e_core hζ hε hH hV ha hab hκ c A hsys ht
  have hsplit : ∫ s in t₁..t₂, (21 / V * e_Dsum ζ ε H V a c A γ s + 2 / V * e_Esum H V a c A γ f s)
      = 21 / V * (∫ s in t₁..t₂, e_Dsum ζ ε H V a c A γ s)
        + 2 / V * (∫ s in t₁..t₂, e_Esum H V a c A γ f s) := by
    rw [intervalIntegral.integral_add (hDint.const_mul _) (hEint.const_mul _)]
    simp only [intervalIntegral.integral_const_mul]
  have hk1 : 21 / V * ∫ s in t₁..t₂, e_Dsum ζ ε H V a c A γ s
      ≤ 84 * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
    calc 21 / V * ∫ s in t₁..t₂, e_Dsum ζ ε H V a c A γ s
        ≤ 21 / V * (4 * V * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2))) :=
          mul_le_mul_of_nonneg_left hD (div_nonneg (by norm_num) hV.le)
      _ = 84 * (budgetD ζ ε A H a V c γ t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
          field_simp
          ring
  have hk2 : 2 / V * ∫ s in t₁..t₂, e_Esum H V a c A γ f s
      ≤ 2 * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
    calc 2 / V * ∫ s in t₁..t₂, e_Esum H V a c A γ f s
        ≤ 2 / V * (V * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2))) :=
          mul_le_mul_of_nonneg_left hF (div_nonneg (by norm_num) hV.le)
      _ = 2 * (budgetE A H a V c γ f t₁ t₂ + Real.exp (-4 * logScale N ^ 2)) := by
          field_simp
  obtain ⟨hbE, hbD, hbB⟩ := sci_budgets_nn (ζ := ζ) (A := A) (γ := γ) (f := f) hε H a V c hH hV.le hab
  have hcard : (0 : ℝ) ≤ ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) := Nat.cast_nonneg _
  have he4 : Real.exp (-4 * logScale N ^ 2) ≤ Real.exp (-1 * logScale N ^ 2) :=
    Real.exp_le_exp.2 (by nlinarith [sq_nonneg (logScale N)])
  have hcore' := hcore
  rw [hsplit] at hcore'
  unfold budget
  have hX := Real.exp_pos (-1 * logScale N ^ 2)
  have hmain : ∑ i ∈ A, la_chi (1 / 2) H V a c t (γ t i) ≤
      ((near A H a t₁ (bigRadius N V) c (γ t₁)).card : ℝ) + 2 * budgetE A H a V c γ f t₁ t₂ +
        84 * budgetD ζ ε A H a V c γ t₁ t₂ + 87 * Real.exp (-1 * logScale N ^ 2) := by
    linarith
  linarith

end ChaosF.Proofs
