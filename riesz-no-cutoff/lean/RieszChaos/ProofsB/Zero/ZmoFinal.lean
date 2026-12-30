module
public import RieszChaos.ProofsB.Zero.ZmoGood

set_option autoImplicit false

@[expose] public section

open MeasureTheory Set Filter

namespace RieszChaos.Zmo

/-- Part (3), product form: `P(∃ i, ‖ψ(Z_i)‖ > N^ε) ≤ C N^(1 - ε p)`. -/
lemma zmo_tail_product {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : Phase → ℝ} {ψ : Phase → E} {A C lam p ε : ℝ} (hFm : Measurable F)
    (hF : ∀ z, 0 < F z) (hA0 : 0 ≤ A) (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A)
    (hprob : ∫ z, F z = 1) (hψm : Measurable ψ) (hC0 : 0 ≤ C) (hlam0 : 0 ≤ lam) (hp : 0 ≤ p)
    (hlp : lam * p ≤ 1 / 2) (hψb : ∀ z, ‖ψ z‖ ≤ C * F z ^ (-lam)) (hε : 0 ≤ ε) (N : ℕ)
    (hN : 1 ≤ N) :
    productMeasure (oneParticleMeasure F) N {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ (x i)‖}
      ≤ ENNReal.ofReal (C ^ p * (max A 1 * zmoI14) * (N:ℝ) ^ (1 - ε * p)) := by
  haveI := zmo_probability_of_mass hFm hF hA0 hA hprob
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  have hR : 0 < (N:ℝ) ^ ε := Real.rpow_pos_of_pos hNpos _
  have hm := zmo_tail_measure hFm hF hA0 hA hψm hC0 hlam0 hp hlp hψb hR
  have hu := zmo_union_product (μF := oneParticleMeasure F) N {z | (N:ℝ) ^ ε < ‖ψ z‖}
    (measurableSet_lt measurable_const hψm.norm) _ hm
  refine hu.trans ?_
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
  have hcombine : (N:ℝ) * (N:ℝ) ^ (ε * -p) = (N:ℝ) ^ (1 - ε * p) := by
    rw [show 1 - ε * p = 1 + ε * -p by ring, Real.rpow_add hNpos, Real.rpow_one]
  rw [← Real.rpow_mul hNpos.le]
  calc (N:ℝ) * (C ^ p * (max A 1 * zmoI14) * (N:ℝ) ^ (ε * -p))
      = (C ^ p * (max A 1 * zmoI14)) * ((N:ℝ) * (N:ℝ) ^ (ε * -p)) := by ring
    _ = _ := by rw [hcombine]

/-- Part (4): the good event has probability at least `1 - C N^(-D)`. -/
theorem zmo_good {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
    {F : Phase → ℝ} {A : ℝ} (hFm : Measurable F) (hF : ∀ z, 0 < F z) (hA0 : 0 ≤ A)
    (hA : ∀ z, (1 + ‖z‖) ^ (28:ℕ) * F z ≤ A) (hprob : ∫ z, F z = 1)
    {ψ : ℝ → Phase → E} (hψm : ∀ lam, Measurable (ψ lam))
    (hψb : ∀ lam : ℝ, 0 < lam → lam < 1 / 4 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖ψ lam z‖ ≤ C * F z ^ (-lam))
    (D ε : ℝ) (hD : 0 ≤ D) (hε : 0 < ε) :
    ∃ lam₀ : ℝ, 0 < lam₀ ∧ ∀ lam : ℝ, 0 < lam → lam ≤ lam₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
        1 - ENNReal.ofReal (C * (N:ℝ) ^ (-D)) ≤
          productMeasure (oneParticleMeasure F) N
            {x : Config N | (∀ i, (N:ℝ) ^ (-(2 * D + 2)) ≤ F (x i)) ∧
              (∀ i, ‖ψ lam (x i)‖ ≤ (N:ℝ) ^ ε)} := by
  refine ⟨min (1 / 8) (ε / (2 * (D + 2))), lt_min (by norm_num) (div_pos hε (by linarith)), ?_⟩
  intro lam hl0 hlle
  have hl8 : lam ≤ 1 / 8 := hlle.trans (min_le_left _ _)
  have hlε : lam ≤ ε / (2 * (D + 2)) := hlle.trans (min_le_right _ _)
  obtain ⟨Cl, hCl0, hCl⟩ := hψb lam hl0 (by linarith)
  obtain ⟨p, hpdef⟩ : ∃ p : ℝ, p = (D + 2) / ε := ⟨_, rfl⟩
  have hp0 : 0 ≤ p := by rw [hpdef]; exact div_nonneg (by linarith) hε.le
  have hεp : ε * p = D + 2 := by rw [hpdef]; field_simp
  have hlp : lam * p ≤ 1 / 2 := by
    have h1 := mul_le_mul_of_nonneg_right hlε hp0
    have h2 : ε / (2 * (D + 2)) * p = 1 / 2 := by
      rw [hpdef]; field_simp
    linarith
  have hK1 : 0 ≤ max A 1 * zmoI14 :=
    mul_nonneg (le_trans zero_le_one (le_max_right _ _)) zmoI14_nonneg
  have hK0 : 0 ≤ Cl ^ p * (max A 1 * zmoI14) := mul_nonneg (Real.rpow_nonneg hCl0 _) hK1
  refine ⟨Cl ^ p * (max A 1 * zmoI14) + max A 1 * zmoI14, add_nonneg hK0 hK1, ?_⟩
  intro N hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0:ℝ) < N := by linarith
  haveI := zmo_probability_of_mass hFm hF hA0 hA hprob
  set μN := productMeasure (oneParticleMeasure F) N with hμN
  haveI : IsProbabilityMeasure μN := by
    rw [hμN]; unfold productMeasure; infer_instance
  set s : ℝ := (N:ℝ) ^ (-(2 * D + 2)) with hs
  have hs0 : 0 ≤ s := Real.rpow_nonneg hNpos.le _
  have hsroot : s ^ (1 / 2 : ℝ) = (N:ℝ) ^ (-(D + 1)) := by
    rw [hs, ← Real.rpow_mul hNpos.le]; congr 1; ring
  have hND : (N:ℝ) * (N:ℝ) ^ (-(D + 1)) = (N:ℝ) ^ (-D) := by
    rw [zmo_rpow_mul_one_add hNpos]; congr 1; ring
  -- bad event 1: some particle has small density
  have hb1 : μN {x : Config N | ∃ i, F (x i) < s} ≤
      ENNReal.ofReal (max A 1 * zmoI14 * (N:ℝ) ^ (-D)) := by
    have hu := zmo_union_product (μF := oneParticleMeasure F) N {z | F z < s}
      (measurableSet_lt hFm measurable_const) _ (zmo_density_tail hFm hF hA0 hA hs0)
    refine hu.trans ?_
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    rw [hsroot]
    calc (N:ℝ) * ((N:ℝ) ^ (-(D + 1)) * (max A 1 * zmoI14))
        = ((N:ℝ) * (N:ℝ) ^ (-(D + 1))) * (max A 1 * zmoI14) := by ring
      _ = _ := by rw [hND]; ring
  -- bad event 2: some particle has large score
  have hb2 : μN {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖} ≤
      ENNReal.ofReal (Cl ^ p * (max A 1 * zmoI14) * (N:ℝ) ^ (-D)) := by
    rw [hμN]
    refine (zmo_tail_product hFm hF hA0 hA hprob (hψm lam) hCl0 hl0.le hp0 hlp hCl hε.le N hN).trans
      (ENNReal.ofReal_le_ofReal ?_)
    apply mul_le_mul_of_nonneg_left _ hK0
    apply Real.rpow_le_rpow_of_exponent_le hN1
    rw [show 1 - ε * p = -(D + 1) by rw [hεp]; ring]
    linarith
  -- covering of the whole space
  have hcov : (Set.univ : Set (Config N)) ⊆
      (({x : Config N | (∀ i, s ≤ F (x i)) ∧ (∀ i, ‖ψ lam (x i)‖ ≤ (N:ℝ) ^ ε)} ∪
        {x : Config N | ∃ i, F (x i) < s}) ∪ {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖}) := by
    intro x _
    by_cases h1 : ∃ i, F (x i) < s
    · exact Or.inl (Or.inr h1)
    · by_cases h2 : ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖
      · exact Or.inr h2
      · push_neg at h1 h2
        exact Or.inl (Or.inl ⟨h1, h2⟩)
  have h1 : (1 : ENNReal) ≤
      μN {x : Config N | (∀ i, s ≤ F (x i)) ∧ (∀ i, ‖ψ lam (x i)‖ ≤ (N:ℝ) ^ ε)} +
        μN {x : Config N | ∃ i, F (x i) < s} + μN {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖} := by
    calc (1 : ENNReal) = μN Set.univ := (measure_univ).symm
      _ ≤ _ := measure_mono hcov
      _ ≤ _ := measure_union_le _ _
      _ ≤ _ := add_le_add (measure_union_le _ _) le_rfl
  have hsum : μN {x : Config N | ∃ i, F (x i) < s} +
      μN {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖} ≤
      ENNReal.ofReal ((Cl ^ p * (max A 1 * zmoI14) + max A 1 * zmoI14) * (N:ℝ) ^ (-D)) := by
    calc _ ≤ ENNReal.ofReal (max A 1 * zmoI14 * (N:ℝ) ^ (-D)) +
          ENNReal.ofReal (Cl ^ p * (max A 1 * zmoI14) * (N:ℝ) ^ (-D)) := add_le_add hb1 hb2
      _ = ENNReal.ofReal (max A 1 * zmoI14 * (N:ℝ) ^ (-D) +
          Cl ^ p * (max A 1 * zmoI14) * (N:ℝ) ^ (-D)) :=
          (ENNReal.ofReal_add (mul_nonneg hK1 (Real.rpow_nonneg hNpos.le _))
            (mul_nonneg hK0 (Real.rpow_nonneg hNpos.le _))).symm
      _ = _ := by congr 1; ring
  rw [tsub_le_iff_right]
  calc (1 : ENNReal) ≤ _ := h1
    _ = μN {x : Config N | (∀ i, s ≤ F (x i)) ∧ (∀ i, ‖ψ lam (x i)‖ ≤ (N:ℝ) ^ ε)} +
          (μN {x : Config N | ∃ i, F (x i) < s} +
            μN {x : Config N | ∃ i, (N:ℝ) ^ ε < ‖ψ lam (x i)‖}) := by ring
    _ ≤ _ := add_le_add le_rfl hsum

end RieszChaos.Zmo
