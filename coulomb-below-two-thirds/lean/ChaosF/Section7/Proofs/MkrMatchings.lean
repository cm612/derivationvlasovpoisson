module

public import ChaosF.Section7.Proofs.MkrMat2
public import ChaosF.Section7.Proofs.MkrMat7
public import ChaosF.Section7.Proofs.SignedCoverScale
public import ChaosF.Section7.Proofs.SignedRestrictWeights

/-! # Marker matchings: assembly (C)

From the probabilistic part (B) (`mkr_probability`: coarse list with the bounds on the contributing
pairs) and the deterministic part (A) (`mkr_deterministic`: colour classes), the matchings of
`MarkMatch` follow: the counts and the sums `other` of a class are at most the totals of (B). -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs

/-- The time interval of every case of `MarkCase` lies in `[α, θ]`. -/
theorem mkr_case_interval {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ : ℝ} (h : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀)
    (hs : s ∈ Icc α₀ θ) : Icc t₁ t₂ ⊆ Icc α₀ θ := by
  have key : α₀ ≤ t₁ ∧ t₂ ≤ θ := by
    cases h with
    | outerSuffix b₁ h1 h2 _ => exact ⟨hs.1.trans h1, le_rfl⟩
    | outerStep b₁ h1 h2 _ => exact ⟨hs.1, h2⟩
    | outerStart => exact ⟨hs.1, le_rfl⟩
    | innerSuffix a₁ b₁ T' Ea e1 e2 e3 e4 e5 e6 e7 e8 => exact ⟨(hs.1).trans e3, e6⟩
    | innerStep a₁ b₁ Ea f1 f2 f3 f4 f5 f6 => exact ⟨hs.1, f4⟩
  intro x hx
  exact ⟨key.1.trans hx.1, hx.2.trans key.2⟩

open Classical in
/-- **The matchings** (L6975-7055), assembled from `mkr_probability_proof` and `mkr_deterministic`. -/
theorem marker_matchings_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ)
    (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧
        ∀ Zh ∈ G, ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S ∧
        ∃ K : ℕ, (K : ℝ) ≤ C * logScale N ^ m ∧
          ∃ (n : Fin K → ℕ) (M : ∀ r, Fin (n r) → Fin N × Fin N) (w : ∀ r, Fin (n r) → Fin N),
            (∀ r, MarkMatch F s A (C * logScale N ^ m) Zh S t₁ t₂ a' h' (M r) (w r)) ∧
            ∀ i ∈ S, ∀ j ∈ S, i < j → F.Cand s Zh A (Icc t₁ t₂) i j →
              (∃ k, k ≠ i ∧ k ≠ j ∧ (MarkEnc F s Zh h' i k ∨ MarkEnc F s Zh h' j k)) →
              ∃! p : (r : Fin K) × Fin (n r), M p.1 p.2 = (i, j) ∨ M p.1 p.2 = (j, i) := by
  obtain ⟨m₀, hB⟩ := mkr_probability_proof P Bs T pad Cf cf hP A hA
  refine ⟨m₀, fun m₁ hm₁ a ha => ?_⟩
  obtain ⟨C, hC, m, N₀, hG⟩ := hB m₁ hm₁ a ha
  have hC₀ : 1 ≤ max 1 C := le_max_left _ _
  have hC₁ : C ≤ max 1 C := le_max_right _ _
  refine ⟨13 * (max 1 C) ^ 2, by positivity, 2 * m, N₀, ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  obtain ⟨G, hSample, hG'⟩ := hG F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  refine ⟨G, hSample, ?_⟩
  intro Zh hZh
  obtain ⟨S, hS, hCoarse, hcount, hother⟩ := hG' Zh hZh
  have hL : 1 ≤ logScale N := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hl, _⟩ := coarse_scale_bounds N hF.two
    exact hl
  have hL0 : 0 ≤ logScale N := by linarith
  have hΛ₁ : 1 ≤ max 1 C * logScale N ^ m := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hL)
  have hΛB : C * logScale N ^ m ≤ max 1 C * logScale N ^ m :=
    mul_le_mul_of_nonneg_right hC₁ (pow_nonneg hL0 _)
  have hpow : logScale N ^ m ≤ logScale N ^ (2 * m) := pow_le_pow_right₀ hL (by omega)
  have hC13 : max 1 C ≤ 13 * (max 1 C) ^ 2 := by nlinarith
  have hΛ₂ : max 1 C * logScale N ^ m ≤ 13 * (max 1 C) ^ 2 * logScale N ^ (2 * m) := by
    calc max 1 C * logScale N ^ m ≤ (13 * (max 1 C) ^ 2) * logScale N ^ m :=
          mul_le_mul_of_nonneg_right hC13 (pow_nonneg hL0 _)
      _ ≤ (13 * (max 1 C) ^ 2) * logScale N ^ (2 * m) :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  have hΛB' : C * logScale N ^ m ≤ 13 * (max 1 C) ^ 2 * logScale N ^ (2 * m) := hΛB.trans hΛ₂
  have hCoarse₀ := signed_coarse_widen hCoarse hΛB
  have hCoarse' := signed_coarse_widen hCoarse₀ hΛ₂
  obtain ⟨D, hD, hD'⟩ := signed_cover_color_scale _ hΛ₁
  have hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ := mkr_case_interval hcase hF.mem
  obtain ⟨n, M, w, hM, hmemE, hex⟩ :=
    mkr_deterministic F s A _ t₁ t₂ h' Zh S hCoarse₀ (by linarith) hJ D hD
  have hsq : (max 1 C * logScale N ^ m) ^ 2 = (max 1 C) ^ 2 * logScale N ^ (2 * m) := by
    rw [mul_pow, ← pow_mul, mul_comm m 2]
  have hK : ((2 * D * (D + 1) + 1 : ℕ) : ℝ) ≤ 13 * (max 1 C) ^ 2 * logScale N ^ (2 * m) := by
    have h1 := hD'
    rw [hsq] at h1
    linarith
  have hX := mkr_weights_nonneg N a' h' (mkr_case_nonneg hcase).1 (mkr_case_nonneg hcase).2
  refine ⟨S, hS, hCoarse', 2 * D * (D + 1) + 1, hK, n, M, w, ?_, hex⟩
  intro r
  have hinj : Function.Injective (M r) := by
    intro e d he
    exact Sum.inl.inj ((hM r).matching (show (M r e).1 = (M r d).1 from congrArg Prod.fst he))
  refine ⟨(hM r).matching, (hM r).mem, (hM r).cand, (hM r).inj, (hM r).third, (hM r).enc,
    (hM r).nonadj, ?_, ?_⟩
  · have h1 := signed_restrict_nonneg_sum _ (M r) hinj (hmemE r) (fun _ => (1 : ℝ))
      (fun _ _ => zero_le_one)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h1
    exact h1.trans ((hcount.trans (mul_le_mul_of_nonneg_right hΛB' hX.1)))
  · let g : Fin N × Fin N → Fin N × Fin N → ℝ := fun p q =>
      if mkr_sep F s A Zh p q then mkr_bpair F s Zh p q else 0
    have h2 := signed_restrict_nonneg_pair_sum _ (M r) hinj (hmemE r) g
      (fun x _ y _ => by
        dsimp only [g]
        split_ifs
        exacts [mkr_bpair_nonneg F s Zh x y, le_refl _])
    have hrow : ∀ x ∈ mkr_pairs F s A h' t₁ t₂ Zh S,
        ∑ y ∈ (mkr_pairs F s A h' t₁ t₂ Zh S).erase x, g x y =
          ∑ y ∈ (mkr_pairs F s A h' t₁ t₂ Zh S).filter (mkr_sep F s A Zh x), mkr_bpair F s Zh x y := by
      intro x _
      have hxx : g x x = 0 := if_neg (fun h => h (SimpleGraph.Reachable.refl _))
      rw [Finset.sum_filter, Finset.sum_erase _ hxx]
    have hL : ∑ e, ∑ d ∈ Finset.univ.erase e, bpair F s Zh (M r) e d =
        ∑ e, ∑ d ∈ Finset.univ.erase e, g (M r e) (M r d) := by
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d hd => ?_
      have hde : d ≠ e := (Finset.mem_erase.mp hd).1
      dsimp only [g]
      rw [if_pos (show mkr_sep F s A Zh (M r e) (M r d) from (hM r).sep e d (Ne.symm hde))]
      rfl
    rw [hL]
    exact (h2.trans ((Finset.sum_congr rfl hrow).le.trans hother)).trans
      (mul_le_mul_of_nonneg_right hΛB' hX.2)

end ChaosF.S7
