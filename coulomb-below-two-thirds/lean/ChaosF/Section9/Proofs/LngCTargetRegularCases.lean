module

public import ChaosF.Section9.Proofs.LngCTargetWitness
public import ChaosF.Section9.Proofs.LngCTargetPrior
public import ChaosF.Section3.Proofs.RegPiece

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest eH sc live)
open S9 Set Classical

theorem lngC_target_regular_cases
    (hlong_partners : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((live D.O fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧ (N : ℝ) ^ (-c) * sc x N < partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
          (¬ Sec D i ∧ (N : ℝ) ^ (-c) * sc xDd N < partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
          (N : ℝ) ^ (-c) * sc eH N < crossP D H D.tf i).card : ℝ) ≤ θ * D.k)
    (hlate_sources : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ Lst : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) →
          ((live D.O fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i ≤ min t (entry D H i) ∧
              (∃ τ ∈ Lst x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i) ∧
              (N : ℝ) ^ (-c) * sc x N < partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
                partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i).card : ℝ) ≤ θ * (D.k * (sc xD N / D')))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ Z₀ : Finset ℝ, (∀ x ∈ Z₀, 0 < x) ∧
    ∀ P : Pm, P.Big m₁ κ₀ Z₀ → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧
    ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ)
      (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
    ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
    ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ F : ℝ → Finset VisitTest,
      (∀ x, IsLvl N x → FinalList P D D' x (F x)) →
      ∃ X : Finset (Fin N), (X.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧
        ∀ i, i ∉ D.O → i ∉ X → crossP D H D.tf i ≤ D'/4 ∧ lngC_PriorOk P D H t F i := by
  obtain ⟨m₁, κ₁, hk₁, Z₁, hZ₁, h₁⟩ := hlong_partners ζ hζ T pad Cf cf
  obtain ⟨m₂, κ₂, hk₂, Z₂, hZ₂, h₂⟩ := hlate_sources ζ hζ T pad Cf cf r hr
  refine ⟨max m₁ m₂, min κ₁ κ₂, lt_min hk₁ hk₂, Z₁ ∪ Z₂, ?_, ?_⟩
  · intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact hZ₁ x hx
    · exact hZ₂ x hx
  intro P hP
  have hP₁ : P.Big m₁ κ₁ Z₁ :=
    ⟨(le_max_left _ _).trans hP.m, ⟨hP.κ.1, hP.κ.2.trans (min_le_left _ _)⟩,
      ⟨(Finset.subset_union_left).trans hP.𝒵.1, hP.𝒵.2⟩, hP.pos⟩
  have hP₂ : P.Big m₂ κ₂ Z₂ :=
    ⟨(le_max_right _ _).trans hP.m, ⟨hP.κ.1, hP.κ.2.trans (min_le_right _ _)⟩,
      ⟨(Finset.subset_union_right).trans hP.𝒵.1, hP.𝒵.2⟩, hP.pos⟩
  obtain ⟨c₁, hc₁, hp₁⟩ := h₁ P hP₁
  obtain ⟨c₂, δ₂, hc₂, hδ₂, hp₂⟩ := h₂ P hP₂
  let δ := min (c₁ / 2) (min δ₂ (1 / 1000))
  have hδ : 0 < δ := lt_min (half_pos hc₁) (lt_min hδ₂ (by norm_num))
  have hδ₁ : δ ≤ c₁ / 2 := min_le_left _ _
  have hδ' : δ ≤ δ₂ := (min_le_right _ _).trans (min_le_left _ _)
  refine ⟨δ, hδ, (min_le_right _ _).trans (min_le_right _ _), ?_⟩
  intro Cs θ hCs hθ
  obtain ⟨N₁, hN₁⟩ := hp₁ (θ / 2) (half_pos hθ)
  obtain ⟨N₂, hN₂⟩ := hp₂ Cs (θ / 2) hCs (half_pos hθ)
  obtain ⟨Na, hNa⟩ := lp_absorb 8 (c₁ / 2) (half_pos hc₁)
  obtain ⟨Nb, hNb⟩ := lp_absorb 8 c₂ hc₂
  refine ⟨N₁ + N₂ + Na + Nb, ?_⟩
  intro E hζE hTE N hlarge hN R Z te g D ho hD H hh n t hpre D' hD' F hF
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hpos := zero_lt_one.trans_le hn
  have hpow {a b : ℝ} (hab : a ≤ b) : sc a N ≤ sc b N := Real.rpow_le_rpow_of_exponent_le hn hab
  have hD₂ : D' ∈ Icc (sc (eH - δ₂) N) (sc xD N) :=
    ⟨(hpow (by linarith)).trans hD'.1, hD'.2⟩
  have hDpos : 0 < D' := (Real.rpow_pos_of_pos hpos _).trans_le hD'.1
  have hQ : 1 ≤ sc xD N / D' := (one_le_div hDpos).mpr hD'.2
  have hk : 0 ≤ D.k := (Real.rpow_nonneg hpos.le _).trans hD.k_low
  have hdζ : D.ζ = ζ := by rw [ho.eq]; exact hζE
  have hcard₁ := hN₁ E.f N (by omega) hN D hdζ hD H hh
  have hcard₂ := hN₂ E hζE hTE N (by omega) hN R Z te g D ho hD H hh n t hpre D' hD₂ F hF
  let Bad₁ := fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧
      (N : ℝ) ^ (-c₁) * sc x N <
        partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
    (¬ Sec D i ∧ (N : ℝ) ^ (-c₁) * sc xDd N <
      partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
    (N : ℝ) ^ (-c₁) * sc eH N < crossP D H D.tf i
  let Bad₂ := fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧
    att D H (sc x N) i ≤ min t (entry D H i) ∧ lngC_FinalHit P D H F i x ∧
      (N : ℝ) ^ (-c₂) * sc x N <
        partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
          partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i
  let X₁ := live D.O Bad₁
  let X₂ := live D.O Bad₂
  change (X₁.card : ℝ) ≤ _ at hcard₁
  change (X₂.card : ℝ) ≤ _ at hcard₂
  have hinv {c : ℝ} (h : (8 : ℝ) ≤ (N : ℝ) ^ c) : sc (-c) N ≤ 1 / 8 := by
    unfold sc
    rw [Real.rpow_neg hpos.le, one_div]
    exact inv_anti₀ (by norm_num) h
  have hsmall₁ := hinv (hNa N (by omega))
  have hsmall₂ := hinv (hNb N (by omega))
  have hsmall₁' : sc (-c₁) N ≤ 1 / 8 := (hpow (by linarith)).trans hsmall₁
  have hcard : ((X₁ ∪ X₂).card : ℝ) ≤ (X₁.card : ℝ) + X₂.card := by
    exact_mod_cast Finset.card_union_le X₁ X₂
  have hbudget : (θ / 2) * D.k ≤ (θ / 2) * (D.k * (sc xD N / D')) :=
    mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hk hQ) (half_pos hθ).le
  refine ⟨X₁ ∪ X₂, by linarith only [hcard, hcard₁.trans hbudget, hcard₂], ?_⟩
  intro i hiO hi
  have hnot₁ : ¬ Bad₁ i := fun hb => hi (Finset.mem_union_left _ (rp_mem_live _ _ i hiO hb))
  have hnot₂ : ¬ Bad₂ i := fun hb => hi (Finset.mem_union_right _ (rp_mem_live _ _ i hiO hb))
  refine ⟨?_, ?_⟩
  · have hcross : crossP D H D.tf i ≤ sc (-c₁) N * sc eH N :=
      le_of_not_gt fun h => hnot₁ (Or.inr (Or.inr h))
    have hDlo : sc (eH - c₁ / 2) N ≤ D' := (hpow (by linarith)).trans hD'.1
    calc
      _ ≤ sc (-c₁) N * sc eH N := hcross
      _ = sc (-(c₁ / 2)) N * sc (eH - c₁ / 2) N := by
        unfold sc
        rw [← Real.rpow_add hpos, ← Real.rpow_add hpos]
        congr 1
        ring
      _ ≤ (1 / 8) * D' := mul_le_mul hsmall₁ hDlo (Real.rpow_nonneg hpos.le _) (by norm_num)
      _ ≤ _ := by linarith
  · intro hregular x hx hx' hatt hhit
    apply lngC_target_prior_reg hsmall₁' hsmall₂
      (hatt.trans ((min_le_left _ _).trans hpre.1.2.2.1))
    · exact le_of_not_gt fun h => hnot₁ (Or.inl ⟨hregular, x, hx, h⟩)
    · exact le_of_not_gt fun h => hnot₂ ⟨hregular, x, hx, hx', hatt, hhit, h⟩

end ChaosF.Proofs
