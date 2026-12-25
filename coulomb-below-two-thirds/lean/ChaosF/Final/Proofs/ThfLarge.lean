module

public import ChaosF.Final.Proofs.TrjLarge

/-! # Large-scale pair counts for a class (prefix `thl_`): `trj_largeG`.

`gcl_LargeStmt ζ β T Cls a` is `TrjLargeStmt` with `E.Good` replaced by `Cls E.f`, `E.ζ = ζ`, `E.β = β`, `E.T = T`
(the same form as `gcl_NearStmt` and `gcl_FarStmt`).  `trj_largeG` is the proof of `trj_large` with the data `BaseData`
taken from `Cls` by the hypothesis `hCls`, and the cut-off and the velocity range from `ζ` and `β`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

/-- The large-scale estimate for a class (general form of `TrjLargeStmt`). -/
def gcl_LargeStmt (ζ : ℝ → ℝ) (β T : ℝ) (Cls : (ℝ → Phase → ℝ) → Prop) (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ mt N₀ : ℕ, ∀ E : Env, Cls E.f → E.ζ = ζ → E.β = β → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    Tested (N := N) E a mt fun Z te => ∀ r : ℝ, (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ r → r ≤ 2 →
      (trjPairCount Z 0 te r : ℝ) ≤ C * (N : ℝ) ^ 2 * r ^ 2

/-- **trj_largeG**: `trj_large` for a class of densities with `BaseData` at `(Cf, cf)`. -/
theorem trj_largeG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf a : ℝ) (ha : 0 < a)
    (hT : 0 < T) (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad Cf cf f) :
    gcl_LargeStmt ζ β T Cls a := by
  unfold gcl_LargeStmt
  obtain ⟨C₁, hC₁, C₂, hC₂, N₁, hlga⟩ := lga_time T pad Cf cf a ha hT
  refine ⟨4 * C₂ * (4 + 2 * T), by positivity, 12, max (max N₁ (⌈T⌉₊ + 2)) ⌈2 * C₁⌉₊, ?_⟩
  intro E hfE hζE hβE hET N hN0 hN2
  have hcut : Cutoff E.ζ := hζE ▸ hζ
  have hBR : BetaRange E.β := hβE ▸ hβ
  have hB : BaseData T pad Cf cf E.f := hCls E.f hfE
  subst hET
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hNT : E.T + 2 ≤ (N : ℝ) := by
    have hA : ⌈E.T⌉₊ + 2 ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN0)
    have h2 : E.T ≤ (⌈E.T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈E.T⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at h3
    linarith
  have hC2N : 2 * C₁ ≤ (N : ℝ) := by
    have h1 : 2 * C₁ ≤ (⌈2 * C₁⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * C₁⌉₊ : ℝ) ≤ N := by exact_mod_cast (le_max_right _ _).trans hN0
    linarith
  have hNlga : N₁ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN0)
  choose G hG using fun t : ℝ => hlga E.f hB N hNlga hN2 t
  set δ : ℝ := (N : ℝ) ^ (-(10 : ℝ)) with hδdef
  have hδpos : 0 < δ := Real.rpow_pos_of_pos hNpos _
  have hδinv : δ = (((N : ℝ)) ^ 10)⁻¹ := lrg_delta hN1
  set M : ℕ := ⌈E.T / δ⌉₊ with hM
  set 𝒯 : Finset ℝ := (Finset.range (M + 1)).image (fun l : ℕ => min E.T ((l : ℝ) * δ)) with h𝒯
  have hlM : ∀ l : ℕ, (l : ℝ) * δ ≤ E.T → l ≤ M := by
    intro l hl
    have h1 : (l : ℝ) ≤ E.T / δ := (le_div_iff₀ hδpos).2 hl
    exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
  refine ⟨𝒯, G, ?_, ?_, ?_⟩
  · have h1 : 𝒯.card ≤ M + 1 := by
      have := Finset.card_image_le (s := Finset.range (M + 1)) (f := fun l : ℕ => min E.T ((l : ℝ) * δ))
      simpa using this
    have hMr : (M : ℝ) ≤ E.T / δ + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hT.le hδpos.le)
      linarith
    have hTd : E.T / δ = E.T * (N : ℝ) ^ 10 := by rw [hδinv, div_inv_eq_mul]
    have h2 : (𝒯.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast h1
    have hN10 : (0 : ℝ) ≤ (N : ℝ) ^ 10 := by positivity
    have hsq : E.T + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN10' : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (𝒯.card : ℝ) ≤ E.T * (N : ℝ) ^ 10 + 2 := by rw [hTd] at hMr; linarith
    have : (N : ℝ) ^ (12 : ℕ) = (N : ℝ) ^ 10 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg hN10 (sub_nonneg.2 hsq)]
  · intro s hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    have hsI : min E.T ((l : ℝ) * δ) ∈ Icc 0 E.T :=
      ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le), min_le_left _ _⟩
    exact ⟨hsI, (hG _ hsI).1⟩
  · intro te hte Z hsol hpass r hr1 hr2
    obtain ⟨L, hL⟩ := hte
    rw [← hδdef] at hL
    have hte0 : 0 ≤ te := by
      rw [hL]; exact le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le)
    have hteT : te ≤ E.T := by rw [hL]; exact min_le_left _ _
    obtain ⟨k, hkN, hk1, hk2⟩ := lrg_dyadic hN1 hr1 hr2
    set ρ : ℝ := (2 : ℝ) ^ k * (N : ℝ) ^ (-(1 / 2 : ℝ)) with hρdef
    have hqpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) := Real.rpow_pos_of_pos hNpos _
    have hρpos : 0 < ρ := mul_pos (by positivity) hqpos
    have hρge : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ ρ := le_trans hr1 hk1
    have hgrid : ∀ l : ℕ, (l : ℝ) * δ ≤ te → (∀ i : Fin N, 1 + ‖(Z ((l : ℝ) * δ) i).2‖ ≤ C₁ * likelihoodScale N) ∧
        (∑ i, ∑ j ∈ univ.erase i,
          (if ‖(Z ((l : ℝ) * δ) i).1 - (Z ((l : ℝ) * δ) j).1‖ ≤ 3 * ρ then (1 + ‖(Z ((l : ℝ) * δ) j).2‖) else 0))
          ≤ C₂ * (N : ℝ) ^ 2 * ρ ^ 3 := by
      intro l hl
      have hlT : (l : ℝ) * δ ≤ E.T := hl.trans hteT
      have hmem : min E.T ((l : ℝ) * δ) ∈ 𝒯 :=
        Finset.mem_image.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le (hlM l hlT)), rfl⟩
      have hpass' := hpass _ hmem (min_le_of_right_le hl)
      rw [min_eq_right hlT] at hpass'
      have hIcc : (l : ℝ) * δ ∈ Icc 0 E.T := ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, hlT⟩
      have hZG := (hG _ hIcc).2 _ hpass'
      exact ⟨hZG.1, hZG.2 k hkN⟩
    obtain ⟨hb1, hb2⟩ := hBR
    have hδ2 : 2 * (N : ℝ) ^ 2 * δ ≤ 1 := by
      have hN8 : (2 : ℝ) ≤ (N : ℝ) ^ 8 := by
        calc (2 : ℝ) ≤ N := hNr
          _ ≤ (N : ℝ) ^ 8 := by
            calc (N : ℝ) = (N : ℝ) ^ 1 := (pow_one _).symm
              _ ≤ (N : ℝ) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
      have h10 : (N : ℝ) ^ 10 = (N : ℝ) ^ 8 * (N : ℝ) ^ 2 := by ring
      have e : 2 * (N : ℝ) ^ 2 * δ = 2 / (N : ℝ) ^ 8 := by
        rw [hδinv, h10]; field_simp
      rw [e, div_le_one (by positivity)]
      exact hN8
    have hBδ : (C₁ * likelihoodScale N) * δ ≤ ρ / 2 :=
      lrg_small hN2 hC₁ hC2N hρge
    have key := lrg_det hcut (by linarith [hb1]) (by linarith [hb2]) hN1 Z hsol.2 hte0 hρpos hδpos
      hδ2 hBδ hgrid
    have hmono : (trjPairCount Z 0 te r : ℝ) ≤ trjPairCount Z 0 te ρ := by
      exact_mod_cast trjPairCount_mono Z 0 te hk1
    have hρ4 : ρ ≤ 4 := by linarith
    have hA : ρ ^ 2 ≤ 4 * r ^ 2 := by nlinarith
    have hB2 : ρ + 2 * te ≤ 4 + 2 * E.T := by linarith
    have hCN : 0 ≤ C₂ * (N : ℝ) ^ 2 := by positivity
    have halg : C₂ * (N : ℝ) ^ 2 * ρ ^ 3 + ρ⁻¹ * (te * (2 * (C₂ * (N : ℝ) ^ 2 * ρ ^ 3))) =
        C₂ * (N : ℝ) ^ 2 * ρ ^ 2 * (ρ + 2 * te) := by
      field_simp <;> ring
    calc (trjPairCount Z 0 te r : ℝ) ≤ trjPairCount Z 0 te ρ := hmono
      _ ≤ C₂ * (N : ℝ) ^ 2 * ρ ^ 3 + ρ⁻¹ * (te * (2 * (C₂ * (N : ℝ) ^ 2 * ρ ^ 3))) := key
      _ = C₂ * (N : ℝ) ^ 2 * ρ ^ 2 * (ρ + 2 * te) := halg
      _ ≤ C₂ * (N : ℝ) ^ 2 * (4 * r ^ 2) * (4 + 2 * E.T) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hCN) hB2 (by positivity) (by positivity)
      _ = 4 * C₂ * (4 + 2 * E.T) * (N : ℝ) ^ 2 * r ^ 2 := by ring



end ChaosF.Proofs
