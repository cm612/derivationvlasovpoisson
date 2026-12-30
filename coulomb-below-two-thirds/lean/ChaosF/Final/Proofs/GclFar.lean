module
public import ChaosF.Final.Proofs.TrjFarTop
public import ChaosF.Final.Proofs.GclInt

/-! # GCL part (6): the far estimate for a class `Cls` (general form of `trj_far`, with `BaseData` for `Cls`).

`gcl_far` proves `gcl_FarStmt ζ β T Cls a` for every class with `hCls : ∀ f, Cls f → BaseData T pad Cf cf f`: the proof of
`trj_far` with `E.Good` replaced by `Cls E.f`, `Cutoff ζ`, `BetaRange β` and the density data `BaseData`.  The
velocity input is `gcl_speed_tail` (through `lga_time`, which now takes `BaseData`), so the far estimate uses no score bound. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Filter Classical Finset
open scoped ENNReal

set_option maxHeartbeats 800000 in
theorem gcl_far (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (T pad Cf cf : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad Cf cf f) (a : ℝ) (ha : 0 < a) :
    gcl_FarStmt ζ β T Cls a := by
  unfold gcl_FarStmt
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ _ hET _ _ _ => absurd (hET ▸ (hCls E.f hE).T_pos) hT⟩
  obtain ⟨C₁, hC₁, C₂, hC₂, N₁, hlga⟩ := lga_time T pad Cf cf (a + 3) (by linarith) hT
  obtain ⟨Cc, hCc, Nc, hcen⟩ := trf_centred T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Ca, hCa, Na, habs⟩ := trf_abs T pad Cf cf (a + 3) (by linarith)
  obtain ⟨Ct, hCt, hEt⟩ := tri_E_all T pad Cf cf
  obtain ⟨L₀, hL₀, hLip⟩ := tri_trfK_lip'
  obtain ⟨Nn, hnum⟩ := Filter.eventually_atTop.1 (tri_num_eventual C₁)
  obtain ⟨Cfa, hCfa0, hCfaEq⟩ : ∃ Cfa : ℝ, 0 ≤ Cfa ∧ Cfa = |Cf| := ⟨_, abs_nonneg _, rfl⟩
  have hKpos : 0 < Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct := by
    have h1 := mul_nonneg hL₀ hC₁.le
    have h2 := mul_nonneg hCfa0 hC₁.le
    nlinarith
  refine ⟨(Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * T, mul_pos hKpos hT, 12,
    max (max (max N₁ Nc) (max Na Nn)) (max (⌈T⌉₊ + 2) 2), ?_⟩
  intro E hE hEζ hEβ hET N hN0 hN2
  subst hET
  have hcut : Cutoff E.ζ := by rw [hEζ]; exact hζ
  have hBR : BetaRange E.β := by rw [hEβ]; exact hβ
  have hdata : BaseData E.T pad Cf cf E.f := hCls E.f hE
  simp only [max_le_iff] at hN0
  obtain ⟨⟨⟨hNlga, hNc⟩, ⟨hNa, hNn⟩⟩, ⟨hA, -⟩⟩ := hN0
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hCfpos : 0 < Cf := hdata.C_pos
  have hNT : E.T + 2 ≤ (N : ℝ) := by
    have h2 : E.T ≤ (⌈E.T⌉₊ : ℝ) := Nat.le_ceil _
    have h3 : ((⌈E.T⌉₊ + 2 : ℕ) : ℝ) ≤ N := by exact_mod_cast hA
    push_cast at h3
    linarith
  obtain ⟨hnum1, hnum2, hnum3⟩ := hnum N hNn
  have hp1 : 1 ≤ ChaosF.likelihoodScale N := tri_p_one hN1
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℝ, δ = (N : ℝ) ^ (-(10 : ℝ)) := ⟨_, rfl⟩
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = C₁ * ChaosF.likelihoodScale N := ⟨_, rfl⟩
  have hδpos : 0 < δ := by rw [hδdef]; exact Real.rpow_pos_of_pos hNpos _
  have hδinv : δ = (((N : ℝ)) ^ 10)⁻¹ := by
    rw [hδdef, show (-(10 : ℝ)) = -((10 : ℕ) : ℝ) by norm_num, Real.rpow_neg hNpos.le,
      Real.rpow_natCast]
  have hB0 : 0 ≤ B := by rw [hBdef]; have := ChaosF.likelihoodScale N; positivity
  -- the grid
  obtain ⟨M, hMdef⟩ : ∃ M : ℕ, M = ⌈E.T / δ⌉₊ := ⟨_, rfl⟩
  have hlM : ∀ l : ℕ, (l : ℝ) * δ ≤ E.T → l ≤ M := by
    intro l hl
    have h1 : (l : ℝ) ≤ E.T / δ := (le_div_iff₀ hδpos).2 (by linarith)
    rw [hMdef]; exact Nat.cast_le.1 (h1.trans (Nat.le_ceil _))
  obtain ⟨𝒯, h𝒯⟩ : ∃ 𝒯 : Finset ℝ, 𝒯 = (Finset.range (M + 1)).image (fun l : ℕ => min E.T ((l : ℝ) * δ)) :=
    ⟨_, rfl⟩
  -- the sets of the three estimates
  obtain ⟨G1, hG1⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∑ i : Fin N, ‖∑ j ∈ univ.erase i,
        ChaosF.charge N • trfK N ((Z i).1 - (Z j).1) - ChaosF.E E.f s (Z i).1‖ ≤
          Cc * N * (N : ℝ) ^ (-(1 / 3 : ℝ)))
    (fun s hs => by
      obtain ⟨G, hG1, hG2⟩ := hcen E.f hdata N hNc hN2 s hs
      exact ⟨G, hG1, hG2⟩)
  obtain ⟨G2, hG2⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∑ i : Fin N, ∑ j ∈ univ.erase i,
        ChaosF.charge N * triKap N ((Z i).1 - (Z j).1) ≤
          Ca * ((N : ℝ) * (N : ℝ) ^ (-(1 / 3 : ℝ)) + ChaosF.likelihoodScale N ^ 2 *
            (ChaosF.charge N / ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2) ^ 2)))
    (fun s hs => by
      have hc2 : (N : ℝ) ^ (-(31 / 50 : ℝ)) / 2 ≤ (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        have := tri_rc_le_D hN1
        have := Real.rpow_nonneg hNpos.le (-(31 / 50 : ℝ))
        linarith
      obtain ⟨G, hG1, hG2⟩ := habs E.f hdata N hNa hN2 s hs ((N : ℝ) ^ (-(31 / 50 : ℝ)) / 2)
        hnum3 hc2 (triKap N) (triKap_meas N) (triKap_nonneg N) (triKap_symm N) (triKap_le N)
        (triKap_zero N)
      exact ⟨G, hG1, hG2⟩)
  obtain ⟨G3, hG3⟩ := tri_choose (S := Icc 0 E.T) (P := fun s G => ChaosF.SampleGood (a + 3) 1
      (ChaosF.productLaw E.f s N) G ∧ ∀ Z ∈ G, ∀ i : Fin N, 1 + ‖(Z i).2‖ ≤ C₁ * ChaosF.likelihoodScale N)
    (fun s hs => by
      obtain ⟨G, hG⟩ := hlga E.f hdata N hNlga hN2 s
      obtain ⟨h1, h2⟩ := hG hs
      exact ⟨G, h1, fun Z hZ => (h2 Z hZ).1⟩)
  -- membership of the grid times
  have hmemI : ∀ l : ℕ, min E.T ((l : ℝ) * δ) ∈ Icc 0 E.T := fun l =>
    ⟨le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le), min_le_left _ _⟩
  have hβE : 7 / 10 ≤ E.β := hBR.1
  have hβE1 : E.β ≤ 1 := by linarith [hBR.2]
  have hεpos : 0 < ChaosF.coreRadius E.β N := Real.rpow_pos_of_pos hNpos _
  have hεle : ChaosF.coreRadius E.β N ≤ (N : ℝ) ^ (-(31 / 50 : ℝ)) := tri_eps_le hN1 hβE
  have hKfar : ∀ x : ChaosF.Pos, (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖x‖ → E.K N x = (‖x‖ ^ 3)⁻¹ • x :=
    fun x hx => trn_coreForce_far hcut hεpos (hεle.trans hx)
  have hEb : ∀ u ∈ Icc (0 : ℝ) E.T, ∀ s ∈ Icc (0 : ℝ) E.T, ∀ X Y : ChaosF.Pos,
      ‖ChaosF.E E.f u X - ChaosF.E E.f s Y‖ ≤ Cfa * ‖X - Y‖ + Ct * |u - s| := by
    intro u hu s hs X Y
    have h := hEt E.f hdata u hu s hs X Y
    have h2 : Cf * ‖X - Y‖ ≤ Cfa * ‖X - Y‖ := by
      rw [hCfaEq]; exact mul_le_mul_of_nonneg_right (le_abs_self Cf) (norm_nonneg _)
    linarith
  refine ⟨𝒯, fun s => G1 s ∩ G2 s ∩ G3 s, ?_, ?_, ?_⟩
  · -- cardinality
    have hcard : 𝒯.card ≤ M + 1 := by
      rw [h𝒯]
      have := Finset.card_image_le (s := Finset.range (M + 1))
        (f := fun l : ℕ => min E.T ((l : ℝ) * δ))
      simpa using this
    have hMr : (M : ℝ) ≤ E.T / δ + 1 := by
      have := Nat.ceil_lt_add_one (div_nonneg hT.le hδpos.le)
      rw [hMdef]; linarith
    have hTd : E.T / δ = E.T * (N : ℝ) ^ 10 := by rw [hδinv, div_inv_eq_mul]
    have h2 : (𝒯.card : ℝ) ≤ (M : ℝ) + 1 := by exact_mod_cast hcard
    have hN10 : (0 : ℝ) ≤ (N : ℝ) ^ 10 := by positivity
    have hsq : E.T + 2 ≤ (N : ℝ) ^ 2 := by nlinarith
    have hN10' : (1 : ℝ) ≤ (N : ℝ) ^ 10 := one_le_pow₀ (by linarith)
    have h3 : (𝒯.card : ℝ) ≤ E.T * (N : ℝ) ^ 10 + 2 := by rw [hTd] at hMr; linarith
    have : (N : ℝ) ^ (12 : ℕ) = (N : ℝ) ^ 10 * (N : ℝ) ^ 2 := by ring
    rw [this]
    nlinarith [mul_nonneg hN10 (sub_nonneg.2 hsq)]
  · intro s hs
    rw [h𝒯] at hs
    obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hs
    have hsI := hmemI l
    obtain ⟨h1, -⟩ := hG1 _ hsI
    obtain ⟨h2, -⟩ := hG2 _ hsI
    obtain ⟨h3, -⟩ := hG3 _ hsI
    exact ⟨hsI, tri_sg_three hp1 h1 h2 h3⟩
  · intro te hte Z hZsol hZG
    obtain ⟨l0, hl0⟩ := hte
    rw [← hδdef] at hl0
    have hte0 : 0 ≤ te := by
      rw [hl0]; exact le_min hT.le (mul_nonneg (Nat.cast_nonneg _) hδpos.le)
    have hteT : te ≤ E.T := by rw [hl0]; exact min_le_left _ _
    have hpointwise : ∀ u ∈ Set.uIoc (0 : ℝ) te,
        ‖∑ i : Fin N, ‖∑ j ∈ (univ.erase i).filter
          (fun j => (N : ℝ) ^ (-(31 / 50 : ℝ)) ≤ ‖(Z u i).1 - (Z u j).1‖),
          ChaosF.charge N • E.K N ((Z u i).1 - (Z u j).1) - ChaosF.E E.f u (Z u i).1‖‖ ≤
        (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) := by
      intro u hu
      rw [Set.uIoc_of_le hte0] at hu
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun i _ => norm_nonneg _)]
      have huI : u ∈ Icc (0 : ℝ) E.T := ⟨hu.1.le, hu.2.trans hteT⟩
      obtain ⟨l, hl1, hl2, -⟩ := lgc_floor δ hδpos u E.T huI
      have hlE : (l : ℝ) * δ ≤ E.T := hl1.trans huI.2
      have hs₀eq : min E.T ((l : ℝ) * δ) = (l : ℝ) * δ := min_eq_right hlE
      have hs₀mem : min E.T ((l : ℝ) * δ) ∈ 𝒯 := by
        rw [h𝒯]
        exact Finset.mem_image.2 ⟨l, Finset.mem_range.2 (Nat.lt_succ_of_le (hlM l hlE)), rfl⟩
      have hs₀le : min E.T ((l : ℝ) * δ) ≤ te := by rw [hs₀eq]; exact hl1.trans hu.2
      have hZs := hZG _ hs₀mem hs₀le
      rw [hs₀eq] at hZs
      obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hZs
      have hs0 : (l : ℝ) * δ ∈ Icc (0 : ℝ) E.T := ⟨mul_nonneg (Nat.cast_nonneg _) hδpos.le, hlE⟩
      have hcen := (hG1 _ hs0).2 _ hz1
      have hκ := (hG2 _ hs0).2 _ hz2
      have hdisp := (hG3 _ hs0).2 _ hz3
      have hudB : u - (l : ℝ) * δ ≤ δ := by
        have h := hl2
        linarith [show ((l : ℝ) + 1) * δ = (l : ℝ) * δ + δ by ring]
      exact tri_pointwise (Cf := Cfa) hN1 hcut hβE hβE1 hZsol.2 (E.K N) hKfar E.f hCfa0 hCt hL₀
        hC₁.le hCa.le hEb (hLip N hN1) hδdef
        (by rw [hδdef]; exact hnum1)
        (by rw [hδdef, ← mul_assoc]; exact hnum2)
        hl1 hudB hs0 huI hcen hκ hdisp
    have hK0 : (0 : ℝ) ≤ Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct := by
      have h1 : 0 ≤ L₀ * C₁ := mul_nonneg hL₀ hC₁.le
      have h2 : 0 ≤ Cfa * C₁ := mul_nonneg hCfa0 hC₁.le
      linarith
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hpointwise
    refine le_trans (le_trans (Real.le_norm_self _) h1) ?_
    rw [sub_zero, abs_of_nonneg hte0]
    have hW' := tri_W hN1
    have hmul := mul_le_mul_of_nonneg_left hteT
      (mul_nonneg hK0 (Real.rpow_nonneg hNpos.le (2 / 3 : ℝ)))
    calc _ ≤ (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * (N : ℝ) ^ (2 / 3 : ℝ) * E.T := hmul
      _ = (Cc + 5 * Ca + 2 * L₀ * C₁ + Cfa * C₁ + Ct) * E.T * N * (N : ℝ) ^ (-(1 / 3 : ℝ)) := by
        rw [hW']; ring

end ChaosF.Proofs
