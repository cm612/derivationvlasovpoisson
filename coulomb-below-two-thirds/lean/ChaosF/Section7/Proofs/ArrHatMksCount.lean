module

public import ChaosF.Section7.Proofs.ArrHatBase
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.ArrHatAdj
public import ChaosF.Section7.Proofs.ArrHatMksTriple
public import ChaosF.Section7.Proofs.MksClauses

/-! # The count clause of the translated marked sums -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem arr_hat_tri_degree {N : ℕ} (F : Pred) (L : Restart N) (Z : Config N)
    (y : Fin N → Fin N → ℝ → Pos) (κ z C₀ : ℝ) (m₀ : ℕ) (hC₀ : 0 ≤ C₀) (hlog : 1 ≤ logScale N)
    (S' : Finset (Fin N)) (hCo : F.Coarse L.I.a Z 20 (C₀ * logScale N ^ m₀) S')
    (S : Finset (Fin N)) (hSS : S ⊆ S')
    (hadj : ∀ i ∈ S, ∀ j ∈ S, Fine F L false Z y κ z (Icc L.I.b L.T') i j →
      j ∈ F.ccomp L.I.a Z 20 i ∧ i ∈ F.ccomp L.I.a Z 20 j)
    (r : Fin N → Fin N → Fin N → Prop)
    (hr : ∀ i j k, r i j k → ∃ t ∈ Icc F.α F.θ, ‖(F.rel L.I.a Z i k t).1‖ ≤ 20 * scRf N)
    (v : Fin N) :
    ((tasm_tri S (Fine F L false Z y κ z (Icc L.I.b L.T')) r).filter fun τ => ∃ i, τ i = v).card ≤
        3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 ∧
      ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
  let B := F.ccomp L.I.a Z 20
  have hB (i : Fin N) (hi : i ∈ S) : (B i).card ≤ ⌈C₀ * logScale N ^ m₀⌉₊ := by
    exact_mod_cast (hCo.comp i (hSS hi)).trans (Nat.le_ceil _)
  constructor
  · rw [pow_two]
    apply tasm_deg3 B B
    · intro τ hτ
      obtain ⟨hinj, hmem, hfine, hr'⟩ := tasm_mem_tri.mp hτ
      obtain ⟨h01, h10⟩ := hadj _ (hmem 0) _ (hmem 1) hfine
      have hne : τ 0 ≠ τ 2 := fun h => (by decide : (0 : Fin 3) ≠ 2) (hinj h)
      have h := ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl (hr _ _ _ hr')⟩ :
        (F.cgraph L.I.a Z 20).Adj (τ 0) (τ 2)).reachable
      exact ⟨h01, h10, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.symm⟩⟩
    · intro τ hτ
      have hmem := (tasm_mem_tri.mp hτ).2.1
      exact ⟨hB _ (hmem 0), hB _ (hmem 1)⟩
    · intro τ hτ
      have hmem := (tasm_mem_tri.mp hτ).2.1
      exact ⟨hB _ (hmem 0), hB _ (hmem 2)⟩
  · have hx : 0 ≤ C₀ * logScale N ^ m₀ := mul_nonneg hC₀ (pow_nonneg (zero_le_one.trans hlog) _)
    have h2 : (⌈C₀ * logScale N ^ m₀⌉₊ : ℝ) ≤ (C₀ + 1) * logScale N ^ m₀ := by
      have h3 := (Nat.ceil_lt_add_one hx).le
      have h4 : 1 ≤ logScale N ^ m₀ := one_le_pow₀ hlog
      linarith
    have h5 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    rw [mul_pow, ← pow_mul, mul_comm m₀ 2] at h5
    push_cast
    linarith

theorem arr_hat_mks_count (P : Prof) (_hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hκ : 1 ≤ κ) (ha : 0<a) (hClass : arr_hat_Class P Bs T pad Cf cf κ χ)
    (hadj : arr_hat_Adj P Bs T pad Cf cf κ χ) :
    arr_hat_Base P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ _ S => mks_CountP F L false Z y κ Λ₁ S := by
  have hκ0 : 0 < κ := by linarith
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨C, hC, m, N₁, hcl⟩ := arr_hat_mks_triple P Bs T pad Cf cf κ χ hClass (a+1+1) (by linarith) 0 1 0
  obtain ⟨N₂, hlev⟩ := tasm_level 0
  obtain ⟨Cj, hCj, mj, N₃, hAdj⟩ := hadj (a+1+1) (by linarith)
  obtain ⟨N₄, hsm⟩ := tasm_pow_le (10 * Cf) (-602113) 0 (by norm_num)
  let K := 6000 * C * (C₀+1)^2
  let M := max (m+2+2*m₀) mj
  have hC₁ : C ≤ K := by
    have h1 : (1:ℝ) ≤ (C₀+1)^2 := one_le_pow₀ (by linarith)
    unfold K
    nlinarith [mul_le_mul_of_nonneg_left h1 hC.le]
  refine ⟨K+Cj, 1, by unfold K; positivity, one_pos, M, N₁+N₂+N₃+N₄+3, ?_⟩
  intro F N L hN hS hout
  have hL := hout.1
  have h3 : 3 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  -- scales
  have hL1 := (tasm_logScale N h3).1
  have hL2 : 1 ≤ logScale N ^ 2 := one_le_pow₀ hL1
  obtain ⟨hh0, hhh, h8, hRh, -⟩ := hlev F N L _ (by omega) hL
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hN0 _
  have hsmall : 10 * Cf * (scTau N * scRf N) ≤ 1 := by
    have h := hsm N (by omega)
    have e : scTau N * scRf N = powScale (-602113) N := by
      unfold scTau scRf powScale
      rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
    have e0 : powScale 0 N = 1 := by simp [powScale]
    rwa [e, ← e0]
  -- the class
  obtain ⟨t₁, ht1, ht2, hwin⟩ := tasm_window F L _ hL h8 hhh hS.ok.length hh0
  have hTriple := hcl F N L (by omega) hS ⟨_, hout⟩ Unit (by simp) (by simp) (fun _ => t₁) (fun _ => t₁ + 8 * L.h') (fun _ => 5 * scRf N)
    (fun _ => 2 * logScale N ^ 2) (fun _ => 5 * logScale N ^ 2) (fun _ => by
      refine ⟨ht1, by linarith, ht2, by linarith, by linarith, ?_, ?_⟩
      · have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 5 * logScale N ^ 2 by linarith)
          (show (0 : ℝ) ≤ 8 * L.h' by linarith)
        rw [add_sub_cancel_left]; linarith
      · have e : Cf * scTau N * (5 * scRf N) = (10 * Cf * (scTau N * scRf N)) / 2 := by ring
        rw [e]; linarith)
  have hAdj' := hAdj F N L (by omega) hS ⟨_, hout⟩
  refine arr_hat_mono (arr_hat_inter (a := a+1) (tut_log_le_p N (by omega)).2 hTriple hAdj') ?_
  intro Zh ξ h
  let Z := shift Zh ξ
  let y := arr_hat_y F L χ Zh Z
  obtain ⟨O₁, hO₁, hcount⟩ := h.1
  obtain ⟨O₂, hO₂, hAdjZ⟩ := h.2
  let O := O₁ ∪ O₂
  have hp0 : 0 ≤ likelihoodScale N := zero_le_one.trans (tut_log_le_p N (by omega)).2
  have hL0 : 0 ≤ logScale N := zero_le_one.trans hL1
  dsimp only
  intro S₀ _ _
  refine ⟨O, ?_, fun S S' _ hSO hSS hCo Λ₁ hΛ => ?_⟩
  · have hp₁ : C * logScale N ^ m ≤ K * logScale N ^ M :=
      mul_le_mul hC₁ (pow_le_pow_right₀ hL1 (by unfold M; omega)) (pow_nonneg hL0 _) (by unfold K; positivity)
    have hp₂ : Cj * logScale N ^ mj ≤ Cj * logScale N ^ M :=
      mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (le_max_right _ _)) hCj.le
    have hcard : (O.card : ℝ) ≤ (O₁.card : ℝ) + (O₂.card : ℝ) := by exact_mod_cast Finset.card_union_le O₁ O₂
    have ha₁ := hO₁.trans (mul_le_mul_of_nonneg_right hp₁ hp0)
    have ha₂ := hO₂.trans (mul_le_mul_of_nonneg_right hp₂ hp0)
    linarith only [hcard, ha₁, ha₂]
  have hΛ' : K * logScale N ^ (m+2+2*m₀) ≤ Λ₁ := by
    refine (mul_le_mul ?_ (pow_le_pow_right₀ hL1 (le_max_left _ _)) (pow_nonneg hL0 _) (by unfold K; positivity)).trans hΛ
    linarith only [hCj]
  have hOa (i : Fin N) (hi : i ∈ S) : i ∉ O₁ := fun hm => hSO i hi (Finset.mem_union_left _ hm)
  have hOb (i : Fin N) (hi : i ∈ S) : i ∉ O₂ := fun hm => hSO i hi (Finset.mem_union_right _ hm)
  -- the sum
  intro z hz
  obtain ⟨z', hz', hz0, hzz, hz'z, hz'ρ⟩ := tasm_shell F.E N (by omega) z hz
  have hz'0 : 0 < z' := hz0.trans_le hzz
  refine (tasm_sum_shell F L false Z κ hκ0.le y z z' hz0 (Icc L.I.b L.T') hzz hz'z S
    (fun i j => ((((S.erase i).erase j).filter (Marked' F L false Z i)).card : ℝ)) (fun _ _ => Nat.cast_nonneg _)).trans ?_
  obtain ⟨𝒮, h𝒮⟩ : ∃ 𝒮, 𝒮 = tasm_tri S (Fine F L false Z y κ z' (Icc L.I.b L.T'))
      (fun i _ k => Marked' F L false Z i k) := ⟨_, rfl⟩
  have hsum : (∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L false Z y κ z' (Icc L.I.b L.T') i j then
      ((((S.erase i).erase j).filter (Marked' F L false Z i)).card : ℝ) else 0) = (𝒮.card : ℝ) := by
    rw [h𝒮, ← tasm_card_triples]
    push_cast
    rfl
  rw [hsum]
  obtain ⟨hdeg, hDb⟩ : (∀ v, (𝒮.filter fun τ => ∃ i, τ i = v).card ≤ 3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2) ∧
      ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) ≤ 3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀) := by
    have h := fun v => arr_hat_tri_degree F L Z y κ z' C₀ m₀ hC₀.le hL1
      S' hCo S hSS (fun i hi j hj => hAdjZ z' hz'ρ i (hOb i hi) j (hOb j hj)) (fun i _ k => Marked' F L false Z i k) (fun i j k ⟨t, ht, _, _, hx⟩ =>
        ⟨t, ht, hx.trans (by linarith)⟩) v
    refine ⟨fun v => ?_, (h ⟨0, by omega⟩).2⟩
    rw [h𝒮]; exact (h v).1
  have hc := hcount () z' hz' 𝒮 (fun τ hτ i => by
      rw [h𝒮] at hτ
      exact hOa _ ((tasm_mem_tri.1 hτ).2.1 i))
    (fun τ hτ => by
      rw [h𝒮] at hτ
      obtain ⟨hinj, hmem, hfine, t, ht, hta, htb, hx⟩ := tasm_mem_tri.1 hτ
      have hsp : ∀ k, ‖(Z (τ k)).2‖ ≤ logScale N ^ 2 := fun k => hCo.speed _ (hSS (hmem k))
      refine ⟨hinj, hfine, hsp, ?_, t, hwin t ht hta htb, hx⟩
      exact (norm_sub_le _ _).trans (by linarith [hsp 0, hsp 2]))
    _ hdeg
  -- arithmetic
  have hU : (1 : ℝ) ≤ 5 * logScale N ^ 2 := by linarith
  rw [min_eq_left (one_le_pow₀ hU), mul_one, add_sub_cancel_left] at hc
  have hq : charge N = (N : ℝ)⁻¹ := rfl
  have hq0 : 0 ≤ 2 * (charge N / z') := by rw [hq]; positivity
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ, Y = (N : ℝ) ^ 2 * scTau N * z' * L.h' * scRf N ^ 2 := ⟨_, rfl⟩
  have hY0 : 0 ≤ Y := by rw [hY]; positivity
  have e1 : 2 * (charge N / z') * (C * logScale N ^ m * (z' / scRf N) ^ 2 *
      ((N : ℝ) ^ 3 * scTau N * scRf N ^ 2 * (8 * L.h' * (5 * scRf N) ^ 2 * (5 * logScale N ^ 2))) *
        ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ))
      = (2000 * C * logScale N ^ (m + 2) * Y) * ((3 * ⌈C₀ * logScale N ^ m₀⌉₊ ^ 2 : ℕ) : ℝ) := by
    rw [hq, hY]
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left hc hq0).trans (e1.le.trans ?_)
  have hA : 0 ≤ 2000 * C * logScale N ^ (m + 2) * Y :=
    mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hL0 _)) hY0
  refine (mul_le_mul_of_nonneg_left hDb hA).trans ?_
  have hYρ : Y ≤ N * scTau N * scRho N * L.f' := by
    have : (N : ℝ) * scTau N * scRho N * L.f' = (N : ℝ) ^ 2 * scTau N * scRho N * L.h' * scRf N ^ 2 := by
      unfold Restart.f'; ring
    rw [this, hY]
    gcongr
  have hΛ0 : 0 ≤ 6000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 2 + 2 * m₀) :=
    mul_nonneg (by positivity) (pow_nonneg hL0 _)
  calc 2000 * C * logScale N ^ (m + 2) * Y * (3 * (C₀ + 1) ^ 2 * logScale N ^ (2 * m₀))
      = (6000 * C * (C₀ + 1) ^ 2 * logScale N ^ (m + 2 + 2 * m₀)) * Y := by
        rw [pow_add _ (m + 2)]; ring
    _ ≤ Λ₁ * (N * scTau N * scRho N * L.f') := mul_le_mul hΛ' hYρ hY0 (hΛ0.trans hΛ')

end ChaosF.Proofs
