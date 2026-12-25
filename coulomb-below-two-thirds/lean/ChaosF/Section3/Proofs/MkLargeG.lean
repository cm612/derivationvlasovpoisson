module

public import ChaosF.Section3.Proofs.MkLargeF
public import ChaosF.Section3.Proofs.ParamsAdmissible

/-! # Part F, Section 3: the crowd bound and the window counts without `n ≤ k` (FILE MkLargeG, prefix `mkl_`)

* `mkl_logN_large`: `K ≤ log N` for `N` large.
* `mkl_crowd`: for `sc eW N ≤ V`, `N^{1/25} ≤ crowd V` (the crowd is monotone in `V`, and at `V = W` its exponent is
  `0.1442… - 0.100315… ≥ 1/25`).  The exponent `1/25` replaces the value `1/10` of the plan: at `V = W` the crowd is
  `N^{0.0439…}/k`, so `1/10` is false there; `1/25` suffices since only `cr ≥ N^δ` for some `δ > 0` is used.
* `mkl_window'`: `mkl_window` without the hypothesis `n ≤ k`, for `cr ≥ N^{1/25}`.
* `mkl_window_fin`: the same for a finite set of centres. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

variable {N : ℕ}

/-- `K ≤ log N` for all large `N`. -/
lemma mkl_logN_large (K : ℝ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K ≤ Real.log N := by
  refine ⟨⌈Real.exp K⌉₊ + 2, fun N hN hN2 => ?_⟩
  have hN' : Real.exp K ≤ (N : ℝ) := by
    have h1 : (⌈Real.exp K⌉₊ : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : ⌈Real.exp K⌉₊ ≤ N)
    exact (Nat.le_ceil _).trans h1
  have hpos : (0 : ℝ) < N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    linarith
  have := Real.log_le_log (Real.exp_pos K) hN'
  rwa [Real.log_exp] at this

/-- The crowd is nondecreasing in `V` on `V ≥ W`. -/
lemma mkl_crowd_mono (P : Sparse.Params) (N : ℕ) (hN : (1 : ℝ) ≤ N) (hW : 0 < P.W) (hsup : 0 < P.sup N)
    (hR0 : 0 < P.R0 N) (hR1 : P.W ≤ P.R1 N) {V : ℝ} (hV : P.W ≤ V) :
    P.crowd N P.W ≤ P.crowd N V := by
  unfold Sparse.Params.crowd
  have hm : max P.W (P.R1 N) = P.R1 N := max_eq_right hR1
  have hm' : P.R1 N ≤ max V (P.R1 N) := le_max_right _ _
  have h1 : P.W / P.sup N ≤ V / P.sup N := div_le_div_of_nonneg_right hV hsup.le
  have h2 : P.R1 N ^ 2 ≤ max V (P.R1 N) ^ 2 := pow_le_pow_left₀ (by linarith) hm' 2
  have hn : (0 : ℝ) ≤ (N : ℝ) ^ (-P.ν) := Real.rpow_nonneg (by linarith) _
  have hden : 0 < P.W * P.R0 N := mul_pos hW hR0
  have hA : 0 ≤ P.W / P.sup N := div_nonneg hW.le hsup.le
  have hB : 0 ≤ P.R1 N ^ 2 / (P.W * P.R0 N) := div_nonneg (sq_nonneg _) hden.le
  calc (N : ℝ) ^ (-P.ν) * (P.W / P.sup N) * (max P.W (P.R1 N) ^ 2 / (P.W * P.R0 N))
      = (N : ℝ) ^ (-P.ν) * (P.W / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N)) := by rw [hm]
    _ ≤ (N : ℝ) ^ (-P.ν) * (V / P.sup N) * (P.R1 N ^ 2 / (P.W * P.R0 N)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hn) hB
    _ ≤ (N : ℝ) ^ (-P.ν) * (V / P.sup N) * (max V (P.R1 N) ^ 2 / (P.W * P.R0 N)) := by
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg hn (div_nonneg (by linarith) hsup.le))
        exact div_le_div_of_nonneg_right h2 hden.le

/-- **The crowd bound (`mkl_crowd`).**  For `C₁ ≥ 1`, all large `N`, all `β`, and `k` between `likelihoodScale N`
and `C₁ likelihoodScale N`, the crowd is at least `N^{1/25}` as soon as `sc eW N ≤ V`. -/
theorem mkl_crowd {C₁ : ℝ} (hC₁ : 1 ≤ C₁) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
    likelihoodScale N ≤ k → k ≤ C₁ * likelihoodScale N → ∀ V : ℝ, sc eW N ≤ V →
      (N : ℝ) ^ (1 / 25 : ℝ) ≤ (params β N k).crowd N V := by
  obtain ⟨N₀, hK⟩ := mkl_logN_large (100 * (4 * Real.log 2 + 4 * Real.log C₁))
  refine ⟨N₀, fun N hN hN2 β k hk1 hk2 V hV => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNl : (1 : ℝ) ≤ N := by linarith
  have hlogN := hK N hN hN2
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos (by linarith) _
  have hkpos : 0 < k := lt_of_lt_of_le hlik hk1
  have hC1 : 0 < C₁ := by linarith
  have hlogk1 : 100315 / 1000000 * Real.log N ≤ Real.log k := by
    have := Real.log_le_log hlik hk1
    rwa [sp_lik_log hN'] at this
  have hlogk2 : Real.log k ≤ 100315 / 1000000 * Real.log N + Real.log C₁ := by
    have := Real.log_le_log hkpos hk2
    rw [Real.log_mul hC1.ne' hlik.ne', sp_lik_log hN'] at this
    linarith
  have hS : SpBundle N C₁ k :=
    ⟨hN', hkpos, hlogk1, hlogk2, Real.log_nonneg hC₁, Real.log_nonneg (by norm_num), by linarith⟩
  have hWpos : 0 < sc eW N := sp_sc_pos hN' eW
  have hWV : sc eW N ≤ V := hV
  have hRW : sc eW N ≤ (params β N k).R1 N := by
    have e : (params β N k).R1 N = (N : ℝ) ^ (6 * eta) * sc eW N := rfl
    rw [e]
    exact le_mul_of_one_le_left hWpos.le (Real.one_le_rpow (by linarith) (by unfold eta; norm_num))
  have hsup := sp_sup_pos N hN' β k hkpos
  have hR0 := sp_R0_pos N hN' β k hkpos
  have hmono : (params β N k).crowd N (sc eW N) ≤ (params β N k).crowd N V :=
    mkl_crowd_mono (params β N k) N hNl hWpos hsup hR0 hRW hWV
  refine le_trans ?_ hmono
  refine sp_rpow_le (by linarith) (sp_crowd_pos N hN' β k hkpos _ hWpos) ?_
  rw [sp_crowd_log N hN' β k hkpos (sc eW N) hWpos]
  have hmax : max (sc eW N) ((params β N k).R1 N) = (params β N k).R1 N := max_eq_right hRW
  rw [hmax]
  have hR1log : Real.log ((params β N k).R1 N) = (6 * eta + eW) * Real.log N := by
    have e : (params β N k).R1 N = (N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW := rfl
    rw [e, Real.log_mul (Real.rpow_pos_of_pos (by linarith) _).ne' (Real.rpow_pos_of_pos (by linarith) _).ne',
      Real.log_rpow (by linarith), Real.log_rpow (by linarith)]
    ring
  have hWlog : Real.log (sc eW N) = eW * Real.log N := by
    unfold sc
    rw [Real.log_rpow (by linarith)]
  have hR0log := sp_R0_log N hN' β k hkpos
  rw [hR1log, hWlog, hR0log]
  norm_num [eta, eW] at hR1log hWlog hR0log ⊢
  linarith [hlogk2, hlogN, Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]

/-- **The window count without `n ≤ k` (`mkl_window'`).**  If each centre has crowd at least `N^{1/25}`, then `n ≤ k`
(otherwise `⌊k⌋₊ ≤ k` centres would give `cr ≤ 2C`), and so `n · cr ≤ C k`. -/
theorem mkl_window' (hB : vlc_BumpsStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (n : ℕ) (c : Fin n → Phase) (τ : Fin n → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → P.κ = 0 → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (N : ℝ) ^ (1 / 25 : ℝ) ≤ cr →
      (∀ α, τ α ∈ Icc a b) → (∀ α α', α ≠ α' → 100 ≤ max (‖(c α).1 - (c α').1‖ / Λ) (‖(c α).2 - (c α').2‖ / U)) →
      (∀ α, cr ≤ ∑ i ∈ A, mkl_b Λ U (c α).1 (c α).2 (τ α - a) (γ (τ α) i)) →
      (n : ℝ) * cr ≤ C * P.k := by
  obtain ⟨C, hC, N₁, hW⟩ := mkl_window hB ζ hζ hζc C₀ hC₀ D
  obtain ⟨N₂, hN₂⟩ := sp_absorb (2 * C + 1) (1 / 25 : ℝ) (by norm_num)
  refine ⟨C, hC, max N₁ N₂, fun N hN hN2 P A entry γ tf a b Λ U cr n c τ hd hκ ha hab hbT hU hU1 hUD hΛU hΛe
    hhor hcr hτ hsep hc => ?_⟩
  have hN1 : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hN2' : N₂ ≤ N := le_trans (le_max_right _ _) hN
  have hcrbig : 2 * C + 1 ≤ cr := (hN₂ N hN2').trans hcr
  have hkpos : 0 < P.k := lt_of_lt_of_le one_pos (hd.pos.2.2.1)
  have hnk : (n : ℝ) ≤ P.k := by
    by_contra hlt
    have hlt' : P.k < n := not_le.1 hlt
    have hmn' : (⌊P.k⌋₊ : ℝ) < n := lt_of_le_of_lt (Nat.floor_le hkpos.le) hlt'
    have hmn : ⌊P.k⌋₊ ≤ n := by exact_mod_cast hmn'.le
    have hm1 : (1 : ℝ) ≤ ⌊P.k⌋₊ := by
      have : 1 ≤ ⌊P.k⌋₊ := Nat.le_floor (by simpa using hd.pos.2.2.1)
      exact_mod_cast this
    have hmk : P.k < ⌊P.k⌋₊ + 1 := Nat.lt_floor_add_one P.k
    have hk2 : P.k ≤ 2 * (⌊P.k⌋₊ : ℝ) := by linarith
    have hres := hW N hN1 hN2 P A entry γ tf a b Λ U cr ⌊P.k⌋₊ (fun α => c (Fin.castLE hmn α))
      (fun α => τ (Fin.castLE hmn α)) hd hκ ha hab hbT hU hU1 hUD hΛU hΛe hhor (Nat.floor_le hkpos.le)
      (fun α => hτ _) (fun α α' h => hsep _ _ (fun e => h (Fin.castLE_injective hmn e)))
      (fun α => hc _)
    have h3 : cr * P.k ≤ 2 * C * P.k := by nlinarith
    have h4 : cr ≤ 2 * C := le_of_mul_le_mul_right h3 hkpos
    linarith
  exact hW N hN1 hN2 P A entry γ tf a b Λ U cr n c τ hd hκ ha hab hbT hU hU1 hUD hΛU hΛe hhor hnk hτ hsep hc

/-- **The window count for a finite set of centres (`mkl_window_fin`).**  The centres are transported by `Y`
(in the application `Y c = (Hf • c.1, c.2)`). -/
theorem mkl_window_fin (hB : vlc_BumpsStmt) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hζc : ContinuousOn ζ (Ici 0))
    (C₀ : ℝ) (hC₀ : 0 < C₀) (D : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Work.Pars) (A : Finset (Fin N))
      (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf a b Λ U cr : ℝ) (𝒞 : Finset Phase) (Y : Phase → Phase)
      (τ : Phase → ℝ),
      Work.Data ζ P (1 / 100000) C₀ D A entry γ tf → P.κ = 0 → 0 ≤ a → a ≤ b → b ≤ tf → P.U ≤ U → U ≤ 1 →
      U ≤ (N : ℝ) ^ (D : ℝ) → Λ ≤ U → P.Th * P.ε = Λ → b - a ≤ Λ / U → (N : ℝ) ^ (1 / 25 : ℝ) ≤ cr →
      (∀ c ∈ 𝒞, τ c ∈ Icc a b) →
      (∀ c ∈ 𝒞, ∀ c' ∈ 𝒞, c ≠ c' → 100 ≤ max (‖(Y c).1 - (Y c').1‖ / Λ) (‖(Y c).2 - (Y c').2‖ / U)) →
      (∀ c ∈ 𝒞, cr ≤ ∑ i ∈ A, mkl_b Λ U (Y c).1 (Y c).2 (τ c - a) (γ (τ c) i)) →
      (𝒞.card : ℝ) * cr ≤ C * P.k := by
  obtain ⟨C, hC, N₀, hW⟩ := mkl_window' hB ζ hζ hζc C₀ hC₀ D
  refine ⟨C, hC, N₀, fun N hN hN2 P A entry γ tf a b Λ U cr 𝒞 Y τ hd hκ ha hab hbT hU hU1 hUD hΛU hΛe hhor
    hcr hτ hsep hc => ?_⟩
  let e := 𝒞.equivFin
  have hW' := hW N hN hN2 P A entry γ tf a b Λ U cr 𝒞.card (fun α => Y (e.symm α).1)
    (fun α => τ (e.symm α).1) hd hκ ha hab hbT hU hU1 hUD hΛU hΛe hhor hcr
    (fun α => hτ _ (e.symm α).2)
    (fun α α' h => hsep _ (e.symm α).2 _ (e.symm α').2 (fun h' => h (e.symm.injective (Subtype.ext h'))))
    (fun α => hc _ (e.symm α).2)
  exact hW'

end ChaosF.Proofs
