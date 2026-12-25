module

public import ChaosF.Section3.Proofs.MkLargeH
public import ChaosF.Section3.Proofs.MkGiven

/-! # Part F, Section 3: the large centres, second family `mk_large2` (FILE MkLargeI, prefix `mkl_` / `mk_`)

* `mkl_absorb`: a power of `N` dominates any fixed constant for `N` large.
* `mkl_HV_mul`, `mkl_Rmax`: elementary identities for `HV` and `Rmax`.
* `mkl_facts2`: the exponent inequalities of the second family, for `N` large.
* `mk_large2`: the centres of one slab `[a, a + HV]`, speed `U = 20 L² V`, spatial scale
  `Λ = 20 L² HV V`, window `[a, min (a + HV) t]`, separation `m = ⌈2000 L²⌉₊`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

variable {N : ℕ}

/-- A fixed constant is dominated by a positive power of `N`, for `N` large. -/
lemma mkl_absorb (K c : ℝ) (hc : 0 < c) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → K ≤ (N : ℝ) ^ c := by
  obtain ⟨N₀, h⟩ := mkl_logN_large (Real.log K / c)
  refine ⟨N₀, fun N hN hN2 => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  by_cases hK : K ≤ 0
  · exact hK.trans (Real.rpow_nonneg hNpos.le _)
  · rw [not_le] at hK
    rw [← Real.log_le_log_iff hK (Real.rpow_pos_of_pos hNpos c), Real.log_rpow hNpos]
    have := h N hN hN2
    rw [div_le_iff₀ hc] at this
    linarith

lemma mkl_HV_mul {V R : ℝ} (hV : 0 < V) : min 1 (R / V) * V = min V R := by
  rcases le_total 1 (R / V) with h | h
  · have hVR : V ≤ R := by
      have := (le_div_iff₀ hV).1 h
      linarith
    rw [min_eq_left h, min_eq_left hVR, one_mul]
  · have hRV : R ≤ V := by
      have := (div_le_iff₀ hV).1 h
      linarith
    rw [min_eq_right h, min_eq_right hRV, div_mul_cancel₀ _ hV.ne']

lemma mkl_Rmax (β k : ℝ) (N : ℕ) (hN : (2 : ℝ) ≤ N) :
    (params β N k).Rmax N = k * (sc eW N) ^ 2 / (likelihoodScale N * sc eWr N) := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hp : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hN0 _
  have hsq : Real.sqrt (likelihoodScale N) ^ 2 = likelihoodScale N := Real.sq_sqrt hp.le
  have hNν : (N : ℝ) ^ (6 * eta) ≠ 0 := (Real.rpow_pos_of_pos hN0 _).ne'
  show (N : ℝ) ^ (6 * eta) * ((N : ℝ) ^ (6 * eta) * k *
    ((N : ℝ) ^ (-(6 * eta)) * sc eW N / Real.sqrt (likelihoodScale N)) ^ 2 / sc eWr N)
    = k * (sc eW N) ^ 2 / (likelihoodScale N * sc eWr N)
  rw [Real.rpow_neg hN0.le, div_pow, mul_pow, hsq]
  field_simp

/-- The exponent inequalities of the second family, for `N` large (`β ∈ [7/10, 739/1000]`,
`likelihoodScale N ≤ k ≤ CR likelihoodScale N`):
1. `20 L² · 2 Rmax ≤ 1`;  2. `Wr ≤ 2 Rmax`;  3. `20 L² H R1 ≤ N^{1/2} N^{-β}`;
4. `k N^{-β} ≤ 20 L² H min(V, R1)` for `W ≤ V`;  5. `R1 / L⁵ < V → W ≤ V`. -/
theorem mkl_facts2 {CR : ℝ} (hCR : 1 ≤ CR) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
    7 / 10 ≤ β → β ≤ 739 / 1000 → likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
    20 * logScale N ^ 2 * (2 * (params β N k).Rmax N) ≤ 1 ∧
    (params β N k).Wr ≤ 2 * (params β N k).Rmax N ∧
    20 * logScale N ^ 2 * (sc eH N * (params β N k).R1 N) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) ∧
    (∀ V : ℝ, sc eW N ≤ V →
      k * (N : ℝ) ^ (-β) ≤ 20 * logScale N ^ 2 * (sc eH N * min V ((params β N k).R1 N))) ∧
    (∀ V : ℝ, (params β N k).R1 N / logScale N ^ 5 < V → sc eW N ≤ V) := by
  obtain ⟨N₁, hF1⟩ := mkl_facts1 hCR
  obtain ⟨K1, hK1, hL2⟩ := mg_log_pow 2 (1 / 200) (by norm_num)
  obtain ⟨K5, hK5, hL5⟩ := mg_log_pow 5 (3 * eta) (by unfold eta; norm_num)
  obtain ⟨N₂, hA⟩ := mkl_absorb (40 * K1 * CR) (69 / 1000) (by norm_num)
  obtain ⟨N₃, hB⟩ := mkl_absorb (20 * K1) (1 / 100) (by norm_num)
  obtain ⟨N₄, hC⟩ := mkl_absorb K5 (3 * eta) (by unfold eta; norm_num)
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hN2 β k hβ1 hβ2 hk1 hk2 => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hN2'⟩, hN3, hN4⟩ := hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have h1N : (1 : ℝ) ≤ N := by linarith
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale; exact Real.rpow_pos_of_pos hNpos _
  have hk0 : 0 < k := lt_of_lt_of_le hlik hk1
  have hp := hlik
  obtain ⟨hHf, hkW, -, -⟩ := hF1 N hN1 hN2 β k hβ1 hβ2 hk1 hk2
  have hWpos : 0 < sc eW N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hWrpos : 0 < sc eWr N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hHfpos : 0 < sc eH N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hR1eq : (params β N k).R1 N = (N : ℝ) ^ (6 * eta) * sc eW N := rfl
  have hR1pos : 0 < (params β N k).R1 N := by
    rw [hR1eq]; exact mul_pos (Real.rpow_pos_of_pos hNpos _) hWpos
  have hη6 : (1 : ℝ) ≤ (N : ℝ) ^ (6 * eta) := Real.one_le_rpow h1N (by unfold eta; norm_num)
  have hR1W : sc eW N ≤ (params β N k).R1 N := by
    rw [hR1eq]; exact le_mul_of_one_le_left hWpos.le hη6
  -- the first part: `Wr ≤ 2 Rmax` and `20 L² 2 Rmax ≤ 1`
  have hWpow : (sc eW N) ^ 2 / sc eWr N = (N : ℝ) ^ (-(74003 / 1000000 : ℝ)) := by
    unfold sc
    rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le, ← Real.rpow_sub hNpos]
    congr 1
    rw [mkl_eW, mkl_eWr]
    norm_num
  have hRm_le : (params β N k).Rmax N ≤ CR * (N : ℝ) ^ (-(74003 / 1000000 : ℝ)) := by
    rw [mkl_Rmax β k N h2N, ← hWpow]
    have e : k * (sc eW N) ^ 2 / (likelihoodScale N * sc eWr N) = (k / likelihoodScale N) * ((sc eW N) ^ 2 / sc eWr N) := by
      rw [div_mul_div_comm]
    rw [e]
    exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).2 hk2) (div_nonneg (sq_nonneg _) hWrpos.le)
  have hRm_nn : 0 ≤ (params β N k).Rmax N := by
    rw [mkl_Rmax β k N h2N]
    exact div_nonneg (mul_nonneg hk0.le (sq_nonneg _)) (mul_nonneg hlik.le hWrpos.le)
  have hL2N := hL2 N hN2
  have hpow1 : (N : ℝ) ^ (69 / 1000 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (-(74003 / 1000000 : ℝ)))
      = (N : ℝ) ^ (-(3 / 1000000 : ℝ)) := by
    simp only [← Real.rpow_add hNpos]
    congr 1
    norm_num
  have hle1 : (N : ℝ) ^ (-(3 / 1000000 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos h1N (by norm_num)
  have part1 : 20 * logScale N ^ 2 * (2 * (params β N k).Rmax N) ≤ 1 := by
    calc 20 * logScale N ^ 2 * (2 * (params β N k).Rmax N)
        ≤ 20 * (K1 * (N : ℝ) ^ (1 / 200 : ℝ)) * (2 * (CR * (N : ℝ) ^ (-(74003 / 1000000 : ℝ)))) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL2N (by norm_num))
            (mul_le_mul_of_nonneg_left hRm_le (by norm_num)) (by linarith) (by
              exact mul_nonneg (by norm_num) (mul_nonneg hK1.le (Real.rpow_nonneg hNpos.le _)))
      _ = (40 * K1 * CR) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (-(74003 / 1000000 : ℝ))) := by ring
      _ ≤ (N : ℝ) ^ (69 / 1000 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) * (N : ℝ) ^ (-(74003 / 1000000 : ℝ))) :=
          mul_le_mul_of_nonneg_right (hA N hN2' hN2) (mul_nonneg (Real.rpow_nonneg hNpos.le _)
            (Real.rpow_nonneg hNpos.le _))
      _ = (N : ℝ) ^ (-(3 / 1000000 : ℝ)) := hpow1
      _ ≤ 1 := hle1
  have part2 : (params β N k).Wr ≤ 2 * (params β N k).Rmax N := by
    have hWrW : sc eWr N ≤ sc eW N := by
      unfold sc; exact Real.rpow_le_rpow_of_exponent_le h1N (by rw [mkl_eW, mkl_eWr]; norm_num)
    have hpk : likelihoodScale N ≤ k := hk1
    show sc eWr N ≤ 2 * (params β N k).Rmax N
    rw [mkl_Rmax β k N h2N, ← mul_div_assoc, le_div_iff₀ (mul_pos hlik hWrpos)]
    have h1 : sc eWr N * sc eWr N ≤ sc eW N * sc eW N := mul_le_mul hWrW hWrW hWrpos.le hWpos.le
    have h2 : likelihoodScale N * (sc eWr N * sc eWr N) ≤ likelihoodScale N * (sc eW N * sc eW N) :=
      mul_le_mul_of_nonneg_left h1 hlik.le
    have h3 : likelihoodScale N * (sc eW N * sc eW N) ≤ k * (sc eW N * sc eW N) :=
      mul_le_mul_of_nonneg_right hpk (mul_nonneg hWpos.le hWpos.le)
    have h4 : 0 ≤ k * (sc eW N * sc eW N) := mul_nonneg hk0.le (mul_nonneg hWpos.le hWpos.le)
    nlinarith [h2, h3, h4]
  -- the third part: `20 L² H R1 ≤ N^{1/2} N^{-β}`
  have hL2N' := hL2 N hN2
  have part3 : 20 * logScale N ^ 2 * (sc eH N * (params β N k).R1 N) ≤
      (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) := by
    have hcomb : (N : ℝ) ^ (1 / 100 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) *
        ((N : ℝ) ^ eH * ((N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW)))
        = (N : ℝ) ^ (-(239249 / 1000000 : ℝ)) := by
      simp only [← Real.rpow_add hNpos]
      congr 1
      rw [mkl_eH, mkl_eW, mkl_eta]
      norm_num
    have hlow : (N : ℝ) ^ (-(239249 / 1000000 : ℝ)) ≤ (N : ℝ) ^ (1 / 2 - β : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le h1N (by linarith)
    have hsplit : (N : ℝ) ^ (1 / 2 - β : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) := by
      rw [← Real.rpow_add hNpos]
      congr 1
    calc 20 * logScale N ^ 2 * (sc eH N * (params β N k).R1 N)
        ≤ 20 * (K1 * (N : ℝ) ^ (1 / 200 : ℝ)) * ((N : ℝ) ^ eH * ((N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hL2N' (by norm_num)) (le_of_eq rfl)
            (mul_nonneg hHfpos.le hR1pos.le) (mul_nonneg (by norm_num) (mul_nonneg hK1.le
              (Real.rpow_nonneg hNpos.le _)))
      _ = (20 * K1) * ((N : ℝ) ^ (1 / 200 : ℝ) * ((N : ℝ) ^ eH * ((N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW))) := by
          ring
      _ ≤ (N : ℝ) ^ (1 / 100 : ℝ) * ((N : ℝ) ^ (1 / 200 : ℝ) *
            ((N : ℝ) ^ eH * ((N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW))) :=
          mul_le_mul_of_nonneg_right (hB N hN3 hN2) (mul_nonneg (Real.rpow_nonneg hNpos.le _)
            (mul_nonneg (Real.rpow_nonneg hNpos.le _)
              (mul_nonneg (Real.rpow_nonneg hNpos.le _) (Real.rpow_nonneg hNpos.le _))))
      _ = (N : ℝ) ^ (-(239249 / 1000000 : ℝ)) := hcomb
      _ ≤ (N : ℝ) ^ (1 / 2 - β : ℝ) := hlow
      _ = (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β) := hsplit
  -- the fourth part: `k N^{-β} ≤ 20 L² H min(V, R1)` for `W ≤ V`
  have part4 : ∀ V : ℝ, sc eW N ≤ V →
      k * (N : ℝ) ^ (-β) ≤ 20 * logScale N ^ 2 * (sc eH N * min V ((params β N k).R1 N)) := by
    intro V hV
    have h1 := hkW (sc eW N) le_rfl
    have hm : sc eW N ≤ min V ((params β N k).R1 N) := le_min hV hR1W
    have hL2ge : (1 : ℝ) ≤ logScale N ^ 2 := one_le_pow₀ (vc_L_ge_one hN2)
    have h2 : sc eH N * sc eW N ≤ sc eH N * min V ((params β N k).R1 N) :=
      mul_le_mul_of_nonneg_left hm hHfpos.le
    have h3 : sc eH N * min V ((params β N k).R1 N) ≤
        logScale N ^ 2 * (sc eH N * min V ((params β N k).R1 N)) :=
      le_mul_of_one_le_left (mul_nonneg hHfpos.le (le_min (by linarith) hR1pos.le)) hL2ge
    nlinarith [h1, h2, h3]
  -- the fifth part: `R1 / L⁵ < V` forces `W ≤ V`
  have part5 : ∀ V : ℝ, (params β N k).R1 N / logScale N ^ 5 < V → sc eW N ≤ V := by
    intro V hV
    have hL5 := hL5 N hN2
    have hK' := hC N hN4 hN2
    have hL5pos : 0 < logScale N ^ 5 := pow_pos (by linarith [vc_L_ge_one hN2]) 5
    have h6 : logScale N ^ 5 ≤ (N : ℝ) ^ (6 * eta) := by
      calc logScale N ^ 5 ≤ K5 * (N : ℝ) ^ (3 * eta) := hL5
        _ ≤ (N : ℝ) ^ (3 * eta) * (N : ℝ) ^ (3 * eta) :=
          mul_le_mul_of_nonneg_right hK' (Real.rpow_nonneg hNpos.le _)
        _ = (N : ℝ) ^ (6 * eta) := by rw [← Real.rpow_add hNpos]; congr 1; ring
    have hle : sc eW N ≤ (params β N k).R1 N / logScale N ^ 5 := by
      rw [le_div_iff₀ hL5pos, hR1eq]
      nlinarith [mul_le_mul_of_nonneg_left h6 hWpos.le]
    linarith
  exact ⟨part1, part2, part3, part4, part5⟩

set_option maxHeartbeats 700000 in
/-- **The second family (`mk_large2`).** Centres `c` of mesh `V` (with `IsSize`, `R1 / L⁵ < V`) crowded inside one slab
`[a, a + HV]`, `a = l HV`, at times `τ c ∈ [a, a+HV] ∩ [0,t]` (near radius `bigRadius = 100 L² V`): their number times the
crowd is at most `C L^{12} k`.  The constant `C` does not depend on `N`; `hB : vlc_BumpsStmt` is supplied by the caller. -/
theorem mk_large2 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hB : vlc_BumpsStmt) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ V : ℝ, D.par.IsSize N V → D.par.R1 N / logScale N ^ 5 < V → ∀ l : ℕ, ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
        (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧
            τ c ∈ Icc ((l : ℝ) * D.par.HV N V) ((l : ℝ) * D.par.HV N V + D.par.HV N V) ∩ Icc 0 t ∧
            D.par.crowd N V ≤ ((Sparse.near (H.before D n) (D.par.HV N V) ((l : ℝ) * D.par.HV N V) (τ c)
              (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
        (𝒞.card : ℝ) * D.par.crowd N V ≤ C * logScale N ^ 12 * D.k := by
  obtain ⟨C₀, hC₀, N₁, hdat⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨Cw, hCw, Nw, hWF⟩ := mkl_window_fin hB ζ hζ hζ.smooth.continuousOn C₀ hC₀ 3
  obtain ⟨N₂, hF1⟩ := mkl_facts1 hCR
  obtain ⟨N₃, hF2⟩ := mkl_facts2 hCR
  obtain ⟨N₄, hCr⟩ := mkl_crowd hCR
  refine ⟨4003 ^ 6 * Cw, by have := hCw; positivity, max (max N₁ Nw) (max (max N₂ N₃) N₄), ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP V hsz hVR l 𝒞 τ hc
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN1, hNw⟩, ⟨hN2', hN3⟩, hN4⟩ := hN
  rcases 𝒞.eq_empty_or_nonempty with hE | hne
  · subst hE
    have hk0 : 0 ≤ D.k := by
      have := hR'.k_low
      have : 0 < likelihoodScale N := by unfold likelihoodScale; exact Real.rpow_pos_of_pos (by exact_mod_cast (by omega : 0 < N)) _
      linarith [hR'.k_low]
    have hC : 0 < 4003 ^ 6 * Cw := mul_pos (by norm_num) hCw
    simp only [Finset.card_empty, Nat.cast_zero, zero_mul]
    exact mul_nonneg (mul_nonneg hC.le (pow_nonneg (by have := vc_L_ge_one hN2; linarith) _)) hk0
  have hdat' := hdat f N hN1 hN2 D hζD hR' H hH n t hP
  obtain ⟨hβ1, hβ2⟩ : 7 / 10 ≤ D.β ∧ D.β ≤ 739 / 1000 := hR'.physical.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ CR * likelihoodScale N := hR'.k_up
  obtain ⟨hHf, hkW, -, -⟩ := hF1 N hN2' hN2 D.β D.k hβ1 hβ2 hk1 hk2
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF2 N hN3 hN2 D.β D.k hβ1 hβ2 hk1 hk2
  have hCr' := hCr N hN4 hN2 D.β D.k hk1 hk2
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 < logScale N := by linarith
  have hL2ge : (1 : ℝ) ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hWpos : 0 < sc eW N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hHfpos : 0 < sc eH N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hεpos : 0 < D.ε := hdat'.pos.2.1
  have hεeq : D.ε = (N : ℝ) ^ (-D.β) := rfl
  have hWV : sc eW N ≤ V := hf5 V hVR
  have hV0 : 0 < V := lt_of_lt_of_le hWpos hWV
  have hR1eq : D.par.R1 N = (N : ℝ) ^ (6 * eta) * sc eW N := rfl
  have hR1pos : 0 < D.par.R1 N := by
    rw [hR1eq]; exact mul_pos (Real.rpow_pos_of_pos hNpos _) hWpos
  have hHV : D.par.HV N V = sc eH N * min 1 (D.par.R1 N / V) := rfl
  have hHVpos : 0 < D.par.HV N V := by
    rw [hHV]; exact mul_pos hHfpos (lt_min one_pos (div_pos hR1pos hV0))
  have hHV1 : D.par.HV N V ≤ 1 := by
    rw [hHV]; nlinarith [min_le_left 1 (D.par.R1 N / V)]
  have hHVV : D.par.HV N V * V = sc eH N * min V (D.par.R1 N) := by
    rw [hHV, mul_assoc, mkl_HV_mul hV0]
  -- the constants of the slab
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 20 * logScale N ^ 2 * (D.par.HV N V * V) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 20 * logScale N ^ 2 * V := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; exact mul_pos (by positivity) (mul_pos hHVpos hV0)
  have hU0 : 0 < U := by rw [hU]; exact mul_pos (by positivity) hV0
  have hVR2 : V ≤ 2 * D.par.Rmax N := mg_V_le D.par N V hsz hf2
  have hU1 : U ≤ 1 := by
    rw [hU]
    calc 20 * logScale N ^ 2 * V ≤ 20 * logScale N ^ 2 * (2 * D.par.Rmax N) :=
          mul_le_mul_of_nonneg_left hVR2 (by positivity)
      _ ≤ 1 := hf1
  have hΛU : Λ ≤ U := by
    rw [hΛ, hU]
    have h1 : D.par.HV N V * V ≤ V := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hΛdivU : Λ / U = D.par.HV N V := by
    rw [hΛ, hU]; field_simp
  have hPU : sc eW N ≤ U := by
    rw [hU]; nlinarith
  -- the time horizon and the new spatial horizon
  have hR1W : sc eW N ≤ D.par.R1 N := by
    rw [hR1eq]
    exact le_mul_of_one_le_left hWpos.le (Real.one_le_rpow (by linarith) (by unfold eta; norm_num))
  have hminW : sc eW N ≤ min V (D.par.R1 N) := le_min hWV hR1W
  have hΛW : 2 * sc eH N * sc eW N ≤ Λ := by
    rw [hΛ, hHVV]
    have h1 : sc eH N * sc eW N ≤ sc eH N * min V (D.par.R1 N) := mul_le_mul_of_nonneg_left hminW hHfpos.le
    have h2 : sc eH N * min V (D.par.R1 N) ≤ logScale N ^ 2 * (sc eH N * min V (D.par.R1 N)) :=
      le_mul_of_one_le_left (mul_nonneg hHfpos.le (le_min hV0.le hR1pos.le)) hL2ge
    nlinarith [h1, h2]
  have hk_le : D.k ≤ Λ / D.ε := by
    rw [le_div_iff₀ hεpos, hεeq, hΛ, hHVV]
    exact hf4 V hWV
  have hTN : Λ / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hεpos, hεeq, hΛ, hHVV]
    have hmin : sc eH N * min V (D.par.R1 N) ≤ sc eH N * D.par.R1 N :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hHfpos.le
    have : 20 * logScale N ^ 2 * (sc eH N * min V (D.par.R1 N)) ≤ 20 * logScale N ^ 2 * (sc eH N * D.par.R1 N) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    have h3 : 20 * logScale N ^ 2 * (sc eH N * D.par.R1 N) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-D.β) := hf3
    linarith
  have ht2 : t ≤ 2 * sc eH N := by
    have e1 : 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) = 2 * sc eH N := by
      field_simp
    have h0 : t ≤ 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) := hdat'.horizon.2.1
    linarith [e1]
  have hT : t ≤ (Λ / D.ε) * (D.ε / sc eW N) := by
    have e2 : Λ / D.ε * (D.ε / sc eW N) = Λ / sc eW N := by field_simp
    have e3 : 2 * sc eH N ≤ Λ / sc eW N := by
      rw [le_div_iff₀ hWpos]; linarith [hΛW]
    linarith
  have hd' := mkl_rehorizon hdat' _ hk_le hTN hT
  obtain ⟨c0, hc0⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (l : ℝ) * D.par.HV N V := ⟨_, rfl⟩
  rw [← ha] at hc
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (Nat.cast_nonneg l) hHVpos.le
  have hτa : ∀ c ∈ 𝒞, a ≤ τ c ∧ τ c ≤ a + D.par.HV N V ∧ τ c ≤ t := fun c hc1 =>
    ⟨(hc c hc1).2.1.1.1, (hc c hc1).2.1.1.2, (hc c hc1).2.1.2.2⟩
  have hat : a ≤ t := ((hτa c0 hc0).1).trans (hτa c0 hc0).2.2
  -- the separated centres
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2000 * logScale N ^ 2⌉₊ := ⟨_, rfl⟩
  have hmge : 2000 * logScale N ^ 2 ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil _
  have hmlt : (m : ℝ) < 2000 * logScale N ^ 2 + 1 := by
    rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨𝒞', hsub, hsep, hcard⟩ := mkl_sep hV0 m 𝒞 (fun c hc' => (hc c hc').1)
  have hτ' : ∀ c ∈ 𝒞', τ c ∈ Icc a (min (a + D.par.HV N V) t) := fun c hc' =>
    ⟨(hτa c (hsub hc')).1, le_min (hτa c (hsub hc')).2.1 (hτa c (hsub hc')).2.2⟩
  have hsepY : ∀ c ∈ 𝒞', ∀ c' ∈ 𝒞', c ≠ c' →
      100 ≤ max (‖(D.par.HV N V • c.1, c.2).1 - (D.par.HV N V • c'.1, c'.2).1‖ / Λ)
        (‖(D.par.HV N V • c.1, c.2).2 - (D.par.HV N V • c'.1, c'.2).2‖ / U) := by
    intro c hc1 c' hc1' hne'
    show 100 ≤ max (‖D.par.HV N V • c.1 - D.par.HV N V • c'.1‖ / Λ) (‖c.2 - c'.2‖ / U)
    have h := hsep c hc1 c' hc1' hne'
    have h' : 2000 * logScale N ^ 2 * V < ‖c - c'‖ :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right hmge hV0.le) h
    rw [Prod.norm_def] at h'
    rcases lt_max_iff.1 h' with h1 | h1
    · apply le_max_of_le_left
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg hHVpos.le, le_div_iff₀ hΛ0, hΛ]
      simp only [Prod.fst_sub] at h1
      nlinarith [mul_le_mul_of_nonneg_left h1.le hHVpos.le]
    · apply le_max_of_le_right
      rw [le_div_iff₀ hU0, hU]
      simp only [Prod.snd_sub] at h1
      linarith
  have hcrow : ∀ c ∈ 𝒞', D.par.crowd N V ≤ ∑ i ∈ H.before D n,
      mkl_b Λ U (D.par.HV N V • c.1, c.2).1 (D.par.HV N V • c.1, c.2).2 (τ c - a) (D.γ (τ c) i) := by
    intro c hc1
    refine le_trans (hc c (hsub hc1)).2.2 ?_
    have hρΛ : Sparse.bigRadius N V * D.par.HV N V ≤ 5 * Λ :=
      le_of_eq (by unfold Sparse.bigRadius; rw [hΛ]; ring)
    have hρU : Sparse.bigRadius N V ≤ 5 * U := le_of_eq (by unfold Sparse.bigRadius; rw [hU]; ring)
    exact mkl_near_le (Hf := D.par.HV N V) (a := a) (τ := τ c) (ρ := Sparse.bigRadius N V) (Λ := Λ) (U := U)
      (H.before D n) c (D.γ (τ c)) hHVpos hΛ0 hU0 hρΛ hρU
  -- the window lemma
  have hUD : U ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) :=
    le_trans hU1 (Real.one_le_rpow (by linarith) (by positivity))
  have hΛe : (Λ / D.ε) * D.ε = Λ := div_mul_cancel₀ Λ hεpos.ne'
  have hhor : min (a + D.par.HV N V) t - a ≤ Λ / U := by
    rw [hΛdivU]
    have := min_le_left (a + D.par.HV N V) t
    linarith
  have hCr'' : (N : ℝ) ^ (1 / 25 : ℝ) ≤ D.par.crowd N V := hCr' V hWV
  have key := hWF N hNw hN2 _ (H.before D n) (H.entry D) D.γ t a (min (a + D.par.HV N V) t) Λ U
    (D.par.crowd N V) 𝒞' (fun c => (D.par.HV N V • c.1, c.2)) τ hd' rfl ha0
    (le_min (by linarith [hHVpos]) hat) (min_le_right _ _) hPU hU1 hUD hΛU hΛe hhor hCr'' hτ' hsepY hcrow
  -- the count of the separated centres
  have hcr0 : 0 ≤ D.par.crowd N V := le_trans (Real.rpow_nonneg hNpos.le _) hCr''
  have hL12 : (2 * (m : ℝ) + 1) ^ 6 ≤ 4003 ^ 6 * logScale N ^ 12 := by
    have hA : 2 * (m : ℝ) + 1 ≤ 4003 * logScale N ^ 2 := by linarith [hmlt, hL2ge]
    have hA0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
    calc (2 * (m : ℝ) + 1) ^ 6 ≤ (4003 * logScale N ^ 2) ^ 6 := pow_le_pow_left₀ hA0 hA 6
      _ = 4003 ^ 6 * logScale N ^ 12 := by ring
  calc (𝒞.card : ℝ) * D.par.crowd N V
      ≤ ((2 * (m : ℝ) + 1) ^ 6 * (𝒞'.card : ℝ)) * D.par.crowd N V :=
        mul_le_mul_of_nonneg_right hcard hcr0
    _ ≤ (4003 ^ 6 * logScale N ^ 12 * (𝒞'.card : ℝ)) * D.par.crowd N V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL12 (Nat.cast_nonneg _)) hcr0
    _ = 4003 ^ 6 * logScale N ^ 12 * ((𝒞'.card : ℝ) * D.par.crowd N V) := by ring
    _ ≤ 4003 ^ 6 * logScale N ^ 12 * (Cw * D.k) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 4003 ^ 6 * Cw * logScale N ^ 12 * D.k := by ring

end ChaosF.Proofs
