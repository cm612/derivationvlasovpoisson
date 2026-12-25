module

public import ChaosF.Section3.Proofs.MkLargeG
public import ChaosF.Section3.Proofs.MkLargeE
public import ChaosF.Section3.Proofs.MkDataB
public import ChaosF.Section3.Proofs.MkSmallC
public import ChaosF.Section3.Proofs.SparseIter

/-! # Part F, Section 3: the large centres, first family `mk_large1` (FILE MkLargeH, prefix `mkl_` / `mk_`)

* `mkl_rehorizon`: a Work.Data with a new horizon parameter `Th` (only the horizon involves `Th`).
* `mkl_facts1`, `mkl_facts2`: the exponent inequalities for `N` large, in logarithms.
* `mk_large1`: the centres of the first family, window `[0, t]`, speed `U = 2V`, spatial scale `Λ = 4 sc eH N · V`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

variable {N : ℕ}

lemma mkl_eta : eta = 1 / 1000000 := by norm_num [eta]
lemma mkl_eH : eH = -(173979 / 1000000) := by norm_num [eH, eta]
lemma mkl_eW : eW = -(80276 / 1000000) := by norm_num [eW, eta]
lemma mkl_eWr : eWr = -(86549 / 1000000) := by norm_num [eWr, eta]

/-- The re-horizoned data: only the horizon involves `Th`. -/
lemma mkl_rehorizon {ζ : ℝ → ℝ} {P : Work.Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {T : ℝ} (h : Work.Data ζ P Δ C₀ D A entry γ T) (Th : ℝ) (hk : P.k ≤ Th)
    (hTN : Th ≤ (N : ℝ) ^ (1 / 2 : ℝ)) (hT : T ≤ Th * (P.ε / P.U)) :
    Work.Data ζ ⟨P.U, P.ε, P.k, Th, P.κ⟩ Δ C₀ D A entry γ T :=
  ⟨h.pos, h.poly, h.card, h.small, ⟨h.horizon.1, hT, hk, hTN⟩, h.system, h.box, h.exterior, h.exteriorB,
    h.outside, h.outside_small⟩

/-- The exponent inequalities of the first family, for `N` large (logarithms; `β ∈ [7/10, 739/1000]`,
`likelihoodScale N ≤ k ≤ CR likelihoodScale N`). -/
theorem mkl_facts1 {CR : ℝ} (hCR : 1 ≤ CR) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ β k : ℝ,
    7 / 10 ≤ β → β ≤ 739 / 1000 → likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
    sc eH N ≤ 1 / 2 ∧ (∀ V : ℝ, sc eW N ≤ V → k * (N : ℝ) ^ (-β) ≤ 4 * sc eH N * V) ∧
    (∀ V : ℝ, 0 < V → V ≤ (params β N k).R1 N → 4 * sc eH N * V ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-β)) ∧
    2 * (params β N k).R1 N ≤ 1 := by
  obtain ⟨N₀, hK⟩ := mkl_logN_large (1000 * (1 + Real.log CR + Real.log 4 + Real.log 2))
  refine ⟨N₀, fun N hN hN2 β k hβ1 hβ2 hk1 hk2 => ?_⟩
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hl := hK N hN hN2
  have hCRl : 0 ≤ Real.log CR := Real.log_nonneg hCR
  have h4l : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  have h2l : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hlN0 : 0 ≤ Real.log N := by linarith
  have hlik : 0 < likelihoodScale N := by
    unfold likelihoodScale
    exact Real.rpow_pos_of_pos hNpos _
  have hkpos : 0 < k := lt_of_lt_of_le hlik hk1
  have hk_up : Real.log k ≤ Real.log CR + 100315 / 1000000 * Real.log N := by
    have := Real.log_le_log hkpos hk2
    rw [Real.log_mul (by linarith) hlik.ne', sp_lik_log hN'] at this
    linarith
  have hβl : 7 / 10 * Real.log N ≤ β * Real.log N := mul_le_mul_of_nonneg_right hβ1 hlN0
  have hβu : β * Real.log N ≤ 739 / 1000 * Real.log N := mul_le_mul_of_nonneg_right hβ2 hlN0
  have hsc : ∀ e : ℝ, Real.log (sc e N) = e * Real.log N := fun e => by
    unfold sc; exact Real.log_rpow hNpos e
  have hpw : ∀ e : ℝ, Real.log ((N : ℝ) ^ e) = e * Real.log N := fun e => Real.log_rpow hNpos e
  have hR1 : (params β N k).R1 N = (N : ℝ) ^ (6 * eta) * (N : ℝ) ^ eW := rfl
  have hR1l : Real.log ((params β N k).R1 N) = (6 / 1000000 - 80276 / 1000000) * Real.log N := by
    rw [hR1, Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hNpos _).ne', hpw, hpw]
    rw [mkl_eta, mkl_eW]
    norm_num
    ring
  have hWpos : ∀ V : ℝ, sc eW N ≤ V → 0 < V := fun V hV => lt_of_lt_of_le (by unfold sc; exact Real.rpow_pos_of_pos hNpos _) hV
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply sp_le_of_log (by unfold sc; exact Real.rpow_pos_of_pos hNpos _) (by norm_num)
    rw [hsc, one_div, Real.log_inv, mkl_eH]
    linarith
  · intro V hV
    have hV0 := hWpos V hV
    apply sp_le_of_log (mul_pos hkpos (Real.rpow_pos_of_pos hNpos _))
      (mul_pos (mul_pos (by norm_num) (by unfold sc; exact Real.rpow_pos_of_pos hNpos _)) hV0)
    rw [Real.log_mul hkpos.ne' (Real.rpow_pos_of_pos hNpos _).ne', hpw,
      Real.log_mul (mul_pos (by norm_num) (by unfold sc; exact Real.rpow_pos_of_pos hNpos _)).ne' hV0.ne',
      Real.log_mul (by norm_num) (by unfold sc; exact (Real.rpow_pos_of_pos hNpos _).ne'), hsc]
    have hlV := Real.log_le_log (by unfold sc; exact Real.rpow_pos_of_pos hNpos _) hV
    rw [hsc, mkl_eW] at hlV
    rw [mkl_eH]
    have := hk_up
    linarith
  · intro V hV hVR
    apply sp_le_of_log (mul_pos (mul_pos (by norm_num) (by unfold sc; exact Real.rpow_pos_of_pos hNpos _)) hV)
      (mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hNpos _))
    rw [Real.log_mul (mul_pos (by norm_num) (by unfold sc; exact Real.rpow_pos_of_pos hNpos _)).ne' hV.ne',
      Real.log_mul (by norm_num) (by unfold sc; exact (Real.rpow_pos_of_pos hNpos _).ne'),
      Real.log_mul (Real.rpow_pos_of_pos hNpos _).ne' (Real.rpow_pos_of_pos hNpos _).ne', hpw, hpw, hsc, mkl_eH]
    have hlV := Real.log_le_log hV hVR
    rw [hR1l] at hlV
    have := hl
    linarith
  · have h2R : (0 : ℝ) < 2 * (params β N k).R1 N := by
      rw [hR1]; exact mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hNpos _))
    apply (Real.log_le_log_iff h2R one_pos).1
    rw [Real.log_one, Real.log_mul (by norm_num) (by rw [hR1]; exact (mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hNpos _)).ne'), hR1l]
    linarith

/-- **The first family (`mk_large1`).**  Centres `c` of mesh `V` with `Rflat ≤ V ≤ R1`, crowded at times `τ c ∈ [0,t]`
(near radius `10 V`): their number times the crowd is at most `C k`.  Compared with the plan, the size hypothesis
`IsSize` is not needed, and `hB : vlc_BumpsStmt` is supplied by the caller. -/
theorem mk_large1 (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (hB : vlc_BumpsStmt) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ) (K CR : ℝ)
    (hK : RegK T pad Cf cf K) (hCR : 1 ≤ CR) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∀ V : ℝ, D.par.Rflat N ≤ V → V ≤ D.par.R1 N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
        (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
            D.par.crowd N V ≤ ((Sparse.near (H.before D n) D.par.H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
        (𝒞.card : ℝ) * D.par.crowd N V ≤ C * D.k := by
  obtain ⟨C₀, hC₀, N₁, hdat⟩ := mk_data ζ hζ T pad Cf cf m₀ m₁ K CR hK hCR
  obtain ⟨Cw, hCw, Nw, hWF⟩ := mkl_window_fin hB ζ hζ hζ.smooth.continuousOn C₀ hC₀ 3
  obtain ⟨N₂, hF⟩ := mkl_facts1 hCR
  obtain ⟨N₃, hCr⟩ := mkl_crowd hCR
  refine ⟨(2 * 400 + 1) ^ 6 * Cw, by positivity, max (max N₁ Nw) (max N₂ N₃), ?_⟩
  intro f N hN hN2 D hζD hR' H hH n t hP V hVR1 hVR2 𝒞 τ hc
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNw : Nw ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2' : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hdat' := hdat f N hN1 hN2 D hζD hR' H hH n t hP
  obtain ⟨hβ1, hβ2⟩ : 7 / 10 ≤ D.β ∧ D.β ≤ 739 / 1000 := hR'.physical.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ CR * likelihoodScale N := hR'.k_up
  obtain ⟨hHf, hkW, hR1, h2R1⟩ := hF N hN2' hN2 D.β D.k hβ1 hβ2 hk1 hk2
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hWpos : 0 < sc eW N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hHfpos : 0 < sc eH N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hεpos : 0 < D.ε := hdat'.pos.2.1
  have hWV : sc eW N ≤ V := by
    have e : D.par.Rflat N = (N : ℝ) ^ (-(6 * eta) / 4) * ((N : ℝ) ^ (6 * eta) * sc eW N) := rfl
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ (-(6 * eta) / 4) * (N : ℝ) ^ (6 * eta) := by
      rw [← Real.rpow_add hNpos]
      exact Real.one_le_rpow (by linarith) (by rw [mkl_eta]; norm_num)
    have : sc eW N ≤ D.par.Rflat N := by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right hp hWpos.le]
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le hWpos hWV
  -- the re-horizoned data with spatial scale Λ = 4 sc eH N · V
  have hΛpos : 0 < 4 * sc eH N * V := by positivity
  have hk_le : D.k ≤ (4 * sc eH N * V) / D.ε := by
    rw [le_div_iff₀ hεpos]; exact hkW V hWV
  have hTN : (4 * sc eH N * V) / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hεpos]; exact hR1 V hV0 hVR2
  have ht2 : t ≤ 2 * sc eH N := by
    have e1 : 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) = 2 * sc eH N := by
      field_simp
    have h0 : t ≤ 2 * sc eH N * sc eW N / D.ε * (D.ε / sc eW N) := hdat'.horizon.2.1
    linarith [e1]
  have hT : t ≤ (4 * sc eH N * V) / D.ε * (D.ε / sc eW N) := by
    have e2 : 4 * sc eH N * V / D.ε * (D.ε / sc eW N) = 4 * sc eH N * V / sc eW N := by field_simp
    have e3 : 2 * sc eH N ≤ 4 * sc eH N * V / sc eW N := by
      rw [le_div_iff₀ hWpos]; nlinarith
    linarith
  have hd' := mkl_rehorizon hdat' _ hk_le hTN hT
  obtain ⟨𝒞', hsub, hsep, hcard⟩ := mkl_sep hV0 400 𝒞 (fun c hc' => (hc c hc').1)
  have hτ' : ∀ c ∈ 𝒞', τ c ∈ Icc 0 t := fun c hc' => (hc c (hsub hc')).2.1
  have hU2 : 0 < 2 * V := by linarith
  have hcrow : ∀ c ∈ 𝒞', D.par.crowd N V ≤ ∑ i ∈ H.before D n,
      mkl_b (4 * sc eH N * V) (2 * V) (sc eH N • c.1) c.2 (τ c - 0) (D.γ (τ c) i) := by
    intro c hc'
    refine le_trans (hc c (hsub hc')).2.2 ?_
    exact mkl_near_le (Hf := sc eH N) (a := 0) (τ := τ c) (ρ := 10 * V) (Λ := 4 * sc eH N * V) (U := 2 * V)
      (H.before D n) c (D.γ (τ c)) hHfpos hΛpos hU2
      (by nlinarith [hV0, hHfpos]) (by linarith)
  have hsepY : ∀ c ∈ 𝒞', ∀ c' ∈ 𝒞', c ≠ c' →
      100 ≤ max (‖(sc eH N • c.1, c.2).1 - (sc eH N • c'.1, c'.2).1‖ / (4 * sc eH N * V))
        (‖(sc eH N • c.1, c.2).2 - (sc eH N • c'.1, c'.2).2‖ / (2 * V)) := by
    intro c hc c' hc' hne
    have h := hsep c hc c' hc' hne
    have h' : 400 * V < ‖c - c'‖ := by push_cast at h; linarith
    rw [Prod.norm_def] at h'
    simp only [Prod.fst_sub, Prod.snd_sub] at h' ⊢
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg hHfpos.le]
    rcases lt_max_iff.1 h' with h1 | h1
    · apply le_max_of_le_left
      rw [le_div_iff₀ hΛpos]
      nlinarith
    · apply le_max_of_le_right
      rw [le_div_iff₀ hU2]
      linarith
  have hVR2' : V ≤ (params D.β N D.k).R1 N := hVR2
  have hU1 : 2 * V ≤ 1 := by linarith [hVR2', h2R1]
  have hU3 : 2 * V ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  have hthε : (4 * sc eH N * V) / D.ε * D.ε = 4 * sc eH N * V := div_mul_cancel₀ _ hεpos.ne'
  have hwin : t - 0 ≤ 4 * sc eH N * V / (2 * V) := by
    have e : 4 * sc eH N * V / (2 * V) = 2 * sc eH N := by field_simp; ring
    linarith [ht2]
  have hCr' : (N : ℝ) ^ (1 / 25 : ℝ) ≤ D.par.crowd N V := hCr N hN3 hN2 D.β D.k hk1 hk2 V hWV
  have key := hWF N hNw hN2 _ (H.before D n) (H.entry D) D.γ t 0 t (4 * sc eH N * V) (2 * V)
    (D.par.crowd N V) 𝒞' (fun c => (sc eH N • c.1, c.2)) τ hd' rfl le_rfl hdat'.horizon.1 le_rfl
    (by linarith [hWV]) hU1 hU3 (by nlinarith [hHf, hV0]) hthε hwin hCr' hτ' hsepY hcrow
  have hcr0 : 0 ≤ D.par.crowd N V := le_trans (by positivity) hCr'
  calc (𝒞.card : ℝ) * D.par.crowd N V
      ≤ ((2 * (400 : ℕ) + 1) ^ 6 * (𝒞'.card : ℝ)) * D.par.crowd N V := mul_le_mul_of_nonneg_right hcard hcr0
    _ = (2 * (400 : ℕ) + 1) ^ 6 * ((𝒞'.card : ℝ) * D.par.crowd N V) := by ring
    _ ≤ (2 * (400 : ℕ) + 1) ^ 6 * (Cw * D.k) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (2 * 400 + 1) ^ 6 * Cw * D.k := by push_cast; ring

end ChaosF.Proofs
