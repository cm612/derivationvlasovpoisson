module

public import ChaosF.Section9.Proofs.LngBInhMarkWindow
public import ChaosF.Section9.Proofs.LngBInhWork
public import ChaosF.Section9.Proofs.LngBInhMarkScales
public import ChaosF.Section9.Proofs.LngBInhMarkCrowd
public import ChaosF.Section3.Proofs.MkLargeI

/-! # Large representative families on a long prefix -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc eW)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

theorem lngB_inh_mark_large1 (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
      ∀ V : ℝ, (par D).Rflat N ≤ V → V ≤ (par D).R1 N → ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
        (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧ τ c ∈ Icc 0 t ∧
            (par D).crowd N V ≤ ((Sparse.near (before D H n) (par D).H 0 (τ c) (10 * V) c (D.γ (τ c))).card : ℝ)) →
        (𝒞.card : ℝ) * (par D).crowd N V ≤ C * D.k := by
  obtain ⟨m,κ,hκ,hwork⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  refine ⟨m,κ,hκ,?_⟩
  intro P hPbig Cs hCs
  have hCR := hPbig.pos.2.1
  obtain ⟨C₀,hC₀,N₁,hdat⟩ := hwork P hPbig Cs hCs
  obtain ⟨Cw, hCw, Nw, hWF⟩ := lngB_inh_window_fin hB ζ hζ hζ.smooth.continuousOn C₀ hC₀ 3
  obtain ⟨N₂, hF⟩ := lngB_inh_mark_scales hCR
  obtain ⟨N₃, hCr⟩ := lngB_mark_crowd hCR
  refine ⟨(2 * 400 + 1) ^ 6 * Cw, by positivity, max (max N₁ Nw) (max N₂ N₃), ?_⟩
  intro E hζE hT' N hN hN2 R Z te g D ho hR' H hH n t hP V hVR1 hVR2 𝒞 τ hc
  have hN1 : N₁ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hN
  have hNw : Nw ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hN
  have hN2' : N₂ ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN3 : N₃ ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hdat' := lngB_inh_mark_delta (hdat E hζE hT' N hN1 hN2 R Z te g D ho hR' H hH n t hP).1 hN2
  have hζD : D.ζ = ζ := by rw [ho.eq]; exact hζE
  rw [hζD] at hdat'
  obtain ⟨hβ1, hβ2⟩ : 7 / 10 ≤ D.β ∧ D.β ≤ 739 / 1000 := hR'.physical.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ P.CR * likelihoodScale N := hR'.k_up
  obtain ⟨hHf, hkW, hR1, h2R1⟩ := hF N hN2' hN2 D.β D.k hβ1 hβ2 hk1 hk2
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hWpos : 0 < sc eW N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hHfpos : 0 < sc xT N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hεpos : 0 < D.ε := hdat'.pos.2.1
  have hWV : sc eW N ≤ V := by
    have e : (par D).Rflat N = (N : ℝ) ^ (-(6 * eta) / 4) * ((N : ℝ) ^ (6 * eta) * sc eW N) := rfl
    have hp : (1 : ℝ) ≤ (N : ℝ) ^ (-(6 * eta) / 4) * (N : ℝ) ^ (6 * eta) := by
      rw [← Real.rpow_add hNpos]
      exact Real.one_le_rpow (by linarith) (by rw [mkl_eta]; norm_num)
    have : sc eW N ≤ (par D).Rflat N := by
      rw [e]; nlinarith [mul_le_mul_of_nonneg_right hp hWpos.le]
    linarith
  have hV0 : 0 < V := lt_of_lt_of_le hWpos hWV
  -- the re-horizoned data with spatial scale Λ = 4 sc xT N · V
  have hΛpos : 0 < 4 * sc xT N * V := by positivity
  have hk_le : D.k ≤ (4 * sc xT N * V) / D.ε := by
    rw [le_div_iff₀ hεpos]; exact hkW V hWV
  have hTN : (4 * sc xT N * V) / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hεpos]; exact hR1 V hV0 hVR2
  have ht2 : t ≤ 2 * sc xT N := hP.1.2.2.1.trans hR'.physical.range.2
  have hT : t ≤ (4 * sc xT N * V) / D.ε * (D.ε / sc eW N) := by
    have e2 : 4 * sc xT N * V / D.ε * (D.ε / sc eW N) = 4 * sc xT N * V / sc eW N := by field_simp
    have e3 : 2 * sc xT N ≤ 4 * sc xT N * V / sc eW N := by
      rw [le_div_iff₀ hWpos]; nlinarith
    linarith
  have hd' := mkl_rehorizon hdat' _ hk_le hTN hT
  obtain ⟨𝒞', hsub, hsep, hcard⟩ := mkl_sep hV0 400 𝒞 (fun c hc' => (hc c hc').1)
  have hτ' : ∀ c ∈ 𝒞', τ c ∈ Icc 0 t := fun c hc' => (hc c (hsub hc')).2.1
  have hU2 : 0 < 2 * V := by linarith
  have hcrow : ∀ c ∈ 𝒞', (par D).crowd N V ≤ ∑ i ∈ before D H n,
      mkl_b (4 * sc xT N * V) (2 * V) (sc xT N • c.1) c.2 (τ c - 0) (D.γ (τ c) i) := by
    intro c hc'
    refine le_trans (hc c (hsub hc')).2.2 ?_
    exact mkl_near_le (Hf := sc xT N) (a := 0) (τ := τ c) (ρ := 10 * V) (Λ := 4 * sc xT N * V) (U := 2 * V)
      (before D H n) c (D.γ (τ c)) hHfpos hΛpos hU2
      (by nlinarith [hV0, hHfpos]) (by linarith)
  have hsepY : ∀ c ∈ 𝒞', ∀ c' ∈ 𝒞', c ≠ c' →
      100 ≤ max (‖(sc xT N • c.1, c.2).1 - (sc xT N • c'.1, c'.2).1‖ / (4 * sc xT N * V))
        (‖(sc xT N • c.1, c.2).2 - (sc xT N • c'.1, c'.2).2‖ / (2 * V)) := by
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
  have hVR2' : V ≤ (lp_prm D.β N D.k).R1 N := hVR2
  have hU1 : 2 * V ≤ 1 := by linarith [hVR2', h2R1]
  have hU3 : 2 * V ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := by
    have : (1 : ℝ) ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) := Real.one_le_rpow (by linarith) (by positivity)
    linarith
  have hthε : (4 * sc xT N * V) / D.ε * D.ε = 4 * sc xT N * V := div_mul_cancel₀ _ hεpos.ne'
  have hwin : t - 0 ≤ 4 * sc xT N * V / (2 * V) := by
    have e : 4 * sc xT N * V / (2 * V) = 2 * sc xT N := by field_simp; ring
    linarith [ht2]
  have hCr' : (N : ℝ) ^ (1 / 25 : ℝ) ≤ (par D).crowd N V := hCr N hN3 hN2 D.β D.k hk1 hk2 V hWV
  have key := hWF N hNw hN2 _ (before D H n) (entry D H) D.γ t 0 t (4 * sc xT N * V) (2 * V)
    ((par D).crowd N V) 𝒞' (fun c => (sc xT N • c.1, c.2)) τ hd' le_rfl hdat'.horizon.1 le_rfl
    (show sc eW N ≤ 2 * V by linarith) hU1 hU3 (by nlinarith [hHf, hV0]) hthε hwin hCr' hτ' hsepY hcrow
  have hcr0 : 0 ≤ (par D).crowd N V := le_trans (by positivity) hCr'
  calc (𝒞.card : ℝ) * (par D).crowd N V
      ≤ ((2 * (400 : ℕ) + 1) ^ 6 * (𝒞'.card : ℝ)) * (par D).crowd N V := mul_le_mul_of_nonneg_right hcard hcr0
    _ = (2 * (400 : ℕ) + 1) ^ 6 * ((𝒞'.card : ℝ) * (par D).crowd N V) := by ring
    _ ≤ (2 * (400 : ℕ) + 1) ^ 6 * (Cw * D.k) := mul_le_mul_of_nonneg_left key (by positivity)
    _ = (2 * 400 + 1) ^ 6 * Cw * D.k := by push_cast; ring

end ChaosF.Proofs
