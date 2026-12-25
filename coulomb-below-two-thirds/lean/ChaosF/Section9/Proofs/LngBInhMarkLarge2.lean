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

set_option maxHeartbeats 480000 in
theorem lngB_inh_mark_large2 (hB : Work.ScoreBumpsUnif) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ)
    (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs →
      ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N),
        Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
      ∀ V : ℝ, (par D).IsSize N V → (par D).R1 N / logScale N ^ 5 < V → ∀ l : ℕ, ∀ (𝒞 : Finset Phase) (τ : Phase → ℝ),
        (∀ c ∈ 𝒞, Sparse.IsLattice V c ∧
            τ c ∈ Icc ((l : ℝ) * (par D).HV N V) ((l : ℝ) * (par D).HV N V + (par D).HV N V) ∩ Icc 0 t ∧
            (par D).crowd N V ≤ ((Sparse.near (before D H n) ((par D).HV N V) ((l : ℝ) * (par D).HV N V) (τ c)
              (Sparse.bigRadius N V) c (D.γ (τ c))).card : ℝ)) →
        (𝒞.card : ℝ) * (par D).crowd N V ≤ C * logScale N ^ 12 * D.k := by
  obtain ⟨m,κ,hκ,hwork⟩ := lngB_inh_work_data ζ hζ T pad Cf cf r hr
  refine ⟨m,κ,hκ,?_⟩
  intro P hPbig Cs hCs
  have hCR := hPbig.pos.2.1
  obtain ⟨C₀,hC₀,N₁,hdat⟩ := hwork P hPbig Cs hCs
  obtain ⟨Cw, hCw, Nw, hWF⟩ := lngB_inh_window_fin hB ζ hζ hζ.smooth.continuousOn C₀ hC₀ 3
  obtain ⟨N₂, hF1⟩ := lngB_inh_mark_scales hCR
  obtain ⟨N₃, hF2⟩ := lngB_inh_mark_scales2 hCR
  obtain ⟨N₄, hCr⟩ := lngB_mark_crowd hCR
  refine ⟨4003 ^ 6 * Cw, by have := hCw; positivity, max (max N₁ Nw) (max (max N₂ N₃) N₄), ?_⟩
  intro E hζE hT' N hN hN2 R Z te g D ho hR' H hH n t hP V hsz hVR l 𝒞 τ hc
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
  have hdat' := lngB_inh_mark_delta (hdat E hζE hT' N hN1 hN2 R Z te g D ho hR' H hH n t hP).1 hN2
  have hζD : D.ζ = ζ := by rw [ho.eq]; exact hζE
  rw [hζD] at hdat'
  obtain ⟨hβ1, hβ2⟩ : 7 / 10 ≤ D.β ∧ D.β ≤ 739 / 1000 := hR'.physical.beta
  have hk1 : likelihoodScale N ≤ D.k := hR'.k_low
  have hk2 : D.k ≤ P.CR * likelihoodScale N := hR'.k_up
  obtain ⟨hHf, hkW, -, -⟩ := hF1 N hN2' hN2 D.β D.k hβ1 hβ2 hk1 hk2
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hF2 N hN3 hN2 D.β D.k hβ1 hβ2 hk1 hk2
  have hCr' := hCr N hN4 hN2 D.β D.k hk1 hk2
  have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hL1 : 1 ≤ logScale N := vc_L_ge_one hN2
  have hL0 : 0 < logScale N := by linarith
  have hL2ge : (1 : ℝ) ≤ logScale N ^ 2 := one_le_pow₀ hL1
  have hWpos : 0 < sc eW N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hHfpos : 0 < sc xT N := by unfold sc; exact Real.rpow_pos_of_pos hNpos _
  have hεpos : 0 < D.ε := hdat'.pos.2.1
  have hεeq : D.ε = (N : ℝ) ^ (-D.β) := rfl
  have hWV : sc eW N ≤ V := hf5 V hVR
  have hV0 : 0 < V := lt_of_lt_of_le hWpos hWV
  have hR1eq : (par D).R1 N = (N : ℝ) ^ (6 * eta) * sc eW N := rfl
  have hR1pos : 0 < (par D).R1 N := by
    rw [hR1eq]; exact mul_pos (Real.rpow_pos_of_pos hNpos _) hWpos
  have hHV : (par D).HV N V = sc xT N * min 1 ((par D).R1 N / V) := rfl
  have hHVpos : 0 < (par D).HV N V := by
    rw [hHV]; exact mul_pos hHfpos (lt_min one_pos (div_pos hR1pos hV0))
  have hHV1 : (par D).HV N V ≤ 1 := by
    rw [hHV]; nlinarith [min_le_left 1 ((par D).R1 N / V)]
  have hHVV : (par D).HV N V * V = sc xT N * min V ((par D).R1 N) := by
    rw [hHV, mul_assoc, mkl_HV_mul hV0]
  -- the constants of the slab
  obtain ⟨Λ, hΛ⟩ : ∃ Λ : ℝ, Λ = 20 * logScale N ^ 2 * ((par D).HV N V * V) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ U : ℝ, U = 20 * logScale N ^ 2 * V := ⟨_, rfl⟩
  have hΛ0 : 0 < Λ := by rw [hΛ]; exact mul_pos (by positivity) (mul_pos hHVpos hV0)
  have hU0 : 0 < U := by rw [hU]; exact mul_pos (by positivity) hV0
  have hVR2 : V ≤ 2 * (par D).Rmax N := mg_V_le (par D) N V hsz hf2
  have hU1 : U ≤ 1 := by
    rw [hU]
    calc 20 * logScale N ^ 2 * V ≤ 20 * logScale N ^ 2 * (2 * (par D).Rmax N) :=
          mul_le_mul_of_nonneg_left hVR2 (by positivity)
      _ ≤ 1 := hf1
  have hΛU : Λ ≤ U := by
    rw [hΛ, hU]
    have h1 : (par D).HV N V * V ≤ V := by nlinarith
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hΛdivU : Λ / U = (par D).HV N V := by
    rw [hΛ, hU]; field_simp
  have hPU : sc eW N ≤ U := by
    rw [hU]; nlinarith
  -- the time horizon and the new spatial horizon
  have hR1W : sc eW N ≤ (par D).R1 N := by
    rw [hR1eq]
    exact le_mul_of_one_le_left hWpos.le (Real.one_le_rpow (by linarith) (by unfold eta; norm_num))
  have hminW : sc eW N ≤ min V ((par D).R1 N) := le_min hWV hR1W
  have hΛW : 2 * sc xT N * sc eW N ≤ Λ := by
    rw [hΛ, hHVV]
    have h1 : sc xT N * sc eW N ≤ sc xT N * min V ((par D).R1 N) := mul_le_mul_of_nonneg_left hminW hHfpos.le
    have h2 : sc xT N * min V ((par D).R1 N) ≤ logScale N ^ 2 * (sc xT N * min V ((par D).R1 N)) :=
      le_mul_of_one_le_left (mul_nonneg hHfpos.le (le_min hV0.le hR1pos.le)) hL2ge
    nlinarith [h1, h2]
  have hk_le : D.k ≤ Λ / D.ε := by
    rw [le_div_iff₀ hεpos, hεeq, hΛ, hHVV]
    exact hf4 V hWV
  have hTN : Λ / D.ε ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    rw [div_le_iff₀ hεpos, hεeq, hΛ, hHVV]
    have hmin : sc xT N * min V ((par D).R1 N) ≤ sc xT N * (par D).R1 N :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hHfpos.le
    have : 20 * logScale N ^ 2 * (sc xT N * min V ((par D).R1 N)) ≤ 20 * logScale N ^ 2 * (sc xT N * (par D).R1 N) :=
      mul_le_mul_of_nonneg_left hmin (by positivity)
    have h3 : 20 * logScale N ^ 2 * (sc xT N * (par D).R1 N) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (-D.β) := hf3
    linarith
  have ht2 : t ≤ 2 * sc xT N := hP.1.2.2.1.trans hR'.physical.range.2
  have hT : t ≤ (Λ / D.ε) * (D.ε / sc eW N) := by
    have e2 : Λ / D.ε * (D.ε / sc eW N) = Λ / sc eW N := by field_simp
    have e3 : 2 * sc xT N ≤ Λ / sc eW N := by
      rw [le_div_iff₀ hWpos]; linarith [hΛW]
    linarith
  have hd' := mkl_rehorizon hdat' _ hk_le hTN hT
  obtain ⟨c0, hc0⟩ := hne
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = (l : ℝ) * (par D).HV N V := ⟨_, rfl⟩
  rw [← ha] at hc
  have ha0 : 0 ≤ a := by rw [ha]; exact mul_nonneg (Nat.cast_nonneg l) hHVpos.le
  have hτa : ∀ c ∈ 𝒞, a ≤ τ c ∧ τ c ≤ a + (par D).HV N V ∧ τ c ≤ t := fun c hc1 =>
    ⟨(hc c hc1).2.1.1.1, (hc c hc1).2.1.1.2, (hc c hc1).2.1.2.2⟩
  have hat : a ≤ t := ((hτa c0 hc0).1).trans (hτa c0 hc0).2.2
  -- the separated centres
  obtain ⟨m, hm⟩ : ∃ m : ℕ, m = ⌈2000 * logScale N ^ 2⌉₊ := ⟨_, rfl⟩
  have hmge : 2000 * logScale N ^ 2 ≤ (m : ℝ) := by rw [hm]; exact Nat.le_ceil _
  have hmlt : (m : ℝ) < 2000 * logScale N ^ 2 + 1 := by
    rw [hm]; exact Nat.ceil_lt_add_one (by positivity)
  obtain ⟨𝒞', hsub, hsep, hcard⟩ := mkl_sep hV0 m 𝒞 (fun c hc' => (hc c hc').1)
  have hτ' : ∀ c ∈ 𝒞', τ c ∈ Icc a (min (a + (par D).HV N V) t) := fun c hc' =>
    ⟨(hτa c (hsub hc')).1, le_min (hτa c (hsub hc')).2.1 (hτa c (hsub hc')).2.2⟩
  have hsepY : ∀ c ∈ 𝒞', ∀ c' ∈ 𝒞', c ≠ c' →
      100 ≤ max (‖((par D).HV N V • c.1, c.2).1 - ((par D).HV N V • c'.1, c'.2).1‖ / Λ)
        (‖((par D).HV N V • c.1, c.2).2 - ((par D).HV N V • c'.1, c'.2).2‖ / U) := by
    intro c hc1 c' hc1' hne'
    show 100 ≤ max (‖(par D).HV N V • c.1 - (par D).HV N V • c'.1‖ / Λ) (‖c.2 - c'.2‖ / U)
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
  have hcrow : ∀ c ∈ 𝒞', (par D).crowd N V ≤ ∑ i ∈ before D H n,
      mkl_b Λ U ((par D).HV N V • c.1, c.2).1 ((par D).HV N V • c.1, c.2).2 (τ c - a) (D.γ (τ c) i) := by
    intro c hc1
    refine le_trans (hc c (hsub hc1)).2.2 ?_
    have hρΛ : Sparse.bigRadius N V * (par D).HV N V ≤ 5 * Λ :=
      le_of_eq (by unfold Sparse.bigRadius; rw [hΛ]; ring)
    have hρU : Sparse.bigRadius N V ≤ 5 * U := le_of_eq (by unfold Sparse.bigRadius; rw [hU]; ring)
    exact mkl_near_le (Hf := (par D).HV N V) (a := a) (τ := τ c) (ρ := Sparse.bigRadius N V) (Λ := Λ) (U := U)
      (before D H n) c (D.γ (τ c)) hHVpos hΛ0 hU0 hρΛ hρU
  -- the window lemma
  have hUD : U ≤ (N : ℝ) ^ ((3 : ℕ) : ℝ) :=
    le_trans hU1 (Real.one_le_rpow (by linarith) (by positivity))
  have hΛe : (Λ / D.ε) * D.ε = Λ := div_mul_cancel₀ Λ hεpos.ne'
  have hhor : min (a + (par D).HV N V) t - a ≤ Λ / U := by
    rw [hΛdivU]
    have := min_le_left (a + (par D).HV N V) t
    linarith
  have hCr'' : (N : ℝ) ^ (1 / 25 : ℝ) ≤ (par D).crowd N V := hCr' V hWV
  have key := hWF N hNw hN2 _ (before D H n) (entry D H) D.γ t a (min (a + (par D).HV N V) t) Λ U
    ((par D).crowd N V) 𝒞' (fun c => ((par D).HV N V • c.1, c.2)) τ hd' ha0
    (le_min (by linarith [hHVpos]) hat) (min_le_right _ _) hPU hU1 hUD hΛU hΛe hhor hCr'' hτ' hsepY hcrow
  -- the count of the separated centres
  have hcr0 : 0 ≤ (par D).crowd N V := le_trans (Real.rpow_nonneg hNpos.le _) hCr''
  have hL12 : (2 * (m : ℝ) + 1) ^ 6 ≤ 4003 ^ 6 * logScale N ^ 12 := by
    have hA : 2 * (m : ℝ) + 1 ≤ 4003 * logScale N ^ 2 := by linarith [hmlt, hL2ge]
    have hA0 : 0 ≤ 2 * (m : ℝ) + 1 := by positivity
    calc (2 * (m : ℝ) + 1) ^ 6 ≤ (4003 * logScale N ^ 2) ^ 6 := pow_le_pow_left₀ hA0 hA 6
      _ = 4003 ^ 6 * logScale N ^ 12 := by ring
  calc (𝒞.card : ℝ) * (par D).crowd N V
      ≤ ((2 * (m : ℝ) + 1) ^ 6 * (𝒞'.card : ℝ)) * (par D).crowd N V :=
        mul_le_mul_of_nonneg_right hcard hcr0
    _ ≤ (4003 ^ 6 * logScale N ^ 12 * (𝒞'.card : ℝ)) * (par D).crowd N V :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hL12 (Nat.cast_nonneg _)) hcr0
    _ = 4003 ^ 6 * logScale N ^ 12 * ((𝒞'.card : ℝ) * (par D).crowd N V) := by ring
    _ ≤ 4003 ^ 6 * logScale N ^ 12 * (Cw * D.k) :=
        mul_le_mul_of_nonneg_left key (by positivity)
    _ = 4003 ^ 6 * Cw * logScale N ^ 12 * D.k := by ring

end ChaosF.Proofs
