module

public import ChaosF.Section2.Proofs.ImpPieceAux

/-! # Part F, Section 2: one interval piece, both families and both cuts (file ImpPiece)

The main theorem `iv_piece`; the auxiliary lemmas (prefix `iv_`) are in `ImpPieceAux`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- **Piece** (file ImpPiece): one interval `[c,e]` of length at most `h`, both families, both cuts, one event.
The constants `Λ`, `N₀` depend only on `T, pad, Cf, cf, χ, ζ, δd, δh, A`. -/
theorem iv_piece {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {T pad Cf cf : ℝ} (hCf : 0 < Cf)
    {δd δh : ℝ} (hexp : ExteriorExponents (100315 * eta) δd δh) {A : ℝ} (hA1 : 1 ≤ A)
    (hA6 : 6 ^ (100315 * eta) / (100315 * eta) ≤ A) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ), ChaosData T pad Cf cf f →
      ∀ (φ : ℝ → ℝ → Phase → Phase), ReferenceFlow T pad f φ → ∀ β : ℝ, BetaRange β →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ {a b c e : ℝ}, a ∈ Icc (0 : ℝ) T → b ∈ Icc (0 : ℝ) T →
      c ∈ Icc (0 : ℝ) T → e ∈ Icc (0 : ℝ) T → c < e → e - c ≤ (N : ℝ) ^ (-δh) →
      ∀ Sf : Finset (Fin N), ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ ≤
          ENNReal.ofReal (32 * Real.exp (-(A * likelihoodScale N))) ∧
        ∀ Z ∈ G,
          (∀ i, ‖∫ u in c..e, outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u
              (fun j => φ u a (Z j)) Sf i‖ ≤
              Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * (e - c)) ∧
          (∑ i, ‖∫ u in c..e, outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u
              (fun j => φ u a (Z j)) Sf i‖ ^ 2 ≤ Λ * logScale N ^ 3 * (e - c)) ∧
          (∀ i, ‖∫ u in c..e, outRow (outForce χ ζ (coreRadius β N) (iv_r N)) f u
              (fun j => φ u a (Z j)) Sf i‖ ≤ Λ * iv_r N * (e - c)) ∧
          (∀ i, ‖∫ u in c..e, outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b
              (iv_ell N δh) u Z Sf i‖ ≤
              Λ * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) * (e - c)) ∧
          (∑ i, ‖∫ u in c..e, outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b
              (iv_ell N δh) u Z Sf i‖ ^ 2 ≤ Λ * logScale N ^ 3 * (e - c)) ∧
          (∀ i, ‖∫ u in c..e, outRowTerminal (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b
              (iv_ell N δh) u Z Sf i‖ ≤ Λ * iv_r N * (e - c)) := by
  obtain ⟨Kg, hKg, hKP⟩ := xs_mean_K
  obtain ⟨Λr, Λs, N₀u, hU⟩ := ip_uniform hCf hχ hζ hexp hA1 hA6 hKg hKP
  have hθ : (0 : ℝ) < 100315 * eta := hexp.theta_pos
  have hθ1 : (100315 * eta : ℝ) ≤ 1 := by linarith [hexp.pp]
  have hδd0 : 0 ≤ δd := by linarith [hexp.d_le]
  have hδd1 : δd ≤ 1 := by linarith [hexp.core]
  have hA0 : 0 ≤ A := by linarith
  have hrho : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hball : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol; exact measureReal_nonneg
  obtain ⟨Kb, hKb⟩ : ∃ Kb : ℝ, Kb = 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf :=
    ⟨_, rfl⟩
  have hKb0 : 0 ≤ Kb := by rw [hKb]; nlinarith [mul_nonneg hball hrho]
  obtain ⟨Cc, hCc⟩ : ∃ Cc : ℝ, Cc = |if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A|
      + 2 * Kb := ⟨_, rfl⟩
  have hCc0 : 0 ≤ Cc := by
    rw [hCc]; linarith [abs_nonneg (if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A)]
  obtain ⟨M1, _, hM1⟩ := xf_log (100315 * eta) hθ
  obtain ⟨M2, hM2⟩ := xf_large (100315 * eta) hθ 2
  obtain ⟨M3, hM3⟩ := xf_large (7 / 10 - δd) (by linarith [hexp.core]) 16
  obtain ⟨Lam, hLam⟩ : ∃ Lam : ℝ, Lam = |Λr| + 2 * Kb + (54 * |Λs| + 64 * Kb ^ 2) + Cc + 1 := ⟨_, rfl⟩
  have hLam0 : 0 < Lam := by
    rw [hLam]; nlinarith [abs_nonneg Λr, abs_nonneg Λs, sq_nonneg Kb]
  have hLamA : |Λr| + 2 * Kb ≤ Lam := by
    rw [hLam]; nlinarith [abs_nonneg Λs, sq_nonneg Kb]
  have hLamB : 54 * |Λs| + 64 * Kb ^ 2 ≤ Lam := by
    rw [hLam]; nlinarith [abs_nonneg Λr]
  have hLamC : Cc ≤ Lam := by
    rw [hLam]; nlinarith [abs_nonneg Λr, abs_nonneg Λs, sq_nonneg Kb]
  refine ⟨Lam, hLam0, N₀u + ⌈M1⌉₊ + ⌈M2⌉₊ + ⌈M3⌉₊ + 2, ?_⟩
  intro f hf φ hφ β hβ N hN hN2 a b c e ha hb hc he hce hlen Sf
  -- numerical facts
  have hNN0 : N₀u ≤ N := by omega
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN2r : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hNpos : (0 : ℝ) < N := by linarith
  have hNle : ∀ M : ℝ, ⌈M⌉₊ ≤ N → M ≤ (N : ℝ) := fun M h => le_trans (Nat.le_ceil M) (by exact_mod_cast h)
  have hM1N : M1 ≤ (N : ℝ) := hNle M1 (by omega)
  have hM2N : M2 ≤ (N : ℝ) := hNle M2 (by omega)
  have hM3N : M3 ≤ (N : ℝ) := hNle M3 (by omega)
  have hp2 : (2 : ℝ) ≤ likelihoodScale N := hM2 _ hM2N
  have hp1 : (1 : ℝ) ≤ likelihoodScale N := by linarith
  have hp0 : (0 : ℝ) ≤ likelihoodScale N := by linarith
  have hpos : (0 : ℝ) < likelihoodScale N := by linarith
  have hq0 : (0 : ℝ) ≤ charge N := by rw [iv_charge]; positivity
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hεd : coreRadius β N ≤ (N : ℝ) ^ (-δd) / 16 := xf_eps N β δd hN1 hβ.1 (hM3 _ hM3N)
  have hd : (0 : ℝ) < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hNpos _
  have hd1 : (N : ℝ) ^ (-δd) ≤ 1 := xf_d1 N δd hN1 hδd0
  have hqd : charge N ≤ (N : ℝ) ^ (-δd) := by rw [iv_charge]; exact xf_dle N δd hN1 hδd0 hδd1
  have hdpq : ((N : ℝ) ^ (-δd)) ^ 3 ≤ likelihoodScale N * charge N :=
    xf_dpq N _ δd hN1 hθ (by linarith [hexp.d_le])
  have hpN : likelihoodScale N ≤ N := by
    have h := Real.rpow_le_rpow_of_exponent_le hN1 hθ1
    rwa [Real.rpow_one] at h
  have hpq1 : likelihoodScale N * charge N ≤ 1 := by
    rw [iv_charge, ← div_eq_mul_inv, div_le_one hNpos]
    exact hpN
  have hr0 : 0 < iv_r N := by
    unfold iv_r ChaosF.scD
    exact mul_pos (Real.rpow_pos_of_pos hNpos _) (Real.rpow_pos_of_pos hpos _)
  have hr3 : iv_r N ^ 3 = likelihoodScale N * charge N := iv_r_cube (by omega)
  have hr1 : iv_r N ≤ 1 := (pow_le_one_iff_of_nonneg hr0.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [hr3]; exact hpq1)
  have hdr : (N : ℝ) ^ (-δd) ≤ iv_r N :=
    (pow_le_pow_iff_left₀ hd.le hr0.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [hr3]; exact hdpq)
  have hqr : charge N ≤ iv_r N := by
    have h3 : charge N ^ 3 ≤ likelihoodScale N * charge N := by
      have h1 : charge N ^ 3 ≤ charge N := by
        have hq1 : charge N ≤ 1 := hqd.trans hd1
        nlinarith [mul_nonneg hq0 hq0]
      have h2 : charge N ≤ likelihoodScale N * charge N := le_mul_of_one_le_left hq0 hp1
      exact h1.trans h2
    exact (pow_le_pow_iff_left₀ hq0 hr0.le (by norm_num : (3 : ℕ) ≠ 0)).1 (by rw [hr3]; exact h3)
  have hεr : coreRadius β N ≤ iv_r N / 16 := by linarith
  have hdX : (N : ℝ) ^ (-δd) + charge N ≤ 2 * (likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2) := by
    have hd2 : ((N : ℝ) ^ (-δd)) ^ 2 ≤ 1 := by nlinarith
    have hpos2 : 0 < ((N : ℝ) ^ (-δd)) ^ 2 := by positivity
    rw [← mul_div_assoc, le_div_iff₀ hpos2]
    have h4 : charge N * ((N : ℝ) ^ (-δd)) ^ 2 ≤ likelihoodScale N * charge N := by
      have := mul_le_mul_of_nonneg_left hd2 hq0
      nlinarith
    nlinarith
  have hNdh : (N : ℝ) * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) ≤ 1 := iv_Ndh (by omega) hexp.hd
  have hlogs := iv_logs hN2 hδd0 hδd1
  have hL3 : (1 / 2 : ℝ) ^ 3 ≤ logScale N ^ 3 := pow_le_pow_left₀ (by norm_num) hlogs.1 3
  have hQ : 1 ≤ A * likelihoodScale N := one_le_mul_of_one_le_of_one_le hA1 hp1
  have hlog : Real.log (6 * (N : ℝ)) ≤ A * likelihoodScale N := by
    have h := hM1 _ hM1N
    have hpN0 : (0 : ℝ) ≤ likelihoodScale N := hp0
    calc Real.log (6 * (N : ℝ)) ≤ (N : ℝ) ^ (100315 * eta) := h
      _ = likelihoodScale N := rfl
      _ ≤ A * likelihoodScale N := le_mul_of_one_le_left hp0 hA1
  have ha' := iv_mem hf.pad_pos ha
  have hb' := iv_mem hf.pad_pos hb
  have hc' := iv_mem hf.pad_pos hc
  have he' := iv_mem hf.pad_pos he
  -- the four events
  obtain ⟨G1, hG1m, hG1μ, hZ1⟩ := hU f hf φ hφ (coreRadius β N) hε Set.univ MeasurableSet.univ
    (fun p => by simp) N hNN0 ha' hc' he' hce hlen Sf
  obtain ⟨G2, hG2m, hG2μ, hZ2⟩ := hU f hf φ hφ (coreRadius β N) hε (ir_Sℓ (φ := φ) a b (iv_ell N δh))
    (ir_S_meas hφ ha' hb' (iv_ell N δh)) (iv_sym_ir (φ := φ) a b (iv_ell N δh)) N hNN0 ha' hc' he' hce hlen Sf
  obtain ⟨G3, hG3m, hG3μ, hZ3⟩ := if_far_row hχ hζ hCf hf hφ hN2 hε hεr hr0 hr1 hA0 hp0 hqr hr3 hQ hlog Kg hKg
    hKP ha' hc' he' hce Sf
  obtain ⟨G4, hG4m, hG4μ, hZ4⟩ := if_far_gen hχ hζ hCf hf hφ hN2 hε hr0 hr1 hA0 hp0 hr3 hQ hlog Kg hKg hKP
    ha' hc' he' hce (ir_S_meas hφ ha' hb' (iv_ell N δh)) (iv_sym_ir (φ := φ) a b (iv_ell N δh)) Sf
  refine ⟨G1 ∩ G2 ∩ G3 ∩ G4, ((hG1m.inter hG2m).inter hG3m).inter hG4m, ?_, ?_⟩
  · calc Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) (G1 ∩ G2 ∩ G3 ∩ G4)ᶜ
        ≤ Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) G1ᶜ +
          Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) G2ᶜ +
          Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) G3ᶜ +
          Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) G4ᶜ := iv_union4 _ _ _ _ _
      _ ≤ ENNReal.ofReal (8 * Real.exp (-(A * likelihoodScale N))) +
          ENNReal.ofReal (8 * Real.exp (-(A * likelihoodScale N))) +
          ENNReal.ofReal (8 * Real.exp (-(A * likelihoodScale N))) +
          ENNReal.ofReal (8 * Real.exp (-(A * likelihoodScale N))) :=
        add_le_add (add_le_add (add_le_add hG1μ hG2μ) hG3μ) hG4μ
      _ = ENNReal.ofReal (32 * Real.exp (-(A * likelihoodScale N))) := iv_ofReal4 (Real.exp_pos _).le
  · intro Z hZ
    obtain ⟨⟨⟨hZ1Z, hZ2Z⟩, hZ3Z⟩, hZ4Z⟩ := hZ
    obtain ⟨hZ1a, hZ1b⟩ := hZ1 Z hZ1Z
    obtain ⟨hZ2a, hZ2b⟩ := hZ2 Z hZ2Z
    obtain ⟨X, hX⟩ : ∃ X : ℝ, X = likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 := ⟨_, rfl⟩
    rw [← hX]
    have hipeq : (N : ℝ) ^ (100315 * eta) * (N : ℝ)⁻¹ * (e - c) / ((N : ℝ) ^ (-δd)) ^ 2 = X * (e - c) := by
      rw [hX]; unfold likelihoodScale charge; ring
    have hX0 : 0 ≤ X := by rw [hX]; exact div_nonneg (mul_nonneg hp0 hq0) (sq_nonneg _)
    have hec0 : 0 ≤ e - c := by linarith
    have hXe : 0 ≤ X * (e - c) := mul_nonneg hX0 hec0
    have hdX' : (N : ℝ) ^ (-δd) + charge N ≤ 2 * X := by rw [hX]; exact hdX
    have hLX : |Λr| * (X * (e - c)) + 2 * Kb * (X * (e - c)) ≤ Lam * (X * (e - c)) := by
      linarith [mul_le_mul_of_nonneg_right hLamA hXe]
    -- the first family, cut d: the kernel sums
    have hI : ∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
        (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e Set.univ) (Z i) (Z k)‖ ≤
        |Λr| * (X * (e - c)) := fun i =>
      (hZ1a i).trans (by rw [hipeq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hXe)
    have hI2 : ∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
        (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e (ir_Sℓ (φ := φ) a b (iv_ell N δh)))
        (Z i) (Z k)‖ ≤ |Λr| * (X * (e - c)) := fun i =>
      (hZ2a i).trans (by rw [hipeq]; exact mul_le_mul_of_nonneg_right (le_abs_self _) hXe)
    -- the bias of the first family
    have hDi := fun (i : Fin N) => iv_bias_part Sf i _ _ (ib_bias hχ hζ hf hφ ha' hc' he' hε hεd hd N hN2 (Z i))
    rw [← hKb] at hDi
    have hbT : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * |e - c|) ≤
        Kb * (2 * X) * (e - c) := by
      rw [abs_of_nonneg hec0]
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
      have e1 : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) =
          Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c) := by
        linear_combination (Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) * hNN
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdX' hKb0) hec0
    have hrow1 : ∀ i, ∫ u in c..e, outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f u
        (fun j => φ u a (Z j)) Sf i = (∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e Set.univ) (Z i) (Z k)) +
          (Sf.erase i).card • iv_bias χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) f φ a c e N (Z i) :=
      fun i => ir_row_first hχ hζ hf hφ ha' hc' he' hε hd N Z Sf i
    have hrow2 : ∀ i, ∫ u in c..e, outRowTerminal (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f φ a b
        (iv_ell N δh) u Z Sf i = ∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e (ir_Sℓ (φ := φ) a b (iv_ell N δh)))
          (Z i) (Z k) :=
      fun i => ir_row_second hχ hζ hf hφ ha' hb' hc' he' hε hd (iv_ell N δh) N Z Sf i
    have hrow4 : ∀ i, ∫ u in c..e, outRowTerminal (outForce χ ζ (coreRadius β N) (iv_r N)) f φ a b
        (iv_ell N δh) u Z Sf i = ∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
          (ic_W χ ζ (coreRadius β N) (iv_r N) (charge N) φ a c e (ir_Sℓ (φ := φ) a b (iv_ell N δh)))
          (Z i) (Z k) :=
      fun i => ir_row_second hχ hζ hf hφ ha' hb' hc' he' hε hr0 (iv_ell N δh) N Z Sf i
    -- bias bounds
    have hDb : ∀ z : Phase, ‖iv_bias χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) f φ a c e N z‖ ≤
        Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * |e - c| := fun z => by
      have h := ib_bias hχ hζ hf hφ ha' hc' he' hε hεd hd N hN2 z
      rw [← hKb] at h
      exact h
    have hbT : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * |e - c|) ≤
        Kb * (2 * X) * (e - c) := by
      rw [abs_of_nonneg hec0]
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
      have e1 : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) =
          Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c) := by
        linear_combination (Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) * hNN
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hdX' hKb0) hec0
    have hqd' : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δd) := hqd
    have hbT2 : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * |e - c|) ≤
        Kb * (2 * (N : ℝ) ^ (-δd)) * (e - c) := by
      rw [abs_of_nonneg hec0]
      have hNN : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
      have e1 : (N : ℝ) * (Kb * (N : ℝ)⁻¹ * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) =
          Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c) := by
        linear_combination (Kb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) * (e - c)) * hNN
      rw [e1]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hKb0) hec0
    have hEi : ∀ i, ‖(Sf.erase i).card • iv_bias χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) f φ a c e N (Z i)‖ ≤
        Kb * (2 * (N : ℝ) ^ (-δd)) * (e - c) := fun i =>
      (iv_bias_part Sf i _ _ (hDb (Z i))).trans hbT2
    have hE2 : ∀ i, ‖(Sf.erase i).card • iv_bias χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) f φ a c e N (Z i)‖ ^ 2 ≤
        4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) * (e - c) := by
      intro i
      have hpow := pow_le_pow_left₀ (norm_nonneg _) (hEi i) 2
      have hh : (e - c) * (e - c) ≤ (N : ℝ) ^ (-δh) * (e - c) := mul_le_mul_of_nonneg_right hlen hec0
      have hK2 : 0 ≤ 4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 := by positivity
      calc _ ≤ (Kb * (2 * (N : ℝ) ^ (-δd)) * (e - c)) ^ 2 := hpow
        _ = 4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * ((e - c) * (e - c)) := by ring
        _ ≤ 4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * ((N : ℝ) ^ (-δh) * (e - c)) :=
            mul_le_mul_of_nonneg_left hh hK2
        _ = 4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) * (e - c) := by ring
    -- the sums of the kernels
    have hm_le : min ((e - c) ^ 2 / (N : ℝ) ^ (-δd)) ((e - c) * (1 + |Real.log ((N : ℝ) ^ (-δd))|) ^ 3) ≤
        27 * logScale N ^ 3 * (e - c) := by
      refine (min_le_right _ _).trans ?_
      have := mul_le_mul_of_nonneg_left hlogs.2 hec0
      linarith
    have hm0 : 0 ≤ min ((e - c) ^ 2 / (N : ℝ) ^ (-δd)) ((e - c) * (1 + |Real.log ((N : ℝ) ^ (-δd))|) ^ 3) :=
      le_min (div_nonneg (sq_nonneg _) hd.le) (mul_nonneg hec0 (by positivity))
    have hsumI : ∑ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
        (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e Set.univ) (Z i) (Z k)‖ ^ 2 ≤
        |Λs| * (27 * logScale N ^ 3 * (e - c)) :=
      hZ1b.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hm0).trans
        (mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)))
    have hsumII : ∑ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
        (ic_W χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N) φ a c e (ir_Sℓ (φ := φ) a b (iv_ell N δh)))
        (Z i) (Z k)‖ ^ 2 ≤ |Λs| * (27 * logScale N ^ 3 * (e - c)) :=
      hZ2b.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) hm0).trans
        (mul_le_mul_of_nonneg_left hm_le (abs_nonneg _)))
    -- the numerical closing of the square bounds
    have hL3e : 0 ≤ logScale N ^ 3 * (e - c) := mul_nonneg (by positivity) hec0
    have hA8 : (1 : ℝ) ≤ 8 * logScale N ^ 3 := by norm_num at hL3; linarith
    have hK8 : 0 ≤ 8 * Kb ^ 2 * (e - c) := mul_nonneg (by positivity) hec0
    have hw : 2 * (N : ℝ) * (4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) * (e - c)) ≤
        8 * Kb ^ 2 * (e - c) := by
      have e2 : 2 * (N : ℝ) * (4 * Kb ^ 2 * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh) * (e - c)) =
          8 * Kb ^ 2 * (e - c) * ((N : ℝ) * ((N : ℝ) ^ (-δd)) ^ 2 * (N : ℝ) ^ (-δh)) := by ring
      rw [e2]
      have := mul_le_mul_of_nonneg_left hNdh hK8
      linarith
    have hfin : 2 * (|Λs| * (27 * logScale N ^ 3 * (e - c))) + 8 * Kb ^ 2 * (e - c) ≤
        Lam * logScale N ^ 3 * (e - c) := by
      have h1 := mul_le_mul_of_nonneg_right hLamB hL3e
      have h2 := mul_le_mul_of_nonneg_left hA8 hK8
      linarith [h1, h2]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      rw [hrow1 i]
      refine (norm_add_le _ _).trans ?_
      have hEiX : ‖(Sf.erase i).card • iv_bias χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) f φ a c e N (Z i)‖ ≤
          Kb * (2 * X) * (e - c) := (iv_bias_part Sf i _ _ (hDb (Z i))).trans hbT
      linarith [hI i, hEiX, hLX]
    · have hsq := iv_sq_total _ _ _ _ hrow1 hE2
      refine hsq.trans ?_
      linarith [hsumI, hw, hfin]
    · intro i
      have hcr : if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A +
          2 * (3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf) ≤ Cc := by
        rw [hCc, ← hKb]
        exact add_le_add (le_abs_self _) le_rfl
      refine (hZ3 Z hZ3Z i).trans ?_
      exact iv_cut _ _ _ _ (hcr.trans hLamC) hr0.le hec0
    · intro i
      rw [hrow2 i]
      have hLX2 : |Λr| * (X * (e - c)) ≤ Lam * (X * (e - c)) :=
        mul_le_mul_of_nonneg_right ((le_add_of_nonneg_right (mul_nonneg (by norm_num) hKb0)).trans hLamA) hXe
      exact (hI2 i).trans (hLX2.trans (le_of_eq (mul_assoc _ _ _).symm))
    · refine iv_sumsq_congr hrow2 (hsumII.trans ?_)
      have hAnn : 0 ≤ |Λs| * (27 * logScale N ^ 3 * (e - c)) :=
        mul_nonneg (abs_nonneg _) (mul_nonneg (by positivity) hec0)
      linarith [hfin, hK8, hAnn]
    · intro i
      have hcr4 : if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A ≤ Cc := by
        rw [hCc]
        exact (le_abs_self _).trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) hKb0))
      rw [hrow4 i]
      exact (hZ4 Z hZ4Z i).trans (iv_cut (if_Cfar (4 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol))) A)
        Lam (e - c) (iv_r N) (hcr4.trans hLamC) hr0.le hec0)
end ChaosF.Proofs
