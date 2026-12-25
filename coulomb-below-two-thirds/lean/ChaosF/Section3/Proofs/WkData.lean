module

public import ChaosF.Section3.Proofs.WkRescale

/-! # Part F, work estimates: `StressData`, `FullStress.Valid` and the tent occupation from `Work.Data` (prefix `wk_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set
open Classical

variable {N : ℕ}

/-- The bundle of facts which Part D needs, for the rescaled data. -/
structure wk_Scaled [ProfileFamily] (ζ : ℝ → ℝ) (P : Pars) (A : Finset (Fin N)) (γ : ℝ → Config N) (tf : ℝ) (D : ℕ) (delta C₀ : ℝ) : Prop where
  data : StressData (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf)
  full : (wk_full ζ P A γ tf D delta C₀).Valid (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf)
  occ : LongEnd.TentOccupation (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) (wk_full ζ P A γ tf D delta C₀) C₀ P.κ
  horizon : tf * (P.U / P.ε) ≤ (N : ℝ) ^ (1 / 2 : ℝ)
  k_le : (⌊P.k⌋₊ : ℝ) ≤ P.k
  k_ge : P.k ≤ 2 * (⌊P.k⌋₊ : ℝ)
  card_le : A.card ≤ ⌊P.k⌋₊

section

variable [ProfileFamily] {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf delta : ℝ}

theorem wk_floor (hk : 1 ≤ P.k) : (⌊P.k⌋₊ : ℝ) ≤ P.k ∧ P.k ≤ 2 * (⌊P.k⌋₊ : ℝ) ∧ 1 ≤ ⌊P.k⌋₊ := by
  have h1 : 1 ≤ ⌊P.k⌋₊ := Nat.le_floor (by simpa using hk)
  have h2 : (⌊P.k⌋₊ : ℝ) ≤ P.k := Nat.floor_le (by linarith)
  have h3 := Nat.lt_floor_add_one P.k
  have h4 : (1 : ℝ) ≤ (⌊P.k⌋₊ : ℝ) := by exact_mod_cast h1
  exact ⟨h2, by linarith, h1⟩

theorem wk_lam_pos (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) : 0 < charge N / P.ε / P.U ^ 2 := by
  have h : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  exact div_pos (div_pos (inv_pos.2 h) hd.pos.2.1) (pow_pos hd.pos.1 2)

theorem wk_valid (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) (hC₀ : 0 < C₀) (hdelta : 0 < delta) (hle : delta ≤ Δ) :
    (wk_params N P tf D delta C₀).Valid := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  obtain ⟨hk1, -, hk3⟩ := wk_floor (P := P) hd.pos.2.2.1
  have hT0 : 0 ≤ tf * (P.U / P.ε) := mul_nonneg hd.horizon.1 (div_pos hU hε).le
  have hsig : (0 : ℝ) < sigmaStar ∧ sigmaStar < 1 := by rw [wk_sigma.2]; norm_num
  refine ⟨hN, hk3, hT0, by dsimp only [wk_params]; positivity, hdelta, hsig.1, hsig.2, wk_lam_pos hd hN, by dsimp only [wk_params]; positivity, ?_, ?_⟩
  · change (⌊P.k⌋₊ : ℝ) + tf * (P.U / P.ε) ≤ (N : ℝ) ^ (2 * (D : ℝ) + 3)
    have hT : tf * (P.U / P.ε) ≤ P.Th := by
      have h := mul_le_mul_of_nonneg_right hd.horizon.2.1 (div_pos hU hε).le
      refine h.trans_eq ?_
      field_simp
    have h2 : (2 : ℝ) ≤ (N : ℝ) ^ (2 * (D : ℝ) + 5 / 2) := by
      have h3 : (N : ℝ) ^ (1 : ℝ) ≤ (N : ℝ) ^ (2 * (D : ℝ) + 5 / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by have : (0 : ℝ) ≤ D := Nat.cast_nonneg D; linarith)
      rw [Real.rpow_one] at h3
      exact le_trans (by exact_mod_cast hN) h3
    calc (⌊P.k⌋₊ : ℝ) + tf * (P.U / P.ε) ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) :=
          add_le_add (hk1.trans (hd.horizon.2.2.1.trans hd.horizon.2.2.2)) (hT.trans hd.horizon.2.2.2)
      _ = 2 * (N : ℝ) ^ (1 / 2 : ℝ) := by ring
      _ ≤ (N : ℝ) ^ (2 * (D : ℝ) + 5 / 2) * (N : ℝ) ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (N : ℝ) ^ (2 * (D : ℝ) + 3) := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring
  · change (⌊P.k⌋₊ : ℝ) * (charge N / P.ε / P.U ^ 2) ≤ (N : ℝ) ^ (-delta)
    refine (mul_le_mul_of_nonneg_right hk1 (wk_lam_pos hd hN).le).trans (hd.small.trans ?_)
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

theorem wk_polyBound (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) (τ : ℝ) (hτ : τ ∈ Icc 0 (tf * (P.U / P.ε)))
    (i j : Fin A.card) :
    (⌊P.k⌋₊ : ℝ) + tf * (P.U / P.ε) + ‖(wk_apaths ζ P A γ tf).v τ i‖ + relR (wk_apaths ζ P A γ tf) τ i j ≤
      (N : ℝ) ^ (2 * (D : ℝ) + 3) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  obtain ⟨hk1, -, -⟩ := wk_floor (P := P) hd.pos.2.2.1
  have hT : tf * (P.U / P.ε) ≤ P.Th := by
    have h := mul_le_mul_of_nonneg_right hd.horizon.2.1 (div_pos hU hε).le
    refine h.trans_eq ?_
    field_simp
  have hinvU : P.U⁻¹ ≤ (N : ℝ) ^ (D : ℝ) := by
    have h := hd.poly.1
    rw [Real.rpow_neg hN0.le] at h
    exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hN0 _) h
  have hinvε : P.ε⁻¹ ≤ (N : ℝ) ^ (D : ℝ) := by
    have h := hd.poly.2.2.1
    rw [Real.rpow_neg hN0.le] at h
    exact inv_le_of_inv_le₀ (Real.rpow_pos_of_pos hN0 _) h
  set X := (N : ℝ) ^ (D : ℝ) with hX
  have hX1 : 1 ≤ X := Real.one_le_rpow hN1 (Nat.cast_nonneg D)
  have hm := wk_cl_mem hd.horizon.1 (τ * (P.ε / P.U))
  have hbi := hd.box (wk_emb A i) _ hm
  have hbj := hd.box (wk_emb A j) _ hm
  have hv : ‖(wk_apaths ζ P A γ tf).v τ i‖ ≤ X * X := by
    change ‖P.U⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).2‖ ≤ X * X
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hU.le]
    exact mul_le_mul hinvU ((norm_snd_le _).trans hbi) (norm_nonneg _) (by linarith)
  have hr : relR (wk_apaths ζ P A γ tf) τ i j ≤ X * (2 * X) := by
    change ‖P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).1 -
      P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A j)).1‖ ≤ X * (2 * X)
    rw [← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hε.le]
    refine mul_le_mul hinvε ?_ (norm_nonneg _) (by linarith)
    refine (norm_sub_le _ _).trans ?_
    have h1 := (norm_fst_le _).trans hbi
    have h2 := (norm_fst_le _).trans hbj
    linarith
  have hXX : X * X = (N : ℝ) ^ (2 * (D : ℝ)) := by
    rw [hX, ← Real.rpow_add hN0]; congr 1; ring
  have h5 : (5 : ℝ) ≤ (N : ℝ) ^ (5 / 2 : ℝ) := by
    have h1 : (2 : ℝ) ^ (5 / 2 : ℝ) ≤ (N : ℝ) ^ (5 / 2 : ℝ) := Real.rpow_le_rpow (by norm_num) hN2 (by norm_num)
    refine le_trans ?_ h1
    have h2 : (2 : ℝ) ^ (5 / 2 : ℝ) = 4 * Real.sqrt 2 := by
      rw [show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add (by norm_num), Real.sqrt_eq_rpow]
      norm_num
    rw [h2]
    have h3 : (5 / 4 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  have hhalf : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.one_le_rpow hN1 (by norm_num)
  have hXX1 : 1 ≤ X * X := by nlinarith
  calc (⌊P.k⌋₊ : ℝ) + tf * (P.U / P.ε) + ‖(wk_apaths ζ P A γ tf).v τ i‖ + relR (wk_apaths ζ P A γ tf) τ i j
      ≤ (N : ℝ) ^ (1 / 2 : ℝ) + (N : ℝ) ^ (1 / 2 : ℝ) + X * X + X * (2 * X) :=
        add_le_add (add_le_add (add_le_add (hk1.trans (hd.horizon.2.2.1.trans hd.horizon.2.2.2)) (hT.trans hd.horizon.2.2.2)) hv) hr
    _ ≤ 5 * ((N : ℝ) ^ (1 / 2 : ℝ) * (X * X)) := by
        have h1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (X * X) := le_mul_of_one_le_right (by positivity) hXX1
        have h2 : X * X ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (X * X) := le_mul_of_one_le_left (by positivity) hhalf
        nlinarith
    _ ≤ (N : ℝ) ^ (5 / 2 : ℝ) * ((N : ℝ) ^ (1 / 2 : ℝ) * (X * X)) := mul_le_mul_of_nonneg_right h5 (by positivity)
    _ = (N : ℝ) ^ (2 * (D : ℝ) + 3) := by
        rw [hXX, ← Real.rpow_add hN0, ← Real.rpow_add hN0]; congr 1; ring

theorem wk_ext_sum (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hC₀ : 0 < C₀) :
    (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i, ‖(wk_apaths ζ P A γ tf).f τ i‖) ≤ 2 * C₀ * (⌊P.k⌋₊ : ℝ) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have htf := hd.horizon.1
  have hT0 : 0 ≤ tf * (P.U / P.ε) := mul_nonneg htf (div_pos hU hε).le
  obtain ⟨-, hk2, -⟩ := wk_floor (P := P) hd.pos.2.2.1
  let F : ℝ → ℝ := fun u => ∑ i ∈ A, ‖acc ζ P.ε A (γ u) i‖
  have h1 : (∫ τ in Icc 0 (tf * (P.U / P.ε)), ∑ i, ‖(wk_apaths ζ P A γ tf).f τ i‖) =
      ∫ τ in (0 : ℝ)..(tf * (P.U / P.ε)), (P.ε / P.U ^ 2) * F (τ * (P.ε / P.U)) := by
    rw [intervalIntegral.integral_of_le hT0, ← integral_Icc_eq_integral_Ioc]
    refine setIntegral_congr_fun measurableSet_Icc (fun τ hτ => ?_)
    have hm := wk_time_mem hU hε hτ
    change (∑ i : Fin A.card, ‖(P.ε / P.U ^ 2) • acc ζ P.ε A (γ (wk_cl tf (τ * (P.ε / P.U)))) (wk_emb A i)‖) =
      (P.ε / P.U ^ 2) * ∑ i ∈ A, ‖acc ζ P.ε A (γ (τ * (P.ε / P.U))) i‖
    rw [wk_cl_eq hm, ← wk_sum_emb A, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [norm_smul, Real.norm_of_nonneg (div_pos hε (pow_pos hU 2)).le]
  have h2 : (tf * (P.U / P.ε)) * (P.ε / P.U) = tf := by field_simp
  rw [h1, intervalIntegral.integral_const_mul, wk_integral_time hU hε F, zero_mul, h2]
  have h3 : (P.ε / P.U ^ 2) * ((P.U / P.ε) * ∫ u in (0 : ℝ)..tf, F u) = P.U⁻¹ * ∫ u in (0 : ℝ)..tf, F u := by
    field_simp
  rw [h3]
  refine (mul_le_mul_of_nonneg_left hd.exterior (inv_nonneg.2 hU.le)).trans ?_
  have h4 : P.U⁻¹ * (C₀ * P.k * P.U) = C₀ * P.k := by field_simp
  rw [h4]
  nlinarith [mul_le_mul_of_nonneg_left hk2 hC₀.le]

theorem wk_data (hζ : Cutoff ζ) (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) (hC₀ : 0 < C₀) (hdelta : 0 < delta) (hle : delta ≤ Δ) :
    StressData (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  obtain ⟨hk1, -, -⟩ := wk_floor (P := P) hd.pos.2.2.1
  have hacc : ∀ i : Fin A.card, Continuous (fun τ => (wk_apaths ζ P A γ tf).f τ i) := fun i =>
    (wk_cont_cl (P := P) hd (wk_acc_cont hζ hd A (wk_emb A i))).const_smul (P.ε / P.U ^ 2)
  refine
    { valid := wk_valid hd hN hC₀ hdelta hle
      count := Nat.le_floor hd.card
      continuous_x := fun i => (wk_path_cont hd _ _ i).1.continuousOn
      continuous_v := fun i => (wk_path_cont hd _ _ i).2.continuousOn
      distinct := fun τ _ i j hij => wk_relR_pos hd _ _ τ (fun h => hij ((wk_emb A).injective h))
      pos_ode := fun i τ hτ => wk_pos_deriv hd _ _ i hτ
      ext_meas := fun i => (hacc i).measurable
      ext_int := fun i => (hacc i).continuousOn.integrableOn_Icc
      vel_ode := fun i τ hτ => ?_
      polyBound := fun τ hτ i j => wk_polyBound hd hN τ hτ i j
      ext_sum := wk_ext_sum hζ hd hC₀ }
  exact wk_vel_int hd _ _ i (fun u => wk_total ζ P.ε (γ u) (wk_emb A i)) (wk_total_cont hζ hd _)
    (wk_velocity hd _) (fun σ => dimAccel (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) σ i)
    (fun σ hσ => wk_A_accel hg hd σ hσ i) hτ

theorem wk_full_valid (hζ : Cutoff ζ) (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) :
    (wk_full ζ P A γ tf D delta C₀).Valid (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) := by
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  refine ⟨fun l => ⟨(wk_path_cont hd id (fun _ _ => (0 : Pos)) l).1.continuousOn, (wk_path_cont hd id (fun _ _ => (0 : Pos)) l).2.continuousOn⟩, fun τ hτ => ?_⟩
  have hm := wk_time_mem hU hε hτ
  refine ⟨fun i j hij => wk_relR_pos (P := P) hd id (fun _ _ => (0 : Pos)) τ hij, fun l => ?_, fun i => ?_⟩
  · refine ⟨?_, wk_pos_deriv hd id (fun _ _ => (0 : Pos)) l hτ, ?_⟩
    · change (P.ε / P.U ^ 2) • (0 : Pos) = 0
      exact smul_zero _
    · exact wk_vel_int hd id (fun _ _ => (0 : Pos)) l (fun u => wk_total ζ P.ε (γ u) l) (wk_total_cont hζ hd _)
        (wk_velocity hd _) (fun σ => dimAccel (wk_params N P tf D delta C₀) (wk_fpaths P γ tf) σ l)
        (fun σ hσ => wk_full_accel hg hd σ hσ l) hτ
  · refine ⟨rfl, rfl, ?_⟩
    change (P.ε / P.U ^ 2) • acc ζ P.ε A (γ (wk_cl tf (τ * (P.ε / P.U)))) (wk_emb A i) =
      ∑ j ∈ Finset.univ.filter (fun j => j ∉ Set.range (wk_emb A)),
        dimForce (wk_params N P tf D delta C₀) (relR (wk_fpaths P γ tf) τ (wk_emb A i) j) •
          relN (wk_fpaths P γ tf) τ (wk_emb A i) j
    have hset : Finset.univ.filter (fun j => j ∉ Set.range (wk_emb A)) =
        Finset.univ.filter (fun l => l ∉ A ∧ l ≠ wk_emb A i) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, wk_range, Finset.mem_coe]
      constructor
      · exact fun h => ⟨h, fun e => h (e ▸ wk_emb_mem A i)⟩
      · exact fun h => h.1
    rw [hset]
    unfold acc
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    have h := wk_pair_force (D := D) (delta := delta) (C₀ := C₀) (γ := γ) (tf := tf) hg hU hε id (fun _ _ => (0 : Pos)) τ
      (wk_emb A i) j (wk_distinct hd _ (Finset.mem_filter.1 hj).2.2.symm)
    exact h.symm

theorem wk_occ (hζ : Cutoff ζ) (hd : Work.Data ζ P Δ C₀ D A entry γ tf) :
    LongEnd.TentOccupation (wk_params N P tf D delta C₀) (wk_apaths ζ P A γ tf) (wk_full ζ P A γ tf D delta C₀) C₀ P.κ := by
  intro i τ₁ hτ₁ τ₂ hτ₂
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  have hc : 0 < P.ε / P.U := div_pos hε hU
  have hτ₂' : τ₂ ∈ Icc 0 (tf * (P.U / P.ε)) := ⟨hτ₁.1.trans hτ₂.1, hτ₂.2⟩
  have h1 := wk_time_mem hU hε (show τ₁ ∈ Icc 0 (tf * (P.U / P.ε)) from hτ₁)
  have h2 := wk_time_mem hU hε hτ₂'
  have h12 : τ₁ * (P.ε / P.U) ≤ τ₂ * (P.ε / P.U) := mul_le_mul_of_nonneg_right hτ₂.1 hc.le
  let F : ℝ → ℝ := fun u => ∑ l ∈ Finset.univ.filter (fun l => l ∉ A),
    ((1 + ‖(γ u (wk_emb A i)).1 - (γ u l).1‖ / P.ε) ^ 3)⁻¹
  have hset : (Finset.univ.filter (fun l => l ∉ Set.range (wk_emb A)) : Finset (Fin N)) =
      Finset.univ.filter (fun l => l ∉ A) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, wk_range, Finset.mem_coe]
  have heq : (∫ u in τ₁..τ₂, ∑ l ∈ Finset.univ.filter (fun l => l ∉ Set.range (wk_full ζ P A γ tf D delta C₀).embed),
        (1 + relR (wk_full ζ P A γ tf D delta C₀).paths u ((wk_full ζ P A γ tf D delta C₀).embed i) l) ^ (-3 : ℝ)) =
      ∫ τ in τ₁..τ₂, F (τ * (P.ε / P.U)) := by
    refine intervalIntegral.integral_congr (fun τ hτ => ?_)
    rw [Set.uIcc_of_le hτ₂.1] at hτ
    have hm := wk_time_mem hU hε (show τ ∈ Icc 0 (tf * (P.U / P.ε)) from ⟨hτ₁.1.trans hτ.1, hτ.2.trans hτ₂.2⟩)
    change (∑ l ∈ (Finset.univ.filter (fun l => l ∉ Set.range (wk_emb A)) : Finset (Fin N)),
      (1 + relR (wk_fpaths P γ tf) τ (wk_emb A i) l) ^ (-3 : ℝ)) = F (τ * (P.ε / P.U))
    rw [hset]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    have hr : relR (wk_fpaths P γ tf) τ (wk_emb A i) l =
        ‖(γ (τ * (P.ε / P.U)) (wk_emb A i)).1 - (γ (τ * (P.ε / P.U)) l).1‖ / P.ε := by
      change ‖P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) (wk_emb A i)).1 -
        P.ε⁻¹ • (γ (wk_cl tf (τ * (P.ε / P.U))) l).1‖ = _
      rw [wk_cl_eq hm, ← smul_sub, norm_smul, norm_inv, Real.norm_of_nonneg hε.le, inv_mul_eq_div]
    rw [hr, Real.rpow_neg (by positivity), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  change _ ≤ C₀ * (RepulsiveChaos.logScale N ^ 4 * (τ₂ - τ₁) + P.κ)
  rw [heq, wk_integral_time hU hε F]
  have h := hd.outside (wk_emb A i) (wk_emb_mem A i) _ h1 (τ₂ * (P.ε / P.U)) ⟨h12, h2.2⟩
  refine (mul_le_mul_of_nonneg_left h (div_pos hU hε).le).trans (le_of_eq ?_)
  change (P.U / P.ε) * (C₀ * (RepulsiveChaos.logScale N ^ 4 * (τ₂ * (P.ε / P.U) - τ₁ * (P.ε / P.U)) + P.κ * (P.ε / P.U))) = _
  field_simp

theorem wk_scaled (hζ : Cutoff ζ) (hg : ProfileFamily.g N sigmaStar = cutG ζ sigmaStar)
    (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hN : 2 ≤ N) (hC₀ : 0 < C₀) (hdelta : 0 < delta) (hle : delta ≤ Δ) :
    wk_Scaled ζ P A γ tf D delta C₀ := by
  obtain ⟨hk1, hk2, -⟩ := wk_floor (P := P) hd.pos.2.2.1
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  refine ⟨wk_data hζ hg hd hN hC₀ hdelta hle, wk_full_valid hζ hg hd, wk_occ hζ hd, ?_, hk1, hk2, Nat.le_floor hd.card⟩
  have h := mul_le_mul_of_nonneg_right hd.horizon.2.1 (div_pos hU hε).le
  refine (h.trans_eq ?_).trans hd.horizon.2.2.2
  field_simp

end

end ChaosF.Proofs
