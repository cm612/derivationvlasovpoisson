module

public import ChaosF.Section3.Proofs.WkPrice
public import ChaosF.Section3.WorkUnif
public import RepulsiveChaos.Stress.Work
public import RepulsiveChaos.Long.SelLocal

/-! # Part F: assembly of the uniform bounds for the fixed set (prefix `wk_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset
open Classical

variable {N : ℕ}

theorem wk_fixed_mono {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
    {γ : ℝ → Config N} {tf Λ Λ' : ℝ} (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (h : Λ ≤ Λ')
    (hb : FixedBounds ζ P A γ tf Λ) : FixedBounds ζ P A γ tf Λ' := by
  have hU := hd.pos.1.le
  have hε := hd.pos.2.1.le
  have hs : 0 ≤ s P N := Real.sqrt_nonneg _
  have hk : 0 ≤ P.k ^ 2 := sq_nonneg _
  have hm : Λ * P.k ^ 2 ≤ Λ' * P.k ^ 2 := mul_le_mul_of_nonneg_right h hk
  refine ⟨hb.fast.trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _)),
    hb.work.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hU) hs),
    hb.triple.trans (mul_le_mul_of_nonneg_right hm hU),
    fun R hR => (hb.kinetic R hR).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hU)
      (hε.trans hR)), ?_,
    hb.row.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm hU) (div_nonneg hε (sq_nonneg _)))⟩
  intro t₁ h1 t₂ h2
  refine (hb.price t₁ h1 t₂ h2).trans (mul_le_mul_of_nonneg_right hm (le_min ?_ (Real.sqrt_nonneg _)))
  exact mul_nonneg (sq_nonneg _) (by linarith [h2.1])

section

variable [ProfileFamily] {ζ : ℝ → ℝ} {P : Pars} {Δ C₀ : ℝ} {D : ℕ} {A : Finset (Fin N)} {entry : Fin N → ℝ}
  {γ : ℝ → Config N} {tf delta C : ℝ}

/-- `sel:price` from `sel:mu` in the units. -/
theorem wk_price_field (hd : Work.Data ζ P Δ C₀ D A entry γ tf) (hsc : wk_Scaled ζ P A γ tf D delta C₀)
    (hC : 1 ≤ C)
    (h : (∫ t in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR (wk_apaths ζ P A γ tf) t i j)⁻¹ ^ 2) ≤
      C * P.k ^ 2 / (wk_params N P tf D delta C₀).lam) :
    ∀ t₁ ∈ Icc 0 tf, ∀ t₂ ∈ Icc t₁ tf, ∫ u in t₁..t₂, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε) ≤ C * P.k ^ 2 * min (s P N ^ 2 * (t₂ - t₁)) (Real.sqrt (charge N * P.U * (t₂ - t₁))) := by
  intro t₁ h1 t₂ h2
  have hU := hd.pos.1
  have hε := hd.pos.2.1
  set a := wk_apaths ζ P A γ tf with ha
  set p := wk_params N P tf D delta C₀ with hp
  have hlam : 0 < p.lam := hsc.data.valid.2.2.2.2.2.2.2.1
  obtain ⟨hs, hs0⟩ := wk_s_sq (delta := delta) hd tf
  rw [← hp] at hs
  have hc : 0 < P.U / P.ε := div_pos hU hε
  set τ₁ := t₁ * (P.U / P.ε) with hτ1
  set τ₂ := t₂ * (P.U / P.ε) with hτ2
  have hτ12 : τ₁ ≤ τ₂ := mul_le_mul_of_nonneg_right h2.1 hc.le
  have hsub : Icc τ₁ τ₂ ⊆ Icc 0 (tf * (P.U / P.ε)) :=
    Icc_subset_Icc (mul_nonneg h1.1 hc.le) (mul_le_mul_of_nonneg_right h2.2 hc.le)
  let Q : ℝ → ℝ := fun τ => ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a τ i j)⁻¹ ^ 2
  let G : ℝ → ℝ := fun τ => ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a τ i j)⁻¹
  have hr0 : ∀ τ i j, 0 ≤ relR a τ i j := fun τ i j => norm_nonneg _
  have hrc : ∀ i j, Continuous (fun τ => relR a τ i j) := fun i j =>
    ((wk_path_cont hd _ _ i).1.sub (wk_path_cont hd _ _ j).1).norm
  have hmc : ∀ i j, Continuous (fun τ => (1 + relR a τ i j)⁻¹) := fun i j =>
    (continuous_const.add (hrc i j)).inv₀ (fun τ => (show (0:ℝ) < 1 + relR a τ i j by have := hr0 τ i j; linarith).ne')
  have hGc : Continuous G := continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => hmc i j))
  have hQc : Continuous Q := continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ => (hmc i j).pow 2))
  have hQ0 : ∀ τ, 0 ≤ Q τ := fun τ => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  -- the number of pairs
  have hpairs : ∑ i : Fin A.card, ((Finset.Ioi i).card : ℝ) ≤ P.k ^ 2 := by
    have h3 : ∀ i : Fin A.card, ((Finset.Ioi i).card : ℝ) ≤ (A.card : ℝ) := fun i => by
      exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    refine (Finset.sum_le_sum (fun i _ => h3 i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sq]
    exact mul_le_mul hd.card hd.card (Nat.cast_nonneg _) (le_trans zero_le_one hd.pos.2.2.1)
  -- change of variables
  have hchange : (∫ u in t₁..t₂, ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) = (P.ε / P.U) * (s P N ^ 2 * ∫ τ in τ₁..τ₂, G τ) := by
    let F : ℝ → ℝ := fun u => ∑ i ∈ A, ∑ l ∈ A.filter (fun l => i < l),
      s P N ^ 2 * Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)
    have h3 : (∫ τ in τ₁..τ₂, F (τ * (P.ε / P.U))) = ∫ τ in τ₁..τ₂, s P N ^ 2 * G τ := by
      refine intervalIntegral.integral_congr (fun τ hτ => ?_)
      rw [uIcc_of_le hτ12] at hτ
      have hm := wk_time_mem hU hε (hsub hτ)
      simp only [F, G]
      rw [← wk_sum_emb A, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← wk_sum_emb_Ioi A i, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hr := wk_relR (ζ := ζ) (A := A) (γ := γ) hε τ hm i j
      rw [← ha] at hr
      unfold Sparse.mu
      rw [hr]
    have e1 : τ₁ * (P.ε / P.U) = t₁ := by rw [hτ1]; field_simp
    have e2 : τ₂ * (P.ε / P.U) = t₂ := by rw [hτ2]; field_simp
    rw [wk_integral_time hU hε F, e1, e2, intervalIntegral.integral_const_mul] at h3
    change (∫ u in t₁..t₂, F u) = _
    rw [← h3]
    field_simp
  rw [hchange]
  have hΔτ : 0 ≤ τ₂ - τ₁ := by linarith
  have hGI0 : 0 ≤ ∫ τ in τ₁..τ₂, G τ := intervalIntegral.integral_nonneg hτ12 (fun τ _ =>
    Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => by have := hr0 τ i j; positivity)))
  have hk2 : 0 ≤ P.k ^ 2 := sq_nonneg _
  have hC0 : 0 ≤ C := zero_le_one.trans hC
  have hQI : (∫ τ in τ₁..τ₂, Q τ) ≤ C * P.k ^ 2 / p.lam := by
    refine le_trans ?_ h
    rw [intervalIntegral.integral_of_le hτ12, ← integral_Icc_eq_integral_Ioc]
    exact setIntegral_mono_set (hQc.integrableOn_Icc) (Filter.Eventually.of_forall hQ0) (Filter.Eventually.of_forall hsub)
  -- the trivial bound
  have htriv : (∫ τ in τ₁..τ₂, G τ) ≤ P.k ^ 2 * (τ₂ - τ₁) := by
    have h3 : ∀ τ, G τ ≤ P.k ^ 2 := by
      intro τ
      refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hpairs
      refine (Finset.sum_le_sum (fun j _ => inv_le_one_of_one_le₀ (by have := hr0 τ i j; linarith))).trans ?_
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
    refine (intervalIntegral.integral_mono_on hτ12 (hGc.intervalIntegrable _ _) intervalIntegrable_const (fun τ _ => h3 τ)).trans_eq ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]
  -- Cauchy–Schwarz
  have hamgm : ∀ c : ℝ, 0 < c → (∫ τ in τ₁..τ₂, G τ) ≤ c / 2 * (C * P.k ^ 2 / p.lam) + P.k ^ 2 * (τ₂ - τ₁) / (2 * c) := by
    intro c hc0
    have h3 : ∀ τ, G τ ≤ c / 2 * Q τ + P.k ^ 2 / (2 * c) := by
      intro τ
      have h4 : ∀ x : ℝ, x ≤ c / 2 * x ^ 2 + 1 / (2 * c) := by
        intro x
        have e : c / 2 * x ^ 2 + 1 / (2 * c) - x = (c * x - 1) ^ 2 / (2 * c) := by field_simp; ring
        have : 0 ≤ (c * x - 1) ^ 2 / (2 * c) := by positivity
        linarith
      refine (Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => h4 _))).trans ?_
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
      refine add_le_add le_rfl ?_
      rw [← Finset.sum_mul, mul_one_div]
      exact div_le_div_of_nonneg_right hpairs (by positivity)
    have hi : IntervalIntegrable (fun τ => c / 2 * Q τ) volume τ₁ τ₂ := (hQc.const_mul _).intervalIntegrable _ _
    refine (intervalIntegral.integral_mono_on hτ12 (hGc.intervalIntegrable _ _)
      (hi.add intervalIntegrable_const) (fun τ _ => h3 τ)).trans ?_
    rw [intervalIntegral.integral_add hi intervalIntegrable_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
    refine add_le_add (mul_le_mul_of_nonneg_left hQI (by positivity)) (le_of_eq ?_)
    ring
  have hCS : (∫ τ in τ₁..τ₂, G τ) ≤ Real.sqrt (C * P.k ^ 2 / p.lam * (P.k ^ 2 * (τ₂ - τ₁))) := by
    have hk1 : 0 < P.k := lt_of_lt_of_le one_pos hd.pos.2.2.1
    have hC1 : 0 < C := lt_of_lt_of_le one_pos hC
    set X := C * P.k ^ 2 / p.lam with hX
    set Y := P.k ^ 2 * (τ₂ - τ₁) with hY
    have hX0 : 0 < X := div_pos (mul_pos hC1 (pow_pos hk1 2)) hlam
    have hY0 : 0 ≤ Y := mul_nonneg hk2 hΔτ
    rcases hY0.eq_or_lt with hY00 | hYpos
    · have : (∫ τ in τ₁..τ₂, G τ) ≤ 0 := by
        exact htriv.trans_eq hY00.symm
      exact this.trans (Real.sqrt_nonneg _)
    · have hsX : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
      have hsY : 0 < Real.sqrt Y := Real.sqrt_pos.2 hYpos
      refine (hamgm (Real.sqrt Y / Real.sqrt X) (div_pos hsY hsX)).trans_eq ?_
      rw [Real.sqrt_mul hX0.le]
      have eX : X = Real.sqrt X ^ 2 := (Real.sq_sqrt hX0.le).symm
      have eY : Y = Real.sqrt Y ^ 2 := (Real.sq_sqrt hY0).symm
      conv_lhs => arg 1; arg 2; rw [eX]
      conv_lhs => arg 2; arg 1; rw [eY]
      field_simp
      ring
  have hk0 : 0 ≤ (P.ε / P.U) * s P N ^ 2 := mul_nonneg (div_pos hε hU).le (sq_nonneg _)
  rw [← mul_assoc]
  have hΔτe : τ₂ - τ₁ = (t₂ - t₁) * (P.U / P.ε) := by rw [hτ1, hτ2]; ring
  have hΔt : 0 ≤ t₂ - t₁ := by linarith [h2.1]
  rw [mul_min_of_nonneg _ _ (mul_nonneg hC0 hk2)]
  refine le_min ?_ ?_
  · refine (mul_le_mul_of_nonneg_left htriv hk0).trans ?_
    have e : (P.ε / P.U) * s P N ^ 2 * (P.k ^ 2 * (τ₂ - τ₁)) = 1 * P.k ^ 2 * (s P N ^ 2 * (t₂ - t₁)) := by
      rw [hΔτe]; field_simp
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC hk2) (mul_nonneg (sq_nonneg _) hΔt)
  · refine (mul_le_mul_of_nonneg_left hCS hk0).trans ?_
    have hq : charge N = s P N ^ 2 * P.ε := by
      have h0 : 0 ≤ charge N / P.ε := by unfold charge; exact div_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) hε.le
      unfold s
      rw [Real.sq_sqrt h0]; field_simp
    have hW : 0 ≤ charge N * P.U * (t₂ - t₁) := by
      rw [hq]; exact mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hε.le) hU.le) hΔt
    have hsne : s P N ≠ 0 := by
      intro h0
      have := hs
      rw [h0, zero_pow two_ne_zero] at this
      exact (mul_pos hlam (pow_pos hU 2)).ne this
    have hlam' : p.lam = s P N ^ 2 / P.U ^ 2 := by rw [hs]; field_simp
    have hinner : ((P.ε / P.U) * s P N ^ 2) ^ 2 * (C * P.k ^ 2 / p.lam * (P.k ^ 2 * (τ₂ - τ₁))) =
        (C * (P.k ^ 2) ^ 2) * (charge N * P.U * (t₂ - t₁)) := by
      rw [hΔτe, hlam', hq]; field_simp
    have hle : (C * (P.k ^ 2) ^ 2) * (charge N * P.U * (t₂ - t₁)) ≤
        (C * P.k ^ 2) ^ 2 * (charge N * P.U * (t₂ - t₁)) := by
      refine mul_le_mul_of_nonneg_right ?_ hW
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (le_self_pow₀ hC two_ne_zero) (sq_nonneg _)
    calc (P.ε / P.U) * s P N ^ 2 * Real.sqrt (C * P.k ^ 2 / p.lam * (P.k ^ 2 * (τ₂ - τ₁)))
        = Real.sqrt (((P.ε / P.U) * s P N ^ 2) ^ 2 * (C * P.k ^ 2 / p.lam * (P.k ^ 2 * (τ₂ - τ₁)))) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hk0]
      _ ≤ Real.sqrt ((C * P.k ^ 2) ^ 2 * (charge N * P.U * (t₂ - t₁))) := by
          rw [hinner]; exact Real.sqrt_le_sqrt hle
      _ = C * P.k ^ 2 * Real.sqrt (charge N * P.U * (t₂ - t₁)) := by
          rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hC0 hk2)]

end

/-- The bounds for the fixed set, uniform in the cut-off, from the kernel integration. -/
theorem wk_fixed_of_kernel (hker : wk_KernelP) : Work.FixedUnif := by
  intro Cz Δ C₀ hΔ hC₀ D
  have hsig : sigmaStar = 1 / 1000000 := wk_sigma.2
  have hsig0 : 0 < sigmaStar := wk_sigma.1
  have hsig2 : sigmaStar < 1 / 2 := by rw [hsig]; norm_num
  have hsig1 : sigmaStar < 1 := by rw [hsig]; norm_num
  have hΔ0 : 0 < Δ := hsig0.trans hΔ
  set delta := min Δ (1 / 100) with hdeltadef
  have hdelta : 0 < delta := lt_min hΔ0 (by norm_num)
  have hsd : sigmaStar < delta := lt_min hΔ (by rw [hsig]; norm_num)
  have hdle : delta ≤ Δ := min_le_left _ _
  set δ' := (sigmaStar + delta) / 4 with hδ'
  have hd1 : sigmaStar / 2 < δ' := by rw [hδ']; linarith
  have hd2 : δ' < delta / 2 := by rw [hδ']; linarith
  set Dr := 2 * (D : ℝ) + 3 with hDr
  have hDr0 : 0 < Dr := by have : (0:ℝ) ≤ D := Nat.cast_nonneg D; rw [hDr]; linarith
  set m := ⌈18 / sigmaStar + 2⌉₊ with hm
  have key := wk_diagonal (fun ζ => Cutoff ζ ∧ CutoffBound Cz ζ)
    (fun C m ζ N => ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → FixedBounds ζ P A γ tf (C * logScale N ^ m)) ?_ ?_
  · obtain ⟨C, hC, m', N₀, h⟩ := key
    exact ⟨C, hC, m', N₀, fun ζ hζ hζ' N hN hN2 => h ζ ⟨hζ, hζ'⟩ N hN hN2⟩
  · intro C C' m1 m2 ζ N hC hCC hmm hN _ h P A entry γ tf hd
    have hL : 1 ≤ logScale N := wk_logScale_one_le hN
    refine wk_fixed_mono hd ?_ (h P A entry γ tf hd)
    exact mul_le_mul hCC (pow_le_pow_right₀ hL hmm) (pow_nonneg (zero_le_one.trans hL) _) (hC.le.trans hCC)
  · intro z hz
    letI : ProfileFamily := wk_family Cz z hz
    obtain ⟨Ci, Cs, hCi, hCs, N₁, hstress⟩ := wk_stress Dr delta sigmaStar (2 * C₀) C₀ δ' hDr0 hdelta hsig0 hsig2
      (by positivity) hC₀.le hd1 hd2
    obtain ⟨Cw, hCw, N₂, hwork⟩ := growing_work_bound Dr delta sigmaStar (2 * C₀) δ' Ci 0 hdelta hDr0 hsig0 hsig1
      (by positivity) (by linarith) hd2 hCi le_rfl
    obtain ⟨Ck, hCk, hkin⟩ := wk_kin Dr hDr0
    obtain ⟨Cr, hCr, N₃, hrow⟩ := wk_row sigmaStar hsig0 hsig2 Dr Cs hDr0 hCs
    obtain ⟨N₄, hsq⟩ := wk_sq hker sigmaStar hsig0 hsig2 C₀ hC₀.le
    set C := Cs + Cw + Ck * Cs ^ 2 + (3 * Cr + 18) + Cr + 1 with hCdef
    have hCkC : 0 ≤ Ck * Cs ^ 2 := by positivity
    have hCpos : 0 < C := by rw [hCdef]; positivity
    refine ⟨C, hCpos, m, max (max N₁ N₂) (max N₃ N₄), fun N hN hN2 P A entry γ tf hd => ?_⟩
    have H₁ : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
    have H₂ : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
    have H₃ : N₃ ≤ N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
    have H₄ : N₄ ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
    have hg : ProfileFamily.g N sigmaStar = cutG (z N) sigmaStar := wk_family_g Cz z hz N sigmaStar
    have hζ : Cutoff (z N) := (hz N).1
    have hsc := wk_scaled (delta := delta) hζ hg hd hN2 hC₀ hdelta hdle
    set p := wk_params N P tf D delta C₀ with hp
    set a := wk_apaths (z N) P A γ tf with ha
    have hfix : fixedStressParams p Dr delta sigmaStar (2 * C₀) := ⟨rfl, rfl, rfl, rfl⟩
    have hsmall : P.κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) := hd.outside_small
    obtain ⟨hpre, hb⟩ := hstress p a hfix H₁ hsc.data hsc.horizon _ hsc.full P.κ Δ hd.pos.2.2.2 hΔ0.le hsc.occ hsmall
    have hTmem : p.T ∈ Icc 0 p.T := ⟨hsc.data.valid.2.2.1, le_rfl⟩
    obtain ⟨hJtop, hJ0, hJk, hB, hW⟩ := hb p.T hTmem
    set L := RepulsiveChaos.logScale N with hLdef
    have hL1 : 1 ≤ L := wk_logScale_one_le hN2
    have hL0 : 0 < L := by linarith
    have hLm : L ≤ L ^ m := by
      refine le_self_pow₀ hL1 ?_
      have : 0 < m := Nat.ceil_pos.2 (by have : 0 ≤ 18 / sigmaStar := by positivity
                                         linarith)
      omega
    have h1Lm : (1:ℝ) ≤ L ^ m := hL1.trans hLm
    have hpow : L ^ (18 / sigmaStar + 2) ≤ L ^ m := by
      rw [← Real.rpow_natCast L m]
      exact Real.rpow_le_rpow_of_exponent_le hL1 (Nat.le_ceil _)
    have hkk : (p.k:ℝ) ^ 2 ≤ P.k ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hsc.k_le 2
    have hlam : 0 < p.lam := hsc.data.valid.2.2.2.2.2.2.2.1
    have hCs_le : Cs ≤ C := by rw [hCdef]; linarith
    have hCw_le : Cw ≤ C := by rw [hCdef]; linarith
    have hCk_le : Ck * Cs ^ 2 ≤ C := by rw [hCdef]; linarith
    have hCr_le : Cr ≤ C := by rw [hCdef]; linarith
    have hCq_le : 3 * Cr + 18 ≤ C := by rw [hCdef]; linarith
    have hC1 : 1 ≤ C := by rw [hCdef]; linarith
    -- every field with `Λ = C L^m`
    set Λ := C * L ^ m with hΛ
    change FixedBounds (z N) P A γ tf Λ
    have hΛ0 : 0 ≤ Λ := mul_nonneg hCpos.le (pow_nonneg hL0.le _)
    have hΛ1 : ∀ c : ℝ, c ≤ C → c * L ≤ Λ := fun c hc => mul_le_mul hc hLm hL0.le hCpos.le
    have hmono1 : ∀ c : ℝ, c ≤ C → c ≤ Λ := fun c hc => hc.trans (le_mul_of_one_le_right hCpos.le h1Lm)
    have hk2 : 0 ≤ P.k ^ 2 := sq_nonneg _
    have hU := hd.pos.1.le
    have hε := hd.pos.2.1.le
    have hs0 : 0 ≤ s P N := Real.sqrt_nonneg _
    -- row in the units
    have hR := hrow p a rfl rfl H₃ hsc.data hJtop hJk
    change (∫ t in Icc 0 p.T, ∑ i, (∑ j ∈ univ.filter (fun j => i ≠ j),
        (if L ^ (-(18/sigmaStar)) ≤ relR a t i j then (1 + relR a t i j)⁻¹ else 0)) ^ 2) ≤
      Cr * L ^ (18/sigmaStar + 2) * (p.k:ℝ) ^ 2 / p.lam at hR
    have hmu := hsq p a rfl H₄ hsc.data _ hsc.full P.κ Δ hd.pos.2.2.2 hΔ0.le hsc.occ hsmall
      (fun i => (wk_path_cont hd _ _ i).1) _ hR
    have hQ : (∫ t in Icc 0 (tf * (P.U / P.ε)), ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a t i j)⁻¹ ^ 2) ≤
        Λ * P.k ^ 2 / p.lam := by
      have e : ∀ t, (∑ i, ∑ j ∈ univ.filter (fun j => i ≠ j), (1 + relR a t i j)⁻¹ ^ 2) =
          2 * ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a t i j)⁻¹ ^ 2 := by
        intro t
        refine wk_sum_symm _ (fun i j => ?_)
        have e1 : relR a t i j = relR a t j i := norm_sub_rev _ _
        rw [e1]
      rw [integral_congr_ae (Filter.Eventually.of_forall e), integral_const_mul] at hmu
      have h0 : 0 ≤ ∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a t i j)⁻¹ ^ 2 :=
        integral_nonneg (fun t => Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _)))
      have h1 : 3 * (Cr * L ^ (18/sigmaStar + 2) * (p.k:ℝ) ^ 2 / p.lam) + 18 * (p.k:ℝ) ^ 2 / p.lam ≤
          (3 * Cr + 18) * L ^ m * (p.k:ℝ) ^ 2 / p.lam := by
        have h2 : 3 * (Cr * L ^ (18/sigmaStar + 2)) + 18 ≤ (3 * Cr + 18) * L ^ m := by
          have h3 := mul_le_mul_of_nonneg_left hpow (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hCr.le)
          linarith
        have h4 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (sq_nonneg (p.k:ℝ))) hlam.le
        refine le_trans (le_of_eq ?_) h4
        ring
      have h5 : (3 * Cr + 18) * L ^ m * (p.k:ℝ) ^ 2 / p.lam ≤ Λ * P.k ^ 2 / p.lam := by
        refine div_le_div_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_right hCq_le (pow_nonneg hL0.le _)) hkk
          (sq_nonneg _) hΛ0) hlam.le
      change (∫ t in Icc 0 p.T, ∑ i, ∑ j ∈ Finset.Ioi i, (1 + relR a t i j)⁻¹ ^ 2) ≤ _
      linarith
    refine ⟨?_, ?_, ?_, ?_, wk_price_field hd hsc (hC1.trans (le_mul_of_one_le_right hCpos.le h1Lm)) hQ, ?_⟩
    · have h := wk_fast_field (C := Cs) hg hd hsc hN2 hCs.le hW
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΛ1 _ hCs_le) hk2) (sq_nonneg _))
    · have h := wk_work_field (C := Cw) hg hd hsc hCw.le
        (hwork p a hfix H₂ hsc.data hpre (fun _ => univ)
          ⟨fun _ _ _ _ _ => subset_rfl, fun i => by
            simp only [Finset.mem_univ, and_true, Set.setOf_mem_eq]; exact measurableSet_Icc⟩).1
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hmono1 _ hCw_le) hk2) hU) hs0)
    · have h := wk_triple_field (C := Cs) hg hd hsc hN2 hCs.le hB
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hΛ1 _ hCs_le) hk2) hU)
    · intro R hR'
      have h := wk_kinetic_field (C := Ck * Cs ^ 2) hd hsc hN2 hCkC (fun u hu => by
        refine (hkin p a rfl hsc.data hJtop u hu).trans ?_
        have h1 : stressJReal p a p.T ^ 2 ≤ Cs ^ 2 * (p.k:ℝ) ^ 2 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ hJ0 hJk 2
        refine (mul_le_mul_of_nonneg_left h1 (mul_nonneg (mul_nonneg hCk.le hL0.le) hu.le)).trans_eq ?_
        change Ck * L * u * (Cs ^ 2 * (p.k:ℝ) ^ 2) = Ck * Cs ^ 2 * L * u * (p.k:ℝ) ^ 2
        ring) R hR'
      exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hΛ1 _ hCk_le) hk2) hU) (hε.trans hR'))
    · have h := wk_row_field (C := Cr) hd hsc hCr.le (18/sigmaStar + 2) hL0.le (L ^ (-(18/sigmaStar))) hR
      refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ?_ hk2) hU) (div_nonneg hε (sq_nonneg _)))
      exact mul_le_mul hCr_le hpow (Real.rpow_nonneg hL0.le _) hCpos.le

/-- The tent form of `sel:local` in physical variables (`Λ`-free). -/
theorem tent_unif :
    ∀ (Cz : ℝ) (Δ C₀ : ℝ), sigmaStar < Δ → 0 < C₀ → ∀ (D : ℕ),
    ∃ N₀ : ℕ, ∀ ζ : ℝ → ℝ, Cutoff ζ → CutoffBound Cz ζ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → ∀ i ∈ A, ∀ t h : ℝ, 0 < h → Icc (t - h) (t + h) ⊆ Icc 0 tf →
        s P N ^ 2 / P.ε ^ 2 * h ^ 2 ≤ logScale N ^ (-8 : ℝ) →
        s P N ^ 2 / P.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
          ∑ l ∈ A.erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤ logScale N ^ (-8 : ℝ) →
        s P N ^ 2 / P.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
          ∑ l ∈ (A.erase i).filter (fun l => ‖(γ u i).1 - (γ u l).1‖ < logScale N ^ (-(18 / sigmaStar)) * P.ε),
            Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤ logScale N ^ (-8 : ℝ) / 2 := by
  intro Cz Δ C₀ hΔ hC₀ D
  have hsig : sigmaStar = 1 / 1000000 := wk_sigma.2
  have hsig0 : 0 < sigmaStar := wk_sigma.1
  have hsig2 : sigmaStar < 1 / 2 := by rw [hsig]; norm_num
  have hΔ0 : 0 < Δ := hsig0.trans hΔ
  set delta := min Δ (1 / 100) with hdeltadef
  have hdelta : 0 < delta := lt_min hΔ0 (by norm_num)
  have hdle : delta ≤ Δ := min_le_left _ _
  have key := wk_diagonal (fun ζ => Cutoff ζ ∧ CutoffBound Cz ζ)
    (fun _ _ ζ N => ∀ (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N) (tf : ℝ),
      Data ζ P Δ C₀ D A entry γ tf → ∀ i ∈ A, ∀ t h : ℝ, 0 < h → Icc (t - h) (t + h) ⊆ Icc 0 tf →
        s P N ^ 2 / P.ε ^ 2 * h ^ 2 ≤ logScale N ^ (-8 : ℝ) →
        s P N ^ 2 / P.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
          ∑ l ∈ A.erase i, Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤ logScale N ^ (-8 : ℝ) →
        s P N ^ 2 / P.ε ^ 2 * (∫ u in (t - h)..(t + h), (h - |t - u|) *
          ∑ l ∈ (A.erase i).filter (fun l => ‖(γ u i).1 - (γ u l).1‖ < logScale N ^ (-(18 / sigmaStar)) * P.ε),
            Sparse.mu (‖(γ u i).1 - (γ u l).1‖ / P.ε)) ≤ logScale N ^ (-8 : ℝ) / 2)
    (fun _ _ _ _ _ _ _ _ _ _ _ hq => hq) (fun z hz => by
    letI : ProfileFamily := wk_family Cz z hz
    obtain ⟨N₀, hrows⟩ := tent_rows_local sigmaStar hsig0 hsig2 C₀ hC₀.le
    refine ⟨1, one_pos, 0, N₀, fun N hN hN2 P A entry γ tf hd i hi t h hh hsub hsq hmass => ?_⟩
    have hg : ProfileFamily.g N sigmaStar = cutG (z N) sigmaStar := wk_family_g Cz z hz N sigmaStar
    have hsc := wk_scaled (delta := delta) (hz N).1 hg hd hN2 hC₀ hdelta hdle
    set p := wk_params N P tf D delta C₀ with hp
    set a := wk_apaths (z N) P A γ tf with ha
    have hU := hd.pos.1
    have hε := hd.pos.2.1
    have hc : 0 < P.U / P.ε := div_pos hU hε
    have hi' : i ∈ range (wk_emb A) := by rw [wk_range]; exact hi
    obtain ⟨b, rfl⟩ := hi'
    obtain ⟨hs, -⟩ := wk_s_sq (delta := delta) hd tf
    rw [← hp] at hs
    have hell : ell p 1 = p.lam := by unfold ell; rw [one_pow, div_one]
    have hsmall : P.κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) := hd.outside_small
    set h' := h * (P.U / P.ε) with hh'
    set t' := t * (P.U / P.ε) with ht'
    have hTmem : p.T ∈ Icc 0 p.T := ⟨hsc.data.valid.2.2.1, le_rfl⟩
    have hbase : Icc (t' - h') (t' + h') ⊆ Icc 0 (1 * p.T) := by
      rw [one_mul]
      have h1 := (hsub ⟨le_rfl, by linarith⟩).1
      have h2 := (hsub ⟨by linarith, le_rfl⟩).2
      refine Icc_subset_Icc ?_ ?_
      · rw [ht', hh', ← sub_mul]; exact mul_nonneg h1 hc.le
      · change _ ≤ tf * (P.U / P.ε)
        rw [ht', hh', ← add_mul]; exact mul_le_mul_of_nonneg_right h2 hc.le
    have hfac : p.lam * (P.U / P.ε) ^ 2 = s P N ^ 2 / P.ε ^ 2 := by rw [hs]; ring
    have hsq' : ell p 1 * h' ^ 2 ≤ tentEta p := by
      rw [hell, hh']
      have e : p.lam * (h * (P.U / P.ε)) ^ 2 = s P N ^ 2 / P.ε ^ 2 * h ^ 2 := by rw [← hfac]; ring
      rw [e]; exact hsq
    -- change of variables in the tent integrals
    have hchange : ∀ (F G : ℝ → ℝ), (∀ u ∈ Icc (t' - h') (t' + h'), F u = G (u * (P.ε / P.U))) →
        ell p 1 * (∫ u in (t' - h')..(t' + h'), (h' - |t' - u|) * F u) =
          s P N ^ 2 / P.ε ^ 2 * ∫ u in (t - h)..(t + h), (h - |t - u|) * G u := by
      intro F G hFG
      have hle : t' - h' ≤ t' + h' := by
        have : 0 < h' := mul_pos hh hc
        linarith
      have h1 : (∫ u in (t' - h')..(t' + h'), (h' - |t' - u|) * F u) =
          ∫ u in (t' - h')..(t' + h'), (P.U / P.ε) * ((h - |t - u * (P.ε / P.U)|) * G (u * (P.ε / P.U))) := by
        refine intervalIntegral.integral_congr (fun u hu => ?_)
        rw [uIcc_of_le hle] at hu
        have e : h' - |t' - u| = (P.U / P.ε) * (h - |t - u * (P.ε / P.U)|) := by
          have e1 : t' - u = (P.U / P.ε) * (t - u * (P.ε / P.U)) := by rw [ht']; field_simp
          rw [e1, abs_mul, abs_of_pos hc, hh']; ring
        change (h' - |t' - u|) * F u = _
        rw [e, hFG u hu]; ring
      have e1 : (t' - h') * (P.ε / P.U) = t - h := by rw [ht', hh']; field_simp
      have e2 : (t' + h') * (P.ε / P.U) = t + h := by rw [ht', hh']; field_simp
      rw [h1, intervalIntegral.integral_const_mul, wk_integral_time hU hε (fun u => (h - |t - u|) * G u), e1, e2, hell, ← hfac]
      ring
    have hr : ∀ u ∈ Icc (t' - h') (t' + h'), ∀ j, scaledR a 1 u b j =
        ‖(γ (u * (P.ε / P.U)) (wk_emb A b)).1 - (γ (u * (P.ε / P.U)) (wk_emb A j)).1‖ / P.ε := by
      intro u hu j
      have hu' := hbase hu
      rw [one_mul] at hu'
      have hm := wk_time_mem hU hε (show u ∈ Icc 0 (tf * (P.U / P.ε)) from hu')
      have h1 := wk_relR (ζ := z N) (A := A) (γ := γ) hε u hm b j
      rw [← ha] at h1
      unfold scaledR
      rw [div_one]; exact h1
    have e1 := hchange (fun u => ∑ j ∈ univ.filter (fun j => b ≠ j), (1 + scaledR a 1 u b j) ^ (-1 : ℝ))
      (fun u => ∑ l ∈ A.erase (wk_emb A b), Sparse.mu (‖(γ u (wk_emb A b)).1 - (γ u l).1‖ / P.ε)) (fun u hu => by
        rw [← wk_sum_emb_ne A b]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hr u hu j, Real.rpow_neg_one]; rfl)
    have e2 := hchange (fun u => ∑ j ∈ univ.filter (fun j => b ≠ j),
        (if scaledR a 1 u b j < RepulsiveChaos.logScale p.N ^ (-(18 / sigmaStar)) then (1 + scaledR a 1 u b j) ^ (-1 : ℝ) else 0))
      (fun u => ∑ l ∈ (A.erase (wk_emb A b)).filter (fun l => ‖(γ u (wk_emb A b)).1 - (γ u l).1‖ <
          logScale N ^ (-(18 / sigmaStar)) * P.ε), Sparse.mu (‖(γ u (wk_emb A b)).1 - (γ u l).1‖ / P.ε)) (fun u hu => by
        conv_rhs => rw [Finset.sum_filter]
        rw [← wk_sum_emb_ne A b]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hr u hu j, Real.rpow_neg_one]
        exact if_congr (div_lt_iff₀ hε) rfl rfl)
    have hmass' := e1.le.trans hmass
    have hres := hrows p a rfl hN hsc.data _ hsc.full P.κ Δ hd.pos.2.2.2 hΔ0.le hsc.occ hsmall 1 p.T
      (pressure_speed_one p hsc.data.valid) hTmem b t' h' (mul_pos hh hc) hbase hsq' hmass'
    exact e2.ge.trans hres)
  obtain ⟨-, -, -, N₀, h⟩ := key
  exact ⟨N₀, fun ζ hζ hζ' N hN hN2 => h ζ ⟨hζ, hζ'⟩ N hN hN2⟩

end ChaosF.Proofs
