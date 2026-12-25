module

public import ChaosF.Section7.Proofs.MkrMat9
public import ChaosF.Section7.Proofs.MkrMat6
public import ChaosF.Section7.Proofs.MkrMat8
public import ChaosF.Section7.Proofs.MkrMat3

/-! # Marker matchings, the three-label count (J4-V, application)

`mkr_count_proof` from the abstract three-label bound `mkr_tree3` (MkrMat9): the visit kernel on
the window `[t₁, t₂]` (length at most `a'`, bounded below by `R := scRf N`) and the encounter
kernel on the launch window (length at most `8 h'`), with `n = ⌈a p⌉₊ + 1`, `p = likelihoodScale N`. -/

@[expose] public section
namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs

/-- The marker case lies in its window: `t₁ ≤ t₂`, `t₂ - t₁ ≤ a'` and `scRf N ≤ a'`. -/
theorem prc_case_len {P : Prof} {N : ℕ} {α₀ θ s : ℝ} {E₁ E₂ : ℝ → ℝ}
    {t₁ t₂ a' h' α h₀ : ℝ} (hN : 1 ≤ N) (hs : α₀ ≤ s ∧ s ≤ θ) (hL : θ - α₀ ≤ scTau N)
    (hcase : MarkCase P N α₀ θ s E₁ E₂ t₁ t₂ a' h' α h₀) :
    t₁ ≤ t₂ ∧ t₂ - t₁ ≤ a' ∧ scRf N ≤ a' := by
  have hsch : scRf N ≤ sch1 N := mkr_mat_pow_le _ _ (by norm_num) N hN
  have hH : scRf N ≤ scH N := mkr_mat_pow_le _ _ (by norm_num) N hN
  have hT : scRf N ≤ scTau N := mkr_mat_pow_le _ _ (by norm_num) N hN
  cases hcase with
  | outerSuffix b₁ h1 h2 h3 => exact ⟨h2, by linarith [hs.1], hT⟩
  | outerStep b₁ h1 h2 h3 => exact ⟨h1, h3, hsch⟩
  | outerStart => exact ⟨hs.2, by linarith [hs.1], hT⟩
  | innerSuffix a₁ b₁ T' Ea e1 e2 e3 e4 e5 e6 e7 e8 => exact ⟨e5, by linarith, hsch⟩
  | innerStep a₁ b₁ Ea f1 f2 f3 f4 f5 f6 => exact ⟨f3, f5, hH⟩

/-- Hypothesis (a) of the six-label lemma with the visit window `[t₁, t₂]` (as `mkr_six_a`). -/
theorem prc_six_a (F : Pred) (N : ℕ) (s A h' t₁ t₂ Λ : ℝ) (Zh : Config N) (S : Finset (Fin N))
    (hA : 7 ≤ A) (hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ) (hS : F.Coarse s Zh A Λ S)
    (p : Fin N × Fin N) (hp : p ∈ mkr_pairs F s A h' t₁ t₂ Zh S) :
    p.1 ≠ p.2 ∧ mkr_wit F s h' Zh p.1 p.2 ≠ p.1 ∧ mkr_wit F s h' Zh p.1 p.2 ≠ p.2 ∧
      mkrRep (F.cgraph s Zh A) p.1 = mkrRep (F.cgraph s Zh A) p.2 ∧
      mkrRep (F.cgraph s Zh A) (mkr_wit F s h' Zh p.1 p.2) = mkrRep (F.cgraph s Zh A) p.1 ∧
      mkrKern F N s (Icc t₁ t₂) ((A + 1) * scRf N) (Zh p.1) (Zh p.2) = 1 ∧
      (mkrKern F N s (mkrWinE F s h') (7 * scRf N) (Zh p.1) (Zh (mkr_wit F s h' Zh p.1 p.2)) = 1 ∨
        mkrKern F N s (mkrWinE F s h') (7 * scRf N) (Zh p.2) (Zh (mkr_wit F s h' Zh p.1 p.2)) = 1) := by
  obtain ⟨⟨h1, h2⟩, hlt, hcand, k, hk1, hk2, henc⟩ := mem_mkr_pairs.mp hp
  obtain ⟨hw1, hw2, hwenc⟩ := mkr_wit_spec ⟨k, hk1, hk2, henc⟩
  have hadj : (F.cgraph s Zh A).Adj p.1 p.2 := mkr_cgraph_adj hJ hcand
  have hreach := hadj.reachable
  have hsp1 := hS.speed p.1 h1
  have hsp2 := hS.speed p.2 h2
  have hR := mkr_scRf_nonneg (N := N)
  have hwr : (F.cgraph s Zh A).Reachable (mkr_wit F s h' Zh p.1 p.2) p.1 := by
    rcases hwenc with h | h
    · exact (mkr_enc_adj hA (Ne.symm hw1) h).reachable.symm
    · exact ((mkr_enc_adj hA (Ne.symm hw2) h).reachable.symm).trans hreach.symm
  refine ⟨hlt.ne, hw1, hw2, (mkrRep_eq_iff _ _ _).mpr hreach, (mkrRep_eq_iff _ _ _).mpr hwr,
    ?_, ?_⟩
  · unfold mkrKern
    obtain ⟨t, ht, hn⟩ := hcand.2.2
    refine if_pos ?_
    exact ⟨hsp1, hsp2, t, ht, le_trans hn (mul_le_mul_of_nonneg_right (by linarith) hR)⟩
  · rcases hwenc with h | h
    · left
      have hadj' := mkr_enc_adj hA (Ne.symm hw1) h
      obtain ⟨t, ht, hts, hn⟩ := h
      unfold mkrKern
      refine if_pos ?_
      exact ⟨hsp1, hS.speed _ (hS.closed p.1 h1 _ hadj'), t, mkrWinE_mem F s h' t ht hts, hn⟩
    · right
      have hadj' := mkr_enc_adj hA (Ne.symm hw2) h
      obtain ⟨t, ht, hts, hn⟩ := h
      unfold mkrKern
      refine if_pos ?_
      exact ⟨hsp2, hS.speed _ (hS.closed p.2 h2 _ hadj'), t, mkrWinE_mem F s h' t ht hts, hn⟩

/-- **Three-label count** (J4-I): off probability `e^{-a p}` for the coarse marks, every coarse
list `S` with `Coarse Λ S` (`Λ ≥ 1`) has at most `C L⁸ (N ff f' a'/τ + p Λ³)` contributing pairs,
with `f' = N h' R²`. -/
theorem mkr_count_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ)
    (hA : 20 ≤ A) :
    ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N →
      F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧
        ∀ Zh ∈ G, ∀ (S : Finset (Fin N)) (Λ : ℝ), 1 ≤ Λ → F.Coarse s Zh A Λ S →
          ((mkr_pairs F s A h' t₁ t₂ Zh S).card : ℝ) ≤
            C * logScale N ^ 8 * (N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) +
              likelihoodScale N * Λ ^ 3) := by
  intro a ha
  obtain ⟨Ck, hCk, Nk, hkm⟩ := mkrKern_mean_proof P hP Bs T pad Cf cf
  obtain ⟨Nm, hNm⟩ := mkr_meas_proof P Bs T pad Cf cf
  obtain ⟨N₁, hN₁⟩ := mkr_ps_large
  obtain ⟨Cl, hCl, Nl, hl⟩ := ChaosF.Proofs.coarse_laws P hP Bs T pad Cf cf
  have hA1 : 0 < A + 1 := by linarith
  obtain ⟨KA, hKAdef⟩ : ∃ KA : ℝ, KA = (A + 1) ^ 3 + (A + 1) ^ 2 := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by rw [hKAdef]; positivity
  obtain ⟨C0, hC0def⟩ : ∃ C0 : ℝ, C0 = 4 * Real.exp 1 * (735 * (Ck ^ 2 * KA)) := ⟨_, rfl⟩
  have hC00 : 0 ≤ C0 := by rw [hC0def]; positivity
  refine ⟨C0 + 12 * (a + 2), by linarith, Nk + Nm + Nl + N₁ + 2, ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := by omega
  obtain ⟨hR0, -, hτ0, -, -, -, -, -, -, -, -, hL1, -⟩ := coarse_scale_bounds N hN2
  have hL0 : 0 ≤ logScale N := by linarith
  have hR' : scRf N ≤ h' := mkr_case_R hN1 hcase
  have hτθ : F.θ - F.α ≤ scTau N := hF.ok.length
  obtain ⟨hcd, hlen, hRa⟩ := prc_case_len hN1 hF.mem hτθ hcase
  obtain ⟨ha', hh'⟩ := mkr_case_nonneg hcase
  have hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ := mkr_case_interval' hcase hF.mem
  have hA1R : 0 < (A + 1) * scRf N := mul_pos hA1 hR0
  have hR7 : 0 < 7 * scRf N := by linarith
  have hWle : max F.α (s - 4 * h') ≤ min F.θ (s + 4 * h') :=
    max_le (le_min hF.ok.order (by linarith [hF.mem.1])) (le_min (by linarith [hF.mem.2]) (by linarith))
  have hWsub : Icc (max F.α (s - 4 * h')) (min F.θ (s + 4 * h')) ⊆ Icc F.α F.θ :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hlenE : min F.θ (s + 4 * h') - max F.α (s - 4 * h') ≤ 8 * h' := by
    linarith [min_le_right F.θ (s + 4 * h'), le_max_right F.α (s - 4 * h')]
  have hkvm : Measurable (Function.uncurry (mkrKern F N s (Icc t₁ t₂) ((A + 1) * scRf N))) :=
    (hNm F N s (by omega) hF t₁ t₂ _ hcd hJ).1
  have hkem : Measurable (Function.uncurry (mkrKern F N s (mkrWinE F s h') (7 * scRf N))) :=
    (hNm F N s (by omega) hF _ _ _ hWle hWsub).1
  haveI : IsProbabilityMeasure (F.hatLaw N s) :=
    (hl F N s (by omega) hF (F.hatLaw N s) (Or.inl rfl)).1
  have hL8 : 1 ≤ logScale N ^ 8 := one_le_pow₀ hL1
  -- the visit and encounter means
  obtain ⟨Mv, hMvd⟩ : ∃ Mv : ℝ, Mv = Ck * logScale N ^ 4 *
      (((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * a') := ⟨_, rfl⟩
  obtain ⟨Me, hMed⟩ : ∃ Me : ℝ, Me = Ck * logScale N ^ 4 *
      ((7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h')) := ⟨_, rfl⟩
  have hMvB : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal (mkrKern F N s (Icc t₁ t₂)
      ((A + 1) * scRf N) x y) ∂(F.hatLaw N s) ≤ ENNReal.ofReal Mv := by
    intro x
    rw [hMvd]
    refine (hkm F N s (by omega) hF (F.hatLaw N s) rfl t₁ t₂ ((A + 1) * scRf N) hcd hJ
      hA1R x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlen (sq_nonneg _)))
      (mul_nonneg hCk.le (pow_nonneg hL0 4))
  have hMeB : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal (mkrKern F N s (mkrWinE F s h')
      (7 * scRf N) x y) ∂(F.hatLaw N s) ≤ ENNReal.ofReal Me := by
    intro x
    rw [hMed]
    refine (hkm F N s (by omega) hF (F.hatLaw N s) rfl (max F.α (s - 4 * h'))
      (min F.θ (s + 4 * h')) (7 * scRf N) hWle hWsub hR7 x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlenE (sq_nonneg _)))
      (mul_nonneg hCk.le (pow_nonneg hL0 4))
  have hMv0 : 0 ≤ Mv := by
    rw [hMvd]
    exact mul_nonneg (mul_nonneg hCk.le (pow_nonneg hL0 4))
      (add_nonneg (pow_nonneg hA1R.le 3) (mul_nonneg (pow_nonneg hA1R.le 2) ha'))
  have hMe0 : 0 ≤ Me := by
    rw [hMed]
    exact mul_nonneg (mul_nonneg hCk.le (pow_nonneg hL0 4))
      (add_nonneg (pow_nonneg hR7.le 3) (mul_nonneg (pow_nonneg hR7.le 2) (by linarith)))
  -- the choice of the tree size
  have hp9 : 9 ≤ likelihoodScale N := hN₁ N (by omega)
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = ⌈a * likelihoodScale N⌉₊ + 1 := ⟨_, rfl⟩
  have hn1 : 1 ≤ n := by omega
  have hnlow : a * likelihoodScale N + 1 ≤ (n : ℝ) := by
    rw [hn]; push_cast; linarith [Nat.le_ceil (a * likelihoodScale N)]
  have hnup : (n : ℝ) ≤ (a + 2) * likelihoodScale N := by
    have hc := Nat.ceil_lt_add_one (mul_nonneg ha.le (by linarith : (0:ℝ) ≤ likelihoodScale N))
    rw [hn]; push_cast; linarith
  obtain ⟨G, hGm, hGν, hG⟩ := mkr_tree3 (F.hatLaw N s)
    (mkrKern F N s (Icc t₁ t₂) ((A + 1) * scRf N)) (mkrKern F N s (mkrWinE F s h') (7 * scRf N))
    hkvm hkem (fun x y => mkrKern_mem F N s _ _ x y) (fun x y => mkrKern_mem F N s _ _ x y)
    Mv Me hMv0 hMe0 hMvB hMeB N n hn1
  refine ⟨G, ⟨hGm, ?_⟩, ?_⟩
  · refine hGν.trans ?_
    have he1 : 2 * Real.exp (-1) ≤ 1 := by
      have h1 : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      have h2 := Real.exp_one_gt_d9
      have h3 := Real.exp_pos (-1)
      nlinarith
    have hE : Real.exp (-(n:ℝ)) ≤ Real.exp (-(a * likelihoodScale N)) * Real.exp (-1) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
    have hE0 : 0 ≤ Real.exp (-(a * likelihoodScale N)) := (Real.exp_pos _).le
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by norm_num), one_mul, neg_mul]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [mul_le_mul_of_nonneg_left hE (by norm_num : (0:ℝ) ≤ 2),
      mul_le_mul_of_nonneg_left he1 hE0]
  · intro Zh hZh S Λ hΛ hC
    have hcard := hG Zh hZh (mkr_pairs F s A h' t₁ t₂ Zh S) (mkrRep (F.cgraph s Zh A))
      (fun p => mkr_wit F s h' Zh p.1 p.2) Λ hΛ
      (fun p hp => by
        obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
          prc_six_a F N s A h' t₁ t₂ Λ Zh S (by linarith) hJ hC p hp
        unfold prc_mkr3Pair
        exact ⟨a1, a2, a3, a4.symm, a5, a6, a7⟩)
      (fun p hp => mkr_six_card F s A Λ Zh S hC p (mem_mkr_pairs.mp hp).1.1)
    have hnn3 : (0:ℝ) ≤ (N:ℝ) ^ 3 := by positivity
    have hMvle : Mv ≤ Ck * logScale N ^ 4 * (KA * scRf N ^ 2 * a') := by
      rw [hMvd, hKAdef]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCk.le (pow_nonneg hL0 4))
      have e1 : scRf N ^ 3 ≤ scRf N ^ 2 * a' := by
        calc scRf N ^ 3 = scRf N ^ 2 * scRf N := by ring
          _ ≤ scRf N ^ 2 * a' := mul_le_mul_of_nonneg_left hRa (sq_nonneg _)
      have e2 : ((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * a' =
          (A + 1) ^ 3 * scRf N ^ 3 + (A + 1) ^ 2 * (scRf N ^ 2 * a') := by ring
      have e3 : ((A + 1) ^ 3 + (A + 1) ^ 2) * scRf N ^ 2 * a' =
          (A + 1) ^ 3 * (scRf N ^ 2 * a') + (A + 1) ^ 2 * (scRf N ^ 2 * a') := by ring
      rw [e2, e3]
      have := mul_le_mul_of_nonneg_left e1 (pow_nonneg hA1.le 3)
      linarith
    have hMele : Me ≤ Ck * logScale N ^ 4 * (735 * scRf N ^ 2 * h') := by
      rw [hMed]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg hCk.le (pow_nonneg hL0 4))
      have e1 : scRf N ^ 3 ≤ scRf N ^ 2 * h' := by
        calc scRf N ^ 3 = scRf N ^ 2 * scRf N := by ring
          _ ≤ scRf N ^ 2 * h' := mul_le_mul_of_nonneg_left hR' (sq_nonneg _)
      have e2 : (7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h') =
          343 * scRf N ^ 3 + 392 * (scRf N ^ 2 * h') := by ring
      have e3 : 735 * scRf N ^ 2 * h' = 343 * (scRf N ^ 2 * h') + 392 * (scRf N ^ 2 * h') := by
        ring
      rw [e2, e3]
      linarith
    have hMM : Mv * Me ≤ (735 * (Ck ^ 2 * KA)) * (logScale N ^ 8 * (scRf N ^ 4 * (a' * h'))) := by
      calc Mv * Me ≤ (Ck * logScale N ^ 4 * (KA * scRf N ^ 2 * a')) *
            (Ck * logScale N ^ 4 * (735 * scRf N ^ 2 * h')) :=
            mul_le_mul hMvle hMele hMe0 (mul_nonneg (mul_nonneg hCk.le (pow_nonneg hL0 4))
              (mul_nonneg (mul_nonneg hKA0 (sq_nonneg _)) ha'))
        _ = (735 * (Ck ^ 2 * KA)) * (logScale N ^ 8 * (scRf N ^ 4 * (a' * h'))) := by ring
    have hXeq : N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) =
        (N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')) := by
      have hτne : scTau N ≠ 0 := hτ0.ne'
      unfold ff
      field_simp
    have h4 : 4 * Real.exp 1 * ((N:ℝ) ^ 3 * (Mv * Me)) ≤
        C0 * (logScale N ^ 8 * ((N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')))) := by
      have h4a := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hMM hnn3)
        (by positivity : (0:ℝ) ≤ 4 * Real.exp 1)
      calc _ ≤ _ := h4a
        _ = C0 * (logScale N ^ 8 * ((N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')))) := by
          rw [hC0def]; ring
    have h12 : 12 * (n:ℝ) * Λ ^ 3 ≤ 12 * ((a + 2) * likelihoodScale N) * Λ ^ 3 :=
      mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (by linarith) 3)
    have hcard2 : ((mkr_pairs F s A h' t₁ t₂ Zh S).card : ℝ) ≤
        C0 * (logScale N ^ 8 * ((N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')))) +
          12 * ((a + 2) * likelihoodScale N) * Λ ^ 3 := by
      linarith [hcard, h4, h12]
    have hX0 : 0 ≤ (N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')) :=
      mul_nonneg hnn3 (mul_nonneg (pow_nonneg hR0.le 4) (mul_nonneg ha' hh'))
    have hpΛ : 0 ≤ likelihoodScale N * Λ ^ 3 :=
      mul_nonneg (by linarith) (pow_nonneg (by linarith) 3)
    rw [hXeq]
    refine hcard2.trans ?_
    have t1 : 0 ≤ 12 * (a + 2) * (logScale N ^ 8 * ((N:ℝ) ^ 3 * (scRf N ^ 4 * (a' * h')))) :=
      mul_nonneg (by linarith) (mul_nonneg (pow_nonneg hL0 8) hX0)
    have t2 : 0 ≤ C0 * (logScale N ^ 8 * (likelihoodScale N * Λ ^ 3)) :=
      mul_nonneg hC00 (mul_nonneg (pow_nonneg hL0 8) hpΛ)
    have t3 : 0 ≤ 12 * (a + 2) * ((logScale N ^ 8 - 1) * (likelihoodScale N * Λ ^ 3)) :=
      mul_nonneg (by linarith) (mul_nonneg (by linarith) hpΛ)
    nlinarith [t1, t2, t3]

end ChaosF.S7
