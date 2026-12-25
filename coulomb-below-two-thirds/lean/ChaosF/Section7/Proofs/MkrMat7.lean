module

public import ChaosF.Section7.Proofs.MkrMat6
public import ChaosF.Section7.Proofs.MkrMat8
public import ChaosF.Section7.Proofs.MkrMat4

/-! # Marker matchings, the probabilistic conclusion (J4-I, part 4)

`mkr_probability_proof` from the three-label count (`mkr_count_proof`, MkrMat4) and from the abstract
six-label lemma (J4-II, MkrTree6.lean). The bound `mkr_tree_bound` and the proof are split off
from MkrMat6.lean to keep the files short. -/

@[expose] public section

namespace ChaosF.S7

open Set MeasureTheory S6 ChaosF.Proofs Classical

variable {N : ℕ}

theorem mkr_tree_bound (S Ms nR Λ : ℝ) (hΛ : 1 ≤ Λ) (hn : 0 ≤ nR) (hMs0 : 0 ≤ Ms)
    (hS : S ≤ 32 * Real.exp 1 * Ms + 384 * nR * Λ ^ 4) : S ≤ 384 * (Ms + nR * Λ ^ 6) := by
  have he : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have hL4 : Λ ^ 4 ≤ Λ ^ 6 := pow_le_pow_right₀ hΛ (by norm_num)
  have h1 : 32 * Real.exp 1 * Ms ≤ 384 * Ms :=
    mul_le_mul_of_nonneg_right (by linarith) hMs0 |>.trans' (le_of_eq rfl) |> fun h => by
      nlinarith [h]
  have h2 : 384 * nR * Λ ^ 4 ≤ 384 * nR * Λ ^ 6 :=
    mul_le_mul_of_nonneg_left hL4 (mul_nonneg (by norm_num) hn)
  nlinarith [h1, h2, hS]

/-- **Probabilistic part (B) of the matchings** (from the count and the six-label theorem). -/
theorem mkr_probability_proof (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (hP : P.Ok) (A : ℝ)
    (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ (E₁ E₂ : ℝ → ℝ) (t₁ t₂ a' h' α h₀ : ℝ), MarkCase P N F.α F.θ s E₁ E₂ t₁ t₂ a' h' α h₀ →
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => F.hatLaw N s) G ∧
        ∀ Zh ∈ G, ∃ S ⊆ F.canon s Zh A m₁, F.Coarse s Zh A (C * logScale N ^ m) S ∧
          ((mkr_pairs F s A h' t₁ t₂ Zh S).card : ℝ) ≤ C * logScale N ^ m *
            (N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) + likelihoodScale N) ∧
          ∑ p ∈ mkr_pairs F s A h' t₁ t₂ Zh S,
            ∑ q ∈ (mkr_pairs F s A h' t₁ t₂ Zh S).filter (mkr_sep F s A Zh p),
              mkr_bpair F s Zh p q ≤ C * logScale N ^ m *
              (N * ff N * (N * h' * scRf N ^ 2) * (scTau N ^ 2 * ff N * (N * h' * scRf N ^ 2))
                + likelihoodScale N) := by
  classical
  obtain ⟨m₀, hcoarse⟩ := ChaosF.S6.coarse_tests P hP Bs T pad Cf cf A hA
  refine ⟨m₀, fun m₁ hm₁ a ha => ?_⟩
  obtain ⟨Cc, hCc, mc, Nc, hcc⟩ := hcoarse m₁ hm₁ (a + 2) (by linarith)
  obtain ⟨Cn, hCn, Nn, hcn⟩ := mkr_count_proof P Bs T pad Cf cf hP A hA (a + 2) (by linarith)
  obtain ⟨Ck, hCk, Nk, hkm⟩ := mkrKern_mean_proof P hP Bs T pad Cf cf
  obtain ⟨Cb, hCb, Nb, hbm⟩ := mkr_bcap_mean_proof P hP Bs T pad Cf cf
  obtain ⟨Nm, hNm⟩ := mkr_meas_proof P Bs T pad Cf cf
  obtain ⟨Cl, hCl, Nl, hl⟩ := ChaosF.Proofs.coarse_laws P hP Bs T pad Cf cf
  obtain ⟨N₁, hN₁⟩ := mkr_ps_large
  have hA1 : 0 < A + 1 := by linarith
  obtain ⟨C1, hC1def⟩ : ∃ C1 : ℝ, C1 = max 1 Cc := ⟨_, rfl⟩
  have hC1 : 1 ≤ C1 := hC1def ▸ le_max_left _ _
  have hCcC1 : Cc ≤ C1 := hC1def ▸ le_max_right _ _
  obtain ⟨KA, hKAdef⟩ : ∃ KA : ℝ, KA = (A + 1) ^ 3 + (A + 1) ^ 2 := ⟨_, rfl⟩
  have hKA0 : 0 ≤ KA := by
    rw [hKAdef]; exact add_nonneg (pow_nonneg hA1.le 3) (pow_nonneg hA1.le 2)
  obtain ⟨K7, hK7def⟩ : ∃ K7 : ℝ, K7 = Ck ^ 4 * KA ^ 2 * 735 ^ 2 * Cb := ⟨_, rfl⟩
  have hK70 : 0 ≤ K7 := by
    rw [hK7def]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity)) (by norm_num)) hCb.le
  have hC10 : 0 ≤ C1 := by linarith
  obtain ⟨Cout, hCoutdef⟩ : ∃ Cout : ℝ,
      Cout = C1 + Cn * (1 + C1 ^ 3) + 384 * (K7 + (a + 3) * C1 ^ 6) := ⟨_, rfl⟩
  have h384 : 0 ≤ 384 * (K7 + (a + 3) * C1 ^ 6) :=
    mul_nonneg (by norm_num) (add_nonneg hK70 (mul_nonneg (by linarith) (pow_nonneg hC10 6)))
  have hCnC : 0 ≤ Cn * (1 + C1 ^ 3) := mul_nonneg hCn.le (by positivity)
  have hCout_C1 : C1 ≤ Cout := by rw [hCoutdef]; linarith
  have hCout_cn : Cn * (1 + C1 ^ 3) ≤ Cout := by rw [hCoutdef]; linarith
  have hCout_six : 384 * (K7 + (a + 3) * C1 ^ 6) ≤ Cout := by rw [hCoutdef]; linarith
  have hCout0 : 0 < Cout := lt_of_lt_of_le (by linarith) hCout_C1
  refine ⟨Cout, hCout0, 17 + 6 * mc, Nc + Nn + Nk + Nb + Nm + Nl + N₁ + 2, ?_⟩
  intro F N s hN hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  have hN1 : 1 ≤ N := by have := hF.two; omega
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNn0 : (0 : ℝ) ≤ N := by linarith
  obtain ⟨hR0, -, hτ0, -, -, -, hcharge, -, -, -, -, hL1, -⟩ := coarse_scale_bounds N hF.two
  have hRτ : scRf N ≤ scTau N := mkr_mat_pow_le _ _ (by norm_num) N hN1
  have hR' : scRf N ≤ h' := mkr_case_R hN1 hcase
  have hR0' : 0 ≤ scRf N := hR0.le
  have hh0 : 0 ≤ h' := le_trans hR0' hR'
  obtain ⟨ha', -⟩ := mkr_case_nonneg hcase
  have hs : s ∈ Icc F.α F.θ := hF.mem
  have hJ : Icc t₁ t₂ ⊆ Icc F.α F.θ := mkr_case_interval' hcase hs
  have hLn : 1 ≤ logScale N := hL1
  have hL0 : 0 ≤ logScale N := by linarith
  have hpN : 9 ≤ likelihoodScale N := hN₁ N (by omega)
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hq0 : 0 ≤ charge N := by
    by_contra h; push_neg at h; nlinarith
  have hτθ : F.θ - F.α ≤ scTau N := hF.ok.length
  have hMeas := hNm F N s (by omega) hF
  have hA1Rpos : 0 < (A + 1) * scRf N := mul_pos (by linarith) hR0
  have hR7pos : 0 < 7 * scRf N := by linarith
  have hWle : max F.α (s - 4 * h') ≤ min F.θ (s + 4 * h') :=
    max_le (le_min hF.ok.order (by linarith [hF.mem.1])) (le_min (by linarith [hF.mem.2]) (by linarith))
  have hWs : s ∈ Icc (max F.α (s - 4 * h')) (min F.θ (s + 4 * h')) :=
    ⟨max_le hF.mem.1 (by linarith), le_min hF.mem.2 (by linarith)⟩
  have hWsub : Icc (max F.α (s - 4 * h')) (min F.θ (s + 4 * h')) ⊆ Icc F.α F.θ :=
    Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)
  have hlenE : min F.θ (s + 4 * h') - max F.α (s - 4 * h') ≤ 8 * h' := by
    linarith [min_le_right F.θ (s + 4 * h'), le_max_right F.α (s - 4 * h')]
  have hA1R : 0 ≤ (A + 1) * scRf N := mul_nonneg hA1.le hR0'
  have hr2 : 0 ≤ 7 * scRf N := by linarith
  have hMvB : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal (mkrKern F N s (Icc F.α F.θ) ((A + 1) * scRf N) x y)
      ∂(F.hatLaw N s) ≤ ENNReal.ofReal (Ck * logScale N ^ 4 *
        (((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N)) := by
    intro x
    refine (hkm F N s (by omega) hF (F.hatLaw N s) rfl F.α F.θ ((A + 1) * scRf N) hF.ok.order
      subset_rfl hA1Rpos x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hτθ (sq_nonneg _)))
      (mul_nonneg hCk.le (pow_nonneg hL0 4))
  have hMeB : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal (mkrKern F N s (mkrWinE F s h') (7 * scRf N) x y)
      ∂(F.hatLaw N s) ≤ ENNReal.ofReal (Ck * logScale N ^ 4 *
        ((7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h'))) := by
    intro x
    refine (hkm F N s (by omega) hF (F.hatLaw N s) rfl (max F.α (s - 4 * h')) (min F.θ (s + 4 * h'))
      (7 * scRf N) hWle hWsub hR7pos x).trans (ENNReal.ofReal_le_ofReal ?_)
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hlenE (sq_nonneg _)))
      (mul_nonneg hCk.le (pow_nonneg hL0 4))
  have hMBB : ∀ x : Phase, ∫⁻ y, ENNReal.ofReal (coarseBcap F N s x y) ∂(F.hatLaw N s) ≤
      ENNReal.ofReal (Cb * charge N * scTau N ^ 2 * logScale N) :=
    fun x => hbm F N s (by omega) hF (F.hatLaw N s) rfl x
  haveI : IsProbabilityMeasure (F.hatLaw N s) :=
    (hl F N s (by omega) hF (F.hatLaw N s) (Or.inl rfl)).1
  have hnpos : (0 : ℝ) < (a + 2) * likelihoodScale N := mul_pos (by linarith) (by linarith)
  have hMv0 : 0 ≤ Ck * logScale N ^ 4 *
      (((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N) :=
    mul_nonneg (mul_nonneg hCk.le (pow_nonneg hL0 4))
      (add_nonneg (pow_nonneg hA1R 3) (mul_nonneg (pow_nonneg hA1R 2) hτ0.le))
  have hMe0 : 0 ≤ Ck * logScale N ^ 4 * ((7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h')) :=
    mul_nonneg (mul_nonneg hCk.le (pow_nonneg hL0 4))
      (add_nonneg (pow_nonneg hr2 3) (mul_nonneg (pow_nonneg hr2 2) (by linarith)))
  have hMB0 : 0 ≤ Cb * charge N * scTau N ^ 2 * logScale N :=
    mul_nonneg (mul_nonneg (mul_nonneg hCb.le hq0) (sq_nonneg _)) hL0
  obtain ⟨G3, hG3m, hG3bd, hG3⟩ := mkr_tree6 (F.hatLaw N s)
    (mkrKern F N s (Icc F.α F.θ) ((A + 1) * scRf N))
    (mkrKern F N s (mkrWinE F s h') (7 * scRf N)) (coarseBcap F N s)
    (hMeas F.α F.θ ((A + 1) * scRf N) hF.ok.order subset_rfl).1
    (hMeas (max F.α (s - 4 * h')) (min F.θ (s + 4 * h')) (7 * scRf N) hWle hWsub).1
    (hMeas F.α F.θ ((A + 1) * scRf N) hF.ok.order subset_rfl).2
    (fun x y => mkrKern_mem F N s _ _ x y) (fun x y => mkrKern_mem F N s _ _ x y)
    (fun x y => mkr_bcap_mem F N s x y)
    (fun x y => mkrKern_symm F N s _ _ x y)
    (Ck * logScale N ^ 4 * (((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N))
    (Ck * logScale N ^ 4 * ((7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h')))
    (Cb * charge N * scTau N ^ 2 * logScale N) hMv0 hMe0 hMB0 hMvB hMeB hMBB N
    (⌈(a + 2) * likelihoodScale N⌉₊)
    (Nat.ceil_pos.mpr hnpos)
  obtain ⟨G1, hG1, hG1Zh⟩ := hcc F N s (by omega) hF (F.hatLaw N s) (Or.inl rfl)
  obtain ⟨G2, hG2, hG2Zh⟩ := hcn F N s (by omega) hF E₁ E₂ t₁ t₂ a' h' α h₀ hcase
  refine ⟨G1 ∩ G2 ∩ G3, ⟨(hG1.1.inter hG2.1).inter hG3m, ?_⟩, ?_⟩
  · rw [Set.compl_inter, Set.compl_inter, one_mul]
    obtain ⟨E, hEdef⟩ : ∃ E : ℝ, E = Real.exp (-(a + 2) * likelihoodScale N) := ⟨_, rfl⟩
    have hE0 : 0 ≤ E := by rw [hEdef]; exact (Real.exp_pos _).le
    have h1 : (Measure.pi fun _ : Fin N => F.hatLaw N s) G1ᶜ ≤ ENNReal.ofReal E := by
      have := hG1.2; rw [hEdef]; simpa using this
    have h2 : (Measure.pi fun _ : Fin N => F.hatLaw N s) G2ᶜ ≤ ENNReal.ofReal E := by
      have := hG2.2; rw [hEdef]; simpa using this
    have h3 : (Measure.pi fun _ : Fin N => F.hatLaw N s) G3ᶜ ≤ ENNReal.ofReal (16 * E) := by
      calc (Measure.pi fun _ : Fin N => F.hatLaw N s) G3ᶜ
          ≤ 8 * ENNReal.ofReal (Real.exp (-((⌈(a + 2) * likelihoodScale N⌉₊ : ℕ) : ℝ))) := hG3bd
        _ ≤ 8 * ENNReal.ofReal E := by
          gcongr
          rw [hEdef]
          apply Real.exp_le_exp.mpr
          have := Nat.le_ceil ((a + 2) * likelihoodScale N)
          linarith
        _ = ENNReal.ofReal (8 * E) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal (16 * E) := ENNReal.ofReal_le_ofReal (by linarith)
    calc (Measure.pi fun _ : Fin N => F.hatLaw N s) (G1ᶜ ∪ G2ᶜ ∪ G3ᶜ)
        ≤ (Measure.pi fun _ : Fin N => F.hatLaw N s) (G1ᶜ ∪ G2ᶜ) +
            (Measure.pi fun _ : Fin N => F.hatLaw N s) G3ᶜ := measure_union_le _ _
      _ ≤ ((Measure.pi fun _ : Fin N => F.hatLaw N s) G1ᶜ +
            (Measure.pi fun _ : Fin N => F.hatLaw N s) G2ᶜ) +
            (Measure.pi fun _ : Fin N => F.hatLaw N s) G3ᶜ :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal E + ENNReal.ofReal E + ENNReal.ofReal (16 * E) :=
          add_le_add (add_le_add h1 h2) h3
      _ = ENNReal.ofReal (18 * E) := by
          rw [← ENNReal.ofReal_add hE0 hE0, ← ENNReal.ofReal_add (add_nonneg hE0 hE0) (by linarith)]
          congr 1; ring
      _ ≤ ENNReal.ofReal (Real.exp (-a * likelihoodScale N)) := by
          apply ENNReal.ofReal_le_ofReal
          rw [hEdef]
          exact mkr_exp_bound a _ hpN
  · intro Zh hZh
    obtain ⟨⟨hZ1, hZ2⟩, hZ3⟩ := hZh
    obtain ⟨-, S, hSsub, hS⟩ := hG1Zh Zh hZ1
    have hΛ1 : (1 : ℝ) ≤ max 1 (Cc * logScale N ^ mc) := le_max_left _ _
    have hΛ0 : 0 ≤ max 1 (Cc * logScale N ^ mc) := by linarith
    have hLm : logScale N ^ mc ≤ logScale N ^ (17 + 6 * mc) :=
      pow_le_pow_right₀ hLn (by omega)
    have hΛle : max 1 (Cc * logScale N ^ mc) ≤ C1 * logScale N ^ mc := by
      apply max_le
      · exact one_le_mul_of_one_le_of_one_le hC1 (one_le_pow₀ hLn)
      · exact mul_le_mul_of_nonneg_right hCcC1 (pow_nonneg hL0 _)
    have hS' : F.Coarse s Zh A (max 1 (Cc * logScale N ^ mc)) S :=
      signed_coarse_widen hS (le_max_right _ _)
    have hSC : F.Coarse s Zh A (Cout * logScale N ^ (17 + 6 * mc)) S := by
      apply signed_coarse_widen hS
      calc Cc * logScale N ^ mc ≤ C1 * logScale N ^ mc :=
            mul_le_mul_of_nonneg_right hCcC1 (pow_nonneg hL0 _)
        _ ≤ Cout * logScale N ^ (17 + 6 * mc) :=
            mul_le_mul hCout_C1 hLm (pow_nonneg hL0 _) (by linarith)
    refine ⟨S, hSsub, hSC, ?_, ?_⟩
    · have hcard := hG2Zh Zh hZ2 S (max 1 (Cc * logScale N ^ mc)) hΛ1 hS'
      have hX1 : 0 ≤ N * ff N * (N * h' * scRf N ^ 2) * (a' / scTau N) := by
        have hff : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
        have hk : 0 ≤ (N : ℝ) * h' * scRf N ^ 2 := mul_nonneg (mul_nonneg hNn0 hh0) (sq_nonneg _)
        exact mul_nonneg (mul_nonneg (mul_nonneg hNn0 hff) hk) (div_nonneg ha' hτ0.le)
      exact hcard.trans (mkr_arith_card Cn C1 (logScale N) (likelihoodScale N) _
        (max 1 (Cc * logScale N ^ mc)) Cout (17 + 6 * mc) mc hLn hCn.le hC10 hX1 hp0 hΛ0 hΛle
        (by omega) hCout_cn)
    · have hpairs : ∀ p ∈ mkr_pairs F s A h' t₁ t₂ Zh S, p.1 ∈ S ∧ p.2 ∈ S :=
        fun p hp => (mem_mkr_pairs.mp hp).1
      have hne : ∀ q ∈ mkr_pairs F s A h' t₁ t₂ Zh S, q.1 ≠ q.2 :=
        fun q hq => ne_of_lt (mem_mkr_pairs.mp hq).2.1
      have hsix := hG3 Zh hZ3 (mkr_pairs F s A h' t₁ t₂ Zh S)
        (mkrRep (F.cgraph s Zh A)) (fun p => mkr_wit F s h' Zh p.1 p.2)
        (fun i l => min 1 (F.Bw s Zh (Icc F.α F.θ) i l)) (max 1 (Cc * logScale N ^ mc)) hΛ1
        (fun p hp => by
          obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ :=
            mkr_six_a F N s A h' t₁ t₂ _ Zh S (by linarith) hJ hS' p hp
          unfold mkr6Pair
          exact ⟨a1, a2, a3, a4.symm, a5, a6, a7⟩)
        (fun p hp => mkr_six_card F s A _ Zh S hS' p (hpairs p hp).1)
        (fun x y => ⟨le_min zero_le_one (mkr_bw_nonneg F s Zh _ x y),
          (mkr_bw_eq_coarseB F N s Zh x y).le⟩)
        (fun i hi => mkr_rows_filter F s A _ Zh S hN1 hS' _ hpairs i hi)
        (fun l => mkr_cols_filter F s A _ Zh S hN1 hS' _ hpairs l)
      rw [mkr_sum_convert2 F s A Zh _ hne] at hsix
      have hRh : scRf N ^ 3 ≤ scRf N ^ 2 * h' := by
        calc scRf N ^ 3 = scRf N ^ 2 * scRf N := by ring
          _ ≤ scRf N ^ 2 * h' := mul_le_mul_of_nonneg_left hR' (sq_nonneg _)
      have hRτ3 : scRf N ^ 3 ≤ scRf N ^ 2 * scTau N := by
        calc scRf N ^ 3 = scRf N ^ 2 * scRf N := by ring
          _ ≤ scRf N ^ 2 * scTau N := mul_le_mul_of_nonneg_left hRτ (sq_nonneg _)
      have hMvle : ((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N ≤
          KA * scRf N ^ 2 * scTau N := by
        rw [hKAdef]
        have h3 := mul_le_mul_of_nonneg_left hRτ3 (pow_nonneg hA1.le 3)
        have e1 : ((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N =
            (A + 1) ^ 3 * scRf N ^ 3 + (A + 1) ^ 2 * scRf N ^ 2 * scTau N := by ring
        have e2 : ((A + 1) ^ 3 + (A + 1) ^ 2) * scRf N ^ 2 * scTau N =
            (A + 1) ^ 3 * (scRf N ^ 2 * scTau N) + (A + 1) ^ 2 * scRf N ^ 2 * scTau N := by ring
        rw [e1, e2]; linarith
      have hMele : (7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h') ≤ 735 * scRf N ^ 2 * h' := by
        have e1 : (7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h') =
            343 * scRf N ^ 3 + 392 * (scRf N ^ 2 * h') := by ring
        have e2 : 735 * scRf N ^ 2 * h' = 343 * (scRf N ^ 2 * h') + 392 * (scRf N ^ 2 * h') := by ring
        rw [e1, e2]; linarith
      have hff : 0 ≤ ff N := by unfold ff scTau scRf powScale; positivity
      have hk : 0 ≤ (N : ℝ) * h' * scRf N ^ 2 := mul_nonneg (mul_nonneg hNn0 hh0) (sq_nonneg _)
      set Mv := Ck * logScale N ^ 4 * (((A + 1) * scRf N) ^ 3 + ((A + 1) * scRf N) ^ 2 * scTau N)
        with hMvd
      set Me := Ck * logScale N ^ 4 * ((7 * scRf N) ^ 3 + (7 * scRf N) ^ 2 * (8 * h')) with hMed
      set MB := Cb * charge N * scTau N ^ 2 * logScale N with hMBd
      set X2 := N * ff N * (N * h' * scRf N ^ 2) * (scTau N ^ 2 * ff N * (N * h' * scRf N ^ 2))
        with hX2d
      have hX2nn : 0 ≤ X2 := by
        rw [hX2d]
        exact mul_nonneg (mul_nonneg (mul_nonneg hNn0 hff) hk)
          (mul_nonneg (mul_nonneg (sq_nonneg _) hff) hk)
      have hMsle := mkr_moment_final N (logScale N) (scRf N) (scTau N) h' (charge N) Ck Cb KA
        hcharge Mv Me MB hMv0 hMe0 rfl hMB0
        (mul_le_mul_of_nonneg_left hMvle (mul_nonneg hCk.le (pow_nonneg hL0 4)))
        (mul_le_mul_of_nonneg_left hMele (mul_nonneg hCk.le (pow_nonneg hL0 4)))
      have hMs_le : (N : ℝ) ^ 6 * (Mv * Me * MB * Mv * Me) ≤ K7 * logScale N ^ 17 * X2 := by
        have e : (N : ℝ) ^ 6 * (Mv * Me * MB * Mv * Me) = (N : ℝ) ^ 6 * Mv ^ 2 * Me ^ 2 * MB := by
          ring
        rw [e]
        refine hMsle.trans (le_of_eq ?_)
        rw [hK7def, hX2d]; unfold ff; ring
      have hMs0 : 0 ≤ (N : ℝ) ^ 6 * (Mv * Me * MB * Mv * Me) :=
        mul_nonneg (pow_nonneg hNn0 6) (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hMv0 hMe0)
          hMB0) hMv0) hMe0)
      have hfin := mkr_tree_bound _ _ _ _ hΛ1 (Nat.cast_nonneg _) hMs0 hsix
      have hnle : ((⌈(a + 2) * likelihoodScale N⌉₊ : ℕ) : ℝ) ≤ (a + 3) * likelihoodScale N := by
        have h1 := Nat.ceil_lt_add_one
          (mul_pos (by linarith : (0:ℝ) < a + 2) (by linarith : (0:ℝ) < likelihoodScale N)).le
        have e : (a + 3) * likelihoodScale N = (a + 2) * likelihoodScale N + likelihoodScale N := by
          ring
        linarith
      exact mkr_arith_sum 384 K7 C1 (logScale N) (likelihoodScale N) X2 Cout
        ((N : ℝ) ^ 6 * (Mv * Me * MB * Mv * Me)) ((⌈(a + 2) * likelihoodScale N⌉₊ : ℕ) : ℝ)
        (max 1 (Cc * logScale N ^ mc)) (a + 3) (17 + 6 * mc) mc hLn (by norm_num) hK70 hC10 hX2nn
        (by linarith) hΛ0 hΛle (by linarith) hnle (Nat.cast_nonneg _) ⟨by omega, by omega⟩
        hCout_six hMs_le _ hfin

end ChaosF.S7
