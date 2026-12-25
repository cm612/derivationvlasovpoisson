module

public import ChaosF.Section3.Proofs.WsDefs
public import ChaosF.Section3.Proofs.WkPrefix
public import ChaosF.Section3.Proofs.WkFixed
public import RepulsiveChaos.Stress.Rest.Growing.MemberSplit
public import RepulsiveChaos.Stress.Rest.Growing.Assembly

/-! # Part F, `sel:signed`: lemmas for the assembly: growing list, budgets (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open scoped ENNReal
open Classical

variable {N : ℕ}

theorem ws_stressMu_le [ProfileFamily] {r : ℝ} (hr : 0 ≤ r) : stressMu r ≤ 3 * Sparse.mu r := by
  unfold stressMu Sparse.mu
  have h := smoothSwitch_mem_Icc (r - 1)
  have hge : 1 ≤ 1 + smoothSwitch (r - 1) * (r - 1) := by
    by_cases h1 : r - 1 ≤ 0
    · rw [StressChord.smoothSwitch_zero h1]; simp
    · have : 0 ≤ smoothSwitch (r - 1) * (r - 1) := mul_nonneg h.1 (by linarith)
      linarith
  have key : 1 + r ≤ 3 * (1 + smoothSwitch (r - 1) * (r - 1)) := by
    by_cases h2 : r ≤ 2
    · linarith
    · have h1 : smoothSwitch (r - 1) = 1 := by
        unfold smoothSwitch
        rw [if_neg (by linarith), if_pos (by linarith)]
      rw [h1]; linarith
  rw [inv_le_iff_one_le_mul₀ (by linarith : (0:ℝ) < 1 + smoothSwitch (r - 1) * (r - 1))]
  have h1r : (0:ℝ) < 1 + r := by linarith
  have e : 3 * (1 + r)⁻¹ * (1 + smoothSwitch (r - 1) * (r - 1)) =
      (3 * (1 + smoothSwitch (r - 1) * (r - 1))) / (1 + r) := by ring
  rw [e, le_div_iff₀ h1r, one_mul]
  exact key

theorem ws_stressMu_nonneg [ProfileFamily] (r : ℝ) : 0 ≤ stressMu r := (stressMu_pos_le_one r).1.le

/-- A sum over the pairs of a subset of `A` as a sum over the pairs of the labels of the units. -/
theorem ws_sum_members (A : Finset (Fin N)) (M : Finset (Fin A.card)) (G : Fin N → Fin N → ℝ) :
    ∑ i ∈ M.map (wk_emb A), ∑ l ∈ (M.map (wk_emb A)).filter (fun l => i < l), G i l =
      ∑ i ∈ M, ∑ l ∈ M.filter (fun l => i < l), G (wk_emb A i) (wk_emb A l) := by
  rw [sum_map]
  refine sum_congr rfl (fun i _ => ?_)
  rw [filter_map, sum_map]
  refine sum_congr ?_ (fun _ _ => rfl)
  refine filter_congr (fun l _ => ?_)
  exact wk_emb_lt A

/-- The growing list of the units. -/
noncomputable def ws_m (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (tf τ : ℝ) : Finset (Fin A.card) :=
  univ.filter (fun i => entry (wk_emb A i) ≤ wk_cl tf (τ * (P.ε / P.U)))

theorem ws_members_eq (P : Pars) (A : Finset (Fin N)) (entry : Fin N → ℝ) (tf τ : ℝ)
    (h : τ * (P.ε / P.U) ∈ Icc 0 tf) :
    Sparse.members A entry (τ * (P.ε / P.U)) = (ws_m P A entry tf τ).map (wk_emb A) := by
  ext x
  simp only [Sparse.members, Finset.mem_filter, Finset.mem_map, ws_m, Finset.mem_univ, true_and, wk_cl_eq h]
  constructor
  · rintro ⟨hx, he⟩
    rw [← wk_map_univ A, Finset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact ⟨i, he, rfl⟩
  · rintro ⟨i, he, rfl⟩
    exact ⟨wk_emb_mem A i, he⟩

theorem ws_growing {P : Pars} {A : Finset (Fin N)} {entry : Fin N → ℝ} {tf : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε)
    (p : StressParams) : GrowingList p (ws_m P A entry tf) := by
  have hmono : Monotone (fun τ => wk_cl tf (τ * (P.ε / P.U))) := fun s t hst =>
    max_le_max le_rfl (min_le_min (mul_le_mul_of_nonneg_right hst (div_pos hε hU).le) le_rfl)
  refine ⟨fun s t _ _ hst i hi => ?_, fun i => ?_⟩
  · simp only [ws_m, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact hi.trans (hmono hst)
  · change MeasurableSet (Icc 0 p.T ∩ {t | i ∈ ws_m P A entry tf t})
    refine measurableSet_Icc.inter ?_
    have e : {t | i ∈ ws_m P A entry tf t} = (fun τ => wk_cl tf (τ * (P.ε / P.U))) ⁻¹' Ici (entry (wk_emb A i)) := by
      ext t; simp [ws_m]
    rw [e]
    exact measurableSet_Ici.preimage hmono.measurable

theorem ws_right_cont {P : Pars} {A : Finset (Fin N)} {entry : Fin N → ℝ} {tf t : ℝ} (hU : 0 < P.U) (hε : 0 < P.ε)
    (ht : t ∈ Ioo 0 tf) :
    ∀ᶠ τ in 𝓝[>] (t * (P.U / P.ε)), ws_m P A entry tf τ = ws_m P A entry tf (t * (P.U / P.ε)) := by
  have e : t * (P.U / P.ε) * (P.ε / P.U) = t := by field_simp
  have h1 : ∀ᶠ τ in 𝓝[>] (t * (P.U / P.ε)), ∀ i : Fin A.card,
      (entry (wk_emb A i) ≤ wk_cl tf (τ * (P.ε / P.U)) ↔ entry (wk_emb A i) ≤ t) := by
    rw [eventually_all]
    intro i
    have hcont : Tendsto (fun τ => τ * (P.ε / P.U)) (𝓝[>] (t * (P.U / P.ε))) (𝓝 t) := by
      have h := ((continuous_id.mul (continuous_const (y := P.ε / P.U))).tendsto (t * (P.U / P.ε)))
      simp only [Pi.mul_apply, id_eq, e] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hgt : ∀ᶠ τ in 𝓝[>] (t * (P.U / P.ε)), t < τ * (P.ε / P.U) := by
      refine eventually_nhdsWithin_of_forall (fun τ hτ => ?_)
      have := mul_lt_mul_of_pos_right (mem_Ioi.1 hτ) (div_pos hε hU)
      rwa [e] at this
    have hlt : ∀ᶠ τ in 𝓝[>] (t * (P.U / P.ε)), τ * (P.ε / P.U) < tf := hcont.eventually_lt_const ht.2
    by_cases hi : entry (wk_emb A i) ≤ t
    · filter_upwards [hgt, hlt] with τ h1 h2
      rw [wk_cl_eq ⟨(ht.1.trans h1).le, h2.le⟩]
      exact ⟨fun _ => hi, fun _ => hi.trans h1.le⟩
    · have hlt' : ∀ᶠ τ in 𝓝[>] (t * (P.U / P.ε)), τ * (P.ε / P.U) < entry (wk_emb A i) :=
        hcont.eventually_lt_const (not_le.1 hi)
      filter_upwards [hgt, hlt, hlt'] with τ h1 h2 h3
      rw [wk_cl_eq ⟨(ht.1.trans h1).le, h2.le⟩]
      exact ⟨fun h => absurd h (not_le.2 h3), fun h => absurd h hi⟩
  filter_upwards [h1] with τ hτ
  unfold ws_m
  refine filter_congr (fun i _ => ?_)
  rw [e, wk_cl_eq (Ioo_subset_Icc_self ht)]
  exact hτ i

/-- The budgets of the growing corollary under the prefix input of Part D. -/
theorem ws_budgets (D delta sigma B Cocc δ' : ℝ) (hD : 0 < D) (hdelta : 0 < delta)
    (hsigma : 0 < sigma) (hsigma' : sigma < 1 / 2) (hB : 0 ≤ B) (hC : 0 ≤ Cocc)
    (hd1 : sigma / 2 < δ') (hd2 : δ' < delta / 2) [ProfileFamily] :
    ∃ K : ℝ, 0 < K ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D delta sigma B → N₀ ≤ p.N → 2 ≤ p.N → StressData p a →
      p.T ≤ (p.N:ℝ)^(1/2:ℝ) → ∀ full : FullStress p a, full.Valid p a →
      ∀ κ Δ : ℝ, 0 ≤ κ → 0 ≤ Δ → LongEnd.TentOccupation p a full Cocc κ →
      κ * Real.sqrt p.lam ≤ (p.N:ℝ) ^ (-Δ) → ws_X p a ≤ K * workScale p δ' := by
  have hsig1 : sigma < 1 := by linarith
  obtain ⟨Ci, Cs, hCi, hCs, N₁, hstress⟩ := wk_stress D delta sigma B Cocc δ' hD hdelta hsigma hsigma' hB hC hd1 hd2
  obtain ⟨Ca, hCa, Na, haction⟩ := stress_action_bound D delta sigma B hdelta hD hsigma hsig1 hB
  obtain ⟨Cb, hCb, Nb, hbud⟩ := stress_three_budgets D delta sigma B hdelta hD hsigma hsig1 hB
  obtain ⟨C₀', hC₀', Nc, hcont⟩ := stress_continuation D delta sigma B δ' Ci hdelta hD hsigma hsig1 hB
    (by linarith) hd2 hCi
  set K := 1 + Cb * Cs ^ (3/2:ℝ) + 2 * Cb * Cs ^ 2 + B + Ci * (Cs ^ (3/2:ℝ) + Cs ^ 2) with hK
  have hCs32 : 0 ≤ Cs ^ (3/2:ℝ) := Real.rpow_nonneg hCs.le _
  have hKpos : 0 < K := by
    have h1 : 0 ≤ Cb * Cs ^ (3/2:ℝ) := mul_nonneg hCb.le hCs32
    have h2 : 0 ≤ 2 * Cb * Cs ^ 2 := mul_nonneg (mul_nonneg (by norm_num) hCb.le) (sq_nonneg _)
    have h3 : 0 ≤ Ci * (Cs ^ (3/2:ℝ) + Cs ^ 2) := mul_nonneg hCi.le (add_nonneg hCs32 (sq_nonneg _))
    rw [hK]; linarith
  refine ⟨K, hKpos, max (max N₁ Nc) (max Na Nb), ?_⟩
  intro n p a hfix hN hN2 ha hT full hfull κ Δ hκ hΔ hocc hsmall
  have H₁ : N₁ ≤ p.N := ((le_max_left _ _).trans (le_max_left _ _)).trans hN
  have Hc : Nc ≤ p.N := ((le_max_right _ _).trans (le_max_left _ _)).trans hN
  have Ha : Na ≤ p.N := ((le_max_left _ _).trans (le_max_right _ _)).trans hN
  have Hb : Nb ≤ p.N := ((le_max_right _ _).trans (le_max_right _ _)).trans hN
  have hpB : p.extBound = B := hfix.2.2.2
  have hT0 : 0 ≤ p.T := ha.valid.2.2.1
  have hTmem : p.T ∈ Icc 0 p.T := ⟨hT0, le_rfl⟩
  have hk0 : (0:ℝ) ≤ p.k := Nat.cast_nonneg _
  have hlam : 0 ≤ p.lam := (ha.valid.2.2.2.2.2.2.2.1).le
  obtain ⟨hprefix, hb⟩ := hstress p a hfix H₁ ha hT full hfull κ Δ hκ hΔ hocc hsmall
  obtain ⟨-, hJ0, hJk, -, -⟩ := hb p.T hTmem
  have hfin : stressJ p a p.T < ⊤ := (haction p a hfix Ha ha p.T hTmem).2.1
  obtain ⟨hbB, hbW, hbT⟩ := hbud p a hfix Hb ha p.T hTmem
  have hexc : (excursionBudget p a p.T).toReal ≤ Ci * (p.N:ℝ)^δ' *
      (Real.sqrt p.lam * (stressJReal p a p.T)^(3/2:ℝ) + p.lam * (stressJReal p a p.T)^2) :=
    hprefix p.T hTmem (hcont p a hfix Hc ha hprefix p.T hTmem).1.le
  have hBE := StressRest.budgetE_le p a ha (s := p.T) hTmem
  rw [hpB] at hBE
  set J := stressJReal p a p.T with hJ
  set L := RepulsiveChaos.logScale p.N with hL
  have hL1 : 1 ≤ L := wk_logScale_one_le hN2
  have hNd : 0 ≤ (p.N:ℝ)^δ' := Real.rpow_nonneg (Nat.cast_nonneg _) _
  set S := L + (p.N:ℝ)^δ' with hS
  set Q := Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) + p.lam * (p.k:ℝ)^2 with hQ
  have hWSQ : workScale p δ' = S * Q := rfl
  have hS1 : 1 ≤ S := by linarith
  have hLS : L ≤ S := by linarith
  have hNdS : (p.N:ℝ)^δ' ≤ S := by linarith
  have hsq0 : 0 ≤ Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) := mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hk0 _)
  have hlk0 : 0 ≤ p.lam * (p.k:ℝ)^2 := mul_nonneg hlam (sq_nonneg _)
  have hQ0 : 0 ≤ Q := by linarith
  have hRQ : p.lam * (p.k:ℝ)^2 ≤ Q := by linarith
  have hsqQ : Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ) ≤ Q := by linarith
  have hSQ0 : 0 ≤ S * Q := mul_nonneg (by linarith) hQ0
  have hQSQ : Q ≤ S * Q := le_mul_of_one_le_left hQ0 hS1
  have hlkSQ : p.lam * (p.k:ℝ)^2 ≤ S * Q := hRQ.trans hQSQ
  have hJ32 : J^(3/2:ℝ) ≤ Cs^(3/2:ℝ) * (p.k:ℝ)^(3/2:ℝ) := by
    have h1 : J^(3/2:ℝ) ≤ (Cs * (p.k:ℝ))^(3/2:ℝ) := Real.rpow_le_rpow hJ0 hJk (by norm_num)
    rwa [Real.mul_rpow hCs.le hk0] at h1
  have hJ2 : J^2 ≤ Cs^2 * (p.k:ℝ)^2 := by rw [← mul_pow]; exact pow_le_pow_left₀ hJ0 hJk 2
  have h1 : Real.sqrt p.lam * J^(3/2:ℝ) ≤ Cs^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) :=
    calc _ ≤ Real.sqrt p.lam * (Cs^(3/2:ℝ) * (p.k:ℝ)^(3/2:ℝ)) := mul_le_mul_of_nonneg_left hJ32 (Real.sqrt_nonneg _)
      _ = _ := by ring
  have h2 : p.lam * J^2 ≤ Cs^2 * (p.lam * (p.k:ℝ)^2) :=
    calc _ ≤ p.lam * (Cs^2 * (p.k:ℝ)^2) := mul_le_mul_of_nonneg_left hJ2 hlam
      _ = _ := by ring
  have hbT' : budgetT p a p.T ≤ Cb * Cs^(3/2:ℝ) * (S * Q) := by
    calc budgetT p a p.T ≤ Cb * Real.sqrt p.lam * J^(3/2:ℝ) := hbT
      _ = Cb * (Real.sqrt p.lam * J^(3/2:ℝ)) := by ring
      _ ≤ Cb * (Cs^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ))) := mul_le_mul_of_nonneg_left h1 hCb.le
      _ = Cb * Cs^(3/2:ℝ) * (Real.sqrt p.lam * (p.k:ℝ)^(3/2:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hsqQ.trans hQSQ) (mul_nonneg hCb.le hCs32)
  have hLlk : L * (p.lam * (p.k:ℝ)^2) ≤ S * Q :=
    (mul_le_mul_of_nonneg_right hLS hlk0).trans (mul_le_mul_of_nonneg_left hRQ (by linarith))
  have hLJ : Cb * L * (p.lam * J^2) ≤ Cb * Cs^2 * (S * Q) := by
    calc Cb * L * (p.lam * J^2) ≤ Cb * L * (Cs^2 * (p.lam * (p.k:ℝ)^2)) :=
          mul_le_mul_of_nonneg_left h2 (mul_nonneg hCb.le (by linarith))
      _ = Cb * Cs^2 * (L * (p.lam * (p.k:ℝ)^2)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hLlk (mul_nonneg hCb.le (sq_nonneg _))
  have hbW' : budgetW p a p.T ≤ Cb * Cs^2 * (S * Q) := by
    refine hbW.trans (le_trans (le_of_eq ?_) hLJ)
    ring
  have hlB' : p.lam * budgetB p a p.T ≤ Cb * Cs^2 * (S * Q) := by
    refine (mul_le_mul_of_nonneg_left hbB hlam).trans (le_trans (le_of_eq ?_) hLJ)
    ring
  have hkbE : p.lam * ((p.k:ℝ) * budgetE a p.T) ≤ B * (S * Q) := by
    calc p.lam * ((p.k:ℝ) * budgetE a p.T) ≤ p.lam * ((p.k:ℝ) * (B * (p.k:ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hBE hk0) hlam
      _ = B * (p.lam * (p.k:ℝ)^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hlkSQ hB
  have hexc' : (excursionBudget p a p.T).toReal ≤ Ci * (Cs^(3/2:ℝ) + Cs^2) * (S * Q) := by
    have hZ : Real.sqrt p.lam * J^(3/2:ℝ) + p.lam * J^2 ≤ (Cs^(3/2:ℝ) + Cs^2) * Q := by
      have h3 := mul_le_mul_of_nonneg_left hsqQ hCs32
      have h4 := mul_le_mul_of_nonneg_left hRQ (sq_nonneg Cs)
      rw [add_mul]
      linarith
    have hZnn : 0 ≤ Real.sqrt p.lam * J^(3/2:ℝ) + p.lam * J^2 :=
      add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hJ0 _)) (mul_nonneg hlam (sq_nonneg _))
    calc (excursionBudget p a p.T).toReal
        ≤ Ci * ((p.N:ℝ)^δ' * (Real.sqrt p.lam * J^(3/2:ℝ) + p.lam * J^2)) := hexc.trans_eq (by ring)
      _ ≤ Ci * (S * ((Cs^(3/2:ℝ) + Cs^2) * Q)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hNdS hZ hZnn (by linarith)) hCi.le
      _ = _ := by ring
  have hKexp : K * (S * Q) = (S * Q) + Cb * Cs^(3/2:ℝ) * (S * Q) + 2 * Cb * Cs^2 * (S * Q) + B * (S * Q) +
      Ci * (Cs^(3/2:ℝ) + Cs^2) * (S * Q) := by rw [hK]; ring
  unfold ws_X
  rw [hWSQ, hKexp, mul_add p.lam]
  linarith [hbT', hbW', hlB', hkbE, hexc', hlkSQ]

/-- A membership sum of products of bounded continuous weights and integrable functions is integrable. -/
theorem ws_memSum_integrable [ProfileFamily] {n : ℕ} {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m)
    (w : Fin n → Fin n → ℝ → ℝ) (Q : Fin n → ℝ → ℝ) (hw : ∀ i l, i < l → ContinuousOn (w i l) (Icc 0 p.T))
    (hQ : ∀ l, IntegrableOn (Q l) (Icc 0 p.T)) :
    IntegrableOn (fun t => ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), w i l t * Q l t) (Icc 0 p.T) := by
  have hI : IntegrableOn (fun t => ∑ i : Fin n, ∑ l ∈ Finset.Ioi i,
      (growingPairSet m p.T i l).indicator (fun s => w i l s * Q l s) t) (Icc 0 p.T) := by
    refine integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun l hl => ?_))
    have h1 : IntegrableOn (fun s => w i l s * Q l s) (Icc 0 p.T) :=
      (hQ l).continuousOn_mul (hw i l (Finset.mem_Ioi.1 hl)) isCompact_Icc
    exact h1.indicator (growingPairSet_measurable hm i l)
  refine hI.congr_fun (fun t ht => ?_) measurableSet_Icc
  exact (memSum_eq_indicator (p := p) (fun i l s => w i l s * Q l s) ht).symm

end ChaosF.Proofs
