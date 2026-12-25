module

public import ChaosF.Section3.Proofs.WsJump4

/-! # Part F, `sel:signed`: the free-derivative cost of the ramps (prefix `ws_`) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.Work RepulsiveChaos MeasureTheory Set Finset Filter Topology
open Classical

variable {n : ℕ}

/-- The indicator of the set where a pair is present in the list (inside `Icc 0 T`). -/
theorem ws_pair_meas {p : StressParams} {m : ℝ → Finset (Fin n)} (hm : GrowingList p m) (i l : Fin n) :
    MeasurableSet {t : ℝ | t ∈ Icc 0 p.T ∧ i ∈ m t ∧ l ∈ m t ∧ i < l} := by
  by_cases hil : i < l
  · have h : {t : ℝ | t ∈ Icc 0 p.T ∧ i ∈ m t ∧ l ∈ m t ∧ i < l} =
        {t : ℝ | t ∈ Icc 0 p.T ∧ i ∈ m t} ∩ {t : ℝ | t ∈ Icc 0 p.T ∧ l ∈ m t} := by
      ext t
      simp only [mem_setOf_eq, mem_inter_iff]
      constructor
      · rintro ⟨h1, h2, h3, -⟩; exact ⟨⟨h1, h2⟩, ⟨h1, h3⟩⟩
      · rintro ⟨⟨h1, h2⟩, ⟨-, h3⟩⟩; exact ⟨h1, h2, h3, hil⟩
    rw [h]
    exact (hm.2 i).inter (hm.2 l)
  · have h : {t : ℝ | t ∈ Icc 0 p.T ∧ i ∈ m t ∧ l ∈ m t ∧ i < l} = ∅ := by
      ext t
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
      rintro ⟨-, -, -, h⟩
      exact hil h
    rw [h]
    exact MeasurableSet.empty

/-- The double sum over the list, written as a sum over all indices with indicators. -/
theorem ws_pair_sum_eq {p : StressParams} {m : ℝ → Finset (Fin n)} (φ : Fin n → Fin n → ℝ → ℝ) {t : ℝ}
    (ht : t ∈ Icc 0 p.T) :
    ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), φ i l t =
      ∑ i : Fin n, ∑ l : Fin n, {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator
        (fun s => φ i l s) t := by
  have hind : ∀ i l : Fin n, {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator
      (fun s => φ i l s) t = if i ∈ m t ∧ l ∈ m t ∧ i < l then φ i l t else 0 := by
    intro i l
    by_cases h : i ∈ m t ∧ l ∈ m t ∧ i < l
    · rw [Set.indicator_of_mem (show t ∈ {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l} from
        ⟨ht, h⟩), if_pos h]
    · rw [if_neg h, Set.indicator_of_notMem]
      intro h'
      exact h h'.2
  simp only [hind]
  rw [← Finset.sum_subset (Finset.subset_univ (m t))
    (show ∀ i ∈ (Finset.univ : Finset (Fin n)), i ∉ m t →
      ∑ l : Fin n, (if i ∈ m t ∧ l ∈ m t ∧ i < l then φ i l t else 0) = 0 from
      fun i _ hi => Finset.sum_eq_zero (fun l _ => if_neg (fun h => hi h.1)))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter]
  congr 1
  ext l
  simp [Finset.mem_filter, hi, and_comm]


/-- The integrand of the free-derivative cost, with the list. -/
noncomputable def ws_Qsum (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (Q : Fin n → ℝ → ℝ)
    (t : ℝ) : ℝ :=
  ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), p.lam * stressMu (relR a t i l) * Q l t

/-- The ramp part of the dominating function at the ramp `τ`, with the list frozen at `τ`. -/
noncomputable def ws_Hsum (p : StressParams) (a : StressPaths n) (m : ℝ → Finset (Fin n)) (J : Finset ℝ)
    (K : ℝ → ℝ → Fin n → ℝ → ws_Op) (δ τ s : ℝ) : ℝ :=
  ∑ i ∈ m τ, ∑ l ∈ (m τ).filter (fun l => i < l),
    p.lam * (‖ws_Rgt p.T J K l τ δ - ws_Lft p.T J K l τ‖ / δ) * stressMu (relR a s i l)

theorem ws_Rd_ramp {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ}
    {δ : ℝ} (hsm : ws_small p.T J δ) {τ0 t : ℝ} (hτ0 : τ0 ∈ J) (ht0 : t ∈ Set.Ioo τ0 (τ0 + δ)) (l : Fin n) :
    ws_Rd p.T J K Q δ l t = ‖ws_Rgt p.T J K l τ0 δ - ws_Lft p.T J K l τ0‖ / δ := by
  unfold ws_Rd
  rw [Finset.sum_eq_single τ0]
  · simp only [Set.indicator_of_mem (Set.Ioo_subset_Ico_self ht0 |> fun _ => ht0)]
    ring
  · intro τ' hτ' hne
    exact Set.indicator_of_notMem (fun ht' => ws_ramp_disj hsm hτ' hτ0 hne
      ⟨Set.Ioo_subset_Ico_self ht', Set.Ioo_subset_Ico_self ht0⟩) _
  · intro h
    exact absurd hτ0 h

theorem ws_Rd_off {p : StressParams} {J : Finset ℝ} {K : ℝ → ℝ → Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ}
    {δ : ℝ} {t : ℝ} (h : ∀ τ ∈ J, t ∉ Set.Ioo τ (τ + δ)) (l : Fin n) :
    ws_Rd p.T J K Q δ l t = Q l t := by
  unfold ws_Rd
  rw [Finset.sum_eq_zero (fun τ hτ => Set.indicator_of_notMem (h τ hτ) _), add_zero]

/-- The pointwise comparison of the free-derivative integrand with the dominating function. -/
theorem ws_pw [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') (m : ℝ → Finset (Fin n))
    (hl : 0 ≤ p.lam) {δ : ℝ} (hsm : ws_small p.T J δ)
    (hmd : ∀ τ ∈ J, ∀ t ∈ Set.Ioo τ (τ + δ), m t = m τ) (t : ℝ) :
    ∑ i ∈ m t, ∑ l ∈ (m t).filter (fun l => i < l), p.lam * stressMu (relR a t i l) *
        ws_Rd p.T J K Q δ l t ≤
      ws_Qsum p a m Q t + ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
        (fun s => ws_Hsum p a m J K δ τ s) t := by
  by_cases hr : ∃ τ0 ∈ J, t ∈ Set.Ioo τ0 (τ0 + δ)
  · obtain ⟨τ0, hτ0, ht0⟩ := hr
    have hmt : m t = m τ0 := hmd τ0 hτ0 t ht0
    have hG : ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator (fun s => ws_Hsum p a m J K δ τ s) t =
        ws_Hsum p a m J K δ τ0 t := by
      rw [Finset.sum_eq_single τ0]
      · exact Set.indicator_of_mem ht0 _
      · intro τ' hτ' hne
        exact Set.indicator_of_notMem (fun ht' => ws_ramp_disj hsm hτ' hτ0 hne
          ⟨Set.Ioo_subset_Ico_self ht', Set.Ioo_subset_Ico_self ht0⟩) _
      · intro h
        exact absurd hτ0 h
    have hQnn : 0 ≤ ws_Qsum p a m Q t := by
      unfold ws_Qsum
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
        mul_nonneg (mul_nonneg hl (stressMu_pos_le_one _).1.le) (hPK.Q0 l t)
    rw [hG]
    have hEq : ∑ i ∈ m τ0, ∑ l ∈ (m τ0).filter (fun l => i < l),
        p.lam * stressMu (relR a t i l) * (‖ws_Rgt p.T J K l τ0 δ - ws_Lft p.T J K l τ0‖ / δ) =
        ∑ i ∈ m τ0, ∑ l ∈ (m τ0).filter (fun l => i < l),
        p.lam * (‖ws_Rgt p.T J K l τ0 δ - ws_Lft p.T J K l τ0‖ / δ) * stressMu (relR a t i l) := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro l _
      ring
    simp only [ws_Rd_ramp hsm hτ0 ht0]
    rw [hmt, hEq]
    unfold ws_Hsum
    linarith [hQnn]
  · push_neg at hr
    have hG : ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator (fun s => ws_Hsum p a m J K δ τ s) t = 0 :=
      Finset.sum_eq_zero fun τ hτ => Set.indicator_of_notMem (hr τ hτ) _
    rw [hG, add_zero]
    simp only [ws_Rd_off hr]
    exact le_refl _


theorem ws_int_ind {T τ δ : ℝ} {f : ℝ → ℝ} (h0 : 0 ≤ τ) (hT : τ + δ ≤ T) (hδ : 0 < δ) :
    ∫ s in Icc 0 T, (Set.Ioo τ (τ + δ)).indicator f s = ∫ s in τ..τ + δ, f s := by
  have hsub : Set.Ioo τ (τ + δ) ⊆ Icc 0 T := fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  rw [setIntegral_indicator measurableSet_Ioo, Set.inter_eq_right.mpr hsub,
    intervalIntegral.integral_of_le (by linarith), integral_Ioc_eq_integral_Ioo]

/-- The interpolated dominating function has the cost of the ramp averages. -/
theorem ws_Qint_ramp_fix [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') (m : ℝ → Finset (Fin n))
    (hm : GrowingList p m) {δ : ℝ} (hδ : 0 < δ) (hsm : ws_small p.T J δ)
    (hmd : ∀ τ ∈ J, ∀ t ∈ Set.Ioo τ (τ + δ), m t = m τ) :
    ws_Qint p a m (ws_Rd p.T J K Q δ) ≤ ws_Qint p a m Q + ws_avg p a m J K δ := by
  have hl : 0 ≤ p.lam := (hd.valid.2.2.2.2.2.2.2.1).le
  have hμ : ∀ i l : Fin n, ContinuousOn (fun s => stressMu (relR a s i l)) (Icc 0 p.T) := fun i l =>
    stressMu_continuous.comp_continuousOn (((hd.continuous_x i).sub (hd.continuous_x l)).norm)
  have hTle : ∀ τ ∈ J, τ + δ ≤ p.T := by
    intro τ hτ
    obtain ⟨-, -, -, -, -, -, -, hRT, -, -⟩ :=
      ws_gap_props hPK.jumps ⟨(hPK.jumps τ hτ).1.le, (hPK.jumps τ hτ).2.le⟩
    linarith [hsm τ hτ]
  have hQsum : IntegrableOn (ws_Qsum p a m Q) (Icc 0 p.T) := by
    have hfun : EqOn (ws_Qsum p a m Q)
        (fun t => ∑ i : Fin n, ∑ l : Fin n, {s : ℝ | s ∈ Icc 0 p.T ∧ i ∈ m s ∧ l ∈ m s ∧ i < l}.indicator
          (fun s => p.lam * stressMu (relR a s i l) * Q l s) t) (Icc 0 p.T) :=
      fun t ht => ws_pair_sum_eq (fun i l s => p.lam * stressMu (relR a s i l) * Q l s) ht
    refine IntegrableOn.congr_fun ?_ hfun.symm measurableSet_Icc
    refine integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => ?_
    have hc : IntegrableOn (fun s => Q l s * (p.lam * stressMu (relR a s i l))) (Icc 0 p.T) :=
      (hPK.Qint l).mul_continuousOn (continuousOn_const.mul (hμ i l)) isCompact_Icc
    have hc' : IntegrableOn (fun s => p.lam * stressMu (relR a s i l) * Q l s) (Icc 0 p.T) :=
      hc.congr_fun (fun s _ => by ring) measurableSet_Icc
    exact hc'.indicator (ws_pair_meas hm i l)
  have hHc : ∀ τ, ContinuousOn (fun s => ws_Hsum p a m J K δ τ s) (Icc 0 p.T) := fun τ =>
    continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun l _ =>
      continuousOn_const.mul (hμ i l)
  have hHI : ∀ τ, IntegrableOn (fun s => ws_Hsum p a m J K δ τ s) (Icc 0 p.T) := fun τ =>
    (hHc τ).integrableOn_Icc
  have hG2 : IntegrableOn (fun t => ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
      (fun s => ws_Hsum p a m J K δ τ s) t) (Icc 0 p.T) :=
    integrable_finsetSum _ fun τ _ => (hHI τ).indicator measurableSet_Ioo
  have hG : IntegrableOn (fun t => ws_Qsum p a m Q t + ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
      (fun s => ws_Hsum p a m J K δ τ s) t) (Icc 0 p.T) := hQsum.add hG2
  have hF0 : 0 ≤ᵐ[volume.restrict (Icc 0 p.T)] (fun t => ∑ i ∈ m t,
      ∑ l ∈ (m t).filter (fun l => i < l), p.lam * stressMu (relR a t i l) * ws_Rd p.T J K Q δ l t) :=
    ae_of_all _ fun t => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_nonneg hl (stressMu_pos_le_one _).1.le) (ws_Rd_nonneg hPK hK hδ hsm l t)
  have hmono := integral_mono_of_nonneg hF0 hG (ae_of_all _ fun t => ws_pw hPK hK m hl hsm hmd t)
  have hsplit : ∫ t in Icc 0 p.T, (ws_Qsum p a m Q t + ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
      (fun s => ws_Hsum p a m J K δ τ s) t) = ws_Qint p a m Q + ∑ τ ∈ J,
        ∫ t in Icc 0 p.T, (Set.Ioo τ (τ + δ)).indicator (fun s => ws_Hsum p a m J K δ τ s) t := by
    rw [integral_add hQsum hG2, integral_finsetSum _ fun τ _ => (hHI τ).indicator measurableSet_Ioo]
    rfl
  have hterm : ∀ τ ∈ J, ∫ t in Icc 0 p.T, (Set.Ioo τ (τ + δ)).indicator
      (fun s => ws_Hsum p a m J K δ τ s) t = ∑ i ∈ m τ, ∑ l ∈ (m τ).filter (fun l => i < l),
        p.lam * ((∫ t in τ..τ + δ, stressMu (relR a t i l)) / δ) * ‖ws_Rgt p.T J K l τ δ - ws_Lft p.T J K l τ‖ := by
    intro τ hτ
    have h0 : 0 ≤ τ := (hPK.jumps τ hτ).1.le
    have hIv : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 p.T) → IntervalIntegrable g volume τ (τ + δ) :=
      fun hg => (hg.mono (Set.uIcc_subset_Icc ⟨h0, (hPK.jumps τ hτ).2.le⟩
        ⟨by linarith, hTle τ hτ⟩)).intervalIntegrable
    rw [ws_int_ind h0 (hTle τ hτ) hδ]
    unfold ws_Hsum
    rw [intervalIntegral.integral_finsetSum]
    · apply Finset.sum_congr rfl
      intro i _
      rw [intervalIntegral.integral_finsetSum]
      · apply Finset.sum_congr rfl
        intro l _
        rw [intervalIntegral.integral_const_mul]
        ring
      · intro l _
        exact hIv (continuousOn_const.mul (hμ i l))
    · intro i _
      exact hIv (continuousOn_finsetSum _ fun l _ => continuousOn_const.mul (hμ i l))
  have hfin : ∑ τ ∈ J, ∫ t in Icc 0 p.T, (Set.Ioo τ (τ + δ)).indicator
      (fun s => ws_Hsum p a m J K δ τ s) t = ws_avg p a m J K δ := by
    unfold ws_avg
    exact Finset.sum_congr rfl hterm
  calc ws_Qint p a m (ws_Rd p.T J K Q δ)
      ≤ ∫ t in Icc 0 p.T, (ws_Qsum p a m Q t + ∑ τ ∈ J, (Set.Ioo τ (τ + δ)).indicator
          (fun s => ws_Hsum p a m J K δ τ s) t) := hmono
    _ = ws_Qint p a m Q + ∑ τ ∈ J, ∫ t in Icc 0 p.T, (Set.Ioo τ (τ + δ)).indicator
          (fun s => ws_Hsum p a m J K δ τ s) t := hsplit
    _ = ws_Qint p a m Q + ws_avg p a m J K δ := by rw [hfin]

/-- The free-derivative cost of the interpolated kernel is at most the cost of `Q` plus the ramp average. -/
theorem ws_Qint_ramp [ProfileFamily] {p : StressParams} {a : StressPaths n} {Cs : ℝ} {J : Finset ℝ}
    {M M' : Fin n → ℝ → ws_Op} {Q : Fin n → ℝ → ℝ} (hd : StressData p a) (hPK : ws_PKer p a Cs J M M' Q)
    {K K' : ℝ → ℝ → Fin n → ℝ → ws_Op} (hK : ws_PiecesOf p.T J M K K') (m : ℝ → Finset (Fin n))
    (hm : GrowingList p m) (hmJ : ∀ τ ∈ J, ∀ᶠ t in 𝓝[>] τ, m t = m τ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ws_Qint p a m (ws_Rd p.T J K Q δ) ≤ ws_Qint p a m Q + ws_avg p a m J K δ := by
  have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ τ ∈ J, ∀ t ∈ Set.Ioo τ (τ + δ), m t = m τ := by
    rw [Filter.eventually_all_finset]
    intro τ hτ
    obtain ⟨u, hu, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (hmJ τ hτ)
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (show τ < u from hu))] with δ hδ
    intro t ht
    exact hsub ⟨ht.1, by linarith [ht.2, hδ.2]⟩
  obtain ⟨δ0, hδ0, hsmall⟩ := ws_small_exists (T := p.T) hPK.jumps
  filter_upwards [Ioo_mem_nhdsGT hδ0, h2] with δ hδ hδ2
  exact ws_Qint_ramp_fix hd hPK hK m hm hδ.1 (hsmall δ hδ.1 hδ.2) hδ2

end ChaosF.Proofs
