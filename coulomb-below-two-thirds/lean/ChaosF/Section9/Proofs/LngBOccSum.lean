module

public import ChaosF.Section9.Proofs.LngAClosed
public import ChaosF.Section9.Proofs.LngBSlow
public import ChaosF.Section9.Proofs.LngBLaunchSep
public import ChaosF.Section9.Proofs.LngBOccProjection

/-! # Integrated occupation of fast and slow candidates (L10115–10153) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block sc)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

noncomputable def lngB_weight (D : Block N) (ε : ℝ) (i j : Fin N) (v : ℝ) :=
  ((1 + D.r v i j / ε) ^ 2)⁻¹

lemma lngB_weight_cont (D : Block N) (hD : Physical D T pad f) {ε : ℝ} (he : 0 < ε)
    (i j : Fin N) {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ D.tf) :
    ContinuousOn (lngB_weight D ε i j) (Icc a b) := by
  have hc := ((lngA_phys_gamma D hD i).sub (lngA_phys_gamma D hD j)).mono (Icc_subset_Icc ha hb)
  refine ((continuousOn_const.add (hc.norm.div_const ε)).pow 2).inv₀ (fun u _ => ?_)
  change (1 + ‖(D.γ u i).1 - (D.γ u j).1‖ / ε) ^ 2 ≠ 0
  positivity

theorem lngB_occ_fast (D : Block N) (hD : Physical D T pad f) {ε : ℝ} (he : 0 < ε)
    (i : Fin N) (S : Finset (Fin N)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.tf)
    {V : ℝ} (hV : 0 < V) (h : ∀ j ∈ S, ∃ W : Pos, V ≤ ‖W‖ ∧ ∀ u ∈ Icc a b,
      ‖((D.γ u i).2 - (D.γ u j).2) - W‖ ≤ ‖W‖ / 2) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D ε i j u) ≤
      (S.card : ℝ) * (2 * Real.pi * ε / V) := by
  rw [intervalIntegral.integral_finsetSum (f := lngB_weight D ε i)
    (fun j _ => (lngB_weight_cont D hD he i j ha hb).intervalIntegrable_of_Icc hab)]
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  obtain ⟨W,hW,hvel⟩ := h j hj
  exact (lngB_occ_proj D hD i j he ha hab hb W (hV.trans_le hW) hvel).trans
    (div_le_div_of_nonneg_left (by positivity) hV hW)

theorem lngB_occ_slow (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f)
    {ε : ℝ} (he : 0 < ε) (i : Fin N) (S : Finset (Fin N)) {m₀ : ℕ}
    (hs : ∀ j ∈ S, (grp D j).card ≤ m₀) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b ≤ D.tf) (hclose : ∀ j ∈ S, ∀ k ∈ S, D.r a k j ≤ 20 * sc (xT + xr) N)
    (hvel : ∀ j ∈ S, ∀ v ∈ Icc 0 b, ‖(D.γ v j).2 - (D.γ 0 j).2‖ ≤ sc xr N) :
    (∫ u in a..b, ∑ j ∈ S, lngB_weight D ε i j u) ≤
      (b - a) * m₀ + (S.card : ℝ) * (S.card * (2 * Real.pi * (2 * ε) / sc xr N)) := by
  have hr : 0 < sc xr N := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _
  have he' : 0 < 2 * ε := by positivity
  let A (j) := S.filter (fun k => j ∉ grp D k)
  let V (j) (v : ℝ) := ∑ k ∈ A j, lngB_weight D (2 * ε) k j v
  have hc (j) : ContinuousOn (V j) (Icc a b) :=
    continuousOn_finsetSum _ fun k _ => lngB_weight_cont D hD he' k j ha hb
  have hint : IntervalIntegrable (fun u => ∑ j ∈ S, lngB_weight D ε i j u) volume a b :=
    (continuousOn_finsetSum _ fun j _ =>
      lngB_weight_cont D hD he i j ha hb).intervalIntegrable_of_Icc hab
  have hint' : IntervalIntegrable (fun u => ∑ j ∈ S, V j u) volume a b :=
    (continuousOn_finsetSum _ fun j _ => hc j).intervalIntegrable_of_Icc hab
  have hconst : IntervalIntegrable (fun _ => (m₀ : ℝ)) volume a b := intervalIntegrable_const
  refine (intervalIntegral.integral_mono_on hab hint (hconst.add hint')
    (fun u _ => lngB_slow_point D S hs u i he)).trans ?_
  rw [intervalIntegral.integral_add hconst hint', intervalIntegral.integral_const, smul_eq_mul,
    intervalIntegral.integral_finsetSum (f := V) (fun j _ => (hc j).intervalIntegrable_of_Icc hab)]
  refine add_le_add le_rfl ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun j hj => ?_
  unfold V
  rw [intervalIntegral.integral_finsetSum (f := fun k => lngB_weight D (2 * ε) k j)
    (fun k _ => (lngB_weight_cont D hD he' k j ha hb).intervalIntegrable_of_Icc hab)]
  refine (Finset.sum_le_card_nsmul _ _ (2 * Real.pi * (2 * ε) / sc xr N) ?_).trans ?_
  · intro k hk
    obtain ⟨hkS,hout⟩ := Finset.mem_filter.mp hk
    have hsep := lngB_launch_sep hN D hD k j hout ⟨ha,hab.trans hb⟩ (hclose j hj k hkS)
      (fun v hv => hvel k hkS v ⟨hv.1,hv.2.trans hab⟩)
      (fun v hv => hvel j hj v ⟨hv.1,hv.2.trans hab⟩)
    let W := (D.γ 0 k).2 - (D.γ 0 j).2
    have hW : sc xr N ≤ ‖W‖ := by unfold W; linarith
    refine (lngB_occ_proj D hD k j he' ha hab hb W (hr.trans_le hW) ?_).trans
      (div_le_div_of_nonneg_left (by positivity) hr hW)
    intro u hu
    have hu' : u ∈ Icc 0 b := ⟨ha.trans hu.1,hu.2⟩
    unfold W
    rw [sub_sub_sub_comm]
    exact (norm_sub_le _ _).trans (by linarith [hvel k hkS u hu', hvel j hj u hu'])
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast Finset.card_le_card (show A j ⊆ S from Finset.filter_subset _ _)) (by positivity)

end ChaosF.Proofs
