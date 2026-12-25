module

public import ChaosF.Section9.Proofs.LngCSlowGates
public import ChaosF.Section9.Proofs.LngCSlowFTC

/-! # Endpoint bounds for the gated slow tests -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries)
open S9 Set MeasureTheory

noncomputable def lngC_slow_der {N : ℕ} (D : Block N) (j : cp_Lat → Fin N)
    (d : cp_Lat → Pos) (L a U σ : ℝ) (e : cp_Lat) (i : Fin N) (u : ℝ) :=
  U/4 * lngC_slow_q D j d L a U σ u e i +
    lngC_slow_f D j d L a U σ u e i (lngC_slow_acc D u i)

lemma lngC_slow_endpoints {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N)
    (H : Entries N) (hD : S9.Physical D T pad f) (hN : 2 ≤ N) (n : ℕ)
    (hk : ((before D H n).card : ℝ) ≤ D.k) (j : cp_Lat → Fin N) (d : cp_Lat → Pos)
    (S : Finset cp_Lat) {L a U σ τ Cp : ℝ} (hσ : 0 ≤ σ) (hst : σ ≤ τ) (ht : τ ≤ D.tf)
    (hε : 0 < D.ε) (hL : 1 ≤ L) (hU : 0 < U) (hp : 0 ≤ Cp)
    (hpack : ∀ z : Phase, ((S.filter (fun e => ‖z - (U/1000) • mx_pt e‖ ≤ 10*(U/1000))).card : ℝ) ≤ Cp)
    (hlog : ∀ e ∈ S, ∀ u ∈ Icc σ τ, ∀ i, |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L)
    (hproj : ∀ e ∈ S, ∀ u ∈ Ioo σ τ, u < entry D H (j e) → ∀ i,
      ‖Sparse.mark a σ u (D.γ u i) - (U/1000) • mx_pt e‖ ≤ 10*(U/1000) →
      U/4 ≤ inner ℝ (d e) ((D.γ u i).2 - (D.γ u (j e)).2)) :
    IntervalIntegrable (lngC_slow_total D H n j S (lngC_slow_der D j d L a U σ)) volume σ τ ∧
      (∫ u in σ..τ, lngC_slow_total D H n j S (lngC_slow_der D j d L a U σ) u) ≤
        D.k * (Cp * (2*L)) := by
  classical
  let F := lngC_slow_der D j d L a U σ
  have hsub : Icc σ τ ⊆ Icc 0 D.tf := Icc_subset_Icc hσ ht
  have hc := fun i => (lngA_cont_gamma D hD i).mono hsub
  have hF (e : cp_Lat) (i : Fin N) : ContinuousOn (F e i) (Icc σ τ) :=
    (continuousOn_const.mul (lngC_slow_q_cont D hc hε j d L a U σ e i)).add
      (lngC_slow_f_cont D hc hε j d L a U σ e i ((lngC_slow_acc_cont D hD hN i).mono hsub))
  obtain ⟨hi, heq⟩ := lngC_slow_total_int D H n j S F hst hF
  refine ⟨hi, ?_⟩
  change (∫ u in σ..τ, lngC_slow_total D H n j S F u) ≤ D.k * (Cp * (2*L))
  rw [heq]
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  let Near (i : Fin N) (e : cp_Lat) :=
    ‖Sparse.mark a σ (max σ (entry D H i)) (D.γ (max σ (entry D H i)) i) -
      (U/1000) • mx_pt e‖ ≤ 10*(U/1000)
  have hone (i : Fin N) (e : cp_Lat) (he : e ∈ S) :
      (∫ u in σ..τ, lngC_slow_gate (entry D H i) (entry D H (j e)) (F e i) u) ≤
        if Near i e then 2*L else 0 := by
    refine lngC_slow_gate_le hst _ _ (hF e i) (by dsimp [Near]; split_ifs <;> positivity) ?_
    intro hrs
    have hr : 0 ≤ max σ (entry D H i) := hσ.trans (le_max_left _ _)
    have hs : min τ (entry D H (j e)) ≤ D.tf := (min_le_left _ _).trans ht
    have hlog' (u : ℝ) (hu : u ∈ Icc (max σ (entry D H i)) (min τ (entry D H (j e)))) :
        |lngC_slow_log D.ε (lngC_slow_X D j d u e i)| ≤ L :=
      hlog e he u ⟨(le_max_left _ _).trans hu.1, hu.2.trans (min_le_left _ _)⟩ i
    exact lngC_slow_ftc D hD hN j d L a U σ e i hr hrs hs hε hL hU hlog' fun u hu hnear =>
      hproj e he u
        ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩
        (hu.2.trans_le (min_le_right _ _)) i hnear
  have hrow (i : Fin N) :
      (∑ e ∈ S, ∫ u in σ..τ, lngC_slow_gate (entry D H i) (entry D H (j e)) (F e i) u) ≤
        Cp * (2*L) := by
    calc
      _ ≤ ∑ e ∈ S, if Near i e then 2*L else 0 := Finset.sum_le_sum fun e he => hone i e he
      _ = ((S.filter (Near i)).card : ℝ) * (2*L) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hpack _) (by positivity)
  calc
    _ ≤ ∑ _i ∈ before D H n, Cp * (2*L) := Finset.sum_le_sum fun i _ => hrow i
    _ = ((before D H n).card : ℝ) * (Cp * (2*L)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right hk (by positivity)

end ChaosF.Proofs
