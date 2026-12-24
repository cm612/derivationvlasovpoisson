module

public import ChaosF.Section6.Proofs.GuardImpulse

@[expose] public section
namespace ChaosF.S6

open Set MeasureTheory ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

/-- The acceleration difference charges only changed source labels.
The mean field cancels because the receiving initial state is fixed. -/
theorem restore_acc_majorant {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ ξ' : Fin N → Pos) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2)
    (hξ : ∀ l, ‖ξ l‖ ≤ 1) (hξ' : ∀ l, ‖ξ' l‖ ≤ 1) (i j : Fin N)
    (U : Finset (Fin N)) (hi : ξ i = ξ' i) (hU : ∀ k ∉ U, ξ k = ξ' k)
    (hR : 0 < scRf N) (u : ℝ) (hu : u ∈ Icc F.α F.θ) :
    ‖F.acc s (shift Zh ξ) i j u - F.acc s (shift Zh ξ') i j u‖ ≤
      (1000 * max 0 (Bs 1) * scRf N * charge N) *
        ∑ k ∈ U, ((scRf N + ‖(F.rel s Zh i k u).1‖)^3)⁻¹ := by
  classical
  let I := (Finset.univ.erase i).erase j
  let x (k : Fin N) := (F.rel s (shift Zh ξ) i k u).1
  let y (k : Fin N) := (F.rel s (shift Zh ξ') i k u).1
  let z (k : Fin N) := (F.rel s Zh i k u).1
  let b (k : Fin N) := ((scRf N + ‖z k‖)^3)⁻¹
  let K := 1000 * max 0 (Bs 1) * scRf N
  let g (k : Fin N) := F.KR (x k) - F.KR (y k)
  have hK : 0 ≤ K := by unfold K; positivity
  have hb (k : Fin N) : 0 ≤ b k := by unfold b; positivity
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hr : F.path s (shift Zh ξ) i u = F.path s (shift Zh ξ') i u := by
    simp only [Pred.path,shift,hi]
  have hsame (k : Fin N) (hk : k ∉ U) : g k = 0 := by
    have hk' : F.path s (shift Zh ξ) k u = F.path s (shift Zh ξ') k u := by
      simp only [Pred.path,shift,hU k hk]
    simp only [g,x,y,Pred.rel,hr,hk',sub_self]
  have hker (k : Fin N) : ‖g k‖ ≤ K*b k := by
    have hx := guard_KR_difference h.ok.trunc hR (x k) (z k)
      ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i k u hu))
    have hy := guard_KR_difference h.ok.trunc hR (y k) (z k)
      ((norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ' hξ' i k u hu))
    have hle := (norm_sub_le (F.KR (x k)-F.KR (z k)) (F.KR (y k)-F.KR (z k))).trans
      (add_le_add hx hy)
    rw [sub_sub_sub_cancel_right] at hle
    exact hle.trans_eq (by unfold K b; ring)
  have he : F.acc s (shift Zh ξ) i j u - F.acc s (shift Zh ξ') i j u =
      charge N • ∑ k ∈ I.filter (· ∈ U), g k := by
    unfold Pred.acc
    rw [hr,sub_sub_sub_cancel_right,←smul_sub,←Finset.sum_sub_distrib]
    congr 1
    change ∑ k ∈ I, g k = _
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl (fun k _ => by by_cases hk : k ∈ U <;> simp [hk,hsame])
  rw [he,norm_smul,Real.norm_of_nonneg hq]
  calc
    _ ≤ charge N * ∑ k ∈ I.filter (· ∈ U), K*b k :=
      mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => hker k)) hq
    _ ≤ charge N * ∑ k ∈ U, K*b k := by
      apply mul_le_mul_of_nonneg_left _ hq
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun k hk => (Finset.mem_filter.mp hk).2)
        (fun k _ _ => mul_nonneg hK (hb k))
    _ = _ := by rw [←Finset.mul_sum]; unfold K b; ring

end ChaosF.S6
