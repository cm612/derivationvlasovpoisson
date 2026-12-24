module
public import ChaosF.Section6.Proofs.RestorePairPrice
public import ChaosF.Section6.Proofs.FrozenWork
public import ChaosF.Section6.Proofs.ProbeTime

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
open scoped RealInnerProductSpace

/-- The coarse encounter gate remains valid for the difference of
two restored integrands. The spatial majorant itself need not
be supported in the fine-core ball. -/
theorem restore_pair_gate {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (ξ : Fin N → Pos) (Q Q' : Finset (Fin n)) (hQ : Q ⊆ Q')
    (ω : Fin n → Pos × Pos) (e : Fin n) (x : Pos × Pos)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N) (hP : F.P.Ok)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hsmall : 8*scRf N ≤ scBf N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hspace : 3*scRf N ≤ scBf N)
    (hrho : scRho N ≤ scRf N) (he : 0 < F.E.ε N) (heρ : F.E.ε N ≤ scRho N) (hb : 0 < scBf N)
    (hc : scBf N/2 ≤ ‖(F.rel s Zh (M e).1 (M e).2 F.α).2‖)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (G : Pos → ℝ) (hG : ∀ z, 0 ≤ G z)
    (hd : ∀ z w, ‖z-w‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ Q'.erase e, restorePairRow (F:=F) s Zh M e d →
      ‖fineK F.E F.Kt N z-fineK F.E F.Kt N w‖ ≤ G z+G w)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) :
    let i := (M e).1
    let j := (M e).2
    let Z := frozenArray Zh M ξ Q ω e x
    let Z' := frozenArray Zh M ξ Q' ω e x
    let z := (F.dz s Z i j t).1
    let w := (F.dz s Z' i j t).1
    |inner ℝ (fineK F.E F.Kt N z-fineK F.E F.Kt N w) (F.coef s Z i j t)| ≤
      (probeTimeSet (F:=F) s Zh i j).indicator
        (fun _ => 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖*(G z+G w)) t := by
  classical
  dsimp only
  let i := (M e).1
  let j := (M e).2
  let Z := frozenArray Zh M ξ Q ω e x
  let Z' := frozenArray Zh M ξ Q' ω e x
  let z := (F.dz s Z i j t).1
  let w := (F.dz s Z' i j t).1
  let H := probeTimeSet (F:=F) s Zh i j
  let B := 4*Cf*min 1 ‖(F.rel s Zh i j F.α).2‖
  let D := fineK F.E F.Kt N
  have hCf := h.env.data.C_pos
  have hRight : 0 ≤ H.indicator (fun _ => B*(G z+G w)) t := by
    rw [indicator_apply]
    split_ifs
    · exact mul_nonneg (by unfold B; positivity) (add_nonneg (hG z) (hG w))
    · exact le_rfl
  change |inner ℝ (D z-D w) (F.coef s Z i j t)| ≤ H.indicator _ t
  by_cases h0 : inner ℝ (D z-D w) (F.coef s Z i j t) = 0
  · simpa [h0] using hRight
  have hfast : scBf N < ‖(F.rel s Z i j F.α).2‖ := by
    by_contra! hl
    have hw0 := hP.ω.2.2.1 _ (div_le_one_of_le₀ hl hb.le)
    exact h0 (by simp [Pred.coef,hw0])
  have heq := restore_receiver_fixed Zh M hM Q Q' hQ e (glue M ξ (Function.update ω e x))
  have hcoef : F.coef s Z i j = F.coef s Z' i j :=
    restore_coef_eq F s Z Z' i j heq.1 heq.2
  have hiEq : Z i = Z' i := heq.1
  have hjEq : Z j = Z' j := heq.2
  have hspeed : (F.rel s Z i j F.α) = (F.rel s Z' i j F.α) := by
    simp only [Pred.rel,Pred.path,hiEq,hjEq]
  have hfast' : scBf N < ‖(F.rel s Z' i j F.α).2‖ := by simpa only [hspeed] using hfast
  have hvisit : ‖z‖ ≤ scRho N ∨ ‖w‖ ≤ scRho N := by
    by_contra! hh
    have hz0 : D z = 0 := cap_fine_support h.env.cut h.ok.smoothed he heρ hh.1.le
    have hw0 : D w = 0 := cap_fine_support h.env.cut h.ok.smoothed he heρ hh.2.le
    exact h0 (by simp [hz0,hw0])
  have hgate : t ∈ H := by
    rcases hvisit with hv|hv
    · exact probe_time_support s Zh P Bs T pad Cf cf 1 (scRho N) h hexp zero_le_one le_rfl
        (by simpa using hrho) _ (frozen_array_unit M ξ Q ω e x) i j ⟨ht,by simpa only [z,Z,frozenArray,one_mul] using hv⟩
    · exact probe_time_support s Zh P Bs T pad Cf cf 1 (scRho N) h hexp zero_le_one le_rfl
        (by simpa using hrho) _ (frozen_array_unit M ξ Q' ω e x) i j ⟨ht,by simpa only [w,Z',frozenArray,one_mul] using hv⟩
  have hcoefB : ‖F.coef s Z i j t‖ ≤ B := by
    rcases hvisit with hv|hv
    · exact (frozen_coef_by_coarse F s Zh _ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho
        (frozen_array_unit M ξ Q ω e x) hc hfast).1 t ht hv
    · rw [hcoef]
      exact (frozen_coef_by_coarse F s Zh _ P Bs T pad Cf cf h hP i j hexp hsmall hs hspace hrho
        (frozen_array_unit M ξ Q' ω e x) hc hfast').1 t ht hv
  rw [indicator_of_mem hgate]
  have hzw := hd z w (restore_pair_position s Zh ξ ω M hM Q Q' hQ e P Bs T pad Cf cf h hexp hR hτ t ht x)
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul hzw hcoefB (norm_nonneg _) (add_nonneg (hG z) (hG w))).trans_eq (mul_comm _ _))

end ChaosF.S6
