module

public import ChaosF.Section7.Proofs.PthMarkControl
public import ChaosF.Section4.Proofs.RatioDwell
public import ChaosF.Section4.Proofs.RatioSupport
public import ChaosF.Section3.Proofs.SparseCells

/-! # Outer displacement away from omitted trajectories and slow partners (L8055–8262) -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set

theorem pth_mark_dev_outer (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (χ : ℝ → ℝ)
    (_hP : P.Ok) (hχ : RadialCutoff χ) : AlongPath P Bs T pad Cf cf χ fun {N} F L Z _ _ _ _ Λ₂ _ S₀ S => L.Outer →
    ∀ i ∈ S, (∀ k, k ∉ S₀ → ∀ u ∈ Icc L.I.a L.I.b, L.I.h ≤ ‖(Z u i).1 - (Z u k).1‖ ∧ ∀ back, L.I.h ≤ ‖(L.I.ref F.E Z back u i).1 - (L.I.ref F.E Z back u k).1‖) →
      ∀ back, ¬ SlowAt F L back (Z (L.I.from' back)) S₀ i → dvv F L Z i ≤ Λ₂ * (L.I.h * (scD N + pPlus L.I.h N * charge N / L.I.h ^ 2 + charge N / (L.I.h * L.I.d * scum N)) + ∑ l ∈ S₀.erase i, bn F L back (Z (L.I.from' back)) S₀ i l) := by
  intro c₀ Cl ml m₁ hc₀
  refine ⟨0,1,one_pos,?_⟩
  intro K _ c' _
  refine ⟨0,0,0,?_⟩
  intro κ _ Ct _ mt _ c₁ C₁ m₂ _
  by_cases hCf : 0 < Cf
  swap
  · refine ⟨1,1,one_pos,one_pos,0,2,?_⟩
    intro F N L Z U S₀ S _ hF
    exact (hCf (hF false).env.data.C_pos).elim
  obtain ⟨n₀,hsmall⟩ := cap_small_power c₀ (1/8) hc₀ (by norm_num)
  obtain ⟨n₁,hcore⟩ := miss_core_small
  obtain ⟨n₂,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  let G := 1 + Real.exp (max 1 Cf)
  have hG : 0 < G := by unfold G; positivity
  refine ⟨200*G*(|Cl|+1)^2,1,by positivity,one_pos,ml*2,n₀+n₁+n₂,?_⟩
  intro F N L Z U S₀ S hN hF h ho i hi hsep b hslow
  have hn := (hF b).two
  have hE := (hF b).env
  have ht : L.I.InTime F.E.T :=
    ⟨(hF b).ok.start.trans h.ok.start,h.ok.order,
      h.ok.suffix.trans (h.ok.stop.trans (hF b).ok.stop),h.ok.len⟩
  have hs : L.I.Scales := .inr (.inl ⟨ho.1,ho.2.1⟩)
  have hD : scD N ≤ L.I.h := by
    rw [ho.1]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ N by omega))
      (by norm_num [eta])
  obtain ⟨hh,hh₁,hd,_,hdSc⟩ := miss_step_scales L.I hn hs
  have hdD := ratio_d_le_near L.I hn hs
  have hed : F.E.ε N ≤ L.I.d / 4 :=
    (hcore N (by omega) hn F.E.β hE.beta L.I hs).trans (by linarith)
  have hp := one_le_pow₀ (st_logScale_one hn) (n := ml)
  have hl : 0 ≤ Cl * logScale N ^ ml := by
    obtain ⟨s,_,hcost⟩ := h.list.square b
    exact nonneg_of_mul_nonneg_left
      ((Finset.sum_nonneg fun _ _ => sq_nonneg _).trans hcost) hh
  rw [pow_mul]
  refine pth_mark_control F L Z χ hE hn ht hh hχ h hd hed hdD (hsmall N (by omega)) b i hi
    ?_ hdSc hslow hl hD hsep hh₁ ho Cl _ hp rfl
  intro j hj
  have hp' := h.list.prices b
  exact (hdwell N (by omega) hn L.I hs F.E hE ht b _ _
    (hp'.speed i ((h.tests b).sub hi)) (hp'.speed j hj)).1

end ChaosF.Proofs
