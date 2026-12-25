module

public import ChaosF.Section7.Proofs.HatTestsDisjointFine
public import ChaosF.Section7.Proofs.ArrVisitIncidence

/-! # Every translated survivor pair has the same original coarse incidence -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7

theorem hat_tests_survivor_row {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (Zh : Config N) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh 20 Λ S)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (hf : 4*scRf N ≤ 2*scYf N) (hy : 4*scRf N ≤ 2*scYv N) (hu : 4*scRf N ≤ 2*scUv N)
    (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
    hatRowOK F L ((250000/gz 2 N)*Λ) Zh i j := by
  intro hξ
  obtain ⟨ξ,hξ,hm⟩ := hξ
  have hP' : F.P.Ok := h.prof.symm ▸ hP
  have hpos := lt_of_le_of_ne (cap_mult_unit L.I.a _ hP' i j).1 (Ne.symm hm)
  exact signed_restore_probe_row_sum L Zh ξ P Bs T pad Cf cf 20 Λ
    h hP' hL S hS i j hi hj hexp hξ hR hτ hf hy hu hpos

theorem hat_tests_survivor_speed {F : Pred} {N : ℕ} (L : Restart N)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N)
    (Zh : Config N) (ξ : Fin N → Pos) (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh 20 Λ S)
    (hd : 2*Cf*scTau N ≤ scBf N/8) (i : Fin N) (hi : i ∈ S) (j : Fin N) (hj : j ∈ S) :
    spd F L false (shift Zh ξ) i j ≤ 4*logScale N^2 := by
  let s := L.I.a
  let Z := shift Zh ξ
  have hp := h.env.data.pad_pos
  have hwin : s ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [h.ok.start,h.mem.1], by linarith [h.ok.stop,h.mem.2]⟩
  have hvel := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j s h.mem
  change ‖(F.E.φ s s (Z i) - F.E.φ s s (Z j)).2 - (F.rel s Z i j F.α).2‖ ≤ _ at hvel
  rw [h.env.flow.self s hwin,h.env.flow.self s hwin,Prod.snd_sub] at hvel
  have hbase := norm_sub_le (Z i).2 (Z j).2
  have hh := norm_sub_le ((Z i).2-(Z j).2) (((Z i).2-(Z j).2)-(F.rel s Z i j F.α).2)
  rw [sub_sub_cancel] at hh
  have ha : (Z i).2 = (Zh i).2 := rfl
  have hb : (Z j).2 = (Zh j).2 := rfl
  rw [ha,hb] at hvel hbase hh
  have hB : scBf N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two))
      (by norm_num [eta])
  have hL := st_logScale_one h.two
  change ‖(F.rel s Z i j F.α).2‖ ≤ _
  nlinarith [hS.speed i hi,hS.speed j hj, sq_nonneg (logScale N-1)]

theorem hat_tests_fine_coarse_adj {F : Pred} {N : ℕ} (L : Restart N) (χ : ℝ → ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) {ΛL : ℝ} (hL : L.Ok F ΛL) (hOut : L.Outer)
    (Zh : Config N) (ξ : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0 < scRf N) (hτ : 0 < scTau N) (hΓ : 250/gz 2 N ≤ 1)
    (hshift : 2*(1+Real.exp (max 1 Cf))*scTau N*T0 L ≤ scRf N)
    (hshiftR : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*(scTau N*T0 L) ≤ scRf N/2)
    (hshiftV : (216*max 0 (Bs 1)*(1+Real.exp (max 1 Cf)))*2*T0 L ≤ scBf N/4)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N) ≤ scBf N/2) (hRbf : 16*scRf N ≤ scBf N)
    (K₀ κ z : ℝ) (hK₀ : K₀ ≤ 1) (hκ : 0 ≤ κ) (hz : 0 ≤ z) (hrR : 2*(κ*z) ≤ scRf N/2)
    (i j : Fin N) (hrow : hatRowOK F L K₀ Zh i j) :
    let Z := shift Zh ξ
    let y a b t := ypos F L false Z a b t +
      if F.mult L.I.a Z a b = 0 then 0 else Qhat F L χ Zh Z a b t
    Fine F L false Z y κ z (Icc L.I.b L.T') i j →
      (F.cgraph L.I.a Zh 20).Adj i j := by
  intro Z y hf
  obtain ⟨hne,hfast,t,ht,hy⟩ := hf
  let Q := if F.mult L.I.a Z i j = 0 then 0 else Qhat F L χ Zh Z i j t
  have hfast' := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf h hexp hs hRbf ξ hξ i j hfast).1
  have hQ : ‖Q‖ ≤ scRf N/2 := by
    unfold Q
    by_cases hm : F.mult L.I.a Z i j = 0
    · rw [ite_eq_left hm,norm_zero]
      positivity
    · let M : Fin 1 → Fin N × Fin N := fun _ => (i,j)
      have he : ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ F.mult L.I.a (shift Zh η) i j ≠ 0 := ⟨ξ,hξ,hm⟩
      rw [ite_eq_right hm]
      exact (hat_tests_row_jets L χ P hP Bs T pad Cf cf h hL hOut hτ hexp hΓ hshift
        Zh M 0 ((hrow he).trans hK₀) hshiftR hshiftV hfast' he ξ hξ t ht).1
  have ht' : t ∈ Icc L.I.a F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hy' : ‖(F.dz L.I.a Z i j t).1+Q‖ ≤ 2*(κ*z) := hy.trans (by nlinarith [mul_nonneg hκ hz])
  have H := (hat_tests_time_support L.I.a Zh P Bs T pad Cf cf h hexp ξ hξ i j t ht' Q hQ (κ*z) hrR hy').2
  exact (SimpleGraph.fromRel_adj _ _ _).mpr
    ⟨hne,Or.inl ⟨t,⟨h.mem.1.trans ht'.1,ht'.2⟩,H.trans (by linarith)⟩⟩

end ChaosF.Proofs
