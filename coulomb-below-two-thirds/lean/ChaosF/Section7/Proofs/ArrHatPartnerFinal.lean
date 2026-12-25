module

public import ChaosF.Section7.Proofs.ArrHatPartner
public import ChaosF.Section7.Proofs.ArrHatPartnerNear
public import ChaosF.Section7.Proofs.ArrHatPartnerFar

/-! # Combining past radii across the reference scale in the translated partner test -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

private theorem arr_hat_partner_speed_band {N : ℕ} (F : Pred) (L : Restart N) (P : Prof) (Bs : ℕ → ℝ)
    (T pad Cf cf : ℝ) (hS : F.Setup L.I.a P Bs T pad Cf cf N) (hpad : scTau N ≤ pad/2)
    (hCf : 32*Cf*scTau N ≤ scBf N) (Z : Config N) (i j : Fin N) (u : ℝ)
    (hu : scBf N/4 ≤ u) (hi : u ≤ spd F L false Z i j) (hj : spd F L false Z i j ≤ 2*u) :
    u/2 ≤ ‖(Z i).2 - (Z j).2‖ ∧ ‖(Z i).2 - (Z j).2‖ ≤ 4*u := by
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by have := hS.two; omega)
  have ht : F.α ∈ Icc F.α (F.α+scTau N) :=
    ⟨le_rfl, le_add_of_nonneg_right (Real.rpow_nonneg hN0.le _)⟩
  have h := stg_pair_motion F L.I.a P Bs T pad Cf cf hS hpad (Z i) (Z j) F.α ht
  let v := (F.E.φ F.α L.I.a (Z i)).2 - (F.E.φ F.α L.I.a (Z j)).2
  have h₁ := norm_sub_norm_le v ((Z i).2-(Z j).2)
  have h₂ := norm_sub_norm_le ((Z i).2-(Z j).2) v
  have he : ‖((Z i).2 - (Z j).2)-v‖ = ‖v-((Z i).2 - (Z j).2)‖ := norm_sub_rev _ _
  rw [he] at h₂
  change u ≤ ‖v‖ at hi
  change ‖v‖ ≤ 2*u at hj
  change ‖v - ((Z i).2 - (Z j).2)‖ ≤ 2*(Cf*scTau N) at h
  have hu0 : 0 ≤ u := (div_nonneg (Real.rpow_nonneg hN0.le _) (by norm_num)).trans hu
  exact ⟨by linarith, by linarith⟩

set_option maxHeartbeats 580000 in
theorem arr_hat_partner_counts (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) :
    arr_hat_PartnerCount P Bs T pad Cf cf κ χ := by
  intro a ha
  have hκ0 : 0 < κ := by linarith
  obtain ⟨C₁,hC₁,m₁,N₁,hnear⟩ := arr_hat_partner_near P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith)
  obtain ⟨C₂,hC₂,m₂,N₂,hfar⟩ := arr_hat_partner_far P hP Bs T pad Cf cf κ hκ0 (a+1) (by linarith)
    8 196 2 χ (arr_hat_class P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_guarded P hP Bs T pad Cf cf κ χ hχ hκ)
  obtain ⟨Ns,hs⟩ := stg_pair_scales P Bs T pad Cf cf κ
  refine ⟨C₁+C₂,add_pos hC₁ hC₂,max m₁ m₂,N₁+N₂+Ns+3,?_⟩
  intro F N L hn hS ho ι _ hi hi' u r hu hr
  have h3 : 3 ≤ N := by omega
  have hN0 : 0 < (N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hN1 : 1 ≤ (N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hN0 _
  have hRd : scRdir N ≤ scRf N := by
    unfold scRdir
    exact mul_le_of_le_one_right hR.le (Real.rpow_le_one_of_one_le_of_nonpos hN1 (by norm_num [eta]))
  have hpos (e : ι) : 0 ≤ r e := (stg_rdir_pos N (by omega)).le.trans (hr e)
  have hu0 (e : ι) : 0 ≤ u e := (div_nonneg (Real.rpow_nonneg hN0.le _) (by norm_num)).trans (hu e)
  obtain ⟨hpad,hCf,_,_⟩ := hs F N L.I.a (by omega) hS
  have hnear' := hnear F N L (by omega) hS ho ι hi hi' u (fun e => min (r e) (scRf N)) hu
    (fun e => le_min (hr e) hRd) (fun e => min_le_right _ _)
  have hfar' := hfar F N L (by omega) hS ho ι hi hi' u r hu
  have hp := (tut_log_le_p N (by omega)).2
  have hp0 := zero_le_one.trans hp
  obtain ⟨hlog,hlogL,_⟩ := tasm_logScale N h3
  have hlog0 := zero_le_one.trans (tcl_log_ge_one N h3)
  refine arr_hat_mono (arr_hat_inter hp hnear' hfar') ?_
  intro Zh ξ hh
  let Z := shift Zh ξ
  obtain ⟨⟨O₁,hO₁,hcount₁⟩,O₂,hO₂,hcount₂⟩ := hh
  refine ⟨O₁ ∪ O₂,?_,?_⟩
  · have hO : ((O₁ ∪ O₂).card:ℝ) ≤ (O₁.card:ℝ)+O₂.card := by
      exact_mod_cast Finset.card_union_le O₁ O₂
    have ho1 := hO₁.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hlog (le_max_left m₁ m₂)) hC₁.le) hp0)
    have ho2 := hO₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((pow_le_pow_left₀ hlog0 hlogL m₂).trans (pow_le_pow_right₀ hlog (le_max_right m₁ m₂)))
      hC₂.le) hp0)
    rw [add_mul,add_mul]
    linarith only [hO,ho1,ho2]
  · intro e z hz hzρ A hlab hmem D hD
    let p (τ : Fin 2 → Fin N) := L.I.pr F.E false (Z (τ 0)) (Z (τ 1)) ≤ scRf N
    let A₁ := A.filter p
    let A₂ := A.filter fun τ => ¬ p τ
    have ha₁ : A₁ ⊆ A := Finset.filter_subset _ _
    have ha₂ : A₂ ⊆ A := Finset.filter_subset _ _
    have hd₁ : ∀ v, (A₁.filter fun τ => ∃ i, τ i = v).card ≤ D :=
      fun v => (Finset.card_le_card (Finset.filter_subset_filter _ ha₁)).trans (hD v)
    have hd₂ : ∀ v, (A₂.filter fun τ => ∃ i, τ i = v).card ≤ D :=
      fun v => (Finset.card_le_card (Finset.filter_subset_filter _ ha₂)).trans (hD v)
    have hc₁ := hcount₁ e z hz hzρ A₁
      (fun τ ht i ho => hlab τ (ha₁ ht) i (Finset.mem_union_left _ ho)) (fun τ ht => by
        obtain ⟨hi,h₁,h₂,hpr,hf⟩ := hmem τ (ha₁ ht)
        exact ⟨hi,h₁,h₂,le_min hpr (Finset.mem_filter.mp ht).2,hf⟩) D hd₁
    have hc₁' : (A₁.card:ℝ) ≤ C₁*(N:ℝ)^2*r e*z^2*(u e)^3*D := by
      refine hc₁.trans ?_
      have := hu0 e
      gcongr
      exact min_le_left _ _
    have hc₂ := hcount₂ e z hz hzρ A₂
      (fun τ ht i ho => hlab τ (ha₂ ht) i (Finset.mem_union_right _ ho)) (fun τ ht => by
        obtain ⟨hi,h₁,h₂,hpr,hf⟩ := hmem τ (ha₂ ht)
        obtain ⟨hv₁,hv₂⟩ := arr_hat_partner_speed_band F L P Bs T pad Cf cf hS hpad hCf Z (τ 0) (τ 1)
          (u e) (hu e) h₁ h₂
        exact ⟨hi,hf,hv₁,hv₂,le_of_not_ge (Finset.mem_filter.mp ht).2,hpr⟩) D hd₂
    have hc₂' : (A₂.card:ℝ) ≤ C₂*(N:ℝ)^2*r e*z^2*(u e)^3*D := by
      rcases Finset.eq_empty_or_nonempty A₂ with he | ⟨τ,ht⟩
      · rw [he,Finset.card_empty,Nat.cast_zero]
        have := hu0 e
        have := hpos e
        positivity
      · have hh : scRf N ≤ r e := (le_of_not_ge (Finset.mem_filter.mp ht).2).trans (hmem τ (ha₂ ht)).2.2.2.1
        rwa [max_eq_left hh] at hc₂
    have hA : (A.card:ℝ) = (A₁.card:ℝ)+(A₂.card:ℝ) := by
      exact_mod_cast (Finset.card_filter_add_card_filter_not (s := A) p).symm
    rw [hA]
    linarith only [hc₁',hc₂']

/-- The partner-price clause of `MarkSums` on the translated array law. -/
theorem arr_hat_marker_partner (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1 ≤ κ) (ha : 0 < a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y _ Λ₁ _ S₀ S => ∀ z ∈ Icc (F.E.ε L.nn) (scRho L.nn),
      ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => scRdir L.nn ≤ L.I.pr F.E false (Z i) (Z j)),
        Uw F L false Z y κ z (Icc L.I.b L.T') i j * bn F L false Z S₀ i j ≤ Λ₁ * (L.nn * scRho L.nn * charge L.nn) :=
  arr_hat_assemble hP ha (arr_hat_partner_of_count P hP Bs T pad Cf cf κ a χ hκ ha
    (arr_hat_partner_counts P hP Bs T pad Cf cf κ χ hχ hκ)
    (arr_hat_adj P hP Bs T pad Cf cf κ χ hχ hκ))

end ChaosF.Proofs
