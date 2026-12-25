module

public import ChaosF.Section9.Proofs.LngCModerateContacts
public import ChaosF.Section9.Proofs.LngCModerateVelocity
public import ChaosF.Section9.Proofs.LngCModerateSum
public import ChaosF.Section9.Proofs.LngCModerateSplit

/-! # Counting labels at the moderate impulse threshold -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eH eW Block Entries VisitTest live)
open S9 Set Classical

theorem lngC_long_moderate
    (hlong_targets : ∀ (ζ : ℝ → ℝ) (_hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (_hr : r.Pos),
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (Lst : ℝ → Finset VisitTest), (Ex.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m₁) ∧
            (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) ∧
            ∀ i, i ∉ D.O → i ∉ Ex → D' ≤ imp D H t i → ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ Lst x, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
              (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨ ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
                ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧ ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
                  ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N)))
    (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ((live D.O fun i => D' ≤ imp D H t i).card : ℝ) ≤ C * (D.k * (sc xD N / D')) := by
  obtain ⟨m,κ,hκ,Z₀,hZ₀,hT⟩ := hlong_targets ζ hζ T pad Cf cf r hr
  refine ⟨max 2 m,min κ (1/1000000),lt_min hκ (by norm_num),Z₀,hZ₀,?_⟩
  intro P hp
  have hm : 2 ≤ P.m := (le_max_left _ _).trans hp.m
  have hk : 0 < P.κ ∧ P.κ ≤ 1/1000000 := ⟨hp.κ.1,hp.κ.2.trans (min_le_right _ _)⟩
  have hp' : P.Big m κ Z₀ := ⟨(le_max_right _ _).trans hp.m,
    ⟨hp.κ.1,hp.κ.2.trans (min_le_left _ _)⟩,hp.𝒵,hp.pos⟩
  obtain ⟨δ,hδ,hD⟩ := hT P hp'
  refine ⟨min δ (1/1000),lt_min hδ (by norm_num),?_⟩
  intro Cs hCs
  obtain ⟨N₁,h₁⟩ := hD Cs 1 hCs zero_lt_one
  obtain ⟨N₂,h₂⟩ := lngC_mod_log P hk.1
  obtain ⟨C,hC,hV⟩ := lngC_mod_velocity P hm hk hp.pos.1
  obtain ⟨A,hA,hL⟩ := lngC_push_levels
  obtain ⟨N₃,h₃⟩ := pth_log_small A P.κ 1 hk.1
  obtain ⟨N₄,h₄⟩ := lp_absorb (16 * P.CR) P.κ hk.1
  let B := 12 * (P.m₀ : ℝ) * P.C + P.C * (2 * (12 * P.m₀ * P.C) + 2)
  have hB : 0 ≤ B := by
    have h := hp.pos.1
    unfold B
    positivity
  refine ⟨1 + C + A * B,by positivity,N₁ + N₂ + N₃ + N₄,?_⟩
  intro E hz ht N hn hN R Z te g D ho hR H hh n t hpre D' hd
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hlow (b : ℝ) (hb : min δ (1/1000) ≤ b) : sc (eH - b) N ≤ D' :=
    (Real.rpow_le_rpow_of_exponent_le hn1 (sub_le_sub_left hb eH)).trans hd.1
  have hd0 : 0 < D' := (Real.rpow_pos_of_pos hn0 _).trans_le (hlow δ (min_le_left _ _))
  have hCR := h₄ N (by omega)
  have hCR' : P.CR ≤ (N : ℝ) ^ P.κ := by linarith [hp.pos.2.1]
  let K := D.k * (sc xD N / D')
  have hK : likelihoodScale N ≤ K := hR.k_low.trans
    (le_mul_of_one_le_right ((Nat.cast_nonneg _).trans hpre.2.1) ((one_le_div hd0).mpr hd.2))
  have hK0 : 0 ≤ K := (Real.rpow_nonneg hn0.le _).trans hK
  obtain ⟨S,hS,hs⟩ := hL N hN
  have hs' : (S.card : ℝ) ≤ (N : ℝ) ^ P.κ := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn0 P.κ)).mp (h₃ N (by omega))
    rw [pow_one] at h
    exact hs.trans (h.trans (mul_le_of_le_one_left (by positivity) (by norm_num)))
  obtain ⟨F,U,L,hF,hU,hbox,hfinal,htarget⟩ :=
    h₁ E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpre D'
      ⟨hlow δ (min_le_left _ _),hd.2⟩
  rw [one_mul] at hF hU
  have hbox' : ∀ v ∈ U, ‖v‖ ≤ (N : ℝ) ^ P.m := fun v hv =>
    (hbox v hv).trans (pow_le_pow_right₀ hn1 hp'.m)
  obtain ⟨V,hv,hvbox,hsub⟩ := lngC_mod_split hN P hm D hR.box hR.physical.range.2 H hh
    hpre.1 hpre.2.1 D' F U L hU hbox' htarget
  have hvel := hV N hN hCR' D hR.physical.beta hR.k_low hR.k_up hR.lists.vel D' hd0 hd.2
    S hs' hS L hfinal V hv hvbox
  have hcont := lngC_mod_sum hN P D L S hS A B K hB hK0 hs (fun x hx =>
    lngC_mod_contacts hN P hm hk hp.pos.1 (h₂ N (by omega) hN) hCR D hR D'
      (hlow _ (min_le_right _ _)) hK x hx.1 _ (hfinal x hx))
  have hu := (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _))
  have hu' := Nat.cast_le (α := ℝ) |>.mpr hu
  rw [Nat.cast_add,Nat.cast_add] at hu'
  refine hu'.trans ((add_le_add (add_le_add hF hvel) hcont).trans_eq ?_)
  unfold K
  ring

end ChaosF.Proofs
