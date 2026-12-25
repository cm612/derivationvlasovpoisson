module

public import ChaosF.Section9.Proofs.LngAReadyLen
public import ChaosF.Section7.Proofs.PthScales
public import ChaosF.Section9.Proofs.LngCPushTrigger
public import ChaosF.Section9.Proofs.LngCPushCount
public import ChaosF.Section9.Proofs.LngCPushForest
public import ChaosF.Section9.Proofs.LngCPushLevels
public import ChaosF.Section9.Proofs.LngCPushVelocity
public import ChaosF.Section9.Proofs.LngCPushRoots

/-! # Entry groups from the trigger rule -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eH eW Block Entries VisitTest live)
open S9 Set Classical

theorem lngC_long_push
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
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : Finset (VisitTest × ℝ)), (Ex.card : ℝ) ≤ θ * D.k ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧ ForestLists P D lists ∧
            ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨ ∃ j ∈ grp D (H.rep i), ∃ v, Qual P D lists j v ∧ (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2) := by
  obtain ⟨m,κ,hκ,Z₀,hZ₀,hT⟩ := hlong_targets ζ hζ T pad Cf cf r hr
  refine ⟨max 2 m,min κ (1/1000000),lt_min hκ (by norm_num),Z₀,hZ₀,?_⟩
  intro P hp Cs θ hCs hθ
  have hm : 2 ≤ P.m := (le_max_left _ _).trans hp.m
  have hk : 0 < P.κ ∧ P.κ ≤ 1/1000000 := ⟨hp.κ.1,hp.κ.2.trans (min_le_right _ _)⟩
  have hp' : P.Big m κ Z₀ := ⟨(le_max_right _ _).trans hp.m,
    ⟨hp.κ.1,hp.κ.2.trans (min_le_left _ _)⟩,hp.𝒵,hp.pos⟩
  let a := θ / (4 * ((P.m₀ : ℝ) + 1))
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨δ,hδ,hD⟩ := hT P hp'
  obtain ⟨N₁,h₁⟩ := hD Cs a hCs ha
  obtain ⟨N₂,h₂⟩ := lngC_push_count P hm hk hp.pos.1 a ha
  obtain ⟨N₃,h₃⟩ := lngC_push_velocity Cf
  obtain ⟨C,_,hL⟩ := lngC_push_levels
  obtain ⟨N₄,h₄⟩ := pth_log_small C P.κ 1 hk.1
  obtain ⟨N₅,h₅⟩ := lp_absorb P.CR P.κ hk.1
  refine ⟨N₁ + N₂ + N₃ + N₄ + N₅,?_⟩
  intro E hz ht N hn hN R Z te g D ho hR H hh n t hpre
  have hn1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn0 := zero_lt_one.trans_le hn1
  have hkD := (Nat.cast_nonneg _).trans hpre.2.1
  have hDpos : 0 < sc xD N := Real.rpow_pos_of_pos hn0 _
  have hDle : sc (eH - δ) N ≤ sc xD N := by
    refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
    norm_num [eH,xD,eta]
    linarith
  obtain ⟨F,A,L,hF,hA,hbox,hfinal,htarget⟩ :=
    h₁ E hz ht N (by omega) hN R Z te g D ho hR H hh n t hpre _ ⟨hDle,le_rfl⟩
  rw [div_self hDpos.ne',mul_one] at hF
  obtain ⟨S,hS,hs⟩ := hL N hN
  have hs' : (S.card : ℝ) ≤ (N : ℝ) ^ P.κ := by
    have h := (div_le_iff₀ (Real.rpow_pos_of_pos hn0 P.κ)).mp (h₄ N (by omega))
    rw [pow_one] at h
    exact hs.trans (h.trans (mul_le_of_le_one_left (by positivity) (by norm_num)))
  obtain ⟨lists,hforest,hlists⟩ := lngC_push_forest hN P D hR.physical.beta hkD hR.k_up
    (h₅ N (by omega)) hk hm S hs' hS L hfinal
  obtain ⟨W,hW,hw,hcov⟩ := lngC_push_cover P D L hR.physical.omitted hR.launch.size θ hθ hkD
    (h₂ N (by omega) hN D hR.physical.beta hR.k_low hR.lists.partner S hs' hS L hfinal)
  have hbox' : ∀ v ∈ A, ‖v‖ ≤ (N : ℝ) ^ P.m := fun v hv =>
    (hbox v hv).trans (pow_le_pow_right₀ hn1 hp'.m)
  obtain ⟨Ex,Aux,he,ha',hb,haux,hw',hex⟩ := lngC_push_roots hN P hm D hR.physical.omitted
    hR.launch.size hR.box F W A hbox' θ D.k hkD hθ hF hw hW hA
  have hend : D.t₀ + D.tf ≤ T := by
    have he' := (lngA_ready_times ho.good.data.T_pos hN ho.te_mem ho.idx).2.2.1
    rw [ho.eq]
    change startOf _ _ + (endOf _ _ _ - startOf _ _) ≤ T
    rw [add_comm,sub_add_cancel]
    exact he'.trans (ho.te_mem.2.trans_eq ht)
  exact ⟨Ex,Aux,lists,he,ha',hb,hforest,lngC_push_trigger hN P D hR.physical H hh hpre.1
    F W Ex A Aux L lists haux hw' hex hcov hlists (h₃ N (by omega) hN P hk.1 T pad cf E.f D hR hend)
    htarget⟩

end ChaosF.Proofs
