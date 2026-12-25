module

public import ChaosF.Section7.RestartDefs
public import ChaosF.Section7.Proofs.PthWorkScales
public import ChaosF.Section6.Proofs.PairCapFast
public import ChaosF.Section3.Proofs.SparseCells

/-! # Incidence and initial relative speed on retained lists -/

@[expose] public section

namespace ChaosF.Proofs

open Set S6 S7 Classical

theorem arr_visit_incidence {N : ℕ} (F : Pred) (L : Restart N) (b : Bool)
    (Z : Config N) (S' S : Finset (Fin N)) (κ Λ z U : ℝ) (hs : S ⊆ S')
    (hc : F.Coarse (L.I.from' b) Z 20 Λ S')
    (hf : ∀ i ∈ S, ∀ j ∈ S, Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') i j →
      (F.cgraph (L.I.from' b) Z 20).Adj i j) :
    let A := (S ×ˢ S).filter fun e =>
      Fine F L b Z (ypos F L b Z) κ z (Icc L.I.b L.T') e.1 e.2 ∧
        spd F L b Z e.1 e.2 ≤ 2*U
    ∀ i, (A.filter fun e => e.1=i ∨ e.2=i).card ≤ 2 * ⌊Λ⌋₊ := by
  intro A i
  let B := A.filter fun e => e.1=i ∨ e.2=i
  by_cases hi : i ∈ S
  · let C := F.ccomp (L.I.from' b) Z 20 i
    let D := ({i} : Finset (Fin N))
    have hsub : B ⊆ (D ×ˢ C) ∪ (C ×ˢ D) := by
      intro e he
      obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
      obtain ⟨hprod,hfine,_⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp hprod
      have ha := hf e.1 h₁ e.2 h₂ hfine
      rcases heq with h | h
      · apply Finset.mem_union_left
        exact Finset.mem_product.mpr ⟨Finset.mem_singleton.mpr h,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,h ▸ ha.reachable⟩⟩
      · apply Finset.mem_union_right
        exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          h ▸ ha.symm.reachable⟩,Finset.mem_singleton.mpr h⟩
    have hC : C.card ≤ ⌊Λ⌋₊ := Nat.le_floor (hc.comp i (hs hi))
    calc
      B.card ≤ ((D ×ˢ C) ∪ (C ×ˢ D)).card := Finset.card_le_card hsub
      _ ≤ (D ×ˢ C).card + (C ×ˢ D).card := Finset.card_union_le _ _
      _ = 2 * C.card := by simp [D,Finset.card_product,two_mul]
      _ ≤ _ := Nat.mul_le_mul_left _ hC
  · have hB : B = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro e he
      obtain ⟨he,heq⟩ := Finset.mem_filter.mp he
      obtain ⟨h₁,h₂⟩ := Finset.mem_product.mp (Finset.mem_filter.mp he).1
      exact hi (heq.elim (fun h => h ▸ h₁) (fun h => h ▸ h₂))
    change B.card ≤ _
    rw [hB,Finset.card_empty]
    exact Nat.zero_le _

theorem arr_visit_speed (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (b : Bool), N₀≤N →
      F.Setup (L.I.from' b) P Bs T pad Cf cf N →
      ∀ (Z : Config N) (S' S : Finset (Fin N)) (Λ : ℝ), S ⊆ S' →
      F.Coarse (L.I.from' b) Z 20 Λ S' →
      ∀ i ∈ S, ∀ j ∈ S, spd F L b Z i j ≤ 4*logScale N^2 := by
  obtain ⟨N₀,hN₀⟩ := pth_work_scales Cf
  refine ⟨N₀,?_⟩
  intro F N L b hN h Z S' S Λ hsub hc i hi j hj
  let s := L.I.from' b
  have hwin : s ∈ paddedWindow F.E.T pad := by
    have hp := h.env.data.pad_pos
    exact ⟨by linarith [h.ok.start,h.mem.1],by linarith [h.ok.stop,h.mem.2]⟩
  have hvel := cap_rel_vel_bound s Z P Bs T pad Cf cf h i j s h.mem
  change ‖(F.E.φ s s (Z i) - F.E.φ s s (Z j)).2 -
    (F.rel s Z i j F.α).2‖ ≤ _ at hvel
  rw [h.env.flow.self s hwin, h.env.flow.self s hwin, Prod.snd_sub] at hvel
  have hbase := norm_sub_le (Z i).2 (Z j).2
  have hh := norm_sub_le ((Z i).2 - (Z j).2) (((Z i).2 - (Z j).2) - (F.rel s Z i j F.α).2)
  rw [sub_sub_cancel] at hh
  have hB : scBf N ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast (show 1 ≤ N from le_trans (by decide) h.two))
      (by norm_num [eta])
  have hRτ : 0 ≤ scRf N/scTau N := by unfold scRf scTau powScale; positivity
  have hsmall := (hN₀ N hN h.two).1
  have hL := st_logScale_one h.two
  change ‖(F.rel s Z i j F.α).2‖ ≤ _
  nlinarith [hc.speed i (hsub hi),hc.speed j (hsub hj), sq_nonneg (logScale N-1)]

end ChaosF.Proofs
