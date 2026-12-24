module
public import ChaosF.Section6.Proofs.RestorePosition
public import ChaosF.Section6.Proofs.RestoreOffsets

@[expose] public section
namespace ChaosF.S6
open Set MeasureTheory ChaosF.Proofs
set_option backward.isDefEq.respectTransparency false

def restoreSources {N n : ℕ} (M : Fin n → Fin N × Fin N) (C : Finset (Fin n)) (e : Fin n) :
    Finset (Fin N) := ((C.erase e).image fun d => (M d).1) ∪ ((C.erase e).image fun d => (M d).2)

theorem mem_restoreSources {N n : ℕ} (M : Fin n → Fin N × Fin N) (C : Finset (Fin n))
    (e : Fin n) (k : Fin N) :
    k ∈ restoreSources M C e ↔ ∃ d ∈ C.erase e, k = (M d).1 ∨ k = (M d).2 := by
  simp only [restoreSources,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro (⟨d,hd,h⟩|⟨d,hd,h⟩)
    · exact ⟨d,hd,Or.inl h.symm⟩
    · exact ⟨d,hd,Or.inr h.symm⟩
  · rintro ⟨d,hd,h|h⟩
    · exact Or.inl ⟨d,hd,h.symm⟩
    · exact Or.inr ⟨d,hd,h.symm⟩

theorem sum_restoreSources {N n : ℕ} (M : Fin n → Fin N × Fin N) (hM : IsMatching M)
    (C : Finset (Fin n)) (e : Fin n) (w : Fin N → ℝ) :
    (∑ k ∈ restoreSources M C e, w k) = ∑ d ∈ C.erase e, (w (M d).1+w (M d).2) := by
  classical
  have h₁ : Function.Injective (fun d => (M d).1) := by
    intro a b h
    exact Sum.inl.inj (show (Sum.inl a : Fin n ⊕ Fin n) = Sum.inl b from hM h)
  have h₂ : Function.Injective (fun d => (M d).2) := by
    intro a b h
    exact Sum.inr.inj (show (Sum.inr a : Fin n ⊕ Fin n) = Sum.inr b from hM h)
  have hd : Disjoint ((C.erase e).image fun d => (M d).1) ((C.erase e).image fun d => (M d).2) := by
    refine Finset.disjoint_left.mpr ?_
    intro k hx hy
    obtain ⟨a,_,ha⟩ := Finset.mem_image.mp hx
    obtain ⟨b,_,hb⟩ := Finset.mem_image.mp hy
    have hh : (Sum.inl a : Fin n ⊕ Fin n) = Sum.inr b := hM (ha.trans hb.symm)
    cases hh
  rw [restoreSources,Finset.sum_union hd,Finset.sum_image (h₁.injOn),Finset.sum_image (h₂.injOn),
    Finset.sum_add_distrib]

noncomputable def restorePairRow {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (M : Fin n → Fin N × Fin N) (e d : Fin n) : ℝ :=
  let J := Icc F.α F.θ
  F.Bw s Zh J (M e).1 (M d).1+F.Bw s Zh J (M e).1 (M d).2+
    F.Bw s Zh J (M e).2 (M d).1+F.Bw s Zh J (M e).2 (M d).2

theorem restore_pair_position {F : Pred} {N n : ℕ} (s : ℝ) (Zh : Config N)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂) (e : Fin n)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf * scTau N) ≤ 2) (hR : 0 < scRf N) (hτ : 0 < scTau N)
    (t : ℝ) (ht : t ∈ Icc s F.θ) (x : Pos × Pos) :
    ‖(F.dz s (frozenArray Zh M ξ C₁ ω e x) (M e).1 (M e).2 t).1-
      (F.dz s (frozenArray Zh M ξ C₂ ω e x) (M e).1 (M e).2 t).1‖ ≤
      (3000*max 0 (Bs 1)+728)*scRf N * ∑ d ∈ C₂.erase e, restorePairRow (F:=F) s Zh M e d := by
  let u := glue M ξ (Function.update ω e x)
  let U := restoreSources M C₂ e
  let w (k : Fin N) := F.Bw s Zh (Icc F.α F.θ) (M e).1 k + F.Bw s Zh (Icc F.α F.θ) (M e).2 k
  have hr := restore_receiver_not_mem M hM C₂ e
  have hc (k : Fin N) (hk : k ∉ U) : freeze M C₁ e u k = freeze M C₂ e u k :=
    restore_offset_eq_of_not_mem M C₁ C₂ hC e u k fun hh => hk ((mem_restoreSources M C₂ e k).mpr hh)
  have hh := restore_predictor_relative s Zh (freeze M C₁ e u) (freeze M C₂ e u) P Bs T pad Cf cf
    h hexp (frozen_array_unit M ξ C₁ ω e x) (frozen_array_unit M ξ C₂ ω e x) (M e).1 (M e).2 U
    (restore_offset_eq_of_not_mem M C₁ C₂ hC e u _ hr.1) (restore_offset_eq_of_not_mem M C₁ C₂ hC e u _ hr.2)
    hc hR hτ t ht
  have he : (∑ k ∈ U, w k) = ∑ d ∈ C₂.erase e, restorePairRow (F:=F) s Zh M e d := by
    unfold U
    rw [sum_restoreSources M hM C₂ e w]
    apply Finset.sum_congr rfl
    intro d _
    unfold w restorePairRow
    ring
  change _ ≤ _ at hh
  exact hh.trans_eq (congrArg ((3000*max 0 (Bs 1)+728)*scRf N * ·) he)

end ChaosF.S6
