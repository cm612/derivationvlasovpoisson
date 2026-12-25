module

public import ChaosF.Section7.Proofs.SignedIncrRestoreOffsets
public import ChaosF.Section7.Proofs.SignedIncrMarkerProduct
public import ChaosF.Section7.Proofs.SignedIncrOffsets

@[expose] public section
namespace ChaosF.S7
open Set S6 ChaosF.Proofs

/-- For a signed matching the marker of the tested edge is unchanged by
a nested restoration. Restored source edges are nonadjacent to the tested
edge at the coarse marks. -/
theorem signed_restore_marker_freeze {F : Pred} {N n : ℕ}
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (L : Restart N)
    (h : F.Setup L.I.a P Bs T pad Cf cf N) (hP : F.P.Ok)
    (A : ℝ) (hA : 8 ≤ A) (Zh : Config N) (M : Fin n → Fin N × Fin N)
    (hM : IsMatching M) (hNA : NonAdj F L.I.a A Zh M)
    (e : Fin n) (C₁ C₂ : Finset (Fin n)) (hC : C₁ ⊆ C₂)
    (ξ : Fin N → Pos) (ω : Fin n → Pos × Pos) (Em : ℝ → ℝ)
    (hR : 0 < scRf N) (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2) :
    F.mark L.I.a (shift Zh (freeze M C₁ e (glue M ξ ω))) Em (M e).1 (M e).2 =
      F.mark L.I.a (shift Zh (freeze M C₂ e (glue M ξ ω))) Em (M e).1 (M e).2 := by
  classical
  let s := L.I.a
  let η₁ := freeze M C₁ e (glue M ξ ω)
  let η₂ := freeze M C₂ e (glue M ξ ω)
  let i := (M e).1
  let j := (M e).2
  let U : Finset (Fin N) := {i,j}
  have hη₁ : ∀ k, ‖η₁ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₁ ω e
  have hη₂ : ∀ k, ‖η₂ k‖ ≤ 1 := signed_incr_frozen_unit M ξ C₂ ω e
  have hz₁ : η₁ i=η₂ i := (signed_restore_freeze_ends M hM C₁ e (glue M ξ ω)).1.trans
    (signed_restore_freeze_ends M hM C₂ e (glue M ξ ω)).1.symm
  have hz₂ : η₁ j=η₂ j := (signed_restore_freeze_ends M hM C₁ e (glue M ξ ω)).2.trans
    (signed_restore_freeze_ends M hM C₂ e (glue M ξ ω)).2.symm
  have hmw (a k : Fin N) (ha : a ∈ U) (hak : a ≠ k) :
      F.mw s (shift Zh η₁) Em a k=F.mw s (shift Zh η₂) Em a k := by
    by_cases hk : k ∈ signedRestoreChanged M C₁ C₂ e
    · obtain ⟨d,hd,hd'⟩ := Finset.mem_biUnion.mp hk
      have hed : e ≠ d := (Finset.ne_of_mem_erase hd).symm
      have hn : ¬ (F.cgraph s Zh A).Adj a k := hNA e d hed a ha k hd'
      have hZero (η : Fin N → Pos) (hη : ∀ p, ‖η p‖ ≤ 1) :
          F.mw s (shift Zh η) Em a k=0 :=
        signed_incr_marker_nonadj s Zh P Bs T pad Cf cf h hP (scRf N) A rfl hR hA
          a k hak hn Em _ (fun t ht => (norm_fst_le _).trans
            (nc_shift_bound s P Bs T pad Cf cf h hexp Zh η hη a k t ht))
      rw [hZero _ hη₁,hZero _ hη₂]
    · have hk' : η₁ k=η₂ k := signed_restore_freeze_eq_off_changed M C₁ C₂ hC e (glue M ξ ω) k hk
      have ha' : a=i ∨ a=j := by simpa [U] using ha
      have he : η₁ a=η₂ a := ha'.elim (fun h => h ▸ hz₁) (fun h => h ▸ hz₂)
      simp [Pred.mw,Pred.rel,Pred.path,shift,he,hk']
  unfold Pred.mark
  refine Finset.prod_congr rfl fun k hk => ?_
  have hk' := Finset.mem_erase.mp hk
  have hi : i ≠ k := (Finset.mem_erase.mp hk'.2).1.symm
  have hj : j ≠ k := hk'.1.symm
  rw [hmw i k (by simp [U]) hi,hmw j k (by simp [U]) hj]

end ChaosF.S7
