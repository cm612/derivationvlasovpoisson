module

public import ChaosF.Section7.Proofs.SignedIncrSupportedCoarseScore

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped RealInnerProductSpace NNReal

/-- At a nonzero difference, one of the two genuine fine-force
increments selects the same coarse time window and speed. -/
theorem signed_restore_work_support {F : Pred} {N : ℕ} (s : ℝ) (Zh : Config N)
    (ξ η : Fin N → Pos) (hξ : ∀ k, ‖ξ k‖ ≤ 1) (hη : ∀ k, ‖η k‖ ≤ 1)
    (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (h : F.Setup s P Bs T pad Cf cf N)
    (hP : F.P.Ok) (K : ℝ≥0) (hK : LipschitzWith K F.P.ω)
    (hexp : Real.exp (max 1 Cf*scTau N) ≤ 2)
    (hR : 0<scRf N) (hb : 0<scBf N) (hb₁ : scBf N ≤ 1)
    (hspace : 8*scRf N ≤ scBf N) (hvel : 2*Cf*scTau N ≤ scBf N/2)
    (i j : Fin N) (t : ℝ) (ht : t∈Icc s F.θ)
    (hw : scBf N/2 ≤ ‖(F.rel s Zh i j F.α).2‖)
    (D : Pos → Pos) (ρ : ℝ) (hρ : ρ ≤ scRf N/2) (hD : ∀ x, ρ<‖x‖ → D x=0)
    (q r : Pos) (hq : ‖q‖ ≤ scRf N/2) (hr : ‖r‖ ≤ scRf N/2)
    (a b : ℝ) :
    let Z := shift Zh ξ
    let W := shift Zh η
    let x := (F.dz s Z i j t).1
    let y := (F.dz s W i j t).1
    let v := F.coef s Z i j t
    let w := min 1 ‖(F.rel s Zh i j F.α).2‖
    v = F.coef s W i j t →
    a*inner ℝ (D (x+q)-D x) v-b*inner ℝ (D (y+r)-D y) v ≠ 0 →
    ‖(F.rel s Zh i j t).1‖ ≤ 7*scRf N ∧ ‖v‖ ≤ 3*Cf*w := by
  dsimp only
  intro he hd
  let x := (F.dz s (shift Zh ξ) i j t).1
  let y := (F.dz s (shift Zh η) i j t).1
  by_cases hx : D (x+q)-D x=0
  · have hy : D (y+r)-D y ≠ 0 := by
      intro hy
      apply hd
      change a*inner ℝ (D (x+q)-D x) _-b*inner ℝ (D (y+r)-D y) _=0
      simp [hx,hy]
    obtain ⟨hS,_,hV,_⟩ := signed_incr_coarse_score_on_difference s Zh η hη P Bs T pad Cf cf
      h hP K hK hexp hR hb hb₁ hspace hvel i j t ht hw D ρ hρ hD r hr hy
    exact ⟨hS,he ▸ hV⟩
  · obtain ⟨hS,_,hV,_⟩ := signed_incr_coarse_score_on_difference s Zh ξ hξ P Bs T pad Cf cf
      h hP K hK hexp hR hb hb₁ hspace hvel i j t ht hw D ρ hρ hD q hq hx
    exact ⟨hS,hV⟩

end ChaosF.S7
