module
public import ChaosF.Section6.Proofs.Fixed2

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped RealInnerProductSpace

/-- The vector space of smooth radial corrections supported in the
closed unit ball. In particular these corrections vanish on its boundary. -/
noncomputable def frameRadialCorrections : Submodule ℝ (Pos→Pos) where
  carrier := {D | ContDiff ℝ (⊤ : ℕ∞) D ∧
    (∃ g : ℝ→ℝ, ∀ x,D x=g ‖x‖ • x) ∧ ∀ x,1≤‖x‖→D x=0}
  zero_mem' := by
    refine ⟨contDiff_const,⟨fun _=>0,fun x=>?_⟩,fun x _=>rfl⟩
    simp
  add_mem' := by
    rintro D H ⟨hD,⟨g,hg⟩,hs⟩ ⟨hH,⟨k,hk⟩,ht⟩
    refine ⟨hD.add hH,⟨fun r=>g r+k r,fun x=>?_⟩,fun x hx=>?_⟩
    · change D x+H x=(g ‖x‖+k ‖x‖) • x
      rw [hg,hk,add_smul]
    · change D x+H x=0
      rw [hs x hx,ht x hx,add_zero]
  smul_mem' := by
    rintro c D ⟨hD,⟨g,hg⟩,hs⟩
    refine ⟨hD.const_smul c,⟨fun r=>c*g r,fun x=>?_⟩,fun x hx=>?_⟩
    · change c • D x=(c*g ‖x‖) • x
      rw [hg,smul_smul]
    · change c • D x=0
      rw [hs x hx,smul_zero]

/-- The finite moment vector: it suffices to test the Euclidean
coordinate linear forms. The output of every test is in Pos. -/
abbrev FrameMomentIndex := Σ j : Fin 8, Fin j.val→Fin 3

noncomputable def frameMomentPoly (i : FrameMomentIndex) (x : Pos) : ℝ :=
  ∏ k, inner ℝ (EuclideanSpace.basisFun (Fin 3) ℝ (i.2 k)) x

theorem frame_moment_poly_cont (i : FrameMomentIndex) : Continuous (frameMomentPoly i) :=
  continuous_finsetProd _ (fun k _=>continuous_const.inner continuous_id)

theorem frame_moment_integrable (D : Pos→Pos) (hD : Continuous D)
    (hS : ∀ x,1≤‖x‖→D x=0) (i : FrameMomentIndex) :
    Integrable (fun x=>frameMomentPoly i x • D x) := by
  apply ((frame_moment_poly_cont i).smul hD).integrable_of_hasCompactSupport
  apply HasCompactSupport.smul_left
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:Pos) 1)
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  by_contra! h
  exact hx (hS x h.le)

noncomputable def frameMoments (D : Pos→Pos) : FrameMomentIndex→Pos :=
  fun i=>∫ x,frameMomentPoly i x • D x

/-- Linearity is asserted only on the compactly supported smooth space,
where all Bochner integrals are genuine. -/
noncomputable def frameMomentMap : frameRadialCorrections →ₗ[ℝ] (FrameMomentIndex→Pos) where
  toFun D := frameMoments D
  map_add' := by
    intro D H
    funext i
    change (∫ x,frameMomentPoly i x • (D.val x+H.val x))=
      (∫ x,frameMomentPoly i x • D.val x)+(∫ x,frameMomentPoly i x • H.val x)
    simp_rw [smul_add]
    exact integral_add (frame_moment_integrable _ D.property.1.continuous D.property.2.2 i)
      (frame_moment_integrable _ H.property.1.continuous H.property.2.2 i)
  map_smul' := by
    intro c D
    funext i
    change (∫ x,frameMomentPoly i x • (c • D.val x))=
      c • (∫ x,frameMomentPoly i x • D.val x)
    simp_rw [smul_comm (frameMomentPoly i _) c]
    exact integral_smul _ _

end ChaosF.Proofs
