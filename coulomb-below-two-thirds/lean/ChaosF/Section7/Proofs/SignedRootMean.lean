module

public import ChaosF.Level1.Proofs.TreeMean

@[expose] public section

namespace ChaosF.S7
open MeasureTheory
open scoped ENNReal
universe u

/-- Integrating a labelled tree from its leaves keeps the root mark
restriction exact, rather than bounding its weight by its supremum. -/
theorem signed_tree_root_mean {α : Type u} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ] {m : ℕ}
    (w : α → ℝ≥0∞) (hw : Measurable w)
    (parent : Fin m → Fin (m + 1)) (hparent : ∀ u : Fin m, (parent u).val < u.val + 1)
    (θ : Fin m → α → α → ℝ≥0∞) (hθ : ∀ u, Measurable (Function.uncurry (θ u))) (ϑ : Fin m → ℝ≥0∞)
    (hmean : ∀ u z, ∫⁻ z', θ u z z' ∂μ ≤ ϑ u) :
    ∫⁻ ζ : Fin (m + 1) → α, w (ζ 0) * (∏ u : Fin m, θ u (ζ (parent u)) (ζ u.succ)) ∂(Measure.pi fun _ : Fin (m + 1) => μ) ≤
      (∫⁻ z, w z ∂μ) * ∏ u, ϑ u := by
  classical
  induction m with
  | zero =>
    simpa using ((measurePreserving_eval (fun _ : Fin 1 => μ) 0).lintegral_comp hw).le
  | succ m ih =>
    let p : Fin m → Fin (m+1) := fun i=>⟨(parent i.castSucc).val,by have h:=hparent i.castSucc; have hi:=i.isLt; simp at h; omega⟩
    let j : Fin (m+1) := ⟨(parent (Fin.last m)).val,by simpa using hparent (Fin.last m)⟩
    have hp (i : Fin m) : (p i).castSucc=parent i.castSucc := Fin.ext rfl
    have hj : j.castSucc=parent (Fin.last m) := Fin.ext rfl
    let ψ := fun ζ : Fin (m+1)→α=> w (ζ 0) * (∏ i : Fin m, θ i.castSucc (ζ (p i)) (ζ i.succ))
    let f := fun ζ : Fin (m+2)→α=> w (ζ 0) * (∏ i : Fin (m+1), θ i (ζ (parent i)) (ζ i.succ))
    have hf : Measurable f := (hw.comp (measurable_pi_apply _)).mul (Finset.measurable_prod _ (fun i _=>by
      change Measurable (Function.uncurry (θ i) ∘ fun ζ : Fin (m+2)→α => (ζ (parent i), ζ i.succ))
      exact (hθ i).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))))
    have hψ : Measurable ψ := (hw.comp (measurable_pi_apply _)).mul (Finset.measurable_prod _ (fun i _=>by
      change Measurable (Function.uncurry (θ i.castSucc) ∘ fun ζ : Fin (m+1)→α => (ζ (p i), ζ i.succ))
      exact (hθ i.castSucc).comp ((measurable_pi_apply _).prodMk (measurable_pi_apply _))))
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m+2) => α) (Fin.last (m+1))).symm
    let P := Measure.pi (fun _ : Fin (m+1) => μ)
    have hmp : MeasurePreserving e (μ.prod P) (Measure.pi fun _ : Fin (m+2)=>μ) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (m+2)=>μ) _).symm _
    have hcast (i : Fin (m+1)) (z : α) (ζ : Fin (m+1)→α) : e (z,ζ) i.castSucc=ζ i := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>α) (Fin.last (m+1)) z ζ i.castSucc=ζ i
      rw [←Fin.succAbove_last_apply,Fin.insertNth_apply_succAbove]
    have hlast (z : α) (ζ : Fin (m+1)→α) : e (z,ζ) (Fin.last (m+1))=z := by
      change Fin.insertNth (α:=fun _ : Fin (m+2)=>α) (Fin.last (m+1)) z ζ (Fin.last (m+1))=z
      exact Fin.insertNth_apply_same _ _ _
    have heq (z : α) (ζ : Fin (m+1)→α) : f (e (z,ζ))=ψ ζ*θ (Fin.last m) (ζ j) z := by
      unfold f ψ
      rw [Fin.prod_univ_castSucc,←hj,show (Fin.last m).succ = Fin.last (m+1) from rfl,hcast,hlast,show (0 : Fin (m+2)) = (0 : Fin (m+1)).castSucc from rfl,hcast,←mul_assoc]
      congr 2
      apply Finset.prod_congr rfl
      intro i _
      rw [←hp,hcast,show i.castSucc.succ=i.succ.castSucc from rfl,hcast]
    change ∫⁻ ζ,f ζ ∂(Measure.pi fun _ : Fin (m+2)=>μ) ≤ _
    rw [←hmp.lintegral_comp_emb e.measurableEmbedding f]
    change (∫⁻ y, (f ∘ e) y ∂μ.prod P) ≤ _
    rw [lintegral_prod_symm _ (hf.comp e.measurable).aemeasurable]
    calc
      _ = ∫⁻ ζ, ψ ζ * (∫⁻ z, θ (Fin.last m) (ζ j) z ∂μ) ∂P := by
        apply lintegral_congr
        intro ζ
        simp_rw [Function.comp_apply,heq]
        have hmeas : Measurable (fun z=>θ (Fin.last m) (ζ j) z) := (hθ (Fin.last m)).comp (measurable_const.prodMk measurable_id)
        exact lintegral_const_mul _ hmeas
      _ ≤ ∫⁻ ζ, ψ ζ * ϑ (Fin.last m) ∂P :=
        lintegral_mono fun ζ=>by gcongr; exact hmean _ _
      _ = (∫⁻ ζ, ψ ζ ∂P)*ϑ (Fin.last m) := lintegral_mul_const _ hψ
      _ ≤ ((∫⁻ z, w z ∂μ) * ∏ i : Fin m,ϑ i.castSucc)*ϑ (Fin.last m) := by
        gcongr
        exact ih p (fun i=>hparent i.castSucc) (fun i=>θ i.castSucc) (fun i=>hθ i.castSucc) (fun i=>ϑ i.castSucc) (fun i=>hmean i.castSucc)
      _ = _ := by rw [Fin.prod_univ_castSucc, mul_assoc]

end ChaosF.S7
