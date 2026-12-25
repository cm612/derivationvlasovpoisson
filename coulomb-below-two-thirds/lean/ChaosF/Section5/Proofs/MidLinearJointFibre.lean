module
public import ChaosF.Section5.Proofs.MidLinearGeometry

@[expose] public section
namespace ChaosF.Proofs
open S5 Finset Classical Set MeasureTheory
open scoped ENNReal

def MidLinearBad {N : ℕ} (μ : Measure Phase) (W : Phase→Phase→ℝ)
    (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ) (U ell : ℝ)
    (S : Finset (Fin N)) (c : Fin N→Bool) (J Γ B D₂ L M t : ℝ) : Set (Config N) :=
  {w | MidLinearGeometry μ W (fun x y=>‖G x y‖) C S c J Γ B D₂ w ∧
      (L≤|midColumnTotal (midLinearColumn G C S c) S c w| ∨
        2*M+t≤midColumnTotal (midPositiveColumn W C U ell S c) S c w)}

theorem mid_column_total_meas {N : ℕ} (F : Config N→Phase→ℝ) (hF : Measurable (Function.uncurry F))
    (S : Finset (Fin N)) (c : Fin N→Bool) : Measurable (midColumnTotal F S c) := by
  unfold midColumnTotal
  exact Finset.measurable_sum _ (fun j _=>hF.comp (measurable_id.prodMk (measurable_pi_apply j)))

theorem mid_linear_bad_meas {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] (W : Phase→Phase→ℝ)
    (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ) (U ell : ℝ)
    (hW : Measurable (Function.uncurry W)) (hG : Measurable (Function.uncurry G))
    (hC : Measurable (Function.uncurry C)) (S : Finset (Fin N)) (c : Fin N→Bool)
    (J Γ B D₂ L M t : ℝ) : MeasurableSet (MidLinearBad μ W G C U ell S c J Γ B D₂ L M t) := by
  exact (mid_linear_geometry_meas μ W (fun x y=>‖G x y‖) C hW hG.norm hC S c J Γ B D₂).inter
    ((measurableSet_le measurable_const (mid_column_total_meas _ (mid_linear_column_meas G C hG hC S c) S c).abs).union
      (measurableSet_le measurable_const (mid_column_total_meas _ (mid_positive_column_meas W C hW hC U ell S c) S c)))

/-- Both fibre tests on exactly the same fixed-list geometry. -/
theorem mid_linear_joint_fibre {N : ℕ} (hN : 0<N) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (W : Phase→Phase→ℝ) (G : Phase→Phase→Phase→L[ℝ]ℝ) (C : Phase→Phase→Phase×ℝ)
    (U ell Cw Cg m J Γ B D₂ L M t v lam : ℝ)
    (hU : 0≤U) (hell : 0<ell) (hCw : 0≤Cw) (hCg : 4≤Cg) (hm : 0≤m)
    (hJ : 0≤J) (hΓ : 0≤Γ) (hB : 0≤B)
    (hW : Measurable (Function.uncurry W)) (hG : Measurable (Function.uncurry G))
    (hC : Measurable (Function.uncurry C))
    (hWb : ∀ x y,0≤W x y ∧ W x y≤Cw) (hWs : ∀ x y,W x y=W y x)
    (hWr : ∀ x,∫ y,W x y ∂μ≤Cw*m/N)
    (hGb : ∀ x y,‖G x y‖≤Cg*(U/ell)*W x y) (hGc : ∀ x,∫ y,G x y ∂μ=0)
    (hM : 16*U*Cw*m/ell^2*D₂≤M)
    (hv : 0<v) (hcap : Cg*(U/ell)*J*B≤v) (hlam : 0≤lam) (hlamv : lam*v≤1)
    (S : Finset (Fin N)) (c : Fin N→Bool) :
    (Measure.pi (fun _ : Fin N=>μ)) (MidLinearBad μ W G C U ell S c J Γ B D₂ L M t)≤
      2*ENNReal.ofReal (Real.exp (2*lam^2*(Γ*D₂)-lam*L))+ENNReal.ofReal (Real.exp (-t/v)) := by
  let Geom := {w | MidLinearGeometry μ W (fun x y=>‖G x y‖) C S c J Γ B D₂ w}
  let X := midLinearColumn G C S c
  let Y := midPositiveColumn W C U ell S c
  have hGeom : MeasurableSet Geom := mid_linear_geometry_meas μ W (fun x y=>‖G x y‖) C hW hG.norm hC S c J Γ B D₂
  have hCg0 : 0≤Cg := by linarith
  have hcap' (w : Config N) (hw : w∈Geom) (j : Fin N) (hj : j∈S) (hjc : c j=false) :=
    mid_column_caps G W C U ell J B Cg hU hell hJ hB hCg0 (fun x y=>(hWb x y).1) hWs hGb S c w hw.row hw.cap j hj hjc
  have hx := mid_column_signed μ X S c Geom hGeom (mid_linear_column_meas G C hG hC S c)
    (fun w w' h y=>mid_linear_column_congr G C S c w w' h y) v (Γ*D₂) lam L hv.le hlam hlamv
    (fun w hw j hj hjc=>(hcap' w hw j hj hjc).1.trans hcap)
    (fun w hw=>mid_linear_column_moments hN μ G C hG hGc (Cg*(U/ell)*Cw) (by positivity)
      (fun x y=>(hGb x y).trans (mul_le_mul_of_nonneg_left (hWb x y).2 (by positivity)))
      S c w Γ D₂ hΓ hw.gram hw.square)
  have hy := mid_column_positive μ Y S c Geom hGeom (mid_positive_column_meas W C hW hC U ell S c)
    (fun w w' h y=>mid_positive_column_congr W C U ell S c w w' h y) v M t hv
    (fun w hw j hj hjc=>(hcap' w hw j hj hjc).2.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCg (by positivity : 0≤U/ell)) hJ) hB).trans hcap))
    (fun w hw=>by
      obtain ⟨hi,hpos,hmean⟩ := mid_positive_column_mean hN μ W C hW U ell Cw m hU hell hCw hm hWb hWr S c w D₂ hw.square
      exact ⟨hi,hpos,hmean.trans hM⟩)
  have he : MidLinearBad μ W G C U ell S c J Γ B D₂ L M t=
      {w | w∈Geom ∧ L≤|midColumnTotal X S c w|} ∪ {w | w∈Geom ∧ 2*M+t≤midColumnTotal Y S c w} := by
    ext w; simp [MidLinearBad,Geom,X,Y]; tauto
  rw [he]
  exact (measure_union_le _ _).trans (add_le_add hx hy)

end ChaosF.Proofs
