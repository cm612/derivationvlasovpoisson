module
public import ChaosF.Section5.Proofs.CentralPieceAlgebra
public import ChaosF.Section5.Proofs.SpatialJetIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

@[expose] public section
namespace ChaosF.Proofs
open S5 MeasureTheory Set Filter

/-- First-slot derivative of the primitive at an arbitrary increment,
expressed at the translated mark. -/
theorem central_piece_first_shift_deriv {Q : Piece} {E : Env} {N : ℕ} {t : ℝ} {x y : Phase}
    (hF : ContDiff ℝ 3 (Q.F E N t x y)) (a : Phase) :
    fderiv ℝ (fun u : Phase=>Q.P E N t (x+bracket (scH N) u) y) a=
      Q.G E N t (x+bracket (scH N) a) y := by
  let L := ContinuousLinearMap.inl ℝ Phase Phase
  let F := Q.F E N t x y
  have he : (fun u : Phase=>Q.P E N t (x+bracket (scH N) u) y)=F ∘ L := by
    funext u; simp [F,L,Piece.F,bracket,Prod.mk_zero_zero]
  have h := (((hF.differentiable (by norm_num) (L a)).hasFDerivAt).comp a L.hasFDerivAt).fderiv
  rw [he,h]
  have hshift := central_piece_shift_deriv hF a (0:Phase)
  have hzero : y+bracket (scH N) 0=y := by simp [bracket,Prod.mk_zero_zero]
  rw [hzero] at hshift
  unfold Piece.G
  rw [hshift]
  rfl

theorem central_measurable_translate (P : Phase→Phase→ℝ) (hP : Measurable (Function.uncurry P)) (c : Phase) :
    Measurable (fun p : Phase×Phase=>P (p.1+c) p.2) := by
  have hm : Measurable (fun p : Phase×Phase=>(p.1+c,p.2)) :=
    (measurable_fst.add measurable_const).prodMk measurable_snd
  simpa only [Function.uncurry,Function.comp_def] using hP.comp hm

theorem central_measurable_section (P : Phase→Phase→ℝ) (hP : Measurable (Function.uncurry P)) (c : Phase) :
    Measurable (P c) := by
  have hm : Measurable (fun y : Phase=>(c,y)) := measurable_const.prodMk measurable_id
  simpa only [Function.uncurry,Function.comp_def] using hP.comp hm

set_option maxHeartbeats 500000 in
theorem central_piece_G_measurable {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (hP : Measurable (Function.uncurry (Q.P E N t)))
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y)) :
    Measurable (Function.uncurry (Q.G E N t)) := by
  let F := fun p : Phase×Phase=>fun u : Phase=>Q.P E N t (p.1+bracket (scH N) u) p.2
  have hFm (u : Phase) : Measurable (fun p=>F p u) := by
    exact central_measurable_translate _ hP _
  have hFd (p : Phase×Phase) : Differentiable ℝ (F p) := by
    let L := ContinuousLinearMap.inl ℝ Phase Phase
    have he : F p=Q.F E N t p.1 p.2 ∘ L := by
      funext u; simp [F,L,Piece.F,bracket,Prod.mk_zero_zero]
    rw [he]
    exact ((hF p.1 p.2).differentiable (by norm_num)).comp L.differentiable
  have hm := measurable_spatial_fderiv F hFm hFd (0:Phase)
  have he (p : Phase×Phase) : fderiv ℝ (F p) 0=Q.G E N t p.1 p.2 := by
    have hh := central_piece_first_shift_deriv (hF p.1 p.2) (0:Phase)
    simpa [F,bracket,Prod.mk_zero_zero] using hh
  simp_rw [he] at hm
  change Measurable (fun p : Phase×Phase=>Q.G E N t p.1 p.2)
  exact hm

set_option maxHeartbeats 500000 in
theorem central_piece_G_centring {Q : Piece} {E : Env} {N : ℕ} {t : ℝ}
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hP : Measurable (Function.uncurry (Q.P E N t)))
    (hPc : ∀ x,∫ y,Q.P E N t x y ∂μ=0)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y))
    (B : ℝ) (hB : 0≤B) (h_bound : ∀ x y, |Q.P E N t x y|≤B ∧ ‖Q.G E N t x y‖≤B)
    (x : Phase) :
    (∫ y,Q.G E N t x y ∂μ)=0 := by
  let F := fun y : Phase=>fun u : Phase=>Q.P E N t (x+bracket (scH N) u) y
  have hFm (u : Phase) : Measurable (fun y=>F y u) := by
    exact central_measurable_section _ hP _
  have hFc (y : Phase) : ContDiff ℝ 1 (F y) := by
    let L := ContinuousLinearMap.inl ℝ Phase Phase
    have he : F y=Q.F E N t x y ∘ L := by
      funext u; simp [F,L,Piece.F,bracket,Prod.mk_zero_zero]
    rw [he]
    exact ((hF x y).of_le (by norm_num)).comp L.contDiff
  have hFd (y u : Phase) : fderiv ℝ (F y) u=Q.G E N t (x+bracket (scH N) u) y := central_piece_first_shift_deriv (hF x y) u
  have hFB (y u : Phase) : ‖F y u‖≤B ∧ ‖fderiv ℝ (F y) u‖≤B := by
    rw [hFd]
    exact h_bound _ _
  have h := (integral_spatial_step μ F hFm hFc B hFB).2 0
  have hzero : (fun u=>∫ y,F y u ∂μ)=fun _ : Phase=>(0:ℝ) := by funext u; exact hPc _
  rw [hzero] at h
  change fderiv ℝ (Function.const Phase (0:ℝ)) 0= _ at h
  rw [fderiv_const] at h
  simp_rw [hFd] at h
  simpa [bracket,Prod.mk_zero_zero] using h.symm

end ChaosF.Proofs
