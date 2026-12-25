module
public import ChaosF.Section5.Proofs.CentralDefectGeomActual

@[expose] public section
namespace ChaosF.Proofs
open S5 MeasureTheory Set Classical Finset

theorem central_defect_prepared {N : ℕ} {χ : ℝ→ℝ} (hχ : RadialCutoff χ) {Cχ : ℝ}
    (hχc : CentralClipData (theta χ 1) (fun x => (clipPhi χ 1 x).1) Cχ)
    (Q : Piece) (I : Step N) (E : Env) (back : Bool) (M : Phase→Phase→Phase)
    (μ : Measure Phase) [IsProbabilityMeasure μ] (A CD Cw : ℝ)
    (hCD : 0<CD) (hCw : 0<Cw) (hell : 0<Q.ell) (hU : 0≤Q.U N) (hU2 : Q.U N≤2)
    (hI : ∀ x y,0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤Cw)
    (hP : Measurable (Function.uncurry (Q.P E N I.b)))
    (hPc : ∀ x,∫ y,Q.P E N I.b x y ∂μ=0)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N I.b x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N I.b x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A I.b x y))
    (hM : Measurable (Function.uncurry (centralImpulse I E back M))) :
    let d := centralImpulseD Q I E back M
    let W := Q.I E N A I.b
    let B := 4*CD
    let U := B*Q.U N
    let K := centralActualKernel χ Q I E back M
    (∀ x y,0≤d x y ∧ d x y≤1) ∧ Measurable (Function.uncurry d) ∧
    ∀ test,Measurable (fun p : Phase×Phase×Phase=>K test p.1 p.2.1 p.2.2) ∧
      (∀ x z,∫ y,K test x y z ∂μ=0) ∧
      (∀ x y z,|K test x y z|≤U*d x z*W x y) ∧
      ∀ x y z,|K test x y z|≤2*B*Cw := by
  intro d W B U K
  have hW (x y : Phase) : 0≤Q.U N*W x y := mul_nonneg hU (hI _ _).1
  have hJ := fun x y=>central_piece_jet_bound (le_rfl (a:=CD)) hell hW hF x y
  let V := fun x y=>CD*(Q.U N*W x y)
  have hV (x y : Phase) : 0≤V x y := mul_nonneg hCD.le (hW _ _)
  have hF' (x y : Phase) := (hF x y).1
  have hbounded (x y : Phase) : |Q.P E N I.b x y|≤CD*Q.U N*Cw*(1+Q.ell⁻¹) ∧
      ‖Q.G E N I.b x y‖≤CD*Q.U N*Cw*(1+Q.ell⁻¹) := by
    obtain ⟨h₀,h₁,_⟩ := hJ x y
    have hv : V x y≤CD*Q.U N*Cw := by
      calc V x y = CD*Q.U N*W x y := by unfold V; ring
           _ ≤ _ := mul_le_mul_of_nonneg_left (hI x y).2 (mul_nonneg hCD.le hU)
    have hc : 0≤CD*Q.U N*Cw*Q.ell⁻¹ := by positivity
    have hP' : |Q.P E N I.b x y|≤V x y := h₀
    have hG' : ‖Q.G E N I.b x y‖≤V x y/Q.ell := h₁
    have hh := div_le_div_of_nonneg_right hv hell.le
    simp only [div_eq_mul_inv] at hG' hh
    exact ⟨hP'.trans (hv.trans (by nlinarith only [hc])),hG'.trans (hh.trans (by nlinarith only [show 0≤CD*Q.U N*Cw by positivity]))⟩
  refine ⟨central_impulse_D_range Q I E back M,central_impulse_D_meas Q I E back M hM,?_⟩
  intro test
  have hKmeas := central_actual_kernel_meas χ Q I E back M test hM (central_signed_kernel_meas hP hF' hχ test)
  have hKcent (x z : Phase) : ∫ y,K test x y z ∂μ=0 :=
    central_signed_kernel_centring μ hP hPc hF' _ (by positivity) hbounded χ hχ test x (centralImpulse I E back M x z)
  have hKb (x y z : Phase) : |K test x y z|≤U*d x z*W x y := by
    have h := central_actual_kernel_bound χ Q I E back M test V
      (central_signed_kernel_bound hχ hχc hell V hV hF' (fun x y=>(hJ x y).1) (fun x y=>(hJ x y).2.2) test) x y z
    exact h.trans_eq (by dsimp [V,U,B,d]; ring)
  refine ⟨hKmeas,hKcent,hKb,?_⟩
  intro x y z
  have hd := central_impulse_D_range Q I E back M x z
  have hB : 0≤B := by unfold B; positivity
  have hU0 : 0≤U := mul_nonneg hB hU
  have hU' : U≤2*B := (mul_le_mul_of_nonneg_left hU2 hB).trans_eq (by ring)
  exact (hKb x y z).trans ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hU0 hd.2) (hI x y).1).trans
    (mul_le_mul hU' (hI x y).2 (hI x y).1 (by positivity)))

end ChaosF.Proofs
