module
public import ChaosF.Section5.Proofs.CentralDefectPieceInput
public import ChaosF.Section5.Proofs.CentralDefectMeas
public import ChaosF.Section5.Proofs.MidLinearProbScale
public import ChaosF.Section5.Proofs.VisitGramCompare

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset MeasureTheory Classical

theorem mid_piece_weight_mono {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs)
    {E : Env} {pad Cf cf t A A' : ℝ} (hE : E.Good pad Cf cf) (ht : t∈Icc 0 E.T)
    (hτpad : scTau N≤pad/2) (hA : A≤A') (x y : Phase) :
    0≤Q.I E N A t x y ∧ Q.I E N A t x y≤Q.I E N A' t x y := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  obtain ⟨hv₀,hvv,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hm : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  simpa only [Piece.I,Piece.ell,hm] using visit_weight_radius hE ht hτ.le hτpad hr hv₀ hvv hv hvτ A A' hA x y

theorem mid_linear_global_Uell {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs) :
    Q.U N/Q.ell≤2*(N:ℝ) := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hq : 0<charge N := by unfold charge; positivity
  obtain ⟨_,_,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hmax : max Q.r Q.v≤2*scTau N := max_le hQ.high (by linarith)
  have hpow' : charge N*scTau N/scRho N^2≤(N:ℝ)^(1:ℝ) := by
    unfold charge scTau scRho powScale
    rw [←Real.rpow_neg_one,←Real.rpow_natCast,←Real.rpow_mul hn.le,←Real.rpow_add hn,←Real.rpow_sub hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hpow : charge N*scTau N/scRho N^2≤(N:ℝ) := by simpa using hpow'
  calc
    _ = charge N*max Q.r Q.v/Q.ar N^2 := mid_piece_U_div_ell hN hQ
    _ ≤ 2*charge N*scTau N/scRho N^2 :=
      (div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hmax hq.le) (pow_pos hρ 2)
        (pow_le_pow_left₀ hρ.le (le_max_right _ _) 2)).trans_eq (by ring)
    _ = 2*(charge N*scTau N/scRho N^2) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hpow (by norm_num)

/-- Measurability, uniform pointwise derivative bound and exact
conditional centring, for the enlarged visit radius used by both
linear tests. -/
theorem mid_linear_piece_prepared {N : ℕ} (hN : 2≤N) {Bs : ℕ→ℝ} {Q : Piece} (hQ : Q.Ok N Bs)
    {E : Env} {pad Cf cf t A A' Cw Cg : ℝ} (hE : E.Good pad Cf cf) (ht : t∈Icc 0 E.T)
    (hτpad : scTau N≤pad/2) (hA : A≤A') (hCw : 0<Cw) (hCg : 0<Cg)
    (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hP : Measurable (Function.uncurry (Q.P E N t))) (hPc : ∀ x,∫ y,Q.P E N t x y ∂μ=0)
    (hF : ∀ x y : Phase,ContDiff ℝ 3 (Q.F E N t x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N t x y) s‖≤Cg*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A t x y))
    (hW : ∀ x y,0≤Q.I E N A' t x y ∧ Q.I E N A' t x y≤Cw) :
    Measurable (Function.uncurry (Q.G E N t)) ∧
    (∀ x,∫ y,Q.G E N t x y ∂μ=0) ∧
    ∀ x y,‖Q.G E N t x y‖≤Cg*(Q.U N/Q.ell)*Q.I E N A' t x y := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  obtain ⟨_,_,hv,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv)
  have hW0 (x y : Phase) := mid_piece_weight_mono hN hQ hE ht hτpad hA x y
  have hjet (x y : Phase) := central_piece_jet_bound (Q:=Q) (E:=E) (N:=N) (A:=A) (t:=t) (CD:=Cg) (B:=Cg)
    le_rfl hell (fun x y=>mul_nonneg hU (hW0 x y).1) (fun x y=>hF x y) x y
  have hPb (x y : Phase) : |Q.P E N t x y|≤Cg*Q.U N*Cw :=
    calc
      _ ≤ Cg*(Q.U N*Q.I E N A t x y) := (hjet x y).1
      _ ≤ Cg*(Q.U N*Cw) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((hW0 x y).2.trans (hW x y).2) hU) hCg.le
      _ = _ := by ring
  have hGb (x y : Phase) : ‖Q.G E N t x y‖≤Cg*(Q.U N/Q.ell)*Q.I E N A' t x y := by
    have h := (hjet x y).2.1
    calc _ ≤ _ := h
         _ = Cg*(Q.U N/Q.ell)*Q.I E N A t x y := by ring
         _ ≤ _ := mul_le_mul_of_nonneg_left (hW0 x y).2 (by positivity)
  let M := Cg*Q.U N*Cw+Cg*(Q.U N/Q.ell)*Cw
  have hM : 0≤M := by unfold M; positivity
  have hbound (x y : Phase) : |Q.P E N t x y|≤M ∧ ‖Q.G E N t x y‖≤M :=
    ⟨(hPb x y).trans (le_add_of_nonneg_right (by positivity)),
      ((hGb x y).trans (mul_le_mul_of_nonneg_left (hW x y).2 (by positivity))).trans (le_add_of_nonneg_left (by positivity))⟩
  exact ⟨central_piece_G_measurable hP (fun x y=>(hF x y).1),
    central_piece_G_centring μ hP hPc (fun x y=>(hF x y).1) M hM hbound,hGb⟩

end ChaosF.Proofs
