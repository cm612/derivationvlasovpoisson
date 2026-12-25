module
public import ChaosF.Section7.Proofs.HatMatrixActiveGuard
public import ChaosF.Section7.Proofs.HatTestsDisjointFine

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Keep both branches of the multiplier in one test. W2's measurable
eligibility mask checks the row only when a nonzero multiplier is possible.
All other restrictions are local measurable functions of the hatted marks. -/
def hatMatrixMask {N : ℕ} (F : Pred) (L : Restart N) (B : ℝ) (i j : Fin N) (Zh : Config N) : Prop :=
  hatRowOK F L B Zh i j ∧ scBf N/4≤spd F L false Zh i j ∧
    ‖(Zh i).2‖≤logScale N^2 ∧ ‖(Zh j).2‖≤logScale N^2

theorem hat_matrix_mask_meas {N : ℕ} {F : Pred} (L : Restart N)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf B : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ) (i j : Fin N) :
    MeasurableSet {Zh : Config N|hatMatrixMask F L B i j Zh} := by
  have hspd : Measurable (fun Zh : Config N=>spd F L false Zh i j) :=
    (xv_speed_meas L.I.a i j P Bs T pad Cf cf hF).norm
  have hv (k : Fin N) : Measurable (fun Zh : Config N=>‖(Zh k).2‖) :=
    (measurable_pi_apply k).snd.norm
  exact (hat_tests_row_mask_meas L P hP Bs T pad Cf cf hF hL i j B).inter
    ((measurableSet_le measurable_const hspd).inter
        ((measurableSet_le (hv i) measurable_const).inter
          (measurableSet_le (hv j) measurable_const)))

theorem hat_matrix_mask_of_coarse {N : ℕ} {F : Pred} (L : Restart N)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf A Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {ΛL : ℝ} (hL : L.Ok F ΛL)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hR : 0<scRf N) (hτ : 0<scTau N)
    (hf : 4*scRf N≤2*scYf N) (hy : 4*scRf N≤2*scYv N) (hu : 4*scRf N≤2*scUv N)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2) (hRbf : 16*scRf N≤scBf N)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ k,‖ξ k‖≤1)
    (S : Finset (Fin N)) (hS : F.Coarse L.I.a Zh A Λ S) (i j : Fin N) (hi : i∈S) (hj : j∈S)
    (hfast : scBf N/2≤spd F L false (shift Zh ξ) i j) :
    hatMatrixMask F L ((250000/gz 2 N)*Λ) i j Zh := by
  refine ⟨?_,(arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hfast).1,
    hS.speed i hi,hS.speed j hj⟩
  rintro ⟨η,hη,hm⟩
  exact signed_restore_probe_row_sum L Zh η P Bs T pad Cf cf A Λ hF (hF.prof.symm ▸ hP) hL
    S hS i j hi hj hexp hη hR hτ hf hy hu
    (lt_of_le_of_ne (cap_mult_unit L.I.a _ (hF.prof.symm ▸ hP) i j).1 (Ne.symm hm))

end ChaosF.Proofs
