module
public import ChaosF.Section7.Proofs.HatMatrixFamilyOffsets
public import ChaosF.Section7.Proofs.MatrixReferenceMeans

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical

/-- The translated visit is supported by the same coarse tube at the
hatted marks. This uses only the size of the actual gated correction,
not an unstated independence or a replacement trajectory. -/
theorem hat_matrix_coarse_dom {N : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    {Λ : ℝ} (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2)
    (hs : 2*Cf*scTau N+2*(scRf N/scTau N)≤scBf N/2) (hRbf : 16*scRf N≤scBf N)
    (Zh : Config N) (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (r : ℝ) (hr : 0<r) (hrR : 2*r≤scRf N/2)
    (i j : Fin N) (hi : ‖(Zh i).2‖≤logScale N^2) (hj : ‖(Zh j).2‖≤logScale N^2)
    (hQ : ∀ t∈Icc L.I.b L.T',F.mult L.I.a (shift Zh ξ) i j≠0→‖Qhat F L χ Zh (shift Zh ξ) i j t‖≤scRf N/2)
    (hf : hatMatrixFine F L χ Zh ξ r i j) :
    matrixCoarseWeight F N L.I.a Cf (Zh i) (Zh j)=1 := by
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hR : 0<scRf N := Real.rpow_pos_of_pos hn _
  have hb : 0<scBf N := Real.rpow_pos_of_pos hn _
  obtain ⟨hne,hfast,t,ht,hvis⟩ := hf
  have hspeed := (arr_probe_motion L.I.a Zh P Bs T pad Cf cf hF hexp hs hRbf ξ hξ i j hfast).1
  let V := if F.mult L.I.a (shift Zh ξ) i j=0 then 0 else Qhat F L χ Zh (shift Zh ξ) i j t
  have hV : ‖V‖≤scRf N/2 := by
    unfold V
    split_ifs with hm
    · rw [norm_zero]; positivity
    · exact hQ t ht hm
  have ht' : t∈Icc L.I.a F.θ := ⟨hL.order.trans ht.1,ht.2.trans hL.stop⟩
  have hvis' : ‖(F.dz L.I.a (shift Zh ξ) i j t).1+V‖≤2*r := by
    change ‖(F.dz L.I.a (shift Zh ξ) i j t).1+V‖≤1*r at hvis
    linarith
  have hcoarse := (hat_tests_time_support L.I.a Zh P Bs T pad Cf cf hF hexp ξ hξ i j t ht' V hV r hrR hvis').2
  refine matrix_coarse_weight_dom L.I.a P Bs T pad Cf cf hF hpad L.I.b L.T' ![Zh i,Zh j] ?_ hi hj
  refine ⟨trivial,hspeed,t,⟨hF.mem.1.trans ht'.1,ht'.2⟩,?_,?_,?_⟩
  · linarith [div_nonneg hR.le hb.le,ht.1]
  · linarith [div_nonneg hR.le hb.le,ht.2]
  · exact hcoarse.trans (by linarith)

end ChaosF.Proofs
