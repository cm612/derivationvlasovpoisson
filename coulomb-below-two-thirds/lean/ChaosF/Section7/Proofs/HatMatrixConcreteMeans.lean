module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section7.Proofs.HatMatrixMaskConditional
public import ChaosF.Section7.Proofs.HatMatrixLocalMajorants

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 750000
attribute [local irreducible] matrixCoarseWeight matrixTheta matrixNearPrice Step.Bker hatMatrixPhysical

/-- The actual three-label weight on the augmented law has exactly
the ordinary coarse/physical row means, up to the hatted density
factor. The cutoff and time powers are unchanged. -/
theorem hat_matrix_triple_mean {N : ℕ} (F : Pred) (L : Restart N) (back : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hpad : scTau N≤pad/2)
    (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ] (D : ℝ≥0∞)
    (hh : μ.map Prod.fst≤D • RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (hp : μ.map (hatMatrixPhysical N)=RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (c : ℝ) (hc : 0≤c) :
    let s := L.I.from' back
    (∫⁻ w,hatMatrixCoarseMajor N 1 (matrixCoarseWeight F N s Cf)
      (fun w=>c*matrixTripleAux F L back w) w ∂(Measure.pi fun _ : Fin 3=>μ))≤
      ENNReal.ofReal c * (D*ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2)) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) := by
  intro s
  let ν := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure ν := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let f := hatMatrixPhysical N
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  have H := hat_matrix_three_tree_mean μ ν D hh hp
    (fun z w=>ENNReal.ofReal (A z w)) (fun z w=>ENNReal.ofReal (B z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal _ _ hAmean hBmean
  let R := fun w : Fin 3→Phase×Pos=>ENNReal.ofReal (A (w 0).1 (w 1).1)*ENNReal.ofReal (B (f (w 0)) (f (w 2)))
  have hpairA : Measurable (fun w : Fin 3→Phase×Pos=>((w 0).1,(w 1).1)) :=
    (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
  have hpairB : Measurable (fun w : Fin 3→Phase×Pos=>(f (w 0),f (w 2))) :=
    ((hat_matrix_physical_meas N).comp (measurable_pi_apply _)).prodMk
        ((hat_matrix_physical_meas N).comp (measurable_pi_apply _))
  have hm : Measurable R := (hAm.ennreal_ofReal.comp hpairA).mul (hBm.ennreal_ofReal.comp hpairB)
  refine (lintegral_mono (g:=fun w=>ENNReal.ofReal c*R w) ?_).trans ?_
  · intro w
    unfold hatMatrixCoarseMajor hatMatrixActualWeight matrixTripleAux matrixTripleWeight
    dsimp only
    by_cases hw : ‖(f (w 0)).2‖≤logScale N^2 ∧ ‖(f (w 1)).2‖≤logScale N^2
    · rw [if_pos hw,ENNReal.ofReal_mul (hA₀ _ _),ENNReal.ofReal_mul hc]
      dsimp only [R,f,A,B,s]
      exact le_of_eq (by ac_rfl)
    · rw [if_neg hw,mul_zero,mul_zero,ENNReal.ofReal_zero]
      exact bot_le
  · rw [lintegral_const_mul _ hm]
    exact (mul_le_mul_right H _).trans_eq (by ac_rfl)

theorem hat_matrix_five_concrete_mean {N : ℕ} (F : Pred) (L : Restart N) (back third : Bool)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup (L.I.from' back) P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hpad : scTau N≤pad/2)
    (μ : Measure (Phase×Pos)) [IsProbabilityMeasure μ] (D : ℝ≥0∞)
    (hh : μ.map Prod.fst≤D • RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (hp : μ.map (hatMatrixPhysical N)=RepulsiveChaos.markLaw F.E.f (L.I.from' back))
    (c Dn : ℝ) (hc : 0≤c)
    (hNear : ∀ z,∫⁻ w,ENNReal.ofReal (matrixNearPrice L.I F.E back z w)
      ∂RepulsiveChaos.markLaw F.E.f (L.I.from' back)≤ENNReal.ofReal Dn) :
    let s := L.I.from' back
    (∫⁻ w,hatMatrixCoarseMajor N 3 (matrixCoarseWeight F N s Cf)
      (fun w=>c*matrixFiveAux F L back third w) w ∂(Measure.pi fun _ : Fin 5=>μ))≤
      ENNReal.ofReal c * (D*ENNReal.ofReal ((16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2)) *
      ENNReal.ofReal ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) *
      ENNReal.ofReal ((256*coarseMassK Cf cf+8)*logScale N*charge N)*ENNReal.ofReal Dn := by
  intro s
  let ν := RepulsiveChaos.markLaw F.E.f s
  letI : IsProbabilityMeasure ν := (dns_markLaw_facts hF.env.data.toDensData s
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩).1
  let A := matrixCoarseWeight F N s Cf
  let B := matrixTheta F N s
  let C := L.I.Bker F.E back L.I.d
  let E := matrixNearPrice L.I F.E back
  let f := hatMatrixPhysical N
  obtain ⟨hAm,hA₀,hAmean⟩ := matrix_coarse_weight_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  obtain ⟨hBm,hB₀,hBmean⟩ := matrix_theta_facts s P Bs T pad Cf cf hF hpad (μ:=ν) rfl
  obtain ⟨hCm,hC₀,_,hCmean⟩ := matrix_step_kernel_facts L back P Bs T pad Cf cf Λ hF hL hpad (μ:=ν) rfl
  have ht : L.I.InTime F.E.T := ⟨hF.ok.start.trans hL.start,hL.order,hL.suffix.trans (hL.stop.trans hF.ok.stop),hL.len⟩
  have hEm := matrix_near_price_meas L.I F.E back hF.env ht
  obtain ⟨ht₀,hth,_,_,_,_⟩ := pth_prop_time hF.two L hL.level
  have hE₀ := matrix_near_price_nonneg L.I F.E back (ht₀.trans_le hth) hL.order
  have H := hat_matrix_five_tree_mean μ ν D hh hp
    (fun z w=>ENNReal.ofReal (A z w)) (fun z w=>ENNReal.ofReal (B z w))
    (fun z w=>ENNReal.ofReal (C z w)) (fun z w=>ENNReal.ofReal (E z w))
    hAm.ennreal_ofReal hBm.ennreal_ofReal hCm.ennreal_ofReal hEm.ennreal_ofReal
    _ _ _ _ hAmean hBmean hCmean hNear third
  let R := fun w : Fin 5→Phase×Pos=>ENNReal.ofReal (A (w 0).1 (w 1).1)*ENNReal.ofReal (B (f (w 0)) (f (w 2)))*
    ENNReal.ofReal (C (f (w (if third then 2 else 0))) (f (w 3)))*ENNReal.ofReal (E (f (w 3)) (f (w 4)))
  have hpair (i j : Fin 5) : Measurable (fun w : Fin 5→Phase×Pos=>(f (w i),f (w j))) :=
    ((hat_matrix_physical_meas N).comp (measurable_pi_apply i)).prodMk ((hat_matrix_physical_meas N).comp (measurable_pi_apply j))
  have hpairA : Measurable (fun w : Fin 5→Phase×Pos=>((w 0).1,(w 1).1)) :=
    (measurable_pi_apply _).fst.prodMk (measurable_pi_apply _).fst
  have hm : Measurable R := by
    exact (((hAm.ennreal_ofReal.comp hpairA).mul
      (hBm.ennreal_ofReal.comp (hpair 0 2))).mul (hCm.ennreal_ofReal.comp (hpair (if third then 2 else 0) 3))).mul
      (hEm.ennreal_ofReal.comp (hpair 3 4))
  refine (lintegral_mono (g:=fun w=>ENNReal.ofReal c*R w) ?_).trans ?_
  · intro w
    unfold hatMatrixCoarseMajor hatMatrixActualWeight matrixFiveAux matrixFiveWeight
    dsimp only
    by_cases hw : ‖(f (w 0)).2‖≤logScale N^2 ∧ ‖(f (w 1)).2‖≤logScale N^2
    · rw [if_pos hw,ENNReal.ofReal_mul (hA₀ _ _),ENNReal.ofReal_mul hc,
        ENNReal.ofReal_mul (mul_nonneg (hB₀ _ _) (hC₀ _ _).1),ENNReal.ofReal_mul (hB₀ _ _)]
      dsimp only [R,f,A,B,C,E,s]
      exact le_of_eq (by ac_rfl)
    · rw [if_neg hw,mul_zero,mul_zero,ENNReal.ofReal_zero]
      exact bot_le
  · rw [lintegral_const_mul _ hm]
    exact (mul_le_mul_right H _).trans_eq (by ac_rfl)

end ChaosF.Proofs
