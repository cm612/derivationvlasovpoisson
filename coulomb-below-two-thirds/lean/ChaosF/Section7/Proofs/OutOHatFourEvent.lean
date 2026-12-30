module
public import ChaosF.Section7.Proofs.OutOHatFourMean
public import ChaosF.Section7.Proofs.HatMatrixMaskConditional

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

noncomputable def out_o_hat_four_actual {N : ℕ} (F : Pred) (L : Restart N)
    (χ : ℝ→ℝ) (κ z B : ℝ) :=
  hatMatrixProbeTuple (d:=2) F L χ (κ*z) (fun a=>hatMatrixMask F L B (a 1) (a 0))
    (hatMatrixActualWeight N 2 (fun w=>charge N/z^2*out_o_mat_four_aux F L false w))

set_option maxHeartbeats 750000 in
theorem out_o_hat_four_event {N : ℕ} {F : Pred} (L : Restart N) (χ : ℝ→ℝ)
    (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hχ : RadialCutoff χ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) {Λ : ℝ} (hL : L.Ok F Λ)
    (hwin : arr_WindowSetup F L.I.a N pad Cf cf) (hpad : scTau N≤pad/2) (κ z B nCf Dn : ℝ)
    (hhat : IsProbabilityMeasure (F.hatLaw N L.I.a))
    (hprob : ∀ x,IsProbabilityMeasure (F.offLaw N L.I.a x))
    (hμ : IsProbabilityMeasure (curJointMarkLaw F N L.I.a)) (D : ℝ)
    (hD : 0≤D) (hnCf : 0≤nCf) (hDn : 0≤Dn)
    (hh : (curJointMarkLaw F N L.I.a).map Prod.fst≤ENNReal.ofReal D • RepulsiveChaos.markLaw F.E.f L.I.a)
    (hp : (curJointMarkLaw F N L.I.a).map (hatMatrixPhysical N)=RepulsiveChaos.markLaw F.E.f L.I.a)
    (hNear : ∀ x,∫⁻ w,ENNReal.ofReal (out_o_mat_near F L false x w)
      ∂RepulsiveChaos.markLaw F.E.f L.I.a≤ENNReal.ofReal Dn)
    (hcoarse : ∀ a p, hatMatrixTupleEvent (d:=2) F L χ (κ*z)
      (fun a=>hatMatrixMask F L B (a 1) (a 0)) a p →
      matrixCoarseWeight F N L.I.a Cf (p.1 (a 0)) (p.1 (a 1)) = 1)
    (n : ℕ) (hn : 1≤n)
    (hcond : ∀ M : Fin n→Fin 4→Fin N,Function.Injective (Function.uncurry M)→
      ∀ (Zh : Config N) (u : {i : Fin N // ¬∃ e,i=M e 1}→Pos),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>∃ e,i=M e 1)
      (Measure.pi fun i : {i : Fin N // ∃ e,i=M e 1}=>F.offLaw N L.I.a (Zh i))
      {v | ∀ b,hatMatrixTupleEvent (d:=2) F L χ (κ*z)
        (fun a=>hatMatrixMask F L B (a 1) (a 0)) (M b) (Zh,e.symm (v,u))}≤
        ENNReal.ofReal ((nCf*(κ*z/scRf N)^2)^n)) :
    let U := out_o_hat_four_actual F L χ κ z B
    let μ := curJointLaw F N L.I.a
    let m := (charge N/z^2) *
      (D*(27*(16*coarseMassK Cf cf*(8000+400*(1+Cf)))*scTau N*scRf N^2*logScale N^2)) *
      ((32*coarseMassK Cf cf+1)*charge N*scTau N^2*logScale N) *
      Dn
    ∃ G : Set (Config N×(Fin N→Pos)),MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,∀ w : (Fin 4→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ a∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w a*U a Z≤J)→
      ∑ a,w a*U a Z≤2*Real.exp 1*((N:ℝ)^4*(nCf*(κ*z/scRf N)^2*m))+2*(n:ℝ)*4*J := by
  intro U μ m
  letI := hμ
  let A := matrixCoarseWeight F N L.I.a Cf
  let Q := fun w : Fin 4→Phase=>charge N/z^2*out_o_mat_four_aux F L false w
  have hF' : F.Setup (L.I.from' false) P Bs T pad Cf cf N := hF
  obtain ⟨hQm,hQ₀,hQ'm,hQ'f⟩ := out_o_hat_four_major_facts F L false P Bs T pad Cf cf Λ hF' hL hpad (charge N/z^2) (div_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (sq_nonneg _))
  have hgeom : 0≤coarseMassK Cf cf := coarseMassK_nonneg Cf cf hF.env.data.C_pos.le
  have hτ : 0≤scTau N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hq : 0≤charge N := inv_nonneg.mpr (Nat.cast_nonneg _)
  have hlog : 0≤logScale N := zero_le_one.trans (prc_logScale_ge_one hF.two)
  have hc : 0≤charge N/z^2 := div_nonneg hq (sq_nonneg _)
  have hmean := out_o_hat_four_concrete_mean F L false P Bs T pad Cf cf Λ hF' hL hpad
    (curJointMarkLaw F N L.I.a) (ENNReal.ofReal D) hh hp (charge N/z^2) Dn hNear
  have hm : 0≤m := by unfold m; positivity [hF.env.data.C_pos]
  have hmean' : (∫⁻ w,outOHatFourMajor F L false Cf (charge N/z^2) w
      ∂(Measure.pi fun _ : Fin 4=>curJointMarkLaw F N L.I.a))≤ENNReal.ofReal m := by
    refine hmean.trans_eq ?_
    unfold m
    repeat rw [ENNReal.ofReal_mul (by positivity [hF.env.data.C_pos])]
    ac_rfl
  obtain ⟨G,hG,hp,hTest⟩ := hat_matrix_weighted_test (d:=2) L χ (κ*z) P hP Bs T pad Cf cf hχ hF hL hhat hprob
    (fun a=>hatMatrixMask F L B (a 1) (a 0))
    (fun a=>hat_matrix_mask_meas L P hP Bs T pad Cf cf B hF hL (a 1) (a 0))
    (hatMatrixActualWeight N 2 Q) hQm hQ₀ (outOHatFourMajor F L false Cf (charge N/z^2)) hQ'm hQ'f
    (fun a p h=>by
      exact out_o_hat_four_major_dom F L false hwin hL (charge N/z^2) hc _ (h.2.2.1 _) (hcoarse a p h))
    n hn _ m (by positivity) hm hmean' hcond
  refine ⟨G,hG,hp,fun p hp w hw J hJ hrow => ?_⟩
  have H := hTest p hp w hw J hJ hrow
  have e : ((↑(2 : ℕ) : ℝ) + 2) = 4 := by norm_num
  simpa only [U, out_o_hat_four_actual, Q, e, show (2 : ℕ) + 2 = 4 by decide] using H

end ChaosF.Proofs
