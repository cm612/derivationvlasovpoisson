module
public import ChaosF.Section6.Proofs.CurrentTcurBiased
public import ChaosF.Section6.Proofs.CurrentFullImpulseCost

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

/-- The actual current displacement sum over any subset of the full
coarse receiver list. Positivity permits later receiver deletions. -/
theorem current_displacement_sum {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ)
    (he : 0<F.E.ε N) (hr : 0<rCur L) (her : F.E.ε N≤rCur L/16)
    (δ : ℝ) (hδ : 0≤δ)
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w,0≤F.hatDens N L.I.a w)
    (hd : ∀ w,|F.hatDens N L.I.a w-F.E.f L.I.a w|≤δ*F.E.f L.I.a w)
    [IsProbabilityMeasure (F.hatLaw N L.I.a)] (Z : Config N)
    (adj hit : Phase→Phase→Prop) (fast : Phase→Prop) (m : ℕ) (Bq : ℝ) (hBq : 0≤Bq)
    (E : Finset (Fin N×Fin N)) (hE : E⊆currentRedEdges Z Finset.univ adj hit fast m) :
    let I := Icc L.I.a L.I.b
    let B := δ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
        (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)*(rCur L+charge N)+2*Cf*charge N
    let Y := currentFullImpulseCost (F:=F) L χ (F.hatLaw N L.I.a) adj hit fast m Bq Z
    ∑ a∈E,Bq*sSup ((fun t=>‖Tcur F L χ Z a.1 a.2 t‖) '' I)≤
      2*L.I.h*(Y+((E.card:ℝ)*Bq)*B*L.I.h) := by
  intro I B Y
  let μ := F.hatLaw N L.I.a
  let W := fun a : Fin N×Fin N=>sSup ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),
    currentCenteredImpulse F L χ μ (Z a.1) (Z k) t‖) '' I)
  have hh : 0≤L.I.h := (sub_nonneg.mpr hL.order).trans hL.len
  have hdata := current_centered_impulse_data L χ hχ P Bs T pad Cf cf Λ hF hL hr μ
  have hW (a : Fin N×Fin N) : 0≤W a := by
    have hb : BddAbove ((fun t=>‖∑ k∈Finset.univ \ ({a.1,a.2}:Finset (Fin N)),
      currentCenteredImpulse F L χ μ (Z a.1) (Z k) t‖) '' I) :=
      (isCompact_Icc.image_of_continuousOn (continuousOn_finsetSum _ (fun k _=>hdata.2.1 _ _)).norm).bddAbove
    exact (norm_nonneg _).trans (le_csSup hb ⟨L.I.a,left_mem_Icc.mpr hL.order,rfl⟩)
  have hbound (a : Fin N×Fin N) (ha : a∈E) :
      sSup ((fun t=>‖Tcur F L χ Z a.1 a.2 t‖) '' I)≤2*L.I.h*(W a+B*L.I.h) := by
    have hne : a.1≠a.2 := (mem_filter.mp (hE ha)).2.1
    apply csSup_le ((Set.nonempty_Icc.mpr hL.order).image _)
    rintro _ ⟨t,ht,rfl⟩
    exact current_tcur_biased L χ hχ P Bs T pad Cf cf Λ hF hL he hr her δ hδ hm hn hd Z a.1 a.2 hne t ht
  have hSum : ∑ a∈E,Bq*W a≤Y := by
    unfold Y currentFullImpulseCost
    exact sum_le_sum_of_subset_of_nonneg hE (fun a _ _=>mul_nonneg hBq (hW a))
  calc
    _ ≤ ∑ a∈E,Bq*(2*L.I.h*(W a+B*L.I.h)) := sum_le_sum fun a ha=>mul_le_mul_of_nonneg_left (hbound a ha) hBq
    _ = 2*L.I.h*((∑ a∈E,Bq*W a)+((E.card:ℝ)*Bq)*B*L.I.h) := by
      simp_rw [show ∀ a,Bq*(2*L.I.h*(W a+B*L.I.h))=2*L.I.h*(Bq*W a+Bq*B*L.I.h) from fun _=>by ring]
      rw [←mul_sum,sum_add_distrib,sum_const,nsmul_eq_mul]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add_left hSum _) (by positivity)

end ChaosF.Proofs
