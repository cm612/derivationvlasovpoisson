module
public import ChaosF.Section6.Proofs.CurrentWeightedFibre
public import ChaosF.Section6.Proofs.CurrentFullImpulseCost
public import ChaosF.Section6.Proofs.CurrentReceiverWeights
public import ChaosF.Section7.Proofs.SignedConditionalColour

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The weighted partial impulse bound is now an event on the original
hatted marks. Receiver weights are chosen in the first colour; all
source marks in the opposite colour remain independent. -/
theorem current_weighted_colour_event (χ : ℝ→ℝ) (hχ : RadialCutoff χ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Cw Cμ : ℝ) (hCμ : 1≤ Cμ) :
    ∃ C : ℝ,0< C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ),N₀≤ N→ F.Setup L.I.a P Bs T pad Cf cf N→ L.Ok F Λ→
      charge N≤ L.I.h→ L.I.h≤1→ charge N≤ rCur L→ rCur L≤1→
      ∀ (μ : Measure Phase) [IsProbabilityMeasure μ], μ≤ ENNReal.ofReal Cμ • RepulsiveChaos.markLaw F.E.f L.I.a→
      ∀ (adj hit : Phase→ Phase→ Prop) (fast : Phase→ Prop) (M : ℕ) (Bq W B : ℝ),
        0≤ Bq→0≤ B→
        MeasurableSet {p : Phase×Phase | adj p.1 p.2}→ MeasurableSet {p : Phase×Phase | hit p.1 p.2}→
        MeasurableSet {z | fast z}→
      ∀ (G : Set (Config N)),MeasurableSet G→
        (∀ Z∈G,∀ c : Fin N→ Bool,
          let E := currentRedEdges Z (currentRed c) adj hit fast M
          (E.card:ℝ)*Bq≤ W ∧
          (∀ u∈Icc L.I.a L.I.b,∀ y≥ rCur L,∀ X : Pos,
            ((E.filter (fun e=>‖currentMarkPath F L (Z e.1) u-X‖≤ y)).card:ℝ)*Bq≤ W*y^3+B) ∧
          ∀ e∈E,∀ u∈Icc L.I.a L.I.b,∀ u'∈Icc L.I.a L.I.b,
            ‖currentMarkPath F L (Z e.1) u-currentMarkPath F L (Z e.1) u'‖≤ Cw*logScale N^2*|u-u'|)→
        ∀ t : ℝ,1≤ t→∀ δ : ℝ≥0∞,δ≠0→δ≠⊤→
        let Θ := C*logScale N^m*(W*Real.sqrt (charge N*L.I.h)+
          Real.sqrt (t*(charge N*L.I.h^2*W*(W+B/rCur L)))+t*(charge N*L.I.h*(W+B/rCur L^2)))
        let Mcap := (N:ℝ)^2*Bq*((N:ℝ)*(2*charge N*(16/rCur L^2)*L.I.h))
        (Measure.pi fun _ : Fin N=>μ) (G∩{Z | 8*(ENNReal.ofReal Θ+ENNReal.ofReal Mcap*δ)<
          ENNReal.ofReal (currentFullImpulseCost (F:=F) L χ μ adj hit fast M Bq Z)})≤
          ENNReal.ofReal (2*Real.exp (-t))/δ := by
  obtain ⟨C,hC,m,N₀,hfibre⟩ := current_weighted_fibre χ hχ P Bs T pad Cf cf Cw Cμ hCμ
  refine ⟨C,hC,m,N₀,?_⟩
  intro F N L Λ hN hF hL hqh hh hqr hr₁ μ hprob hμ adj hit fast M Bq W B hBq hB hA hH hfast G hG hgeom t ht δ hδ hδtop Θ Mcap
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0< N by have := hF.two; omega)
  have hr : 0< rCur L := (inv_pos.mpr hNpos).trans_le hqr
  let ρ := signedColourLaw (Fin N)
  haveI : IsProbabilityMeasure ρ := by unfold ρ signedColourLaw; infer_instance
  let p := fun (c : Fin N→ Bool) i=>c i=true
  let Cost := fun Z c=>ENNReal.ofReal (currentColourCost (F:=F) L χ μ adj hit fast M Bq Z c)
  let Y := fun Z=>ENNReal.ofReal (currentFullImpulseCost (F:=F) L χ μ adj hit fast M Bq Z)
  have hCost : Measurable (Function.uncurry Cost) :=
    ENNReal.measurable_ofReal.comp (current_colour_cost_meas L χ hχ P Bs T pad Cf cf Λ hF hL hr μ adj hit fast M Bq hA hH hfast)
  have hcap (Z : Config N) (_ : Z∈G) (c : Fin N→ Bool) : Cost Z c≤ ENNReal.ofReal Mcap :=
    ENNReal.ofReal_le_ofReal (current_colour_cost_cap L χ hχ P Bs T pad Cf cf Λ hF hL hr μ adj hit fast M Bq hBq Z c)
  have havg (Z : Config N) (_ : Z∈G) : Y Z≤8*(∫⁻ c,Cost Z c ∂ρ) :=
    current_full_impulse_average L χ hχ P Bs T pad Cf cf Λ hF hL hr μ adj hit fast M Bq hBq Z
  refine signed_conditional_colour_cost μ ρ p G hG Cost hCost Y 8 (ENNReal.ofReal Θ) (ENNReal.ofReal Mcap)
    (ENNReal.ofReal (2*Real.exp (-t))) δ hδ hδtop hcap havg ?_
  intro c v
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Phase) (p c)
  by_cases hgood : ∃ w : {i // ¬p c i}→ Phase,e.symm (v,w)∈G
  swap
  · have he : {w : {i // ¬p c i}→ Phase | e.symm (v,w)∈G ∧ ENNReal.ofReal Θ< Cost (e.symm (v,w)) c}=∅ :=
      eq_empty_iff_forall_notMem.mpr fun w hw=>hgood ⟨w,hw.1⟩
    change (Measure.pi fun _ : {i // ¬p c i}=>μ) {w | e.symm (v,w)∈G ∧ ENNReal.ofReal Θ< Cost (e.symm (v,w)) c}≤_
    rw [he,measure_empty]
    exact bot_le
  obtain ⟨w₀,hw₀⟩ := hgood
  let Z₀ := e.symm (v,w₀)
  let E := currentRedEdges Z₀ (currentRed c) adj hit fast M
  let f := E.equivFin.symm
  let z := fun r : Fin E.card=>Z₀ (f r).val.1
  let w := fun _ : Fin E.card=>Bq
  have hgeom₀ := hgeom Z₀ hw₀ c
  have hW : ∑ r,w r≤ W := (current_receiver_weights E Bq (fun _=>True)).1.trans_le hgeom₀.1
  have hmass (u : ℝ) (hu : u∈Icc L.I.a L.I.b) (y : ℝ) (hy : rCur L≤ y) (X : Pos) :
      ∑ r∈Finset.univ.filter (fun r=>‖currentMarkPath F L (z r) u-X‖≤ y),w r≤ W*y^3+B := by
    exact (current_receiver_weights E Bq (fun a=>‖currentMarkPath F L (Z₀ a.1) u-X‖≤ y)).2.trans_le
      (hgeom₀.2.1 u hu y hy X)
  have hmod (r : Fin E.card) (u : ℝ) (hu : u∈Icc L.I.a L.I.b) (u' : ℝ) (hu' : u'∈Icc L.I.a L.I.b) :
      ‖currentMarkPath F L (z r) u-currentMarkPath F L (z r) u'‖≤ Cw*logScale N^2*|u-u'| :=
    hgeom₀.2.2 (f r).val (f r).property u hu u' hu'
  have H := hfibre F N L Λ hN hF hL hqh hh hqr hr₁ μ hμ E.card z w W B (fun _=>hBq) hB hW hmass hmod (p c) t ht
  refine (measure_mono ?_).trans H
  intro w' hw'
  let Z := e.symm (v,w')
  have hlocal (i : Fin N) (hi : i∈currentRed c) : Z i=Z₀ i := by
    have hp : p c i := (Finset.mem_filter.mp hi).2
    simp [Z,Z₀,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply,hp]
  have hred : currentRedEdges Z (currentRed c) adj hit fast M=E :=
    current_red_edges_local Z Z₀ (currentRed c) adj hit fast M hlocal
  have hsum (i : Fin N) (s : ℝ) :
      (∑ k,if c k=false then currentCenteredImpulse F L χ μ (Z i) (Z k) s else 0)=
        ∑ k : {i // ¬p c i},currentCenteredImpulse F L χ μ (Z i) (w' k) s := by
    rw [←sum_filter]
    have hfil : (Finset.univ.filter (fun k : Fin N=>c k=false))=
        Finset.univ.filter (fun k : Fin N=>¬p c k) := by
      ext k
      simp [p]
    rw [hfil,←Finset.sum_subtype_eq_sum_filter]
    simp only [Finset.subtype_univ]
    have heq (k : {i // ¬p c i}) : Z k.val=w' k := by
      have hp : ¬p c k.val := k.property
      simp [Z,e,MeasurableEquiv.piEquivPiSubtypeProd,Equiv.piEquivPiSubtypeProd_symm_apply,hp]
    have hf : (fun k : {i // ¬p c i}=>currentCenteredImpulse F L χ μ (Z i) (Z k.val) s)=
        fun k=>currentCenteredImpulse F L χ μ (Z i) (w' k) s :=
      funext fun k=>congrArg (fun y=>currentCenteredImpulse F L χ μ (Z i) y s) (heq k)
    rw [hf]
  have hform : currentColourCost (F:=F) L χ μ adj hit fast M Bq Z c=
      ∑ r,w r*sSup ((fun s=>‖∑ i : {i // ¬p c i},currentCenteredImpulse F L χ μ (z r) (w' i) s‖) '' Icc L.I.a L.I.b) := by
    unfold currentColourCost
    rw [hred,←current_receiver_reindex E]
    apply Finset.sum_congr rfl
    intro r _
    have hmem : (f r).val.1∈currentRed c := (mem_product.mp (mem_filter.mp (f r).property).1).1
    have hZ := hlocal _ hmem
    change Bq*sSup ((fun s=>‖∑ k,if c k=false then currentCenteredImpulse F L χ μ (Z (f r).val.1) (Z k) s else 0‖) '' Icc L.I.a L.I.b)=
      Bq*sSup ((fun s=>‖∑ i : {i // ¬p c i},currentCenteredImpulse F L χ μ (Z₀ (f r).val.1) (w' i) s‖) '' Icc L.I.a L.I.b)
    simp_rw [hsum,hZ]
  have hlt : ENNReal.ofReal Θ< ENNReal.ofReal (currentColourCost (F:=F) L χ μ adj hit fast M Bq Z c) := hw'.2
  rw [hform] at hlt
  exact lt_of_not_ge fun h=>hlt.not_ge (ENNReal.ofReal_le_ofReal h)

end ChaosF.Proofs
