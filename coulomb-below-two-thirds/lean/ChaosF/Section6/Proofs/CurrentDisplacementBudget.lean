module
public import ChaosF.Section6.Proofs.CurrentDisplacementSum
public import ChaosF.Section6.Proofs.CurrentImpulseScales

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset ChaosF.S6 ChaosF.S7 Classical

/-- The full weighted current shift budget on the good coarse event.
Each directed pair keeps its own leave-two correction; no new
independence is invoked in this deterministic step. -/
theorem current_displacement_budget {F : Pred} {N : ℕ} (L : Restart N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf Λ : ℝ)
    (hF : F.Setup L.I.a P Bs T pad Cf cf N) (hL : L.Ok F Λ) (hInner : L.InnerL)
    (hrEq : rCur L=curSigR N) (he : 0<F.E.ε N) (hr : 0<rCur L) (her : F.E.ε N≤rCur L/16)
    (δ Cδ : ℝ) (hδ : 0≤δ) (hCδ : 0≤Cδ) (hδR : δ≤Cδ*scRf N)
    (hm : Measurable (F.hatDens N L.I.a)) (hn : ∀ w,0≤F.hatDens N L.I.a w)
    (hd : ∀ w,|F.hatDens N L.I.a w-F.E.f L.I.a w|≤δ*F.E.f L.I.a w)
    [IsProbabilityMeasure (F.hatLaw N L.I.a)] (Z : Config N)
    (adj hit : Phase→Phase→Prop) (fast : Phase→Prop) (m : ℕ)
    (C : ℝ) (hC : 0≤C) (j : ℕ)
    (hY : currentFullImpulseCost (F:=F) L χ (F.hatLaw N L.I.a) adj hit fast m (charge N/scRf N^2) Z≤
      C*logScale N^j*((N:ℝ)*L.I.h*charge N/rCur L))
    (hcard : ((currentRedEdges Z Finset.univ adj hit fast m).card:ℝ)*(charge N/scRf N^2)≤
      C*logScale N^j*((N:ℝ)*L.I.h)) :
    let D := Cδ*(RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1)+
      (3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf)+2*Cf
    ∀ E⊆currentRedEdges Z Finset.univ adj hit fast m,
    ∑ a∈E,(charge N/scRf N^2)*sSup ((fun t=>‖Tcur F L χ Z a.1 a.2 t‖) '' Icc L.I.a L.I.b)≤
      2*C*(1+3*D)*logScale N^j*((N:ℝ)*L.I.h^2*charge N/rCur L) := by
  intro D E hE
  let h := L.I.h
  let r := rCur L
  let q := charge N
  let R := scRf N
  let Bq := q/R^2
  let A := RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)+1
  let K := 3*RepulsiveChaos.ballVol*RepulsiveChaos.rhoBound Cf cf+2*Cf
  let B := δ*A+K*(r+q)+2*Cf*q
  have hCf := hF.env.data.C_pos.le
  have hL1 := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hLog : 0≤logScale N := zero_le_one.trans hL1
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hh : 0≤h := (sub_nonneg.mpr hL.order).trans hL.len
  have hq : 0≤q := inv_nonneg.mpr hNpos.le
  have hR : 0<R := Real.rpow_pos_of_pos hNpos _
  have hBq : 0≤Bq := by unfold Bq; positivity
  have hρ := RepulsiveChaos.rhoBound_nonneg (Cd:=Cf) (cd:=cf) hCf
  have hvol := RepulsiveChaos.ballVol_nonneg
  have hA : 0≤A := by unfold A; positivity
  have hK : 0≤K := by unfold K; positivity
  have hB : 0≤B := by unfold B; positivity
  have hD : 0≤D := by unfold D; positivity
  have hbias : B≤D*(R+r+q) := by
    have H := mul_le_mul_of_nonneg_right hδR hA
    change δ*A+K*(r+q)+2*Cf*q≤(Cδ*A+K+2*Cf)*(R+r+q)
    nlinarith only [H,mul_nonneg (mul_nonneg hCδ hA) (add_nonneg hr.le hq),
      mul_nonneg hK hR.le,mul_nonneg (show 0≤2*Cf by positivity) (add_nonneg hR.le hr.le)]
  have hs := (current_impulse_scales N hF.two).1
  rw [←hInner.1,←hrEq] at hs
  have hB' : B*h≤3*D*(q/r) := by
    calc
      _ ≤ D*(R+r+q)*h := mul_le_mul_of_nonneg_right hbias hh
      _ = D*(h*(R+r+q)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left hs hD).trans_eq (by ring)
  have hcard' : (E.card:ℝ)*Bq≤C*logScale N^j*((N:ℝ)*h) :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hE) hBq).trans hcard
  have H := current_displacement_sum L χ hχ P Bs T pad Cf cf Λ hF hL he hr her δ hδ hm hn hd Z adj hit fast m Bq hBq E hE
  refine H.trans ?_
  have H1 := mul_le_mul hcard' hB' (by positivity : 0≤B*h) (mul_nonneg (mul_nonneg hC (pow_nonneg hLog _)) (by positivity))
  have H2 := mul_le_mul_of_nonneg_left (add_le_add hY H1) (show 0≤2*h by positivity)
  change 2*h*(currentFullImpulseCost (F:=F) L χ (F.hatLaw N L.I.a) adj hit fast m Bq Z+((E.card:ℝ)*Bq)*B*h)≤_
  exact (by convert H2 using 1 <;> ring)

end ChaosF.Proofs
