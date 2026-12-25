module
public import ChaosF.Section7.Proofs.CurShiftKernelMean


@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The conditional source kernel means, with the actual fine-shell
charge included. -/
noncomputable def curShiftMean {N : ℕ} (L : Restart N) (Bs : ℕ→ℝ)
    (Cf cf Dh r : ℝ) (kind : Fin 4) : ℝ :=
  let Mc := |Cf| * (∫ v : Pos,Real.exp (-(cf*‖v‖)))*(4*Real.pi/3+16*Real.pi)+1
  let Mn := (max 0 (Bs 0)+4)*RepulsiveChaos.rhoBound Cf cf*(3*RepulsiveChaos.ballVol)
  let Mm := (Real.logb 2 (scTau N/scRf N)+2)*(216*(coarseMassK Cf cf+Cf*RepulsiveChaos.spatialBallConstant^2)*512^4)
  if kind=0 then charge N/r^2/((N:ℝ)-2)
  else if kind=1 then charge N/r^2*(Dh*Mc*charge N*(rCur L)^(-(1/4:ℝ)))
  else if kind=2 then charge N/r^2*(charge N*L.I.h*Mn*rCur L)
  else charge N/r*(Mm*(scTau N*scRf N^2*GG N^4))

/-- The full expectation term from the current weighted triple test. -/
noncomputable def curShiftMass {N : ℕ} (L : Restart N) (Bs : ℕ→ℝ)
    (Cf cf D Dh U r : ℝ) (kind : Fin 4) : ℝ :=
  let R := 7*scRf N
  let C := D*(202*(1+4*Real.pi/3)*24^3)*(r/scRf N)^2
  let mV := 16*Dh*coarseMassK Cf cf*(R^3+L.I.h*R^2*(U+Cf*L.I.h))
  (N:ℝ)^3*C*mV*curShiftMean L Bs Cf cf Dh r kind

end ChaosF.Proofs
