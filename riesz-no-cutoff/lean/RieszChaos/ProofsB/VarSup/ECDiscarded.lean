module

public import RieszChaos.ProofsB.VarSup.ECDiscPair
public import RieszChaos.ProofsB.VarSup.ECFree
public import RieszChaos.ProofsB.VarSup.ECForce
public import RieszChaos.ProofsB.VarSup.ECQuad
public import RieszChaos.ProofsB.VarSup.ECTransport
public import RieszChaos.ProofsB.EcVDisc

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Measurability at each fixed terminal of the discarded backward error.
The modified flow handles collision configurations without changing the law. -/
theorem varSup_ec_discarded {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) {N : ℕ} (hN : 1 ≤ N)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) T) :
    Measurable (fun p : ℝ × Config N =>
      exactCoulombBackwardErrorDisc (EcS.ecsModSetup D) T N (ecwCl t p.1) t p.2) := by
  let E := EcS.ecsModSetup D
  have ht' : t ∈ softTimeInterval T0 := ⟨ht.1.le,ht.2.trans hT⟩
  have eq : (fun p : ℝ × Config N =>
      exactCoulombBackwardErrorDisc E T N (ecwCl t p.1) t p.2) =
      fun p => exactCoulombDiscTransportTerm E T N (ecwCl t p.1) t p.2 +
        exactCoulombDiscPairingTerm E N (ecwCl t p.1) t +
        exactCoulombDiscQuadraticTerm E N (ecwCl t p.1) t p.2 :=
    funext fun p => ecv_discErr_parts D T hN (ecwCl_mem ht'.1 ht'.2 _) ht' p.2
  rw [eq]
  have htr : Measurable (fun p : ℝ × Config N =>
      exactCoulombDiscTransportTerm E T N (ecwCl t p.1) t p.2) :=
    (varSup_ec_transport D hTpos hT hN ht).sub
      ((varSup_ec_free E hTpos hT hN ht).add (varSup_ec_force E hTpos hT hN ht)).measurable
  have hpair : Measurable (fun p : ℝ × Config N =>
      exactCoulombDiscPairingTerm E N (ecwCl t p.1) t) :=
    (varSup_ec_pair_disc E hN ht'.1 ht'.2).comp measurable_fst
  exact (htr.add hpair).add (varSup_ec_quad_disc E hTpos hT hN ht)

end RieszChaos.ProofsB
