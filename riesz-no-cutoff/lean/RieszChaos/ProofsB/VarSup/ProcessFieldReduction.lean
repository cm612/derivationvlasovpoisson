module

public import RieszChaos.ProofsB.VarSup.ProcessFieldFamily
public import RieszChaos.ProofsB.VarSup.ProcessFieldSingle

/-! # Uniform empirical comparison from one-particle transport (TeX 648–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}

theorem varSup_field_estimate {P : VarSupExperiment hf} {φ : ProcessTest f T}
    {ψ : AdjointRepresentative P.D φ} (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (A : VarSupAdjointCurve P ψ) : VarSupFieldEstimate P ψ := by
  obtain ⟨L,hL,hH⟩ := varSup_field_family hα hα2 A
  obtain ⟨C,hC,hG⟩ := varSup_field_single A
  exact ⟨L,C,hL,hC,fun n hn => ⟨varSupFieldSweep A n,
    fun z _ t => varSup_field_endpoints A n z t,fun s hs => ⟨varSupFieldH A s,
      hH s hs,fun z _ t _ => hG n hn s hs z t⟩⟩⟩

/-- The particle-number-dependent estimates are consequences of a deterministic
family of adjoint tests with bounded derivatives. -/
theorem varSup_field_transport (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    (ψ : ∀ i, AdjointRepresentative P.D (φ i))
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (ha : ∀ i, Nonempty (VarSupAdjointCurve P (ψ i))) : VarSupStoppedField P ψ X :=
  varSup_field_cost P ψ hx fun i => varSup_field_estimate hα hα2 (ha i).some

end RieszChaos.ProofsB
