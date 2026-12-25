module

public import ChaosF.Section3.Proofs.RfDefs
public import ChaosF.Section9.Proofs.LngCShellAssemble

/-! Parameters and weighted families restricted to a time interval. -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries VisitTest sc eW)
open S9 MeasureTheory Set Classical

noncomputable def lngC_cap_par {N : ℕ} (D : Block N) (J : ℝ) : rf_Par :=
  ⟨D.ε, sc eW N, charge N / D.ε / sc eW N ^ 2, J, logScale N ^ (-(8 : ℝ))⟩

noncomputable def lngC_cap_QQ {N : ℕ} (D : Block N) (H : Entries N) (n : ℕ) (t : ℝ) (B : rf_Box) : ℝ :=
  ∫ u in (0 : ℝ)..t, ∑ i ∈ Sparse.members (before D H n) (entry D H) u,
    cp_Qp D.ε B.s B.w B.M B.σ B.σ' (fun _ => B.a) B.𝒞 B.X u (D.γ u i).1 (D.γ u i).2

def lngC_cap_Fam {N : ℕ} (P : Pm) (D : Block N) (H : Entries N) (z U : ℝ)
    (m : ℕ) (bound α β : ℝ) : Prop :=
  ∃ (k : ℕ) (τ : Fin k → VisitTest) (ω : Fin k → ℝ),
    (∀ e, 0 ≤ ω e ∧ lngC_ShellTubeOk (N := N) P z U m (τ e)) ∧
    ∑ e, ω e ≤ bound ∧
    ∀ i, i ∉ D.O → ∀ a ∈ Icc α β, ∀ b ∈ Icc a β, b ≤ entry D H i →
      shellB D H U a b i ≤
        ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc a b, lngC_ShellTubeHit P D U i (τ e) u), ω e

end ChaosF.Proofs
