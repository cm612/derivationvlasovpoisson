module
public import RepulsiveChaos.Blocks.RescaleDefs
public import RepulsiveChaos.Stress.Rest.Removable.NominalAssembly
public import RepulsiveChaos.Stress.Rest.Removable.JumpTransition
public import RepulsiveChaos.Blocks.Scaling.Assembly
public import RepulsiveChaos.Blocks.Scaling.Score.Assembly
public import RepulsiveChaos.Infra.ProfileMin

@[expose] public section
namespace RepulsiveChaos
open scoped RepulsiveChaos.MinProfile
open MeasureTheory Set Classical
open scoped ENNReal

/-- B1/D15 extension: use a fixed nominal free-coordinate scale Tnom.
Proof: repeat the approved D15 proof with r>Tnom in jump split, k≤Tnom,
and t/Tnom≤1. It does not extend paths beyond p.T. -/
theorem nominal_removable_bound (D Delta sigma B delta' Cinput Cbump Cext : ℝ)
    (hDelta : 0 < Delta) (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1)
    (hB : 0 ≤ B) (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2)
    (hC : 0 < Cinput) (hbump : 0 ≤ Cbump) (hext : 0 ≤ Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ Tnom : ℝ, p.T ≤ Tnom → (p.k:ℝ) ≤ Tnom →
      ∀ m : ℝ → Finset (Fin n), GrowingList p m → growingExterior p a m ≤ Cext*p.k →
      ∀ b : RemovableBumps, b.Valid p Cbump →
        |signedGrowingWork p a m (nominalRemovableTest Tnom b)| ≤ C*workScale p delta' := by
  exact nominal_removable_bound_of D Delta sigma B delta' Cinput Cbump Cext hDelta hD hsigma hsigma' hB hd' hd'' hC hbump hext (StressRest.jump_transition sigma B hsigma hsigma' hB)

/-- B1: genuine physical full dynamics in dimensionless units. The score
requires a smooth time extension outside the padded window; its values on the
physical interval are exactly the rescaled log. -/
theorem block_rescaling (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ B Cscore : ℝ, 0 < B ∧ 0 < Cscore ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      ∃ p : StressParams, ∃ hN : p.N=N, p.k=blockBudget b ∧
        p.T=t*bumpW δ N/coreRadius δ N ∧ p.lam=localLambda δ N ∧
        fixedStressParams p 5 δ σ B ∧ p.T ≤ (N:ℝ)^(5/12:ℝ) ∧
      ∃ n : ℕ, ∃ a : StressPaths n, StressData p a ∧
      ∃ full : FullStress p a, full.Valid p a ∧ ExteriorOccupation p a full Cocc ∧
        (∀ u ∈ Icc 0 p.T, ∀ i : Fin p.N,
          full.paths.x u i = (coreRadius δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).1 ∧
          full.paths.v u i = (bumpW δ N)⁻¹ • (blockPath b (coreRadius δ N*u/bumpW δ N) (Fin.cast hN i)).2) ∧
        (∀ i : Fin p.N, i ∈ Set.range full.embed ↔
          (Fin.cast hN i) ∈ finalBlockSet b es t) ∧
      ∃ m : ℝ → Finset (Fin n), GrowingList p m ∧
        (∀ u ∈ Icc 0 p.T, ∀ i, i ∈ m u ↔ Fin.cast hN (full.embed i) ∈ blockActive b es (coreRadius δ N*u/bumpW δ N)) ∧
        growingExterior p a m ≤ Cext*(p.k:ℝ)*(blockH N)/(bumpW δ N) ∧
        (bumpW δ N)^2*growingImpulse p a m=blockImpulse b es t ∧
      ∃ g : ℝ × Phase → ℝ, StressScore p Cscore g ∧
        (∀ u ∈ Icc 0 p.T, ∀ z,
          g (u,z) = -((bumpW δ N)^2)⁻¹*
            Real.log (b.f (b.t₀+coreRadius δ N*u/bumpW δ N)
              (coreRadius δ N • z.1,bumpW δ N • z.2))) ∧
        (bumpW δ N)^2*signedGrowingWork p a m g=blockSigned b es t (fun u => score b.f (b.t₀+u)) := by
  exact block_rescaling_of δ σ T pad Cdata cdata Cstar Cext Cocc
    (fun δ σ T pad Cdata cdata hδ hδ' => ScoreSplit.rescaled_score_exists δ σ T pad Cdata cdata hδ hδ')
    hδ hδ' hσ hσ' hCs hext hocc

/-- B1/D16 physical absolute and signed score work. Crucial: Cext is arbitrary
and fixed BEFORE C, not the final exterior constant. Valid on first-contact
prefixes, whose exterior bound can have a larger constant. -/
theorem block_absolute_and_score (δ σ T pad Cdata cdata Cstar Cext Cocc : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hext : 0 ≤ Cext) (hocc : 0 ≤ Cocc) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar →
      RepulsiveData T pad Cdata cdata b.f →
      b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
      0 ≤ b.len → b.len ≤ blockH N →
      (∀ u ∈ Icc 0 b.len, ∀ i, ‖(blockPath b u i).1‖+‖(blockPath b u i).2‖ ≤ (N:ℝ)^3) →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        blockExterior b es t ≤ Cext*blockBudget b*blockH N →
        RegularOccupation b es t Cocc →
      let k := (blockBudget b:ℝ)
      let W := bumpW δ N
      let s := scatterS δ N
      blockImpulse b es t ≤ C*k^2*W*s ∧
      |blockSigned b es t (fun u => score b.f (b.t₀+u))| ≤
        C*(N:ℝ)^(δ/4)*(k^(3/2:ℝ)*W*s+k^2*s^2) := by
  exact block_absolute_and_score_of δ σ T pad Cdata cdata Cstar Cext Cocc
    (fun δ σ T pad Cdata cdata hδ hδ' => ScoreSplit.rescaled_score_exists δ σ T pad Cdata cdata hδ hδ')
    hδ hδ' hσ hσ' hCs hext hocc

end RepulsiveChaos
