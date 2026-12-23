module

public import VPFPChaos.Endgame.Thin
public import VPFPChaos.Infra.Entropy.Gibbs

/-! Transfer the thinned exponential moment from the product position law
to the comparison law, at the cost of its time-marginal relative entropy. -/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory InformationTheory
open VPFPChaos.Hierarchy (Dd)

open scoped ENNReal

/-- Setting-independent likelihood transfer (ENDGAME E4). The bound `E`
is instantiated by the comparison drift energy divided by `4σ`.
The constants only depend on the reference parameters. -/
theorem likelihood_transfer (I : Interaction) (Cρ CA q : ℝ)
    (hCA : 0 < CA) (hq : 0 < q) (hq4 : q ≤ min (1 / 4) (1 / (4 * CA ^ 2))) :
    ∃ (C : ℝ) (N0 : ℕ), ∀ (N : ℕ), N0 ≤ N →
      ∀ (ρ : Measure Pos) [IsProbabilityMeasure ρ], PosLaw I.geom ρ Cρ →
      ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (X : Ω → (Fin N → Pos)), Measurable X →
        ∀ E : ℝ, 0 ≤ E →
          klDiv (P.map X) (Measure.pi fun _ : Fin N => ρ) ≤ ENNReal.ofReal E →
          ∫ p, Vfun I N (Dd N) q CA ρ (X p) ∂P ≤ E + C / Dd N := by
  obtain ⟨C,N0,hthin⟩ := thin_exp_bound I Cρ CA hCA q hq hq4
  refine ⟨C,N0,fun N hN ρ _ hρ Ω _ P _ X hX E hE hEnt => ?_⟩
  let μ := P.map X
  let ν := Measure.pi fun _ : Fin N => ρ
  have : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hX.aemeasurable).2 inferInstance
  obtain ⟨hV,hb⟩ := Vfun_bounded I N (Dd N) q CA hq.le ρ
  have hfin : klDiv μ ν ≠ ⊤ := (hEnt.trans_lt ENNReal.ofReal_lt_top).ne
  have hg := gibbs_le (μ := μ) (ν := ν) hV
    (fun x => by rw [abs_of_nonneg (hb x).1]; exact (hb x).2) hfin
  have hR : (klDiv μ ν).toReal ≤ E := by
    calc
      _ ≤ (ENNReal.ofReal E).toReal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hEnt
      _ = E := ENNReal.toReal_ofReal hE
  change (∫ p, Vfun I N (Dd N) q CA ρ (X p) ∂P) ≤ _
  rw [← integral_map hX.aemeasurable hV.aestronglyMeasurable]
  exact hg.trans (add_le_add hR (hthin N hN ρ hρ))

end VPFPChaos
