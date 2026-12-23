module

public import VPFPChaos.Endgame.Assembly
public import VPFPChaos.Endgame.Block
public import VPFPChaos.Endgame.CalA
public import VPFPChaos.Endgame.OccupationPart
public import VPFPChaos.Endgame.OccShell
public import VPFPChaos.Occupation.GeneratorBound
public import VPFPChaos.Endgame.EntropyCase
public import VPFPChaos.Endgame.EntropyRange
public import VPFPChaos.Endgame.IidBound
public import VPFPChaos.Endgame.SolutionData
public import VPFPChaos.Endgame.Close
public import VPFPChaos.Limit.EquationPart
public import VPFPChaos.Stops.Total
public import VPFPChaos.Stops.ExitV
public import VPFPChaos.Stops.ExitQ
public import VPFPChaos.Stops.ExitM
public import VPFPChaos.Stops.OriginalPair
public import VPFPChaos.Stops.Repulsion
public import VPFPChaos.Stops.Angular

/-! # All the frozen statements of Part C, from the statements still open

`all_frozen_of`: `VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim`.
Everything already proved is supplied. The remaining hypotheses are exactly the open statements:

* `hR`: the exit estimate for attraction (`ExitRAttractiveStatement`, `first_approach_pair`);
* `hfwd`: `forward_part_of` (the forward part, from the entropy case);
* `hpath`: `path_bound_part` (companion note). -/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory Filter Topology Set
open VPFPChaos VPFPChaos.Stops
open scoped NNReal ENNReal

/-- **The total exit estimate** from the exit estimates `V, Q, M` (proved) and the one for attraction. -/
theorem exit_total_all {I : Interaction} (hR : ExitRAttractiveStatement I) :
    ExitTotalStatement I :=
  exit_total_of (fun l0 C0 α Mα Λ hα => exit_V l0 C0 α Mα Λ hα) (fun l0 C0 => exit_Q l0 C0)
    (fun l0 C0 α Mα Λ hα => exit_M l0 C0 α Mα Λ hα) hR

/-- **The good stop** (`stop_exists`), from the exit estimate for attraction. -/
theorem stop_exists_all {I : Interaction} (hR : ExitRAttractiveStatement I)
    (α Mα Λ : ℝ) (hα : 0 < α) : StopExistsStatement I α Mα Λ :=
  stop_exists_of (exit_total_all hR) angular_holds α Mα Λ hα

/-- **The i.i.d. bound** (`iid_bound_part`) from the exit estimate for attraction. -/
theorem iid_bound_all {I : Interaction} (hR : ExitRAttractiveStatement I)
    (α Mα Λ : ℝ) (hα : 0 < α) : IidBoundStatement I α Mα Λ :=
  iid_bound_part_of I α Mα Λ hα (stop_exists_all hR α Mα Λ hα)
    (fun T c Cρ Cℓ => labels_bound I α Mα Λ T c Cρ Cℓ)
    (fun T c Cρ Cℓ => comp_block_tv_of I α Mα Λ T c Cρ Cℓ (calA_bound I α Mα Λ T c Cρ Cℓ))
    (fun _ _ _ _ => switch_cost)

/-- For the repulsive sign nothing is left open in the exit estimate. -/
theorem exitRAttractive_of_repulsive {I : Interaction} (hε : I.ε = 1) : ExitRAttractiveStatement I := by
  intro h
  rw [hε] at h
  norm_num at h

/-- **The repulsive bound for independent data** (paper, repulsive case): the frozen claim, without open hypotheses. -/
theorem repulsive_iid_bound : RepulsiveIIDBoundClaim := by
  intro I α Mα Λ hα hε
  obtain ⟨T0, hT0, hh⟩ := iid_bound_all (exitRAttractive_of_repulsive hε) α Mα Λ hα
  obtain ⟨C, hC, hall⟩ := hh T0 hT0 le_rfl
  exact ⟨T0, C, hT0, hC, fun fIn hfIn => (hall fIn hfIn).2 hε⟩

/-- **All the frozen statements of Part C**, from the three open statements `hR`, `hfwd`, `hpath`. -/
theorem all_frozen_of (hR : ∀ I : Interaction, ExitRAttractiveStatement I)
    (hfwd : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → EntropyCaseStatement I α Mα Λ →
      ForwardStatement I α Mα Λ)
    (hpath : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → PathBoundStatement I α Mα Λ) :
    VPFPMainStatement ∧ RepulsionNoExplosionPart ∧ RepulsiveIIDBoundClaim ∧ OccupationClaim := by
  have hiid : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → IidBoundStatement I α Mα Λ :=
    fun I α Mα Λ hα => iid_bound_all (hR I) α Mα Λ hα
  have hent : ∀ (I : Interaction) (α Mα Λ : ℝ), 0 < α → EntropyCaseStatement I α Mα Λ :=
    fun I α Mα Λ hα => entropy_case_part_of I α Mα Λ (hiid I α Mα Λ hα)
  refine ⟨?_, Stops.repulsion_no_explosion, repulsive_iid_bound, ?_⟩
  · refine main_statement_of ?_ hiid hent ?_ ?_
    · intro I α Mα Λ hα
      obtain ⟨T0, h0, -, h⟩ := limit_equation_part I α Mα Λ hα
      exact ⟨T0, h0, h⟩
    · exact fun I α Mα Λ hα => empirical_part_of I α Mα Λ (hiid I α Mα Λ hα)
    · exact fun I α Mα Λ hα => hfwd I α Mα Λ hα (hent I α Mα Λ hα)
  · refine occupation_claim_of hpath ?_ ?_
    · exact fun I α Mα Λ hα => occupation_part_of (stop_exists_all (hR I) α Mα Λ hα)
        (occ_pair_of (fun T c hc => occ_shell occStar_holds T c hc))
    · exact fun I α Mα Λ hα => entropy_range_part_of I α Mα Λ (hpath I α Mα Λ hα)

end VPFPChaos.Endgame
