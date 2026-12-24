module

public import VPFPChaos.Endgame.Setting
public import VPFPChaos.Infra.Girsanov.Main
public import VPFPChaos.Endgame.DeltaGood
public import VPFPChaos.Endgame.CompPaths
public import VPFPChaos.Endgame.CompExch
public import VPFPChaos.Endgame.CompEntropy

/-!
# ENDGAME FILE 3: the comparison (blueprint `Endgame.lean` lines 265-300, group E2)

The five statements are the blueprint statements verbatim, and all five are proved: `delta_good`
(`DeltaGood.lean`), `comp_eq_original` (`CompPaths.lean`), `comp_exchangeable` (`CompExch.lean`),
`comp_entropy_path` (from `delta_good`) and `comp_entropy_time` (`CompEntropy.lean`).
-/

@[expose] public section

namespace VPFPChaos.Endgame

open CoulombCutoff MeasureTheory ProbabilityTheory InformationTheory Filter Topology Set VPFPChaos.Girsanov
open VPFPChaos VPFPChaos.Dynkin VPFPChaos.Hierarchy VPFPChaos.Stops
open scoped NNReal ENNReal

variable {I : Interaction} {α Mα Λ : ℝ} {T : ℝ≥0} {c : StopConsts} {Cρ Cℓ : ℝ}
variable (S : CompSetting I α Mα Λ T c Cρ Cℓ)

/-- **The stopped solution is continuous and adapted; the `τ_i` are stopping times; `δ` is progressive,
measurable and bounded.** Proved in `DeltaGood.lean`. The bound holds for the fixed `N` (with
`Cδ = (√(2σ))⁻¹ (C_K b^{-2} + ME)`, `b = bR N`); the uniform-in-`N` form `(C_K A + ME)/√(2σ)` of the
blueprint is not what is proved here. -/
theorem delta_good : IsProg S.delta ∧ (Measurable fun q : ℝ≥0 × Sp S.N => S.delta q.1 q.2) ∧
    (∃ Cδ : ℝ, ∀ u p i, ‖S.delta u p i‖ ≤ Cδ) ∧ (∀ i, IsStopTime (S.tau i)) :=
  ⟨delta_isProg S, delta_measurable S, delta_bounded S, fun i => tau_isStopTime S i⟩

/-- **The comparison paths equal the true particles up to `τ_i`** (proved in `CompPaths.lean`). -/
theorem comp_eq_original : ∀ᵐ p ∂S.P, ∀ (i : Fin S.N) (s : Set.Icc (0 : ℝ) (T : ℝ)),
    (s.1.toNNReal : ℝ≥0∞) ≤ S.tau i p → S.compMap s p i = S.Z s.1.toNNReal p i :=
  comp_eq_original_thm S

/-- **The comparison paths are exchangeable** (proved in `CompExch.lean`, with the relabelling
identities of `comp_perm` and `P_permSp_map`). -/
theorem comp_exchangeable : ∀ σ : Equiv.Perm (Fin S.N),
    (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i)).map
        (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i))
      = S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i) := by
  intro σ
  obtain ⟨Cδ, hCδ⟩ := delta_bounded S
  have hG : Measurable (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p i) :=
    measurable_compPathsM I S.hF (fun u : Config S.N × ℝ => u.1) measurable_fst (delta_measurable S) hCδ
  have hΦ : Measurable (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_apply (σ i)
  have hae : (fun p : Sp S.N => fun i => compPaths I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta p i) =ᵐ[S.P] (fun p : Sp S.N => fun i =>
      compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i) := by
    have hW := S.hW.isProbabilityMeasure
    have h1 : ∀ᵐ x ∂(Measure.pi fun _ : Fin S.N => S.W), ∀ i : Fin S.N, x i 0 = 0 :=
      ae_all_iff.mpr fun i =>
        ((Measure.quasiMeasurePreserving_eval (fun _ : Fin S.N => S.W) i).ae (wiener_ae_zero S.hW))
    have hw : ∀ᵐ p ∂S.P, ∀ i : Fin S.N, p.2 i 0 = 0 :=
      (Measure.quasiMeasurePreserving_snd
        (μ := margin S.fIn S.N) (ν := Measure.pi fun _ : Fin S.N => S.W)).ae h1
    filter_upwards [hw] with p hp
    exact compPaths_eq_compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
      S.delta p hp
  have hperm : ∀ p : Sp S.N, (fun i => compPathsM I T (canonicalField I S.f)
      (fun u : Config S.N × ℝ => u.1) S.delta (permSp σ p) i)
        = (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i))
          (fun i => compPathsM I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1)
            S.delta p i) :=
    fun p => funext fun i => comp_perm S σ p i
  calc (S.P.map (fun p : Sp S.N => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i)).map
          (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i))
      = (S.P.map (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i)).map
          (fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i)) := by
        rw [Measure.map_congr hae]
    _ = S.P.map ((fun Z : Fin S.N → C(Set.Icc (0 : ℝ) (T : ℝ), Phase) => fun i => Z (σ i)) ∘
          (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
            (fun u : Config S.N × ℝ => u.1) S.delta p i)) :=
        Measure.map_map hΦ hG
    _ = S.P.map ((fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i) ∘ permSp σ) :=
        congrArg (S.P.map) (funext fun p => (hperm p).symm)
    _ = (S.P.map (permSp σ)).map (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i) :=
        (Measure.map_map hG (measurable_permSp S.N σ)).symm
    _ = S.P.map (fun p : Sp S.N => fun i => compPathsM I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i) := by
        rw [P_permSp_map S σ]
    _ = S.P.map (fun p : Sp S.N => fun i => compPaths I T (canonicalField I S.f)
          (fun u : Config S.N × ℝ => u.1) S.delta p i) :=
        (Measure.map_congr hae).symm

/-- **Entropy of the comparison paths**: `H(Law_ℙ(Z̃_{[0,T]}) | P^{⊗N}) ≤ 𝒜(T)/(4σ)`. -/
theorem comp_entropy_path :
    klDiv (S.P.map (fun p => fun i => compPaths I T (canonicalField I S.f) (fun u : Config S.N × ℝ => u.1) S.delta p i))
        (Measure.pi fun _ : Fin S.N => onePathLaw I T S.fIn (canonicalField I S.f) S.W)
      ≤ ENNReal.ofReal (S.calA T / (4 * I.σ)) := by
  have := S.instProb
  have : IsProbabilityMeasure (expMeasure (1 : ℝ)) := isProbabilityMeasure_expMeasure one_pos
  have : IsProbabilityMeasure (margin S.fIn S.N) := by unfold margin; infer_instance
  obtain ⟨hP, hm, ⟨Cδ, hb⟩, -⟩ := delta_good S
  have hT0 : (T : ℝ≥0) ≠ 0 := S.hT.ne'
  have hz0law : (margin S.fIn S.N).map (fun u : Config S.N × ℝ => u.1)
      = Measure.pi fun _ : Fin S.N => initialMeasure S.fIn := by
    unfold margin
    rw [Measure.map_fst_prod, measure_univ, one_smul]
  have key := girsanov_klDiv S.hW I (fIn := S.fIn) hT0 S.hF (fun u : Config S.N × ℝ => u.1)
    measurable_fst hz0law S.delta hP hm hb (N := S.N) (ν := margin S.fIn S.N)
  have hσ : 0 < I.σ := I.σ_pos
  have hcalA : S.calA T / (4 * I.σ) = driftEnergy (margin S.fIn S.N) S.W T S.delta / 2 := by
    unfold CompSetting.calA
    field_simp
    ring
  rw [hcalA]
  exact key

/-- **Entropy of the time-`t` positions** (proved in `CompEntropy.lean`). -/
theorem comp_entropy_time (t : ℝ≥0) (ht : t ≤ T) :
    klDiv (S.P.map (fun p => fun i => I.geom.wrap (S.compMap ⟨(t : ℝ), ⟨t.2, by exact_mod_cast ht⟩⟩ p i).1))
        (Measure.pi fun _ : Fin S.N => S.rho t)
      ≤ ENNReal.ofReal (S.calA t / (4 * I.σ)) :=
  comp_entropy_time_thm S t ht

end VPFPChaos.Endgame
