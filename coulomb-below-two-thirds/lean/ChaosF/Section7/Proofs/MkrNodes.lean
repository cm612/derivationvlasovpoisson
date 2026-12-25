module

public import ChaosF.Section7.Proofs.MkrCase

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S6

/-- **Outer markers** (statement of `marker_outer` in `RestartNodes`), from `marker_case`: the three `MarkCase` instances `outerSuffix`, `outerStep`, `outerStart`. -/
theorem marker_outer_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (H : S7.MkrCaseInputs P Bs T pad Cf cf hP) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ sch1 N → ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := F.PiC A m₁ a Z
        |Pj (outMark P N a) (Icc b₁ F.θ) - Pj (outMark P N b₁) (Icc b₁ F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sch1 N) ∧
        |Pj (outMark P N a) (Icc a F.θ) - Pj (fun _ => 0) (Icc a F.θ)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scTau N) := by
  obtain ⟨A₀, hA₀, hcase⟩ := S7.marker_case_proof P Bs T pad Cf cf hP H
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  obtain ⟨m₀, hm⟩ := hcase A hA
  refine ⟨m₀, fun m₁ hm₁ a₀ ha₀ => ?_⟩
  obtain ⟨c, hc, N₀, hb⟩ := hm m₁ hm₁ (a₀ + 3) (by linarith)
  refine ⟨c, hc, max N₀ 1, fun F N a hN hF b₁ hb₁ hb₁a => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hb₁' : a ≤ b₁ ∧ b₁ ≤ F.θ := hb₁
  obtain ⟨G₁, hG₁, h₁⟩ := hb F N a hN0 hF (outMark P N a) (outMark P N b₁) b₁ F.θ (scTau N) (hMark N) (sch1 N / hMark N) (sch1 N)
    (S7.MarkCase.outerSuffix b₁ hb₁'.1 hb₁'.2 hb₁a)
  obtain ⟨G₂, hG₂, h₂⟩ := hb F N a hN0 hF (outMark P N a) (fun _ => 0) a b₁ (sch1 N) (hMark N) 1 (sch1 N)
    (S7.MarkCase.outerStep b₁ hb₁'.1 hb₁'.2 hb₁a)
  obtain ⟨G₃, hG₃, h₃⟩ := hb F N a hN0 hF (outMark P N a) (fun _ => 0) a F.θ (scTau N) (hMark N) 1 (scTau N)
    S7.MarkCase.outerStart
  refine ⟨G₁ ∩ G₂ ∩ G₃, ?_, fun Z hZ => ⟨h₁ Z hZ.1.1, h₂ Z hZ.1.2, h₃ Z hZ.2⟩⟩
  refine ⟨(hG₁.1.inter hG₂.1).inter hG₃.1, ?_⟩
  rw [compl_inter, compl_inter]
  refine (measure_union_le _ _).trans ?_
  refine (add_le_add (measure_union_le _ _) le_rfl).trans ?_
  have hab := ChaosF.Proofs.initial_confidence_absorb N hN1 a₀ 3 (by norm_num)
  have hX : 0 ≤ Real.exp (-(a₀ + 3) * likelihoodScale N) := Real.exp_nonneg _
  have hs : ENNReal.ofReal 3 * ENNReal.ofReal (Real.exp (-(a₀ + 3) * likelihoodScale N)) =
      ENNReal.ofReal (Real.exp (-(a₀ + 3) * likelihoodScale N)) + ENNReal.ofReal (Real.exp (-(a₀ + 3) * likelihoodScale N)) +
        ENNReal.ofReal (Real.exp (-(a₀ + 3) * likelihoodScale N)) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hX hX,
      ← ENNReal.ofReal_add (by positivity) hX]
    congr 1
    ring
  calc _ ≤ ENNReal.ofReal (1 * Real.exp (-(a₀ + 3) * likelihoodScale N)) + ENNReal.ofReal (1 * Real.exp (-(a₀ + 3) * likelihoodScale N)) +
          ENNReal.ofReal (1 * Real.exp (-(a₀ + 3) * likelihoodScale N)) := by
          gcongr
          · exact hG₁.2
          · exact hG₂.2
          · exact hG₃.2
    _ = ENNReal.ofReal 3 * ENNReal.ofReal (Real.exp (-(a₀ + 3) * likelihoodScale N)) := by
          rw [hs]; simp only [one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a₀ * likelihoodScale N)) := hab
    _ = ENNReal.ofReal (1 * Real.exp (-a₀ * likelihoodScale N)) := by rw [one_mul]

/-- **Inner markers** (statement of `marker_inner` in `RestartNodes`), from `marker_case`: the `MarkCase` instances `innerSuffix` and `innerStep`. -/
theorem marker_inner_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) (H : S7.MkrCaseInputs P Bs T pad Cf cf hP) :
    ∃ A₀ : ℝ, 20 ≤ A₀ ∧ ∀ A ≥ A₀, ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a₀ : ℝ, 0 < a₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (a : ℝ), N₀ ≤ N → F.Setup a P Bs T pad Cf cf N →
      ∀ a' ∈ Icc F.α a, a - a' ≤ scH N → ∀ b₁ ∈ Icc a F.θ, b₁ - a ≤ scH N → ∀ T' ∈ Icc b₁ F.θ, T' - a ≤ sch1 N → ∀ Ea : ℝ → ℝ, (Ea = inMark a' a ∨ Ea = fun _ => 0) →
        ∃ G : Set (Config N), SampleGood a₀ 1 (productLaw F.E.f a N) G ∧ ∀ Z ∈ G, let Pj := F.PiC A m₁ a Z
          |Pj Ea (Icc b₁ T') - Pj (inMark a b₁) (Icc b₁ T')| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) ∧
          |Pj Ea (Icc a b₁) - Pj (fun _ => 0) (Icc a b₁)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  obtain ⟨A₀, hA₀, hcase⟩ := S7.marker_case_proof P Bs T pad Cf cf hP H
  refine ⟨A₀, hA₀, fun A hA => ?_⟩
  obtain ⟨m₀, hm⟩ := hcase A hA
  refine ⟨m₀, fun m₁ hm₁ a₀ ha₀ => ?_⟩
  obtain ⟨c, hc, N₀, hb⟩ := hm m₁ hm₁ (a₀ + 2) (by linarith)
  refine ⟨c, hc, max N₀ 1, fun F N a hN hF a' ha' haa' b₁ hb₁ hb₁a T' hT' hT'a Ea hEa => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hb₁' : a ≤ b₁ ∧ b₁ ≤ F.θ := hb₁
  have hT'' : b₁ ≤ T' ∧ T' ≤ F.θ := hT'
  obtain ⟨G₁, hG₁, h₁⟩ := hb F N a hN0 hF Ea (inMark a b₁) b₁ T' (sch1 N) (scH N) 1 (scH N)
    (S7.MarkCase.innerSuffix a' b₁ T' Ea ha' haa' hb₁'.1 hb₁a hT''.1 hT''.2 hT'a hEa)
  obtain ⟨G₂, hG₂, h₂⟩ := hb F N a hN0 hF Ea (fun _ => 0) a b₁ (scH N) (scH N) 1 (scH N)
    (S7.MarkCase.innerStep a' b₁ Ea ha' haa' hb₁'.1 hb₁'.2 hb₁a hEa)
  refine ⟨G₁ ∩ G₂, ?_, fun Z hZ => ⟨h₁ Z hZ.1, h₂ Z hZ.2⟩⟩
  refine ⟨hG₁.1.inter hG₂.1, ?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ?_
  have hab := ChaosF.Proofs.initial_confidence_absorb N hN1 a₀ 2 (by norm_num)
  have hX : 0 ≤ Real.exp (-(a₀ + 2) * likelihoodScale N) := Real.exp_nonneg _
  have hs : ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) =
      ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) + ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) := by
    rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hX hX]
    congr 1
    ring
  calc _ ≤ ENNReal.ofReal (1 * Real.exp (-(a₀ + 2) * likelihoodScale N)) + ENNReal.ofReal (1 * Real.exp (-(a₀ + 2) * likelihoodScale N)) := by
          gcongr
          · exact hG₁.2
          · exact hG₂.2
    _ = ENNReal.ofReal 2 * ENNReal.ofReal (Real.exp (-(a₀ + 2) * likelihoodScale N)) := by
          rw [hs]; simp only [one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-a₀ * likelihoodScale N)) := hab
    _ = ENNReal.ofReal (1 * Real.exp (-a₀ * likelihoodScale N)) := by rw [one_mul]

end S6

end ChaosF
