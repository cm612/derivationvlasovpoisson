module

public import ChaosF.Section9.Proofs.LngCLateSources
public import ChaosF.Section9.Proofs.LngCPartners
public import ChaosF.Section9.Proofs.LngCLongTargets
public import ChaosF.Section9.Proofs.LngCLongModerate
public import ChaosF.Section9.Proofs.LngCLongPush
public import ChaosF.Section9.Proofs.LngBLongCompare
public import ChaosF.Section9.Proofs.LngCLongConclusion
public import ChaosF.Section9.Proofs.LngBLongInherited
public import ChaosF.Section3.WorkBounds
public import ChaosF.Section9.Proofs.LngBLongScore
public import ChaosF.Section9.Proofs.LngBLongExterior
public import ChaosF.Section9.Proofs.LngAReadyTested
public import ChaosF.Section9.Proofs.LngALaunchTests
public import ChaosF.Section9.Proofs.LngAForest
public import ChaosF.Section9.Proofs.LngAPairs
public import ChaosF.Section9.Proofs.LngBOccupation
public import ChaosF.Section9.Proofs.LngBRegular
public import ChaosF.Section9.Proofs.LngBStrong
public import ChaosF.Section3.Proofs.RegSystemVirial
public import ChaosF.Section9.Proofs.LngAVisits
public import ChaosF.Section9.Proofs.LngAForceTests
public import ChaosF.Section9.Proofs.LngAExists
public import ChaosF.Section9.Proofs.TubeCounts
public import ChaosF.Section9.Proofs.WitnessCount
public import ChaosF.Level0.Proofs.DisjointWitness
public import ChaosF.Section9.Proofs.WeightedSampling
public import ChaosF.Section9.Proofs.LongParams
public import ChaosF.Section9.LongDefs
public import ChaosF.Section4.StepNodes
public import ChaosF.Section9.Proofs.MacB

/-! # Part F, Section 9.1: the signed work on several consecutive blocks (L9912-11178), statements

Order: exponents and parameters; probability (`witness_count` is the abstract form of all "simultaneous over the lists" arguments); the history of entries on the long interval and its deterministic bounds; regular partners; the
contributions of the growing set; the count of the targets of a given impulse (`long_targets`), from which the entries (`long_push`, `long_count`) and the moderate impulses (`long_moderate`) follow; closing of the provisional
stop (`long_conclusion`); the signed work (`long_score`) and the comparison with the blocks (`long_compare`).  `macro_score` in `Section4/Frame.lean` is the assembly.
The parameters `P : Pm` are chosen as follows: a degree `m`, a small loss `κ` and the slab exponents are fixed by the deterministic statements (`P.Big m₁ κ₀ 𝒵₀`); then the tests hold with some `C, m₀, mc, γ`, where `m₀, γ` do not
depend on `CR` (so that `C_*` in `k = ⌈C_* p⌉` can be chosen after `γ` and the constant of the omitted set).
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S9

open S3 (sc eH eW Block Entries VisitTest ref live)

/-! ## Exponents and parameters -/

/-- The comparisons of L9968-10000 and L10300-10340 which are used at all levels; `S = 0.261`, `n = 1 + 3 xT`, `m = S + xD`, `m_j = S + x`.  (At the two ends, then affine in `x`.) -/
theorem level_exponents : ∀ x ∈ Icc xe xD, let S : ℝ := 261 / 1000; let n := 1 + 3 * xT; let π := S3.ep; let m := S + xD; let mj := S + x
    xVd + 1 / 1000 < xVp x ∧ xVp x + 1 / 200 < xVs x ∧ -mj + 1 / 20000 < xVp x ∧ xVs x < 0 ∧ eW + 1 / 200 < xVs x ∧
    n + 2 * x - m + π + 3 * xVs x < -(5 / 100000) ∧ 2 * n + 2 * x + 2 * xD - m + 4 * xVp x < -(1 / 200) ∧
    n + 2 * eW + 2 * x + π - mj - m + 3 * (xD - x) - 8 * (mj + xVs x) / 3 < -(1 / 100) :=
  level_exponents_proof

/-- The hypotheses `ad:parameters` and the inequality of `ad:count` at the longer scales. -/
theorem long_params (C₁ : ℝ) (hC₁ : 1 ≤ C₁) :
    ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ D : Block N, BetaRange D.β → likelihoodScale N ≤ D.k → D.k ≤ C₁ * likelihoodScale N →
      (par D).Admissible N c C₁ m ∧
      ∀ V, sc xr N ≤ V → V ≤ 2 * (par D).Rmax N → sc xT N * S3.markMean (par D) N V / ((par D).HV N V * (par D).crowd N V) ≤ (N : ℝ) ^ (-c) :=
  long_params_proof C₁ hC₁

/-! ## Probability -/

/-- **Counting disjoint witnesses, simultaneously over a catalogue** (L10186-10204).  `A c` is the length of the description of `c`, `μ c` a bound for the expected number of witnesses, that is of injective `w`-tuples of labels whose marks
satisfy `W c`.  Off one exceptional event every family of pairwise disjoint witnesses, for every `c`, has at most `C (A c + p/L + N^κ μ c)` members.
Proof: for `b` disjoint witnesses the probability is at most `μ^b/b!` by independence; `b = ⌈C (…)⌉` absorbs the number `exp(C₀ a L)` of catalogues of length `≤ a`, and the confidence. -/
theorem witness_count (w m : ℕ) (C₀ κ a : ℝ) (hC₀ : 0 < C₀) (hκ : 0 < κ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ ν : Measure Phase, IsProbabilityMeasure ν → ∀ (𝒞 : Type) [Fintype 𝒞] (A μ : 𝒞 → ℝ) (W : 𝒞 → Set (Fin w → Phase)),
      (∀ c, 0 ≤ A c ∧ A c ≤ (N : ℝ) ^ m ∧ 0 ≤ μ c ∧ MeasurableSet (W c)) → (∀ s : ℝ, 0 ≤ s → ((Finset.univ.filter fun c => A c ≤ s).card : ℝ) ≤ Real.exp (C₀ * (s + 1) * logScale N)) →
      (∀ c, ∑ e : Fin w ↪ Fin N, Measure.pi (fun _ : Fin N => ν) {Z | (fun j => Z (e j)) ∈ W c} ≤ ENNReal.ofReal (μ c)) →
        ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧ ∀ Z ∈ G, ∀ c, ∀ ℰ : Finset (Fin w ↪ Fin N),
          (∀ e ∈ ℰ, (fun j => Z (e j)) ∈ W c) → (∀ e ∈ ℰ, ∀ e' ∈ ℰ, e ≠ e' → ∀ j j', e j ≠ e' j') →
            (ℰ.card : ℝ) ≤ C * (A c + likelihoodScale N / logScale N + (N : ℝ) ^ κ * μ c) := by
  simpa only [SampleGood, likelihoodScale, logScale, RepulsiveChaos.logScale, one_mul] using
    (ChaosF.Proofs.witness_count_generic (α := Phase) w m C₀ κ a (100315 * eta) hC₀ hκ ha
      (by norm_num [eta]) (fun N ν _ support V hV hdep b =>
        ChaosF.Proofs.disjoint_witness_tail_proof ν support V hV hdep b))

/-- **The uniform counts of visits** at one time, with a small erased set (L10376-10400), for all labels. -/
theorem tube_counts (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ Ca : ℝ, 0 < Ca ∧ ∃ mc N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ Er : Finset (Fin N), (Er.card : ℝ) ≤ Ca * likelihoodScale N ∧
        ∀ P : Pm, P.m = m → P.mc = mc → 1 ≤ P.C → TubeCounts P φ t₀ Z Er (fun _ => True) 1 :=
  ChaosF.Proofs.tube_counts_proof T pad Cf cf a ha m

/-- **The launch tests**: outside an exceptional event there is a union `O` of groups with `≤ C_a p` labels such that the launch and the source tests hold for every larger union of groups.  `m₀` and `C_a` do not depend on `CR` nor `κ`. -/
theorem launch_tests (T pad Cf cf a : ℝ) (ha : 0 < a) (m : ℕ) :
    ∃ m₀ : ℕ, ∃ Ca : ℝ, 0 < Ca ∧ ∀ κ CR : ℝ, 0 < κ → κ ≤ 1 / 100000 → 1 ≤ CR → ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ,
      ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → P.mc = mc → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
        ∀ β : ℝ, BetaRange β → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
          ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∃ O : Finset (Fin N), (O.card : ℝ) ≤ Ca * likelihoodScale N ∧
            ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.β = β → D.k = k → D.γ 0 = Z → Closed D O ∧ (O ⊆ D.O → Closed D D.O → LaunchTests P D ∧ SourceTests P D) :=
  ChaosF.Proofs.lngA_launch_tests T pad Cf cf a ha m

/-- **The tests for prescribed lists**, one and two visits and velocity restrictions (L10150-10204, L10640-10690). -/
theorem list_visits (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → OneVisit P D ∧ TwoVisit P D ∧ VelVisit P D :=
  ChaosF.Proofs.lngA_list_visits T pad Cf cf a ha m₀ m κ hκ

/-- The tests for pairs: a slow partner, a source from a list, a source near a centre (L10812-10960). -/
theorem list_pairs (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → PartnerVisit P D ∧ SourceVisit P D ∧ CentreVisit P D :=
  ChaosF.Proofs.lngA_list_pairs T pad Cf cf a ha m₀ m κ hκ

/-- **The rooted forest estimate** at the longer scales (L11010-11030); `γ` does not depend on `CR`. -/
theorem list_forest (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ CR : ℝ, 1 ≤ CR → ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → P.γ = γ → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f →
      ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∀ k : ℝ, likelihoodScale N ≤ k → k ≤ CR * likelihoodScale N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.k = k → D.γ 0 = Z → ForestOK P D :=
  ChaosF.Proofs.lngA_list_forest T pad Cf cf a ha m₀ m κ hκ

/-- **The force tests above `b`** (L10056, L11196-11208): Bernstein at a polynomial mesh of times, signed and absolute, for all labels. -/
theorem force_tests (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ mc : ℕ, ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ P : Pm, mc ≤ P.mc → C₁ ≤ P.C → ∀ g < nSteps (longLen T N) te, ∀ (k : ℝ) (O : Finset (Fin N)), ForceTests P (longBlock E Z te g k O) E.f :=
  ChaosF.Proofs.lngA_force_tests T pad Cf cf a ha

/-- **All the tests** (assembly of this section).  Order of the constants: `m ≥ m₁`, then `m₀, C_a` (`launch_tests`), `κ ≤ κ₀`, `γ` (`list_forest`; these do not depend on `CR`), then `k = ⌈CR p⌉` with `CR ≥ 4 C_a/γ`, so that
`|O| ≤ γ k/4`, then `mc`, `C`.  The tests are made at the starts of the long intervals, of the slabs, and on the mesh of `force_tests`. -/
theorem ready_tested (T pad Cf cf a : ℝ) (ha : 0 < a) (m₁ : ℕ) (κ₀ : ℝ) (hκ₀ : 0 < κ₀) (𝒵₀ : Finset ℝ) (h𝒵 : ∀ x ∈ 𝒵₀, 0 < x) :
    ∃ P : Pm, P.Big m₁ κ₀ 𝒵₀ ∧ ∃ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ g < nSteps (longLen T N) te, ∃ (k : ℝ) (O : Finset (Fin N)), (O.card : ℝ) ≤ P.γ / 4 * k ∧ Ready P (longBlock E Z te g k O) T pad Cf cf E.f :=
  ChaosF.Proofs.lngA_ready_tested T pad Cf cf a ha m₁ κ₀ hκ₀ 𝒵₀ h𝒵

/-! ## The history on the long interval -/

/-- Existence of a history of entries. -/
theorem exists_long_history {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ} (D : Block N) (hD : Physical D T pad f) (hk : 0 < D.k) : ∃ H : Entries N, IsHistory D H :=
  ChaosF.Proofs.lngA_exists_history_proof hN D hD hk

/-- **Tracking of the references** (L10058-10110): the guards, `D_mid` for a mild secondary group, and `O(D_j)` for an ordinary label up to the attainment of `D_j` in total impulse within `b`. -/
theorem long_regular (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ u ∈ Icc 0 D.tf, ∀ j, u ≤ entry D H j → let e := (D.γ u j).2 - (D.bar u j).2; let ξ := (D.γ u j).1 - (D.bar u j).1
        ‖e‖ ≤ guard D j ∧ ‖ξ‖ ≤ 3 * sc xT N * guard D j ∧ (Sec D j → ¬ Strong D j → ‖e‖ ≤ sc xDm N ∧ ‖ξ‖ ≤ 3 * sc (xT + xDm) N) ∧
        (¬ Sec D j → ∀ x ∈ Icc xe xD, u ≤ att D H (sc x N) j → ‖e‖ ≤ C * sc x N ∧ ‖ξ‖ ≤ C * sc (xT + x) N) :=
  ChaosF.Proofs.lngB_regular (ChaosF.Proofs.lngB_strong ChaosF.Proofs.sv_projected_virial) ζ hζ T pad Cf cf

/-- **`macro:occupation`** (L10112-10176): `(1+r/ε)^{-2}` integrated against the labels outside the fixed set `𝓤`, on every interval, along every member of `𝓤`. -/
theorem long_occupation (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f →
      ∀ H : Entries N, IsHistory D H → ∀ n t, Current D H n t → ((before D H n).card : ℝ) ≤ D.k → ∀ i ∈ before D H n, ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t,
        ∫ u in t₁..t₂, ∑ j ∈ Finset.univ.filter (fun j => j ∉ before D H n), ((1 + D.r u i j / D.ε) ^ 2)⁻¹ ≤
          C * ((t₂ - t₁) + logScale N ^ m * (D.ε / sc xr N + N * sc (3 * (xT + xD)) N * D.ε / sc xo N)) :=
  ChaosF.Proofs.lngB_occupation long_regular ζ hζ T pad Cf cf

/-- **Exterior impulses** (L10206-10256): all terms but the deferred ones cost `≤ C₁ k T'`, with `C₁` independent of the constant `C_*'` of the stop.  The pairs regular on their old block are paid by the bounds of Section 3 on it. -/
theorem long_exterior (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          extB D H t + extU D H n t ≤ C₁ * (D.k * sc xT N) + 4 * deferred R E Z te D H t ∧ extU D H n t ≤ 2 * extB D H t + C₁ * (D.k * sc xT N) :=
  ChaosF.Proofs.lngB_long_exterior ζ hζ T pad Cf cf r hr

/-- **The inherited estimates** (L10258-10272): the sparse part of the force integral, the marked labels, the entries by encounters, and the velocity and phase centres, on prefixes before the stop. -/
theorem long_inherited (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (mf : ℕ) (c₁ : ℝ) (hc₁ : 0 < c₁) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ c : ℝ, 0 < c ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          Sparse.sparseSum D.ζ (par D) (before D H n) (entry D H) D.γ t (logScale N ^ mf * (par D).Rflat N) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((Finset.univ.filter fun j => Marked D H n t j ∧ j ∉ D.O).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          ((enteredBy D H (ByEncounter D H) n).card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧
          (∀ V : ℝ, (N : ℝ) ^ c₁ * sc eW N ≤ V → V ≤ (N : ℝ) ^ (-c₁) → ∃ Q : Finset Pos, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧
            ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
              (∃ q ∈ Q, ‖(D.γ u i).2 - q‖ ≤ 100 * V) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖(D.γ u i).2 - (D.γ 0 l).2‖ ≤ 100 * V) ∧
          ∃ Q : Finset Phase, (Q.card : ℝ) ≤ (N : ℝ) ^ (-c) * D.k ∧ (∀ q ∈ Q, ‖q‖ ≤ (N : ℝ) ^ m) ∧ ∀ u ∈ Icc 0 t, ∀ i ∈ before D H n, entry D H i ≤ u →
            let z := Sparse.mark (sc xT N) 0 u (D.γ u i)
            (∃ q ∈ Q, ‖z - q‖ ≤ 300 * sc eW N) ∨ ∃ l ∈ before D H n, entry D H l ≤ u ∧ ‖z - Sparse.mark (sc xT N) 0 0 (D.γ 0 l)‖ ≤ 300 * sc eW N :=
  ChaosF.Proofs.lngB_long_inherited Work.fixed_bounds_unif Work.signed_score_bumps_unif ζ hζ T pad Cf cf r hr mf c₁ hc₁

/-! ## Regular partners -/

/-- **Regular partners on the long interval** (L10274-10560), the four rows of the table: outside `θ k` labels, the impulse within `b` from regular partners is smaller by a power than
(1) `D_j`, for an ordinary target up to its attainment of `D_j`, at speeds `≥ V'_j`, from ordinary sources up to their attainment of `D_†` and secondary ones; (2) `D_†`, for an ordinary target up to its attainment of `D_†`, at
speeds `≥ V_†`; (3), (4) `H`, for every target up to its entry, from the other groups. -/
theorem long_partners (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∀ θ : ℝ, 0 < θ → ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = ζ → Ready P D T pad Cf cf f → ∀ H : Entries N, IsHistory D H →
        ((live D.O fun i => (¬ Sec D i ∧ ∃ x, IsLvl N x ∧ (N : ℝ) ^ (-c) * sc x N < partI D H (stopD D H) (sc (xVp x) N / logScale N) (min D.tf (att D H (sc x N) i)) i) ∨
          (¬ Sec D i ∧ (N : ℝ) ^ (-c) * sc xDd N < partI D H (fun _ => D.tf + 1) (sc xVd N / logScale N) (min D.tf (att D H (sc xDd N) i)) i) ∨
          (N : ℝ) ^ (-c) * sc eH N < crossP D H D.tf i).card : ℝ) ≤ θ * D.k :=
  ChaosF.Proofs.lngC_partners ζ hζ T pad Cf cf

/-! ## Contributions of the growing set -/

/-- **Sampling a list from weighted tests** (L10660-10668): if each of at most `N^m` target sets has weight at least `A`, a list of length `C (L Ω/A + 1)` meets all of them. -/
theorem weighted_sampling (m : ℕ) : ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 2 ≤ N → ∀ (ι : Type) [Fintype ι] (ω : ι → ℝ) (Ω A : ℝ), (∀ i, 0 ≤ ω i) → ∑ i, ω i ≤ Ω → 0 < A →
    ∀ 𝒯 : Finset (Finset ι), (𝒯.card : ℝ) ≤ (N : ℝ) ^ m → (∀ S ∈ 𝒯, A ≤ ∑ i ∈ S, ω i) →
      ∃ Lst : Finset ι, (Lst.card : ℝ) ≤ C * (logScale N * Ω / A + 1) ∧ ∀ S ∈ 𝒯, ∃ i ∈ S, i ∈ Lst :=
  weighted_sampling_proof m

/-- **Weighted tubes on the long interval** (L10562-10660: `pc:capacity`, `refine:cap` and their versions at the speeds between `W_r/4` and `L⁴W`).  For a slab exponent `z` and a dyadic speed `U` there is a finite family of straight tubes on slabs
of length `T' N^{-z}/max(1,U)`, of width `Λv` times `T' N^{-4z/3} W` (`U ≥ L⁴ W`) or `T' N^{-z} U/max(1,U)`, with total weight `≤ Λv k s² N^z/min(1,U)`, dominating the impulse received from `𝓑` on every interval by every regular label at this
speed; only the tubes visited by the true path of the label in the interval are used. -/
theorem long_tubes (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) (z₀ : ℝ) (hz₀ : 0 < z₀) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∀ Cs : ℝ, 0 < Cs → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ z ∈ Icc z₀ (261 / 1000 + xD), ∀ l : ℕ, let U := 2 ^ l * (sc xr N / 4)
          U ≤ (N : ℝ) ^ (5 : ℝ) → ∃ (n' : ℕ) (τ : Fin n' → VisitTest) (ω : Fin n' → ℝ),
            (∀ e, 0 ≤ ω e ∧ (∃ ζ : Phase, ‖ζ‖ ≤ (N : ℝ) ^ m₁ ∧ (τ e).path = fun u => (ζ.1 + u • ζ.2, ζ.2)) ∧ 0 ≤ (τ e).start ∧ (τ e).start + (τ e).len ≤ 3 * sc xT N ∧
              (τ e).len = sc (xT - z) N / max 1 U ∧ (τ e).U = U ∧
              (τ e).B = P.Lv N * (if logScale N ^ 4 * sc eW N ≤ U then sc (xT - 4 * z / 3 + eW) N else sc (xT - z) N * U / max 1 U)) ∧
            ∑ e, ω e ≤ P.Lv N * (D.k * (charge N / D.ε) * sc z N / min 1 U) ∧
            ∀ i, i ∉ D.O → ∀ t₁ ∈ Icc 0 t, ∀ t₂ ∈ Icc t₁ t, t₂ ≤ entry D H i →
              shellB D H U t₁ t₂ i ≤ ∑ e ∈ Finset.univ.filter (fun e => ∃ u ∈ Icc t₁ t₂, u ∈ Icc (τ e).start ((τ e).start + (τ e).len) ∧
                ‖((τ e).path u).1 - (D.γ u i).1‖ ≤ (τ e).B ∧ ‖((τ e).path u).2 - (D.γ u i).2‖ ≤ P.Lv N * U), ω e :=
  ChaosF.Proofs.lngC_long_tubes_proof ζ hζ T pad Cf cf r hr z₀ hz₀

/-! ## The targets of a given impulse -/

/-- **Sources which have attained `D_†`** (L10744-10990): for final lists as above, outside `θ k D/D'` labels, an ordinary target with a final visit at least `T' D_j/D` after its attainment `u_j` of `D_j` receives before `u_j`, from ordinary regular sources after
their attainment of `D_†` and at speeds `≥ V'_j`, less than `N^{-c} D_j`. -/
theorem late_sources (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N), ∀ Lst : ℝ → Finset VisitTest, (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) →
          ((live D.O fun i => ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ att D H (sc x N) i ≤ min t (entry D H i) ∧
              (∃ τ ∈ Lst x, ∃ u, att D H (sc x N) i + sc (xT + x - xD) N ≤ u ∧ Hits P D τ u i) ∧
              (N : ℝ) ^ (-c) * sc x N < partI D H (fun _ => D.tf + 1) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i -
                partI D H (stopD D H) (sc (xVp x) N / logScale N) (att D H (sc x N) i) i).card : ℝ) ≤ θ * (D.k * (sc xD N / D')) :=
  ChaosF.Proofs.lngC_late_sources ζ hζ T pad Cf cf r hr

/-- **The targets of the impulse `D'`** (L10692-10742, L10962-11006, L11042-11064), `D' = D` for the entries.  Outside `θ k D/D'` labels, a label `i` whose impulse from other groups reaches `D'` is ordinary, and for some level `x` it visits a test of the
final list at least `T' D_j/D` after its attainment `u_j` of `D_j`; before `u_j` it had a contact with a label of `𝓑` at speed `≲ V_j^*`, so that its launch velocity is near a launch velocity of `𝓑` or an auxiliary one, or with a regular partner at speed `≲ V'_j`.
Here `δ < 0.036` is needed, so that `D'` is above the smallest level. -/
theorem long_targets (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (Lst : ℝ → Finset VisitTest), (Ex.card : ℝ) ≤ θ * (D.k * (sc xD N / D')) ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ m₁) ∧
            (∀ x, IsLvl N x → FinalList P D D' x (Lst x)) ∧
            ∀ i, i ∉ D.O → i ∉ Ex → D' ≤ imp D H t i → ¬ Sec D i ∧ ∃ x, IsLvl N x ∧ x < xD ∧ ∃ τ ∈ Lst x, ∃ u₂, Hits P D τ u₂ i ∧ ∃ u₁ ∈ Icc 0 D.tf, u₁ < trg D H D' i ∧ u₁ + sc (xT + x - xD) N ≤ u₂ ∧
              (((∃ v ∈ Aux, ‖(D.γ 0 i).2 - v‖ ≤ P.Lv N * sc (xVs x) N) ∨ ∃ l, l ∈ cur D H u₁ ∧ ‖(D.γ 0 i).2 - (D.γ 0 l).2‖ ≤ P.Lv N * sc (xVs x) N) ∨
                ∃ l, l ∉ cur D H u₁ ∧ l ≠ i ∧ ‖(D.bar u₁ i).2 - (D.bar u₁ l).2‖ ≤ P.Lv N * sc (xVp x) N ∧
                  ‖(D.bar u₁ i).1 - (D.bar u₁ l).1‖ ≤ P.Lv N * (if Sec D l then sc (xT + xf) N else sc (xT + xD) N)) :=
  ChaosF.Proofs.lngC_long_targets long_partners late_sources ζ hζ T pad Cf cf r hr

/-- **The entries by the impulse rule** (L10966-11012): `long_targets` with `D' = D`, and a maximal matching of the slow contacts with regular partners, counted by `PartnerVisit`. -/
theorem long_push (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∀ Cs θ : ℝ, 0 < Cs → 0 < θ → ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t →
          ∃ (Ex : Finset (Fin N)) (Aux : Finset Pos) (lists : Finset (VisitTest × ℝ)), (Ex.card : ℝ) ≤ θ * D.k ∧ (Aux.card : ℝ) ≤ θ * D.k ∧ (∀ v ∈ Aux, ‖v‖ ≤ (N : ℝ) ^ P.m) ∧ ForestLists P D lists ∧
            ∀ i < H.len, i < n → ByTrigger D H i → grp D (H.rep i) ⊆ Ex ∨ ∃ j ∈ grp D (H.rep i), ∃ v, Qual P D lists j v ∧ (v ∈ Aux ∨ ∃ l ∈ before D H i, v = (D.γ 0 l).2) :=
  ChaosF.Proofs.lngC_long_push long_targets ζ hζ T pad Cf cf r hr

/-- **`macro:moderate`** (L11034-11120): the number of labels whose impulse from other groups reaches `D'`, for `N^{-δ} H ≤ D' ≤ D`. -/
theorem long_moderate (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ δ : ℝ, 0 < δ ∧ ∀ Cs : ℝ, 0 < Cs → ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f →
        ∀ H : Entries N, IsHistory D H → ∀ n t, Prefix D H Cs n t → ∀ D' ∈ Icc (sc (eH - δ) N) (sc xD N),
          ((live D.O fun i => D' ≤ imp D H t i).card : ℝ) ≤ C * (D.k * (sc xD N / D')) :=
  ChaosF.Proofs.lngC_long_moderate long_targets ζ hζ T pad Cf cf r hr

/-- **Conclusion on a long interval** (L11012-11032, L11122-11150): the stop is not reached, the final set has at most `k` labels, its exterior impulse is `O(k T')`, and the deferred terms are smaller by a power. -/
theorem long_conclusion (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k ∧ extB D H D.tf + extU D H H.len D.tf ≤ C * (D.k * sc xT N) ∧
          deferred R E Z te D H D.tf ≤ (N : ℝ) ^ (-c) * (D.k * sc xT N) :=
  ChaosF.Proofs.mac_long_conc_uniform long_inherited long_push long_moderate ζ hζ T pad Cf cf r hr

/-! ## The score -/

/-- **The signed work on the fixed set** (L11152-11156): `Work.signed_score_bumps` with `U = W`, `Th = 2 T' W/ε`, and the occupation constant of `long_occupation`; `k^{3/2} W s + k² s² ≪ p T'`. -/
theorem long_score (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (Ce : ℝ) (hCe : 0 < Ce) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∀ P : Pm, P.Big m₁ κ₀ ∅ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ D : Block N, D.ζ = E.ζ → D.β = E.β → D.φ = E.φ → Ready P D T pad Cf cf E.f → ∀ H : Entries N, IsHistory D H → ((before D H H.len).card : ℝ) ≤ D.k →
        extB D H D.tf + extU D H H.len D.tf ≤ Ce * (D.k * sc xT N) → |setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) :=
  ChaosF.Proofs.lngB_long_score Work.signed_score_bumps_unif ζ hζ T pad Cf cf Ce hCe

/-- **Comparison with the blocks** (L11156-11178): the pairs of the `𝓤_I` missing from `𝓤`, and the pairs of `𝓤` missing from the `𝓤_I`. -/
theorem long_compare (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ m₁ : ℕ, ∃ κ₀ : ℝ, 0 < κ₀ ∧ ∃ 𝒵₀ : Finset ℝ, (∀ x ∈ 𝒵₀, 0 < x) ∧ ∀ P : Pm, P.Big m₁ κ₀ 𝒵₀ → ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.ζ = ζ → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (R : Run N) (Z : ℝ → Config N) (te : ℝ) (g : ℕ) (D : Block N), Over pad Cf cf r E R Z te g D → Ready P D T pad Cf cf E.f → (D.O.card : ℝ) ≤ P.γ / 4 * D.k →
        ∀ H : Entries N, IsHistory D H →
          |∑ l ∈ (Finset.range (nSteps (blockLen T N) te)).filter (fun l => l / longN T N = g), R.scoreWork E Z te l - setWork E D (before D H H.len)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * sc xT N) :=
  ChaosF.Proofs.lngB_long_compare (fun ζ hζ T pad Cf cf r hr =>
    let ⟨C, hC, m₁, κ₀, hκ, 𝒵, h𝒵, k⟩ := long_conclusion ζ hζ T pad Cf cf r hr
    ⟨m₁, κ₀, hκ, 𝒵, h𝒵, fun P hP => let ⟨c, hc, q⟩ := k P hP; ⟨C, c, hC, hc, q⟩⟩) ζ hζ T pad Cf cf r hr

end S9

end ChaosF
