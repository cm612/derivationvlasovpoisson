module

public import ChaosF.Section4.Proofs.SttFinal
public import ChaosF.Section4.Proofs.TrpFinal
public import ChaosF.Section4.Proofs.WtsFinal
public import ChaosF.Section4.Proofs.PrcNear
public import ChaosF.Section4.Proofs.PrcDeg
public import ChaosF.Section4.Proofs.PrcFin
public import ChaosF.Section4.Proofs.PrcInner
public import ChaosF.Section4.Proofs.InlTop
public import ChaosF.Section4.Proofs.ContactBlockFinal
public import ChaosF.Section4.Proofs.ContactClassAssembly
public import ChaosF.Section3.WorkBounds
public import ChaosF.Section4.Proofs.ContactUniformAssembly
public import ChaosF.Section4.Proofs.RegularComponents
public import ChaosF.Section4.Proofs.PairDifference
public import ChaosF.Section4.Proofs.ForceDifferenceSum
public import ChaosF.Section4.Proofs.SquareEstimate
public import ChaosF.Section4.Proofs.PriceTimesImpulse
public import ChaosF.Section4.Proofs.FarSquareRows
public import ChaosF.Section4.Proofs.CappedKernelRows
public import ChaosF.Section4.Proofs.RatioBoundFinal
public import ChaosF.Section4.Proofs.TubeCount
public import ChaosF.Section4.Proofs.MissSum
public import ChaosF.Section4.Proofs.FreeGroups
public import ChaosF.Section4.Proofs.FarRow
public import ChaosF.Section4.Proofs.SpeedTail
public import ChaosF.Section4.Proofs.PackingRow
public import ChaosF.Section4.Proofs.BlockCountScales
public import ChaosF.Section4.StepDefs

/-! # Part F, Section 4: the nodes of the comparison on one step (L3176-4169)

First the tests for the product law at the start of the step (marks of independent particles), then deterministic lemmas, then the signed estimate.
`Λ` denotes `C L^m`.  Omissions by reference tests are finite sets `D` of labels, depending on the marks; all conclusions are on sublists of `Dᶜ`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Classical
open scoped ENNReal

namespace S4

/-! ## Tests for the contact lemma -/

/-- **Speed tails** at a fixed time: `∑_{|V_i| > L²} (1+|V_i|) ≤ C p` (hence at most `C p/U` labels have speed above `U ≥ L²`). -/
theorem speed_tail (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ∑ i ∈ Finset.univ.filter (fun i => logScale N ^ 2 < ‖(Z i).2‖), (1 + ‖(Z i).2‖) ≤ C * likelihoodScale N :=
  ChaosF.Proofs.speed_tail_proof T pad Cf cf a ha

/-- **Free groups** (L3193-3205): all but `p` labels lie in components of bounded size of the graph of flights within `50 d`; the forest count.  `N h d² ≤ N^{-c₀}`. -/
theorem free_groups (T pad Cf cf a c₀ : ℝ) (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ m₁ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ h r : ℝ, 0 < r → r ≤ h → h ≤ 1 → N * h * r ^ 2 ≤ (N : ℝ) ^ (-c₀) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        ((Finset.univ.filter fun i => m₁ < (Finset.univ.filter fun j => (flightGraph r (-h) h Z).Reachable i j).card).card : ℝ) ≤ likelihoodScale N := by
  obtain ⟨m₁, N₀, h0⟩ := ChaosF.Proofs.free_groups_proof T pad Cf cf a c₀ ha hc₀
  refine ⟨m₁, N₀, fun f hf N hN hN2 t ht h r hr hrh h1 h2 => ?_⟩
  obtain ⟨G, hG, h3⟩ := h0 f hf N hN hN2 t ht h r hr hrh h1 h2
  refine ⟨G, hG, fun Z hZ => ?_⟩
  have h4 := h3 Z hZ
  have hg : flightGraph r (-h) h Z = SimpleGraph.fromRel fun i j => ChaosF.Proofs.freeEncounter (logScale N ^ 2) r (-h) h (Z i) (Z j) := rfl
  rw [hg]
  refine le_of_eq_of_le ?_ h4
  congr 2
  all_goals
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    refine Eq.to_iff (congrArg (fun n : ℕ => m₁ < n) (congrArg Finset.card ?_))
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]

/-- **Tube counts** (L3207-3226): after `O_L(p)` deletions every short affine path meets `O_L(1 + N h r²)` slow flights. -/
theorem tube_count (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ h r : ℝ, (N : ℝ) ^ (-1 : ℝ) ≤ r → r ≤ h → h ≤ 1 →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ x v : Pos, ‖x‖ ≤ 2 * N ^ 3 → ‖v‖ ≤ 2 * N ^ 3 → ∀ u₀ ∈ Icc (-1 : ℝ) 1, ∀ l ∈ Icc 0 (10 * h * logScale N ^ 2 / (logScale N ^ 2 + ‖v‖)),
          ((Dᶜ.filter fun j => ‖(Z j).2‖ ≤ logScale N ^ 2 ∧ ∃ u ∈ Icc u₀ (u₀ + l), ‖(x + (u - u₀) • v) - ((Z j).1 + u • (Z j).2)‖ ≤ 20 * r).card : ℝ) ≤ C * logScale N ^ m * (1 + N * h * r ^ 2) :=
  ChaosF.Proofs.tube_count_proof T pad Cf cf a ha

/-- **`C:far`** (L3184-3192): the truncated force rows are bounded, at a fixed time. -/
theorem far_row (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ f, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ d ∈ Ioc (0 : ℝ) 1, likelihoodScale N * charge N ≤ d ^ 2 →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G, ∀ i, ∑ j ∈ Finset.univ.erase i, charge N / max d ‖(Z i).1 - (Z j).1‖ ^ 2 ≤ C :=
  ChaosF.Proofs.far_row_proof T pad Cf cf a ha

/-- **Packing** (used throughout): if every ball of radius `d` contains at most `M` of the points, the sum of `max(d,|x-x_j|)^{-3}` is `O(M log(2N) d^{-3})`. -/
theorem packing_row : ∃ C : ℝ, 0 < C ∧ ∀ (N : ℕ), 1 ≤ N → ∀ (X : Fin N → Pos) (S : Finset (Fin N)) (d M : ℝ), 0 < d → 1 ≤ M →
    (∀ x : Pos, ((S.filter fun j => ‖X j - x‖ ≤ d).card : ℝ) ≤ M) → ∀ x : Pos, ∑ j ∈ S, (max d ‖x - X j‖ ^ 3)⁻¹ ≤ C * M * Real.log (2 * N) / d ^ 3 :=
  ChaosF.Proofs.packing_row_proof

/-- **Regular components** (L3228-3240): the first claim of `C:contact`. -/
theorem regular_components (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        (∀ i, i ∉ I.J → ∀ u ∈ Icc I.a I.b, ∀ back, ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ Step.regErr C N ∧
          ‖(Z u i).1 - ((Z (I.from' back) i).1 + (u - I.from' back) • (Z (I.from' back) i).2)‖ ≤ Step.regErr C N) ∧
        ∃ Ex : Finset (Fin N), (Ex.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i, i ∉ I.J → i ∉ Ex →
          (I.regComp Z i).card ≤ m₁ ∧ ∀ u ∈ Icc I.a I.b, ‖(Z u i).2‖ ≤ 2 * logScale N ^ 2 :=
  ChaosF.Proofs.regular_components_proof T pad Cf cf a ha r hr

/-- **Contacts with the fixed set** (L3242-3315): the work inequality `sel:signed` with the test built on one contact of each regular label. -/
theorem contacts_with_fixed_set (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ((Finset.univ.filter fun i => i ∉ I.J ∧ ∃ i' ∈ I.J, (I.graph Z).Adj i i').card : ℝ) ≤ C * logScale N ^ m * pPlus (scH N) N :=
  ChaosF.Proofs.contacts_with_fixed_set_proof T pad Cf cf a ha r hr Work.signed_scalar_unif

/-! ## The contacts over one block (L3352-3464) -/

/-- The inequalities between the scales of the block count (L3355-3358), with a power to spare. -/
theorem block_count_scales : ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → hc' N ≤ (N : ℝ) ^ (-c) * scH N ∧ hc' N ≤ (N : ℝ) ^ (-c) * scw N ∧ N * hc' N * rc' N ^ 2 ≤ 1 ∧
    (scW N / scw N) ^ 3 ≤ (N : ℝ) ^ (-c) * (scBigH N / hc' N) ∧ likelihoodScale N * Real.sqrt (charge N * scW N / scBigH N) ≤ (N : ℝ) ^ (-c) * scw N ^ 2 :=
  ChaosF.Proofs.block_count_scales_proof

/-- **The test of the block count for one speed class** (L3386-3454): `g(u,x,v) = γ(v) ∑_{u ≤ u_j} ξ((u_j-u)/a) β₀((x+(u_j-u)v-y_j)/r_c')`, `a = h_c'/B`, in `sel:signed` (`Work.signed_scalar`) over the block with the fixed set `𝓤`.
Bounds: `|g| ≤ Λ M`, `|D_v^m g| ≤ Λ M (B w)^{-m}`, `|D_x D_v g| + |𝒟 D_v² g| ≤ Λ M (h_c' w²)^{-1}`, jumps `≤ C B^{-2}|[g]|`; initial value `Λ M k`, `∫ 𝒟g ≤ Λ M k H/h_c'`; the jump terms are absorbed by `k s² ≪ 1`. -/
theorem class_contacts (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ l < nSteps (blockLen T N) te, let D := R.block E Z te l
        ∀ (n : ℕ) (u : Fin n → ℝ) (y : Fin n → Pos) (i : Fin n → Fin N) (B V₀ V₁ M : ℝ), (n : ℝ) ≤ (N : ℝ) ^ 10 → 1 ≤ M →
          (∀ j, u j ∈ Icc 0 D.tf ∧ i j ∈ R.U E Z te l ∧ ‖(D.γ (u j) (i j)).1 - y j‖ ≤ 3 * rc' N ∧ SpeedClass N B V₀ V₁ (D.γ (u j) (i j)).2) → ContactTubes u y (hc' N / B) (20 * rc' N) M V₀ V₁ →
            (n : ℝ) ≤ C * logScale N ^ m * (M * (likelihoodScale N * (1 + scBigH N / hc' N))) :=
  ChaosF.Proofs.class_contacts_proof T pad Cf cf a ha r hr Work.signed_scalar_unif Work.fixed_bounds_unif

/-- **The contacts of regular labels with `𝓤`, summed over the inner steps of a block**: one contact for each regular label and step; the deletions of `tube_count` at the start of each step, the fast labels (`speed_tail`) and the exceptional components
cost `Λ p` per step, `h_c' ≤ h`; the others are divided into `O(L)` speed classes of the member of `𝓤`; only `O(1)` steps meet an interval of length `h_c'`, so `ContactTubes` holds with `M = Λ`; `class_contacts`. -/
theorem block_contacts (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ l < nSteps (blockLen T N) te,
        ∑ j ∈ (Finset.range (nSteps (innerLen T N) te)).filter (fun j => j / (nOuter T N * nInner T N) = l),
          ((Finset.univ.filter fun i => i ∉ (R.inner E Z te j).J ∧ ∃ i' ∈ (R.inner E Z te j).J, ((R.inner E Z te j).graph Z).Adj i i').card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (1 + scBigH N / hc' N)) :=
  ChaosF.Proofs.block_contacts_proof T pad Cf cf a ha r hr Work.signed_scalar_unif Work.fixed_bounds_unif

/-! ## Tests for the pairs, at the start of a step -/

/-- **`S:prices`** (L3535-3579), on all three pairs of scales. -/
theorem near_prices (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N * (I.h / scH N)) ∧ I.Prices E back (C * logScale N ^ m) Dᶜ Z :=
  ChaosF.Proofs.near_prices_of T pad Cf cf a ha (ChaosF.Proofs.prc_pairCover T pad Cf cf (a + 1) (by linarith)) (ChaosF.Proofs.prc_tripleCover T pad Cf cf (a + 1) (by linarith)) (ChaosF.Proofs.prc_degree T pad Cf cf (a + 1) (by linarith))

/-- The strengthened prices on inner steps (L3569-3600). -/
theorem inner_prices (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ I.InnerPrices E back (C * logScale N ^ m) Dᶜ Z :=
  ChaosF.Proofs.inner_prices_of T pad Cf cf a ha (ChaosF.Proofs.prc_pairCover T pad Cf cf (a + 1) (by linarith)) (ChaosF.Proofs.prc_tripleCover T pad Cf cf (a + 1) (by linarith)) (ChaosF.Proofs.prc_degree T pad Cf cf (a + 1) (by linarith))

/-- The omission test for `min(1, \bar B)` (L3703-3710): bounded rows towards the retained sources from all centres. -/
theorem capped_kernel_rows (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ i, ∑ l ∈ Dᶜ.erase i, min 1 (I.Bker E back I.d (Z i) (Z l)) ≤ C * logScale N ^ m :=
  ChaosF.Proofs.capped_kernel_rows_proof T pad Cf cf a ha

/-- The square sum of the rows of `B^+` over a list on which the rows of `\bar B` are `O_L(q/d³)` (L3755-3775), on inner steps. -/
theorem far_square_rows (T pad Cf cf a : ℝ) (ha : 0 < a) (C' : ℝ) (m' : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ S : Finset (Fin N),
        (∀ i ∈ S, ∑ j ∈ S.erase i, I.Bker E back I.d (Z i) (Z j) ≤ C' * logScale N ^ m' * (charge N / I.d ^ 3)) →
          ∑ i ∈ S, (∑ j ∈ S.erase i, I.Bker E back (dPlus I.h N) (Z i) (Z j)) ^ 2 ≤ C * logScale N ^ m * N :=
  ChaosF.Proofs.far_square_rows_proof T pad Cf cf a ha C' m'

/-- **The product test for `U_{ij} A_{i,-j}`** (L3796-3828), `U_{ij} = h b_e/r_e`, on inner steps. -/
theorem price_times_impulse (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ (D : Finset (Fin N)) (s : Fin N → Fin N → ℝ),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        (∀ i j, ∀ t ∈ Icc I.a I.b, ‖I.extImp E χ I.d back Z ((Finset.univ.erase i).erase j) t i‖ ≤ s i j) ∧
        ∑ i ∈ Dᶜ, ∑ j ∈ (Dᶜ.erase i).filter (fun j => I.near E back (Z i) (Z j) ∧ I.pb E back (Z i) (Z j) ^ 2 / I.pu E back (Z i) (Z j) ≤ I.h / likelihoodScale N ∧
            I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) ≤ Omega (E.ε N) I.h N),
          I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) * (s i j + charge N * I.h) ≤ C * logScale N ^ m * (I.h * CPlus (E.ε N) I.h I.d N) :=
  ChaosF.Proofs.price_times_impulse_proof χ hχ T pad Cf cf a ha

/-! ## Deterministic comparison -/

/-- **`S:miss`** (L3671-3687): the integrated absolute exterior force differences from the omitted sources.  Here `d'` is the radius at which the exterior force is cut. -/
theorem miss_sum (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        ∑ i ∈ S, I.miss E Z (outForce χ E.ζ (E.ε N) I.d) back S i ≤ C * logScale N ^ m * (I.h * I.P * (charge N / I.d ^ 2 + I.h)) :=
  ChaosF.Proofs.miss_sum_proof χ hχ T pad Cf cf Cl ml m₁

/-- **`S:ratio`** (L3617-3640): the relative displacement of near pairs, given bounds `h² a₁ l` for the exterior displacement errors of all the
retained labels `l`, small relative to the reference distance on every near pair: the bootstrap (first ratio `1/2`) runs on all near pairs at once, since the impulses of the neighbouring pairs are needed. -/
theorem ratio_bound (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) → ∀ a₁ : Fin N → ℝ,
          (∀ l ∈ S, ∀ t ∈ Icc I.a I.b, ‖∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1 - (Z u k).1) -
            ChaosF.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * a₁ l) →
          (∀ l ∈ S, ∀ k ∈ S, l ≠ k → I.near E back (Z (I.from' back) l) (Z (I.from' back) k) →
            I.h ^ 2 * (a₁ l + a₁ k) ≤ powScale (-30) N * I.pr E back (Z (I.from' back) l) (Z (I.from' back) k)) →
          ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) →
          let z := Z (I.from' back) i
          let z' := Z (I.from' back) j
          (∀ u ∈ Icc I.a I.b, ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ C * logScale N ^ m * max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ *
            (I.h ^ 2 * (a₁ i + a₁ j) / I.pr E back z z' + I.pb E back z z' / I.pu E back z z' +
              ∑ l ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d), I.h * I.pb E back (Z (I.from' back) l) (Z (I.from' back) k) / I.pr E back z z')) :=
  ChaosF.Proofs.ratio_bound_proof χ hχ T pad Cf cf Cl ml m₁

/-- **The square estimate in `S:lin`** (L3641-3667), on all scales: from the contact list, the prices, the exterior bounds and the ratio bound on near pairs. -/
theorem square_estimate (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → I.P ≤ Cl * logScale N ^ ml * pPlus I.h N →
      ∀ Z : ℝ → Config N, E.Solution Z → ∀ (δ : ℝ) (S : Finset (Fin N)), δ ≤ I.d / 8 → I.IsContactList E Z δ (Cl * logScale N ^ ml) m₁ S → ∀ back,
        I.Prices E back (Cl * logScale N ^ ml) S (Z (I.from' back)) →
        ExteriorImpulseBounds (Cl * logScale N ^ ml) I.h I.d (I.from' back) (I.to' back) (fun u i => outRow (outForce χ E.ζ (E.ε N) I.d) E.f u (I.ref E Z back u) Finset.univ i) →
        (∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z (I.from' back) i) (Z (I.from' back) j) → ∀ u ∈ Icc I.a I.b,
          ‖((Z u i).1 - (Z u j).1) - ((I.ref E Z back u i).1 - (I.ref E Z back u j).1)‖ ≤ max (E.ε N) ‖(I.ref E Z back u i).1 - (I.ref E Z back u j).1‖ / 2) →
          ∃ s : Fin N → ℝ, (∀ i ∈ S, ∀ u ∈ Icc I.a I.b, ‖I.dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S, s i ^ 2 ≤ C * logScale N ^ m * I.h :=
  ChaosF.Proofs.square_estimate_proof χ hχ T pad Cf cf Cl ml m₁

/-- **Existence of the lists on inner steps** (assembly of `contact_lists` and all tests above). -/
theorem inner_lists (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₁ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te,
        ∃ S₀ S : Finset (Fin N), InnerLists (R.inner E Z te j) E χ Z (C * logScale N ^ m) m₁ S₀ S :=
  ChaosF.Proofs.inner_lists_of (fun T pad Cf cf a ha => near_prices T pad Cf cf a ha) (fun T pad Cf cf a ha => inner_prices T pad Cf cf a ha) χ hχ T pad Cf cf a ha r hr

/-- **The sum of the force differences** (L3669-3830): the second half of `S:lin` in absolute form.  The kernel is `K_ε` or `K^R`. -/
theorem force_difference_sum (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ K ∈ ({E.K N, nearK E χ N} : Set (Pos → Pos)), ∀ back, ∑ i ∈ S₁, ∑ k ∈ Finset.univ.erase i, I.fdiff E Z K back i k ≤ C * logScale N ^ m * (scH N * CPlus (E.ε N) (scH N) (scd N) N) :=
  ChaosF.Proofs.force_difference_sum_of_pair χ hχ T pad Cf cf a ha r hr Cl ml m₁ (ChaosF.Proofs.pair_difference_proof χ hχ T pad Cf cf Cl ml)

/-! ## The work on a step -/

/-- **Score increments and projections** (L3833-3882): the difference of the works is the signed work of the force differences up to `≪ p h`. -/
theorem work_to_signed (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |(I.work E (nearK E χ N) S' Z - I.work E (nearK E χ N) S' (I.ref E Z back)) - I.signedWork E Z (nearK E χ N) back S'| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.wts_work_to_signed χ hχ T pad Cf cf a ha r hr Cl ml m₁ ChaosF.Work.signed_scalar_unif

/-- **Reduction to the triple sum `signed:main`** (L3884-3998), with `r_* = ε N^{-ν₁/2}` and the exterior force cut at `d^♭/4`. -/
theorem signed_to_triple (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ back, ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |I.signedWork E Z (nearK E χ N) back S' - I.tripleSum E χ (nearK E χ N) (E.ε N * powScale (-10350) N) (Step.dFlat N) back (fun _ _ => 1) (Z (I.from' back)) S'| ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.signed_to_triple_proof χ hχ T pad Cf cf a ha r hr Cl ml m₁

/-- **`signed:main` for independent marks** (L4001-4128): a pure product test; `K` is `K^R` or a coarser smooth radial truncation with the same derivative bounds. -/
theorem triple_sum_test (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a CK : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Inner → I.InTime T → ∀ back, ∀ K : Pos → Pos, (∃ g : ℝ → ℝ, ∀ x, K x = g ‖x‖ • x) → ContDiffOn ℝ 2 K {x | x ≠ 0} → (∀ x, 2 < ‖x‖ → K x = 0) →
        (∀ x, x ≠ 0 → ‖fderiv ℝ K x‖ ≤ CK * (if ‖x‖ ≤ E.ε N then E.ε N ^ (-3 : ℝ) * (E.ε N / ‖x‖) ^ (1 + sigmaStar) else ‖x‖ ^ (-3 : ℝ))) →
      ∀ g : Phase → Phase → ℝ, Measurable (Function.uncurry g) → (∀ z z', g z z' = g z' z) → (∀ z z', |g z z'| ≤ 1) →
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
        ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
          |I.tripleSum E χ K (E.ε N * powScale (-10350) N) (Step.dFlat N) back g Z S| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) :=
  ChaosF.Proofs.triple_sum_test_proof χ hχ T pad Cf cf a CK ha

end S4

end ChaosF
