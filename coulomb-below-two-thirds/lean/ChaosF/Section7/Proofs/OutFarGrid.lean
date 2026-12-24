module

public import ChaosF.Section4.StepDefs
public import ChaosF.Section2.Proofs.LikCharacteristicsTransport
public import ChaosF.Section7.Proofs.OutFarMesh
public import ChaosF.Section7.Proofs.OutFarRow

/-! # Centred far rows on the reference grid of a step -/

@[expose] public section

namespace ChaosF.Proofs

open Set Classical

/-- Every time on the step has a nearby grid time whose reference array satisfies
the centred far-row estimate. -/
theorem out_ref_grid (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.InTime T → ∀ back,
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw E.f (I.from' back) N) G ∧
          ∀ Z ∈ G, ∀ u ∈ Icc I.a I.b, ∃ v ∈ Icc I.a I.b, |u - v| ≤ (N : ℝ) ^ (-10 : ℝ) ∧
            ∀ i, let r₀ := scD N * likelihoodScale N ^ (1 / 3 : ℝ)
              ‖∑ k ∈ Finset.univ.erase i, charge N • outForce χ E.ζ (E.ε N) r₀
                  ((I.path E back v (Z i)).1 - (I.path E back v (Z k)).1) -
                ChaosF.E E.f v (I.path E back v (Z i)).1‖ ≤ C * r₀ := by
  obtain ⟨C, hC, Nr, hr⟩ := out_far_centred_row χ hχ T pad Cf cf ((a + 1) + 1) (by linarith)
  obtain ⟨Nm, hm⟩ := out_mesh_good (a + 1) 11
  obtain ⟨Nt, ht⟩ := exists_nat_ge (T + 2)
  refine ⟨C, hC, max Nr (max Nm Nt), ?_⟩
  intro E hE hT N hN hN2 I hI back
  have hNr : Nr ≤ N := by omega
  have hNm : Nm ≤ N := by omega
  have hNt : Nt ≤ N := by omega
  have hTN : T + 2 ≤ (N : ℝ) := ht.trans (by exact_mod_cast hNt)
  obtain ⟨S, hSsize, hS, hcover⟩ := out_mesh_cover hN2 hI.order
  have hcard : (S.card : ℝ) ≤ (N : ℝ) ^ (11 : ℕ) := by
    refine hSsize.trans ?_
    calc
      (I.b - I.a + 2) * (N : ℝ) ^ (10 : ℕ) ≤ (N : ℝ) * (N : ℝ) ^ (10 : ℕ) :=
        mul_le_mul_of_nonneg_right (by linarith [hI.start, hI.stop]) (by positivity)
      _ = _ := by rw [pow_succ (N : ℝ) 10, mul_comm]
  have hstep {v : ℝ} (hv : v ∈ Icc I.a I.b) : v ∈ Icc 0 T :=
    ⟨hI.start.trans hv.1, hv.2.trans hI.stop⟩
  have hlaunch : I.from' back ∈ Icc I.a I.b := by
    unfold Step.from'
    split
    · exact ⟨hI.order, le_rfl⟩
    · exact ⟨le_rfl, hI.order⟩
  have hpadded {v : ℝ} (hv : v ∈ Icc I.a I.b) : v ∈ paddedWindow E.T pad := by
    have hs := hstep hv
    rw [hT]
    exact ⟨by linarith [hs.1, hE.data.pad_pos], by linarith [hs.2, hE.data.pad_pos]⟩
  choose G hG hGrows using fun v : {v : ℝ // v ∈ S} =>
    hr E hE hT N hNr hN2 v (hstep (hS v v.2))
  let A := fun v : ℝ => if hv : v ∈ S then G ⟨v, hv⟩ else Set.univ
  let F := fun v (Z : Config N) i => I.path E back v (Z i)
  have hF (v : ℝ) (hv : v ∈ S) :
      MeasureTheory.MeasurePreserving (F v) (productLaw E.f (I.from' back) N)
        (productLaw E.f v N) :=
    characteristics_transport_proof hE.data hE.flow N (hpadded (hS v hv)) (hpadded hlaunch)
  have hA (v : ℝ) (hv : v ∈ S) : SampleGood ((a + 1) + 1) 1 (productLaw E.f v N) (A v) := by
    simpa only [A, dif_pos hv] using hG ⟨v, hv⟩
  obtain ⟨H, hH, hHgrid⟩ :=
    hm N hNm S hcard (productLaw E.f (I.from' back) N) (fun v => productLaw E.f v N) F A hF hA
  refine ⟨H, hH, ?_⟩
  intro Z hZ u hu
  obtain ⟨v, hv, huv⟩ := hcover u hu
  have hzv : F v Z ∈ G ⟨v, hv⟩ := by
    simpa only [A, dif_pos hv] using hHgrid Z hZ v hv
  exact ⟨v, hS v hv, huv, hGrows ⟨v, hv⟩ (F v Z) hzv⟩

end ChaosF.Proofs
