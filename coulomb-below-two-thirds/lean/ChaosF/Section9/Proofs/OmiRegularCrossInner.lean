module

public import ChaosF.Section9.Proofs.OmiRegularShiftStep
public import ChaosF.Section9.Proofs.OmiRegularGrid
public import ChaosF.Section3.Proofs.HistoryLocal

/-! # Crossing work of exceptional groups on a canonical inner step -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 Set MeasureTheory Classical

theorem omi_regular_cross_inner (T pad Cf cf : ℝ) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0<C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T=T →
      ∀ N ≥ N₀, 2≤N → ∀ Z : ℝ → Config N, ∀ te : ℝ, ∀ R : Run N,
      R.Valid E Z te pad Cf cf r → ∀ j<nSteps (innerLen T N) te,
      let l := j / (nOuter T N * nInner T N)
      let I := R.inner E Z te j
      let D := R.block E Z te l
      let H := R.H l
      let U := R.U E Z te l
      ∀ X ⊆ I.Jᶜ,
        let Y := X.biUnion D.grp
        let a := I.a
        let b := I.b
        let δ := H.displacedImpulse D (b-D.t₀) - H.displacedImpulse D (a-D.t₀)
        let F := fun u i => Finset.univ.filter (fun j => j∉I.J ∧ j∉D.grp i ∧ ‖(Z u i).1-(Z u j).1‖ < S9.dm N)
        I.J = U ∧ (∀ i, i ∉ I.J → D.grp i ⊆ I.Jᶜ) ∧
        (∀ i ∈ X, (D.grp i).card ≤ r.m₀) ∧ Y.card ≤ X.card*r.m₀ ∧ 0 ≤ δ ∧
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, charge N * ‖E.K N ((Z u i).1-(Z u j).1)‖) ≤
          Y.card * (r.C * logScale N ^ r.m * (charge N / D.ε) * (1/sc eUm N + scH N/sc ehs N)) + δ ∧
        (∫ u in a..b, ∑ i ∈ Y, ∑ j ∈ F u i, S9.Fω E (Z u) i j) ≤
          Y.card * (C * logScale N ^ 4 * (charge N/D.ε) * (1+scH N/sc ehs N)) + δ := by
  by_cases hT : 0 < T
  · obtain ⟨C, hC, Ns, hs⟩ := omi_regular_shift_step T pad Cf cf r hr
    obtain ⟨Ng, hg⟩ := omi_regular_grid T hT
    refine ⟨C, hC, max Ns Ng, ?_⟩
    intro E hE hET N hn hN Z te R hR j hj
    let l := j / (nOuter T N * nInner T N)
    let D := R.block E Z te l
    let H := R.H l
    let I := R.inner E Z te j
    let U := R.U E Z te l
    obtain ⟨hl, hJ, ha, hab, hb, hlen⟩ :=
      hg N ((le_max_right _ _).trans hn) hN E hET R Z te j hj
    dsimp only
    intro X hx
    let Y := X.biUnion D.grp
    have hl' : l < nSteps (blockLen E.T N) te := by rwa [hET]
    obtain ⟨hReady, hh, _, _, _⟩ := hR l hl'
    have ho : ∀ i, i ∉ I.J → D.grp i ⊆ I.Jᶜ := by
      intro i hi k hk
      rw [hJ] at hi ⊢
      exact Finset.mem_compl.mpr (grp_before_disj D H hReady.physical.omitted hi hk)
    have hm (i : Fin N) (hi : i ∈ X) : (D.grp i).card ≤ r.m₀ := by
      have hiJ : i ∉ I.J := Finset.mem_compl.mp (hx hi)
      rw [hJ] at hiJ
      exact hReady.ref.size i (fun hO => hiJ (Finset.mem_union_left _ hO))
    have hY : Y ⊆ Uᶜ := by
      intro i hi
      obtain ⟨k, hk, hki⟩ := Finset.mem_biUnion.mp hi
      change i ∈ (R.U E Z te (j / (nOuter T N * nInner T N)))ᶜ
      rw [← hJ]
      exact ho k (Finset.mem_compl.mp (hx hk)) hki
    have hcard : Y.card ≤ X.card * r.m₀ := by
      calc
        _ ≤ ∑ i ∈ X, (D.grp i).card := Finset.card_biUnion_le
        _ ≤ ∑ _i ∈ X, r.m₀ := Finset.sum_le_sum hm
        _ = _ := by simp
    have hδ : 0 ≤ H.displacedImpulse D (I.b-D.t₀) - H.displacedImpulse D (I.a-D.t₀) :=
      omi_regular_disp_nonneg hN D hReady.physical H hh (sub_nonneg.mpr ha)
        (sub_le_sub_right hab _) (by linarith only [hb])
    have hcross := hs E hE hET N ((le_max_left _ _).trans hn) hN Z te R hR l hl
      Y hY I.a I.b ha hab hb hlen
    refine ⟨hJ, ho, hm, hcard, hδ, ?_⟩
    rw [hJ]
    exact hcross
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro E hE hET
    exact False.elim (hT (hET ▸ hE.data.T_pos))

end ChaosF.Proofs
