module
public import ChaosF.Section4.Proofs.RatioBound

/-! # `S4.ratio_bound`: the simultaneous half bound (`ratio_full_half`) and the exact estimate (`ratio_bound_of_half`), with the exterior bound `a₁ i + a₁ j` on each near pair. -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Finset Classical
open ChaosF.S4
set_option backward.isDefEq.respectTransparency false

theorem ratio_bound_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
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
              ∑ l ∈ ({i, j} : Finset (Fin N)), ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z (I.from' back) l) (Z (I.from' back) k) ≤ I.d), I.h * I.pb E back (Z (I.from' back) l) (Z (I.from' back) k) / I.pr E back z z')) := by
  obtain ⟨C, hC, m, n₁, h₁⟩ := ratio_bound_of_half χ hχ T pad Cf cf Cl ml m₁
  by_cases hCf : 0 < Cf
  · obtain ⟨n₂, h₂⟩ := ratio_full_half pad Cf cf Cl hCf ml m₁
    refine ⟨C, hC, m, max n₁ n₂, ?_⟩
    intro E hE hT N hN hN2 I hI ht Z hZ δ S hδ hlist back hp a₁ hext hsmall i hi j hj hij hn
    have hpos : ∀ l ∈ S, 0 ≤ I.h ^ 2 * a₁ l := fun l hl =>
      (norm_nonneg _).trans (hext l hl I.a ⟨le_rfl, ht.order⟩)
    have hpair : ∀ i ∈ S, ∀ j ∈ S, ∀ l ∈ ({i, j} : Finset (Fin N)), ∀ t ∈ Icc I.a I.b,
        ‖∫ u in (I.from' back)..t, (t - u) • (∑ k ∈ Finset.univ.erase l, charge N • outForce χ E.ζ (E.ε N) I.d ((Z u l).1 - (Z u k).1) -
          ChaosF.E E.f u (I.ref E Z back u l).1)‖ ≤ I.h ^ 2 * (a₁ i + a₁ j) := by
      intro i hi j hj l hl t htt
      rcases Finset.mem_insert.1 hl with rfl | hl
      · refine (hext l hi t htt).trans ?_
        have := hpos j hj
        rw [mul_add]; linarith
      · rw [Finset.mem_singleton] at hl
        subst hl
        refine (hext l hj t htt).trans ?_
        have := hpos i hi
        rw [mul_add]; linarith
    have hhalf := h₂ N (le_trans (le_max_right _ _) hN) hN2 I hI E hE (hT.symm ▸ ht) Z hZ χ hχ δ S hδ hlist back hp
      (fun i hi j hj hij hn => ⟨a₁ i + a₁ j, hsmall i hi j hj hij hn, hpair i hi j hj⟩)
    exact h₁ E hE hT N (le_trans (le_max_left _ _) hN) hN2 I hI ht Z hZ δ S hδ hlist back hp hhalf i hi j hj hij hn
      (a₁ i + a₁ j) (hsmall i hi j hj hij hn) (hpair i hi j hj)
  · exact ⟨1, one_pos, 0, 0, fun E hE => absurd hE.data.C_pos hCf⟩

end ChaosF.Proofs
