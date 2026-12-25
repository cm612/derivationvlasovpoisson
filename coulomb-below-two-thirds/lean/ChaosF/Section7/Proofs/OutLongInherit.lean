module

public import ChaosF.Section7.Proofs.OutLongPartition
public import ChaosF.Section7.Proofs.OutLongBudget

/-! # Inheriting the outer-step set from the auxiliary lists -/

@[expose] public section

namespace ChaosF.Proofs

open Set S7

/-- The consecutive auxiliary lists satisfy the inheritance premises of the
outer step, with their allowances paid by the outer budget. -/
theorem out_long_inherit
    (hin : ∀ (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ),
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ (I : Step N) (U : Finset (Fin N)) (l' : ℝ), I.InTime T → I.d = scd1 N →
      ((I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N)) → likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ (n : ℕ) (sub : ℕ → Step N) (S : ℕ → Finset (Fin N)), 1 ≤ n → (n : ℝ) * l' ≤ 4 * I.h → (sub 0).a = I.a → (sub (n - 1)).b = I.b → (∀ k < n - 1, (sub k).b = (sub (k + 1)).a) →
        ∑ k ∈ Finset.range n, (sub k).P ≤ Cl * logScale N ^ ml * I.P →
        (∀ k < n, (sub k).h = l' ∧ scd1 N ≤ (sub k).d ∧ (sub k).InTime T ∧ U ⊆ (sub k).J ∧ (sub k).IsList Z (Cl * logScale N ^ ml) m₁ (S k) ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S k, ∀ u ∈ Icc (sub k).a (sub k).b, ‖(sub k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S k, s i ^ 2 ≤ Cl * logScale N ^ ml * l') →
        ∃ J : Finset (Fin N), (∀ k < n, (S k)ᶜ ⊆ J) ∧ Inherited E Z { I with J := J } U c (C * logScale N ^ m))
    (T pad Cf cf Cl : ℝ) (hCl : 0 < Cl) (ml m₁ : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N ≥ N₀, 2 ≤ N →
        ∀ Z : ℝ → Config N, E.Solution Z → ∀ (R : Run N) (te : ℝ) (jo : ℕ),
        jo < nSteps (outerLen T N) te →
        (∀ J I, IsLong R E Z te J jo I → I.InTime T ∧ likelihoodScale N * (I.h / scH N) ≤ I.P) →
        ∀ (χ : ℝ → ℝ) (c₀ : ℝ),
        (∀ k : ℕ, (auxStep R E Z te ∅ jo k).a < (auxStep R E Z te ∅ jo k).b →
          ∃ J S₁ S₀ : Finset (Fin N),
            Inherited E Z (auxStep R E Z te J jo k) (outU R E Z te jo) c₀ (Cl * logScale N ^ ml) ∧
            LongLists (auxStep R E Z te J jo k) E χ Z c₀ (Cl * logScale N ^ ml) m₁ S₁ S₀) →
        ∃ J : Finset (Fin N),
          Inherited E Z (outStep R E Z te J jo) (outU R E Z te jo) c (C * logScale N ^ m) := by
  classical
  by_cases hT : 0 < T
  swap
  · exact ⟨1, 1, one_pos, one_pos, 0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨Np, hpartition⟩ := out_long_partition T hT
  obtain ⟨c, C, hc, hC, m, Ni, hInherit⟩ := hin T pad Cf cf (Cl + 4) ml m₁
  refine ⟨c, C, hc, hC, m, max Np Ni, ?_⟩
  intro E hE hET N hN hN2 Z hZ R te jo hjo hallow χ c₀ hAux
  let I := outStep R E Z te ∅ jo
  let U := outU R E Z te jo
  have hjoE : jo < nSteps (outerLen E.T N) te := by rwa [hET]
  obtain ⟨n, hn, hcount, ha, hb, hadj, hpos⟩ :=
    hpartition N ((le_max_left _ _).trans hN) hN2 R E Z te jo hET hjo
  have hlocal (k : ℕ) (hk : k < n) := hAux k (hpos k hk)
  choose! J S₁ S₀ hNested hLists using hlocal
  let A := fun k => auxStep R E Z te (J k) jo k
  have hshort (k : ℕ) (hk : k < n) : IsLong R E Z te (J k) jo (A k) :=
    IsLong.aux k hjoE (hpos k hk)
  have hOuter : IsLong R E Z te ∅ jo I := IsLong.outer hjoE
  obtain ⟨ht, hP⟩ := hallow ∅ I hOuter
  let L := logScale N ^ ml
  have hL : 1 ≤ L := one_le_pow₀ (mid_logScale_one_le N hN2)
  have hcoeff : Cl * L ≤ (Cl + 4) * L := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
  have hfour : 4 ≤ (Cl + 4) * L := by
    calc
      _ ≤ Cl + 4 := by linarith
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hL
  have hsc : 0 ≤ scHm N := by unfold scHm powScale; positivity
  have hP0 : 0 ≤ I.P := by
    refine (show 0 ≤ likelihoodScale N * (sch1 N / scH N) by
      unfold likelihoodScale sch1 scH powScale
      positivity).trans hP
  have hsum : (∑ k ∈ Finset.range n, (A k).P) ≤ (Cl + 4) * L * I.P :=
    (out_long_budget hN2 R E Z te jo n J hcount).trans (mul_le_mul_of_nonneg_right hfour hP0)
  have hdata (k : ℕ) (hk : k < n) : (A k).h = scHm N ∧ scd1 N ≤ (A k).d ∧
      (A k).InTime T ∧ U ⊆ (A k).J ∧ (A k).IsList Z ((Cl + 4) * L) m₁ (S₀ k) ∧
      ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S₀ k, ∀ u ∈ Set.Icc (A k).a (A k).b,
        ‖(A k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S₀ k, s i ^ 2 ≤ (Cl + 4) * L * scHm N := by
    obtain ⟨hAt, hAp⟩ := hallow (J k) (A k) (hshort k hk)
    have hAp0 : 0 ≤ (A k).P :=
      (mul_nonneg (by unfold likelihoodScale; positivity)
        (div_nonneg (show 0 ≤ (A k).h from hsc) (by unfold scH powScale; positivity))).trans hAp
    have hlist := (hLists k hk).list.contact.list
    refine ⟨rfl, le_rfl, hAt, (hNested k hk).sub, ?_, ?_⟩
    · exact ⟨hlist.closed, hlist.avoid, hlist.bounded, hlist.speed,
        hlist.missing.trans (mul_le_mul_of_nonneg_right hcoeff hAp0)⟩
    · intro back
      obtain ⟨s, hdev, hs⟩ := (hLists k hk).list.square back
      exact ⟨s, hdev, hs.trans (mul_le_mul_of_nonneg_right hcoeff hsc)⟩
  obtain ⟨J', _, hInherited⟩ := hInherit E hE hET N ((le_max_right _ _).trans hN) hN2
    Z hZ I U (scHm N) ht rfl (Or.inr ⟨rfl, rfl⟩) hP n A S₀ hn hcount ha hb hadj hsum hdata
  exact ⟨J', hInherited⟩

end ChaosF.Proofs
