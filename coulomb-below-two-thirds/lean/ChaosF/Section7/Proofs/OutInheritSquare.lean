module

public import ChaosF.Section7.Proofs.SquareInherit
public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section3.Proofs.SparseCells

/-! The inherited square bound on the intersection of the shorter lists. -/

@[expose] public section

namespace ChaosF.Proofs

open S7 Set Finset

private lemma out_inherit_chain {N n : ℕ} (I : Step N) (sub : ℕ → Step N) (T : ℝ)
    (hn : 1 ≤ n) (ha : (sub 0).a = I.a) (hb : (sub (n - 1)).b = I.b)
    (hj : ∀ k < n - 1, (sub k).b = (sub (k + 1)).a)
    (ht : ∀ k < n, (sub k).InTime T) :
    ∃ t : ℕ → ℝ, t 0 = I.a ∧ t n = I.b ∧ Monotone t ∧
      ∀ k < n, t k = (sub k).a ∧ t (k + 1) = (sub k).b := by
  let t (k : ℕ) := if k < n then (sub k).a else I.b
  have hpair (k : ℕ) (hk : k < n) : t k = (sub k).a ∧ t (k + 1) = (sub k).b := by
    refine ⟨ite_eq_left hk, ?_⟩
    by_cases h : k + 1 < n
    · exact (ite_eq_left h).trans (hj k (by omega)).symm
    · have he : k = n - 1 := by omega
      exact (ite_eq_right h).trans (by rw [he, hb])
  refine ⟨t, (ite_eq_left (by omega)).trans ha, ite_eq_right (Nat.lt_irrefl n), ?_, hpair⟩
  apply monotone_nat_of_le_succ
  intro k
  by_cases hk : k < n
  · rw [(hpair k hk).1, (hpair k hk).2]
    exact (ht k hk).order
  · rw [show t k = I.b from ite_eq_right hk, show t (k + 1) = I.b from ite_eq_right (by omega)]

private lemma out_inherit_intersection {N n : ℕ} (S : ℕ → Finset (Fin N))
    (p : ℕ → ℝ) {A B : ℝ} (hA : 0 ≤ A) (hp : ∑ k ∈ range n, p k ≤ A * B)
    (hcard : ∀ k < n, ((S k)ᶜ.card : ℝ) ≤ A * p k) :
    ∃ S₀ : Finset (Fin N), (∀ k < n, S₀ ⊆ S k) ∧ (S₀ᶜ.card : ℝ) ≤ A ^ 2 * B := by
  classical
  let D := (range n).biUnion (fun k => (S k)ᶜ)
  refine ⟨Dᶜ, ?_, ?_⟩
  · intro k hk i hi
    by_contra h
    exact (mem_compl.mp hi) (mem_biUnion.mpr ⟨k, mem_range.mpr hk, mem_compl.mpr h⟩)
  · rw [compl_compl]
    calc
      _ ≤ ∑ k ∈ range n, ((S k)ᶜ.card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
      _ ≤ A * ∑ k ∈ range n, p k := by
        rw [mul_sum]
        exact sum_le_sum fun k hk => hcard k (mem_range.mp hk)
      _ ≤ A * (A * B) := mul_le_mul_of_nonneg_left hp hA
      _ = _ := by ring

theorem out_inherit_square (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z →
      ∀ (I : Step N) (U : Finset (Fin N)) (l' : ℝ), I.InTime T → I.d = scd1 N →
      ((I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N)) →
      likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ (n : ℕ) (sub : ℕ → Step N) (S : ℕ → Finset (Fin N)), 1 ≤ n →
        (n : ℝ) * l' ≤ 4 * I.h → (sub 0).a = I.a → (sub (n - 1)).b = I.b →
        (∀ k < n - 1, (sub k).b = (sub (k + 1)).a) →
        ∑ k ∈ range n, (sub k).P ≤ Cl * logScale N ^ ml * I.P →
        (∀ k < n, (sub k).h = l' ∧ scd1 N ≤ (sub k).d ∧ (sub k).InTime T ∧
          U ⊆ (sub k).J ∧ (sub k).IsList Z (Cl * logScale N ^ ml) m₁ (S k) ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S k, ∀ u ∈ Icc (sub k).a (sub k).b,
            ‖(sub k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S k, s i ^ 2 ≤ Cl * logScale N ^ ml * l') →
        ∃ S₀ : Finset (Fin N), (∀ k < n, S₀ ⊆ S k) ∧ (S₀ᶜ.card : ℝ) ≤ C * logScale N ^ m * I.P ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S₀, ∀ u ∈ Icc I.a I.b,
            ‖(Z u i).1 - (I.ref E Z back u i).1‖ ≤ s i) ∧
            ∑ i ∈ S₀, s i ^ 2 ≤ C * logScale N ^ m * (I.h ^ 4 / l') := by
  obtain ⟨C₀, hC₀, hsquare⟩ := square_inherit_proof T pad Cf cf
  let K := max 1 Cl
  have hK : 0 ≤ K := zero_le_one.trans (le_max_left _ _)
  let C := 1 + K ^ 2 + C₀ * K
  refine ⟨C, by dsimp [C]; positivity, ml + ml, 0, ?_⟩
  intro E hE hT N _ hN Z _ I U l' ht _ hsc hP n sub S hn hnl ha hb hj hp hlocal
  have hH : 0 < scH N := powScale_pos _ (by omega)
  obtain ⟨_, hHm, hmo⟩ := out_allowance_scales hN
  have hh' : 0 < l' ∧ l' ≤ I.h := by
    rcases hsc with ⟨hh, rfl⟩ | ⟨hh, rfl⟩
    · exact ⟨hH, hh ▸ hHm⟩
    · exact ⟨hH.trans_le hHm, hh ▸ hmo⟩
  have hh1 : I.h ≤ 1 := by
    have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
    have ho : sch1 N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn' (by norm_num [eta])
    rcases hsc with ⟨hh, _⟩ | ⟨hh, _⟩
    · rw [hh]; exact hmo.trans ho
    · exact hh ▸ ho
  have hP₀ : 0 ≤ I.P := (mul_nonneg (by unfold likelihoodScale; positivity)
    (div_nonneg (hh'.1.trans_le hh'.2).le hH.le)).trans hP
  let L := logScale N ^ ml
  have hL : 1 ≤ L := one_le_pow₀ (st_logScale_one hN)
  let A := K * L
  have hA : 0 ≤ A := mul_nonneg hK (zero_le_one.trans hL)
  have hA' : Cl * L ≤ A := mul_le_mul_of_nonneg_right (le_max_right _ _) (zero_le_one.trans hL)
  obtain ⟨s₀, _, hs₀⟩ := (hlocal 0 (by omega)).2.2.2.2.2 false
  have hClL : 0 ≤ Cl * L := nonneg_of_mul_nonneg_left
    ((sum_nonneg fun i _ => sq_nonneg (s₀ i)).trans hs₀) hh'.1
  obtain ⟨S₀, hsub, hmissing⟩ := out_inherit_intersection S (fun k => (sub k).P) hClL hp
    (fun k hk => (hlocal k hk).2.2.2.2.1.missing)
  obtain ⟨t, ht0, htn, hmono, hend⟩ := out_inherit_chain I sub T hn ha hb hj
    (fun k hk => (hlocal k hk).2.2.1)
  have hlen (k : ℕ) (hk : k < n) : t (k + 1) - t k ≤ l' := by
    rw [(hend k hk).1, (hend k hk).2, ← (hlocal k hk).1]
    exact (hlocal k hk).2.2.1.length
  have ht0' : 0 ≤ t 0 := ht0.symm ▸ ht.start
  have htn' : t n ≤ T := htn.symm ▸ ht.stop
  have hcoeff : A ^ 2 ≤ C * logScale N ^ (ml + ml) := by
    rw [pow_add]
    have h : K ^ 2 ≤ C := by dsimp [C]; nlinarith [mul_nonneg hC₀.le hK]
    change (K * L) ^ 2 ≤ C * (L * L)
    rw [mul_pow, pow_two L]
    exact mul_le_mul_of_nonneg_right h (mul_nonneg (zero_le_one.trans hL) (zero_le_one.trans hL))
  have hcoeff' : C₀ * A ≤ C * logScale N ^ (ml + ml) := by
    rw [pow_add]
    change C₀ * (K * L) ≤ C * (L * L)
    have h : C₀ * K ≤ C := by dsimp [C]; nlinarith [sq_nonneg K]
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h (zero_le_one.trans hL)).trans
      (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (zero_le_one.trans hL) hL) (by dsimp [C]; positivity))
  refine ⟨S₀, hsub, hmissing.trans (mul_le_mul_of_nonneg_right
    ((pow_le_pow_left₀ hClL hA' 2).trans hcoeff) hP₀), ?_⟩
  intro back
  obtain ⟨s, hs, hsum⟩ := hsquare E hE hT N Z n t I.h l' A hh'.1 hh'.2 hh1 hA hn hnl hmono
    ht0' htn' hlen S₀ (by
      intro k hk b
      obtain ⟨e, hdev, hsq⟩ := (hlocal k hk).2.2.2.2.2 b
      have hh := (hlocal k hk).1
      rw [(hend k hk).1, (hend k hk).2]
      refine ⟨e, ?_, ?_⟩
      · intro i hi u hu
        have hd := hdev i (hsub k hk hi) u hu
        rw [Step.dev, Prod.norm_def, max_le_iff, hh] at hd
        have hpos := hd.1
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh'.1.le),
          inv_mul_le_iff₀ hh'.1] at hpos
        exact ⟨hpos, hd.2⟩
      · exact (sum_le_sum_of_subset_of_nonneg (hsub k hk) fun i _ _ => sq_nonneg (e i)).trans
          (hsq.trans (mul_le_mul_of_nonneg_right hA' hh'.1.le))) back
  rw [ht0, htn] at hs
  exact ⟨s, hs, hsum.trans (mul_le_mul_of_nonneg_right hcoeff'
    (div_nonneg (by positivity) hh'.1.le))⟩

end ChaosF.Proofs
