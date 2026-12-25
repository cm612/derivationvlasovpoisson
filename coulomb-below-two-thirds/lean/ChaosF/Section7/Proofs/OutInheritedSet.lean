module

public import ChaosF.Section7.Proofs.OutInheritTrim
public import ChaosF.Section4.Proofs.ContactRefFree
public import ChaosF.Section6.Proofs.PairCapScales

/-! The inherited omitted set for both longer step lengths. -/

@[expose] public section

namespace ChaosF.Proofs

open S7 Set

private lemma out_inherited_cover {N : ℕ} (sub : ℕ → Step N) (u : ℝ)
    (n : ℕ) (hn : 1 ≤ n) (hj : ∀ k < n - 1, (sub k).b = (sub (k + 1)).a)
    (hu : u ∈ Icc (sub 0).a (sub (n - 1)).b) :
    ∃ k < n, u ∈ Icc (sub k).a (sub k).b := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hk : (sub n).a ≤ u
    · exact ⟨n, Nat.lt_succ_self n, ⟨hk, hu.2⟩⟩
    have hn' : 1 ≤ n := by
      by_contra! h
      have he : n = 0 := by omega
      exact hk (he.symm ▸ hu.1)
    have he : (sub (n - 1)).b = (sub n).a := by
      have h := hj (n - 1) (by omega)
      rwa [show n - 1 + 1 = n by omega] at h
    obtain ⟨k, hk', hku⟩ :=
      ih hn' (fun k h => hj k (by omega)) ⟨hu.1, he.symm ▸ (lt_of_not_ge hk).le⟩
    exact ⟨k, by omega, hku⟩

private lemma out_inherited_scale (Cf c : ℝ) (hc : c ≤ eta) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N → ∀ I : Step N, I.d = scd1 N →
      (I.h = scHm N ∨ I.h = sch1 N) →
      Cf * I.h ^ 2 ≤ (N : ℝ) ^ (-c) * I.d / 2 := by
  let B := max 1 Cf
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨N₀, hsmall⟩ := cap_small_power (48000 * eta) (1 / (2 * B))
    (by norm_num [eta]) (by positivity)
  refine ⟨N₀, ?_⟩
  intro N hN₀ hN I hd hh
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hp : (0 : ℝ) < N := zero_lt_one.trans_le hn
  have hsc : I.h ^ 2 ≤ (N : ℝ) ^ (-(48000 * eta)) * ((N : ℝ) ^ (-c) * I.d) := by
    rw [hd]
    rcases hh with hh | hh <;> rw [hh] <;>
      simp only [scHm, sch1, scd1, powScale, ← Real.rpow_mul_natCast hp.le, ← Real.rpow_add hp] <;>
      apply Real.rpow_le_rpow_of_exponent_le hn <;>
      norm_num [eta] at hc ⊢ <;> linarith
  have hd₀ : 0 ≤ I.d := by rw [hd]; exact (Real.rpow_pos_of_pos hp _).le
  have hq : 0 ≤ (N : ℝ) ^ (-c) * I.d := mul_nonneg (Real.rpow_nonneg hp.le _) hd₀
  have hcoef : B * (N : ℝ) ^ (-(48000 * eta)) ≤ 1 / 2 := by
    have h := (le_div_iff₀ (show 0 < 2 * B by positivity)).mp (hsmall N hN₀)
    linarith only [show 2 * (B * (N : ℝ) ^ (-(48000 * eta))) ≤ 1 by nlinarith only [h]]
  calc
    _ ≤ B * I.h ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    _ ≤ B * ((N : ℝ) ^ (-(48000 * eta)) * ((N : ℝ) ^ (-c) * I.d)) :=
      mul_le_mul_of_nonneg_left hsc hB.le
    _ ≤ _ := by
      rw [← mul_assoc, div_eq_mul_inv, mul_comm _ (2 : ℝ)⁻¹]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hcoef) hq

theorem out_inherited_set (T pad Cf cf Cl : ℝ) (ml m₁ : ℕ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Z : ℝ → Config N, E.Solution Z → ∀ (I : Step N) (U : Finset (Fin N)) (l' : ℝ), I.InTime T → I.d = scd1 N →
      ((I.h = scHm N ∧ l' = scH N) ∨ (I.h = sch1 N ∧ l' = scHm N)) → likelihoodScale N * (I.h / scH N) ≤ I.P →
      ∀ (n : ℕ) (sub : ℕ → Step N) (S : ℕ → Finset (Fin N)), 1 ≤ n → (n : ℝ) * l' ≤ 4 * I.h → (sub 0).a = I.a → (sub (n - 1)).b = I.b → (∀ k < n - 1, (sub k).b = (sub (k + 1)).a) →
        ∑ k ∈ Finset.range n, (sub k).P ≤ Cl * logScale N ^ ml * I.P →
        (∀ k < n, (sub k).h = l' ∧ scd1 N ≤ (sub k).d ∧ (sub k).InTime T ∧ U ⊆ (sub k).J ∧ (sub k).IsList Z (Cl * logScale N ^ ml) m₁ (S k) ∧
          ∀ back, ∃ s : Fin N → ℝ, (∀ i ∈ S k, ∀ u ∈ Icc (sub k).a (sub k).b, ‖(sub k).dev E Z back u i‖ ≤ s i) ∧ ∑ i ∈ S k, s i ^ 2 ≤ Cl * logScale N ^ ml * l') →
        ∃ J : Finset (Fin N), (∀ k < n, (S k)ᶜ ⊆ J) ∧ Inherited E Z { I with J := J } U c (C * logScale N ^ m) := by
  classical
  obtain ⟨c₁, C, hc₁, hC, m, N₁, htrim⟩ := out_inherit_trim T pad Cf cf Cl ml m₁
  let c := min c₁ eta
  have hc : 0 < c := lt_min hc₁ (by norm_num [eta])
  obtain ⟨N₂, hscale⟩ := out_inherited_scale Cf c (min_le_right _ _)
  refine ⟨c, C, hc, hC, m, max N₁ N₂, ?_⟩
  intro E hE hT N hN₀ hN Z hZ I U l' ht hd hsc hP n sub S hn hnl ha hb hj hp hlocal
  obtain ⟨S₀, hsub, hcard, herror⟩ := htrim E hE hT N (le_of_max_le_left hN₀) hN
    Z hZ I U l' ht hd hsc hP n sub S hn hnl ha hb hj hp hlocal
  have hh : I.h = scHm N ∨ I.h = sch1 N := hsc.imp And.left And.left
  have hn' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ : (0 : ℝ) < N := zero_lt_one.trans_le hn'
  have hh₀ : 0 < I.h := by rcases hh with h|h <;> rw [h] <;> exact Real.rpow_pos_of_pos hn₀ _
  have hd₀ : 0 ≤ I.d := by rw [hd]; exact (Real.rpow_pos_of_pos hn₀ _).le
  have hmono : (N : ℝ) ^ (-c₁) * I.d / 2 ≤ (N : ℝ) ^ (-c) * I.d / 2 := by
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn' (neg_le_neg (min_le_left _ _))) hd₀) (by norm_num)
  have hfree := hscale N (le_of_max_le_right hN₀) hN I hd hh
  refine ⟨S₀ᶜ, fun k hk => Finset.compl_subset_compl.mpr (hsub k hk), ?_⟩
  refine ⟨?_, hcard, ?_, ?_⟩
  · intro i hi
    exact Finset.mem_compl.mpr fun hs =>
      Finset.disjoint_left.mp ((hlocal 0 (by omega)).2.2.2.2.1).avoid
        (hsub 0 (by omega) hs) ((hlocal 0 (by omega)).2.2.2.1 hi)
  · intro i hi u hu back
    have hi' : i ∈ S₀ := by simpa using hi
    have he := (herror i hi' u hu back).trans hmono
    have hf := contact_ref_free I E Z hE (hT.symm ▸ ht) hh₀ back i u hu
    have hhalf : (N : ℝ) ^ (-c) * I.d / 2 ≤ (N : ℝ) ^ (-c) * I.d :=
      by linarith [mul_nonneg (Real.rpow_nonneg hn₀.le (-c)) hd₀]
    refine ⟨he.trans hhalf, ?_⟩
    exact (norm_sub_le_norm_sub_add_norm_sub _ (I.ref E Z back u i).1 _).trans
      ((add_le_add he (hf.trans hfree)).trans_eq (by ring))
  · intro i hi j hjU u hu
    have hi' : i ∈ S₀ := by simpa using hi
    have hu' : u ∈ Icc (sub 0).a (sub (n - 1)).b := by rwa [ha, hb]
    obtain ⟨k, hk, hku⟩ := out_inherited_cover sub u n hn hj hu'
    have hlist := (hlocal k hk).2.2.2.2.1
    have hin := hsub k hk hi'
    have hj' := (hlocal k hk).2.2.2.1 hjU
    apply lt_of_not_ge
    intro hclose
    apply Finset.disjoint_left.mp hlist.avoid _ hj'
    apply hlist.closed i hin
    simp only [Step.comp, Finset.mem_filter, Finset.mem_univ, true_and]
    have hne : i ≠ j := fun e => Finset.disjoint_left.mp hlist.avoid (e ▸ hin) hj'
    exact ((SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨hne, Or.inl ⟨u, hku, hclose.trans (hd.symm ▸ (hlocal k hk).2.1)⟩⟩ :
        ((sub k).graph Z).Adj i j).reachable

end ChaosF.Proofs
