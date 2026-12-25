module

public import ChaosF.Section6.Proofs.PairCap
public import ChaosF.Section6.Proofs.CoarseTests
public import ChaosF.Section6.Proofs.TestedFamily
public import ChaosF.Section4.Proofs.TestedAnd
public import ChaosF.Section4.Proofs.PartitionLengths
public import ChaosF.Section4.Proofs.FdiffInnerGrid
public import ChaosF.Section7.RestartDefs

/-! # Common tools for the restart nodes: exchange of the lists, sums over pairs, the tests for the canonical lists -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF.S6 ChaosF.S7

theorem rst_card_sdiff {α : Type*} [Fintype α] [DecidableEq α] (S Ca Cb T : Finset α) (hT : S ∩ Ca ∩ Cb = T) :
    ((Ca \ T).card : ℝ) ≤ (Sᶜ.card : ℝ) + (Cbᶜ.card : ℝ) ∧ ((Cb \ T).card : ℝ) ≤ (Sᶜ.card : ℝ) + (Caᶜ.card : ℝ) := by
  subst hT
  constructor
  · have h : Ca \ (S ∩ Ca ∩ Cb) ⊆ Sᶜ ∪ Cbᶜ := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at hx ⊢
      tauto
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  · have h : Cb \ (S ∩ Ca ∩ Cb) ⊆ Sᶜ ∪ Caᶜ := by
      intro x hx
      simp only [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_union, Finset.mem_compl] at hx ⊢
      tauto
    exact_mod_cast (Finset.card_le_card h).trans (Finset.card_union_le _ _)

/-- A sum over the pairs `i < j` of a sublist against the sum of the absolute values over all ordered pairs. -/
theorem rst_lt_sum_abs {N : ℕ} {T S : Finset (Fin N)} (h : T ⊆ S) (g : Fin N → Fin N → ℝ) :
    |∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g i j| ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, |g i j| := by
  have hsub (i : Fin N) : T.filter (fun j => i < j) ⊆ S.erase i := by
    intro j hj
    rw [Finset.mem_filter] at hj
    exact Finset.mem_erase.mpr ⟨(ne_of_lt hj.2).symm, h hj.1⟩
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_sum fun i _ => (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (hsub i) fun _ _ _ => abs_nonneg _)).trans ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg h fun _ _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _

/-- Removal of labels from a signed sum of a symmetric family with bounded rows. -/
theorem rst_signed_delete {N : ℕ} {T S : Finset (Fin N)} (h : T ⊆ S) (g : Fin N → Fin N → ℝ) (hg : ∀ i j, g i j = g j i)
    (B : ℝ) (hB : ∀ i ∈ S, ∑ j ∈ S.erase i, |g i j| ≤ B) :
    |∑ i ∈ T, ∑ j ∈ T.filter (fun j => i < j), g i j| ≤
      |∑ i ∈ S, ∑ j ∈ S.filter (fun j => i < j), g i j| + ((S \ T).card : ℝ) * B := by
  have key (U : Finset (Fin N)) : ∑ i ∈ U, ∑ j ∈ U.filter (fun j => i < j), g i j =
      ∑ p ∈ (U ×ˢ U).filter (fun p => p.1 < p.2), g p.1 p.2 := by
    rw [Finset.sum_filter, Finset.sum_product]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_filter _ _
  rw [key T, key S]
  set PS := (S ×ˢ S).filter (fun p : Fin N × Fin N => p.1 < p.2) with hPS
  set PT := (T ×ˢ T).filter (fun p : Fin N × Fin N => p.1 < p.2) with hPT
  have hsub : PT ⊆ PS := by
    intro p hp
    simp only [hPS, hPT, Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨h hp.1.1, h hp.1.2⟩, hp.2⟩
  let φ : Fin N × Fin N → Σ _ : Fin N, Fin N := fun p => if p.1 ∈ T then ⟨p.2, p.1⟩ else ⟨p.1, p.2⟩
  have hφ (p : Fin N × Fin N) : |g (φ p).1 (φ p).2| = |g p.1 p.2| := by
    unfold φ
    split
    · rw [hg]
    · rfl
  have hmem : (PS \ PT).image φ ⊆ (S \ T).sigma (fun i => S.erase i) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    simp only [hPS, hPT, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_product] at hp
    obtain ⟨⟨⟨h1, h2⟩, hlt⟩, hn⟩ := hp
    rw [Finset.mem_sigma]
    unfold φ
    split
    · rename_i hT1
      have hT2 : p.2 ∉ T := fun hT2 => hn ⟨⟨hT1, hT2⟩, hlt⟩
      exact ⟨Finset.mem_sdiff.mpr ⟨h2, hT2⟩, Finset.mem_erase.mpr ⟨ne_of_lt hlt, h1⟩⟩
    · rename_i hT1
      exact ⟨Finset.mem_sdiff.mpr ⟨h1, hT1⟩, Finset.mem_erase.mpr ⟨(ne_of_lt hlt).symm, h2⟩⟩
  have hinj : Set.InjOn φ ↑(PS \ PT) := by
    intro p hp q hq hpq
    simp only [Finset.coe_sdiff, Set.mem_sdiff, Finset.mem_coe, hPS, Finset.mem_filter] at hp hq
    have hp' := hp.1.2
    have hq' := hq.1.2
    unfold φ at hpq
    split at hpq <;> split at hpq <;> simp only [Sigma.mk.injEq, heq_eq_eq] at hpq <;> obtain ⟨e1, e2⟩ := hpq
    · exact Prod.ext e2 e1
    · rw [e1, e2] at hp'
      exact absurd (hp'.trans hq') (lt_irrefl _)
    · rw [e1, e2] at hp'
      exact absurd (hp'.trans hq') (lt_irrefl _)
    · exact Prod.ext e1 e2
  have hbound : ∑ p ∈ PS \ PT, |g p.1 p.2| ≤ ((S \ T).card : ℝ) * B := by
    calc ∑ p ∈ PS \ PT, |g p.1 p.2| = ∑ q ∈ (PS \ PT).image φ, |g q.1 q.2| := by
          rw [Finset.sum_image hinj]
          exact Finset.sum_congr rfl fun p _ => (hφ p).symm
      _ ≤ ∑ q ∈ (S \ T).sigma (fun i => S.erase i), |g q.1 q.2| :=
          Finset.sum_le_sum_of_subset_of_nonneg hmem fun _ _ _ => abs_nonneg _
      _ = ∑ i ∈ S \ T, ∑ j ∈ S.erase i, |g i j| := Finset.sum_sigma _ _ _
      _ ≤ ∑ _i ∈ S \ T, B := Finset.sum_le_sum fun i hi => hB i (Finset.mem_sdiff.mp hi).1
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
  have hsplit := Finset.sum_sdiff (f := fun p : Fin N × Fin N => g p.1 p.2) hsub
  have : ∑ p ∈ PT, g p.1 p.2 = ∑ p ∈ PS, g p.1 p.2 - ∑ p ∈ PS \ PT, g p.1 p.2 := by
    rw [← hsplit]; ring
  rw [this]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  exact (Finset.abs_sum_le_sum_abs _ _).trans hbound

/-- Exchange of the two canonical lists for a common sublist `T`, with the price of a label. -/
theorem rst_exchange {N : ℕ} {Ca Cb T : Finset (Fin N)} (ha : T ⊆ Ca) (hb : T ⊆ Cb) (Fa Fb : Finset (Fin N) → ℝ)
    (Cp s2 : ℝ) (hpa : ∀ Q : Finset (Fin N), |Fa Ca - Fa (Ca \ Q)| ≤ Cp * Q.card * s2)
    (hpb : ∀ Q : Finset (Fin N), |Fb Cb - Fb (Cb \ Q)| ≤ Cp * Q.card * s2) :
    |Fa Ca - Fb Cb| ≤ Cp * (Ca \ T).card * s2 + Cp * (Cb \ T).card * s2 + |Fa T - Fb T| := by
  have h1 := hpa (Ca \ T)
  have h2 := hpb (Cb \ T)
  rw [Finset.sdiff_sdiff_eq_self ha] at h1
  rw [Finset.sdiff_sdiff_eq_self hb] at h2
  have : Fa Ca - Fb Cb = (Fa Ca - Fa T) + (Fa T - Fb T) - (Fb Cb - Fb T) := by ring
  rw [this]
  refine (abs_sub _ _).trans ?_
  have := abs_add_le (Fa Ca - Fa T) (Fa T - Fb T)
  linarith

theorem rst_tested_mono {N : ℕ} {E : Env} {a : ℝ} {mt : ℕ} {Q Q' : (ℝ → Config N) → ℝ → Prop} (h : Tested E a mt Q)
    (hQ : ∀ te ∈ obsMesh E.T N, ∀ Z : ℝ → Config N, E.Solution Z → Q Z te → Q' Z te) : Tested E a mt Q' := by
  obtain ⟨T, G, hc, ht, h⟩ := h
  exact ⟨T, G, hc, ht, fun te hte Z hZ hm => hQ te hte Z hZ (h te hte Z hZ hm)⟩

theorem rst_logScale_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have h : (4 : ℝ) ≤ 2 * (N : ℝ) := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  change 1 ≤ Real.log (2 * (N : ℝ))
  rw [Real.le_log_iff_exp_le (by linarith)]
  exact le_trans (le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))) h

theorem rst_p_one {N : ℕ} (hN : 2 ≤ N) : 1 ≤ likelihoodScale N := by
  unfold likelihoodScale
  exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by omega)) (by norm_num [eta])

theorem rst_sStar2_nonneg (E : Env) (N : ℕ) : 0 ≤ sStar2 E N := by
  unfold sStar2 Env.ε coreRadius charge
  positivity

/-- The canonical lists at the launch times miss `≤ C L^m p` labels: one test for each observation time, step and end.
The statement is used under the standing hypotheses at the launch time, which the path data provide. -/
theorem rst_canon_tested (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) :
    ∃ m₀ : ℕ, ∀ m₁ ≥ m₀, ∀ a : ℝ, 0 < a → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ (F : ℝ → ℕ → Pred) (s : ℝ → ℕ → Bool → ℝ), (∀ te j, (F te j).E = E) →
        Tested (N := N) E a 16 fun Z te => ∀ j < nSteps (innerLen T N) te, ∀ back, (F te j).Setup (s te j back) P Bs T pad Cf cf N → s te j back ≤ te →
          (((F te j).canon (s te j back) (Z (s te j back)) A m₁)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N := by
  obtain ⟨m₀, h₀⟩ := coarse_tests_proof P hP Bs T pad Cf cf A hA
  refine ⟨m₀, fun m₁ hm₁ a ha => ?_⟩
  obtain ⟨C, hC, m, N₁, hco⟩ := h₀ m₁ hm₁ (a + 1) (by linarith)
  refine ⟨C, hC, m, ?_⟩
  obtain ⟨N₂, hfam⟩ := tested_of_family_proof a 16
  by_cases hT : 0 < T
  swap
  · refine ⟨0, fun E hE hET => absurd (hET ▸ hE.data.T_pos) hT⟩
  obtain ⟨N₃, hpart⟩ := partition_lengths_proof T hT
  refine ⟨max (max N₁ N₂) (max (max N₃ ⌈T⌉₊) 3), ?_⟩
  intro E hE hET N hN hN2 F s hFE
  have hN3 : 3 ≤ N := by omega
  have hTN : T ≤ N := (Nat.le_ceil T).trans (by exact_mod_cast (show ⌈T⌉₊ ≤ N by omega))
  have hl : innerLen T N ∈ Icc (scH N / 2) (scH N) := (hpart N (by omega)).2.2.2.2.2.1
  have hH : 0 < scH N := powScale_pos _ (by omega)
  have hl0 : 0 < innerLen T N := lt_of_lt_of_le (by linarith) hl.1
  let k := fdiffInnerGrid T N
  let st : k → ℝ := fun x => s x.1.1.1 x.1.1.2 x.1.2
  let Fk : k → Pred := fun x => F x.1.1.1 x.1.1.2
  let good : k → Prop := fun x => (Fk x).Setup (st x) P Bs T pad Cf cf N
  have hex : ∀ x : k, ∃ G : Set (Config N), ∃ s' : ℝ, s' ∈ Icc 0 E.T ∧ SampleGood (a + 1) 1 (productLaw E.f s' N) G ∧
      (good x → s' = st x ∧ ∀ Z ∈ G, (((Fk x).canon (st x) Z A m₁)ᶜ.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N) := by
    intro x
    by_cases hg : good x
    · obtain ⟨G, hG, hZ⟩ := hco (Fk x) N (st x) (by omega) hg _ (Or.inr rfl)
      have hEx : (Fk x).E = E := hFE _ _
      refine ⟨G, st x, ⟨hg.ok.start.trans hg.mem.1, hg.mem.2.trans (hEx ▸ hg.ok.stop)⟩, ?_, fun _ => ⟨rfl, fun Z hZ' => (hZ Z hZ').1⟩⟩
      rw [← hEx]
      exact hG
    · refine ⟨univ, 0, ⟨le_rfl, hE.data.T_pos.le⟩, ⟨MeasurableSet.univ, by simp⟩, fun h => absurd h hg⟩
  choose G s' h1 h2 h3 using hex
  have hcard : (Fintype.card k : ℝ) ≤ (N : ℝ) ^ 16 := by
    rw [Fintype.card_coe]
    exact fdiff_inner_grid_card T N hN3 hT hTN hl.1
  refine hfam E N (by omega) hN2 k hcard s' G (fun x => ⟨h1 x, h2 x⟩) _ ?_
  intro te hte Z _ hZ j hj back hsetup hle
  have hmem := fdiff_inner_grid_mem T hN2 hT hl0 te (hET ▸ hte) j hj back
  let x : k := ⟨((te, j), back), hmem⟩
  obtain ⟨e, hb⟩ := h3 x hsetup
  have := hZ x (e ▸ hle)
  rw [e] at this
  exact hb _ this

end ChaosF.Proofs
