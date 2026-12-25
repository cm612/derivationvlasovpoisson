module

public import ChaosF.Section3.Proofs.WsAll
public import ChaosF.Section7.Proofs.OutAllowanceTime
public import ChaosF.Section7.Proofs.OutAllowanceCard
public import ChaosF.Section7.Proofs.OutAllowanceSum
public import ChaosF.Section4.Proofs.ContactListFinal
public import ChaosF.Section5.Proofs.MidDyadicCount

/-! # Allowance on each auxiliary and outer step (L6060–6103) -/

@[expose] public section

namespace ChaosF.Proofs

open S7 Set Classical

lemma out_allowance_total {N : ℕ} (hN : 2 ≤ N) (R : Run N) (E : Env)
    (Z : ℝ → Config N) (te L : ℝ) (hL : 0 ≤ L)
    (hnum : 1 ≤ nInner E.T N) (houter : outerLen E.T N ≤ sch1 N)
    (hinner : innerLen E.T N ∈ Icc (scH N / 2) (scH N))
    (heq : outerLen E.T N = nInner E.T N * innerLen E.T N)
    (ht : ∀ j < nSteps (innerLen E.T N) te,
      (((R.inner E Z te j).touched Z).card : ℝ) ≤ L * pPlus (scH N) N)
    (J : Finset (Fin N)) (jo : ℕ) (I : Step N) (hI : IsLong R E Z te J jo I) :
    likelihoodScale N * (I.h / scH N) ≤ I.P ∧ I.P ≤ (3 + 4 * L) * pPlus I.h N := by
  let n := nSteps (innerLen E.T N) te
  let f := fun i => (R.inner E Z te i).P
  have hf (i : ℕ) (hi : i < n) : 0 ≤ f i ∧ f i ≤ likelihoodScale N + L * pPlus (scH N) N := by
    refine ⟨?_, add_le_add le_rfl (ht i hi)⟩
    change 0 ≤ likelihoodScale N + (((R.inner E Z te i).touched Z).card : ℝ)
    unfold likelihoodScale
    positivity
  have hh : 0 < scH N := powScale_pos _ (by omega)
  have hin : 0 < innerLen E.T N := by linarith [hinner.1]
  obtain ⟨_, hHm, hmo⟩ := out_allowance_scales hN
  have count (S : Finset ℕ) (k : ℕ) (h : ℝ) (hs : S.card ≤ k)
      (hk : k * innerLen E.T N ≤ h) : (S.card : ℝ) * scH N ≤ 2 * h := by
    have h1 := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr hs) hh.le
    have h2 := mul_le_mul_of_nonneg_left hinner.1 (Nat.cast_nonneg (α := ℝ) k)
    linarith
  cases hI with
  | outer hj =>
    let S := (Finset.range n).filter fun i => i / nInner E.T N = jo
    have hc := count S (nInner E.T N) (sch1 N) (out_allowance_card n _ jo hnum)
      (heq.symm.le.trans houter)
    exact out_allowance_sum hN (hHm.trans hmo) hL S hc f
      (fun i hi => hf i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))
  | aux k hj ha =>
    obtain ⟨hk, hb⟩ := floor_partition (scHm N) (innerLen E.T N) hin (hinner.2.trans hHm)
    let S := (Finset.range n).filter fun i =>
      i / nInner E.T N = jo ∧ (i % nInner E.T N) / nAux E.T N = k
    have hc := count S (nAux E.T N) (scHm N) (out_allowance_aux_card n _ jo _ k hnum hk) hb.2
    exact out_allowance_sum hN hHm hL S hc f
      (fun i hi => hf i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1))

theorem out_long_allowance_of (hS : Work.SignedUnif) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) :
    ∃ C : ℝ, 0 < C ∧ ∃ m mt N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ (jo : ℕ) (J : Finset (Fin N)) (I : Step N), IsLong R E Z te J jo I →
        I.InTime T ∧ likelihoodScale N * (I.h / scH N) ≤ I.P ∧ I.P ≤ C * logScale N ^ m * pPlus I.h N := by
  by_cases hT : 0 < T
  swap
  · exact ⟨1, one_pos, 0, 0, 0, fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩
  obtain ⟨N₁, hpart⟩ := partition_lengths_proof T hT
  obtain ⟨C, hC, m, _, mt, N₂, htest⟩ := contact_lists_proof T pad Cf cf a ha r hr hS
  refine ⟨3 + 4*C, by positivity, m, mt, N₁ + N₂, ?_⟩
  intro E hE hET N hn hN
  obtain ⟨𝒯, G, hcard, hgood, hpass⟩ := htest E hE hET N (by omega) hN
  subst T
  obtain ⟨_, hi, _, _, ho, hl, _, _, heq⟩ := hpart N (by omega)
  have hp : 0 < scH N := powScale_pos _ (by omega)
  have hp' : 0 < sch1 N := powScale_pos _ (by omega)
  have hlog := one_le_pow₀ (mid_logScale_one_le N hN) (n := m)
  have hL : 0 ≤ C * logScale N ^ m := mul_nonneg hC.le (zero_le_one.trans hlog)
  refine ⟨𝒯, G, hcard, hgood, ?_⟩
  intro te hte Z hz hpassZ R hv jo J I hI
  have ht : te ≤ E.T := by
    obtain ⟨k, rfl⟩ := hte
    exact min_le_left _ _
  have htime := out_allowance_time R E Z te ht (by linarith [ho.1]) ho.2
    (by linarith [hl.1]) J jo I hI
  have hinner := hpass te hte Z hz hpassZ R hv
  obtain ⟨hlo, hhi⟩ := out_allowance_total hN R E Z te _ hL hi ho.2 hl heq
    (fun j hj => (hinner j hj).2.2.1) J jo I hI
  have hIpos : 0 < I.h := by
    cases hI with
    | outer => exact hp'
    | aux => exact powScale_pos _ (by omega)
  have hn' : 0 < N := by omega
  have hpp : 0 ≤ pPlus I.h N := by
    unfold pPlus muPlus likelihoodScale hc scD scW powScale
    positivity
  exact ⟨htime, hlo, hhi.trans (mul_le_mul_of_nonneg_right (by linarith) hpp)⟩

end ChaosF.Proofs
