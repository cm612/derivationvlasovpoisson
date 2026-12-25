module

public import ChaosF.Section3.Proofs.PeFast
public import ChaosF.Section3.Proofs.RbList
public import ChaosF.Section3.Proofs.RbFasterB
public import ChaosF.Section3.Proofs.RbLow2
public import ChaosF.Section3.Proofs.RegHyp

/-! # Part F, Section 3: the lists of `push_entries` at the level `E_*` (prefix `pe_`)

`pe_lists`: for the primary groups satisfying the shell condition (A) of `rch_tri` at `E_*`
(`pe_Acond`), one list of visit tests per dyadic speed `U_{c,2}`, of the size of `ForestLists`
(`forestListSize`), hit by the chosen member of each such group (`rch_list`).
The list of a speed `2^l U_{c,2}/2` is built from the labels `x` with the shell impulse
`A ≤ shellImpulse` on `[pl_t1 x, pl_t2 x]`; for a group `j` the member `j₂` from (A) is one of them,
and `pl_t1`, `pl_t2` only depend on the group (`rch_cr_grp`).
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology Finset
open Entries VisitTest

variable {N : ℕ}

/-- The start of the shell interval of the label `x` (the crossing time of `c_*` plus `E_*`-shift). -/
noncomputable def pl_t1 (N : ℕ) (D : Block N) (H : Entries N) (t : ℝ) (x : Fin N) : ℝ :=
  rch_cr D H t (sc (eD cStar) N) x + sc (eH + (cStar - EStar) * eP) N

/-- The end of the shell interval of the label `x` (the crossing time of `E_*`). -/
noncomputable def pl_t2 (N : ℕ) (D : Block N) (H : Entries N) (t : ℝ) (x : Fin N) : ℝ :=
  rch_cr D H t (sc (eD EStar) N) x

lemma pl_cr_grp (D : Block N) (H : Entries N) (t x : ℝ) {j₂ j : Fin N} (h : j₂ ∈ D.grp j) :
    rch_cr D H t x j₂ = rch_cr D H t x j :=
  rch_cr_grp D H t x (fun v => rfb_Amax_grp D H v (rh_grp_eq D h))

lemma pl_t1_grp (D : Block N) (H : Entries N) (t : ℝ) {j₂ j : Fin N} (h : j₂ ∈ D.grp j) :
    pl_t1 N D H t j₂ = pl_t1 N D H t j := by
  unfold pl_t1; rw [pl_cr_grp D H t _ h]

lemma pl_t2_grp (D : Block N) (H : Entries N) (t : ℝ) {j₂ j : Fin N} (h : j₂ ∈ D.grp j) :
    pl_t2 N D H t j₂ = pl_t2 N D H t j := by
  unfold pl_t2; rw [pl_cr_grp D H t _ h]

lemma pl_cr_nonneg (D : Block N) (H : Entries N) (t x : ℝ) (ht : 0 ≤ t) (j : Fin N) :
    0 ≤ rch_cr D H t x j := by
  unfold rch_cr
  split_ifs with h
  · exact Real.sInf_nonneg (fun y hy => hy.1.1)
  · linarith

/-- **The lists of the slow groups at `E_*`** (`pe_lists`). -/
theorem pe_lists (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (T pad Cf cf : ℝ) (m₀ m₁ : ℕ)
    (hW : rch_WeightedStmt ζ hζ T pad Cf cf m₀ m₁) :
    ∃ m₂ : ℕ, 5 ≤ m₂ ∧ ∀ K CR : ℝ, RegK T pad Cf cf K → 1 ≤ CR → ∀ C₁ : ℝ, 1 ≤ C₁ →
      ∃ Ks₀ : ℝ, 0 < Ks₀ ∧ ∃ Λ₀ : ℝ, 0 < Λ₀ ∧ ∀ m : ℕ, m₂ ≤ m → ∀ Ks : ℝ, Ks₀ ≤ Ks →
      ∃ N₀ : ℕ, ∀ (f : ℝ → Phase → ℝ) (N : ℕ), N₀ ≤ N → 2 ≤ N → ∀ D : Block N, D.ζ = ζ →
      D.Ready T pad Cf cf m₀ m₁ K CR f → ∀ H : Entries N, H.IsHistory D → ∀ n t, H.Prefix D n t →
      ∃ lists : ℕ → Finset VisitTest, ForestLists N D.β D.k m Ks (Λ₀ * logScale N ^ m) lists ∧
        ∀ j : Fin N, D.kind j = .primary → ∀ a : ℕ, pe_Acond D H t C₁ j a →
          ∃ j₂ ∈ D.grp j, ∃ τ ∈ lists a, ∃ u ∈ Icc (pl_t1 N D H t j) (pl_t2 N D H t j),
            τ.Hit D.φ D.t₀ Ks u (D.γ 0 j₂) := by
  classical
  obtain ⟨ml, hL⟩ := rch_list ζ hζ T pad Cf cf m₀ m₁ hW
  refine ⟨max (ml + 1) 5, le_max_right _ _, fun K CR hK hCR C₁ hC₁ => ?_⟩
  obtain ⟨Cl, Kp, hCl, hKp, N₀l, hLN⟩ := hL K CR hK hCR
  refine ⟨Kp, hKp, Cl * C₁, mul_pos hCl (by linarith), fun m hm Ks hKs => ?_⟩
  have hm5 : 5 ≤ m := le_trans (le_max_right _ _) hm
  have hmL : ml + 1 ≤ m := le_trans (le_max_left _ _) hm
  refine ⟨N₀l, fun f N hN hN2 D hζD hR H hH n t hP => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hL1 : 1 ≤ logScale N := ro_logScale_ge hN2
  have hLpos : 0 < logScale N := by linarith
  have hk0 : 0 ≤ D.k := le_trans (Nat.cast_nonneg _) hP.2.1
  have ht0 : 0 ≤ t := hP.1.2.1
  have hcg : cStar ≤ EStar := by unfold cStar EStar; norm_num
  have hI : IsLevel N EStar := pe_isLevel_EStar N
  have hUf : Uc N false EStar = sc (-(v2 EStar) * eP) N := by simp [Uc]
  have hUc' : 0 < Uc N false EStar := by rw [hUf]; exact rch_sc_pos N hN2 _
  have hch0 : 0 ≤ charge N := by unfold charge; positivity
  have hεpos : 0 < D.ε := block_eps_pos D hN2
  have hscS : scS D.β N ^ 2 = charge N / D.ε := by
    show Real.sqrt (charge N / D.ε) ^ 2 = _
    rw [Real.sq_sqrt (div_nonneg hch0 hεpos.le)]
  have hTr : Tr false EStar = S3.T2 EStar := by simp [Tr]
  have hth : thetaR N false EStar = theta2 N EStar := by simp [thetaR, theta2, Tr]
  have hJ2 : Jr N false EStar = J2 N EStar := by simp [Jr]
  have hDg : 0 < sc (eD EStar) N := rch_sc_pos N hN2 _
  have hS2 : 0 < sc (S3.T2 EStar * eP) N := rch_sc_pos N hN2 _
  have hA_pos : 0 < sc (eD EStar) N / (C₁ * logScale N) :=
    div_pos hDg (mul_pos (by linarith) hLpos)
  have hUnn : ∀ l : ℕ, 0 ≤ (2 : ℝ) ^ l * (Uc N false EStar / 2) := fun l =>
    mul_nonneg (pow_nonneg two_pos.le _) (div_nonneg hUc'.le two_pos.le)
  -- one list for each dyadic speed index `l`
  have hcl : ∀ l : ℕ, ∃ Lst : Finset VisitTest,
      ((N : ℝ) ^ 5 < (2 : ℝ) ^ l * (Uc N false EStar / 2) → Lst = ∅) ∧
      ((2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 →
        (Lst.card : ℝ) ≤ forestListSize D.β N D.k EStar ((2 : ℝ) ^ l * (Uc N false EStar / 2))
            (Cl * C₁ * logScale N ^ m) ∧
        (∀ τ ∈ Lst, ForestTube N EStar Ks ((2 : ℝ) ^ l * (Uc N false EStar / 2)) m τ) ∧
        ∀ j : Fin N, D.kind j = .primary → pe_Acond D H t C₁ j l →
          ∃ j₂ ∈ D.grp j, ∃ τ ∈ Lst, ∃ u ∈ Icc (pl_t1 N D H t j) (pl_t2 N D H t j),
            τ.Hit D.φ D.t₀ Kp u (D.γ 0 j₂)) := by
    intro l
    by_cases hU : (2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5
    · set U : ℝ := (2 : ℝ) ^ l * (Uc N false EStar / 2) with hUdef
      have hUpos : 0 < U := mul_pos (pow_pos two_pos l) (half_pos hUc')
      set J : Finset (Fin N) := Finset.univ.filter fun x => D.kind x = .primary ∧
        0 ≤ pl_t1 N D H t x ∧ pl_t1 N D H t x ≤ pl_t2 N D H t x ∧ pl_t2 N D H t x ≤ t ∧
        pl_t2 N D H t x ≤ H.entry D x ∧
        sc (eD EStar) N / (C₁ * logScale N) ≤ H.shellImpulse D U (pl_t1 N D H t x) (pl_t2 N D H t x) x
        with hJdef
      obtain ⟨Lst, hLc, hLp, hLh⟩ := hLN f N hN hN2 D hζD hR H hH n t hP false EStar hI hcg l hU
        (sc (eD EStar) N / (C₁ * logScale N)) hA_pos J (pl_t1 N D H t) (pl_t2 N D H t)
        (fun x hx => (Finset.mem_filter.1 hx).2)
      refine ⟨Lst, fun h => absurd hU (not_le.2 h), fun _ => ⟨?_, ?_, ?_⟩⟩
      · -- the cardinality against the forest size
        have hLc' := hLc
        rw [hTr] at hLc'
        have hLbound : (Lst.card : ℝ) ≤ (Cl * C₁ * logScale N ^ m) * (D.k * (charge N / D.ε) *
            sc (S3.T2 EStar * eP) N / (sc (eD EStar) N * min 1 U)) := by
          have hA_eq : D.k * (charge N / D.ε) * sc (S3.T2 EStar * eP) N /
              (sc (eD EStar) N / (C₁ * logScale N) * min 1 U)
              = C₁ * logScale N * (D.k * (charge N / D.ε) * sc (S3.T2 EStar * eP) N /
                (sc (eD EStar) N * min 1 U)) := by
            have hC1 : C₁ ≠ 0 := by linarith
            have hLne : logScale N ≠ 0 := hLpos.ne'
            have hDne : sc (eD EStar) N ≠ 0 := hDg.ne'
            have hMne : min 1 U ≠ 0 := (lt_min one_pos hUpos).ne'
            field_simp
          have hY0 : 0 ≤ D.k * (charge N / D.ε) * sc (S3.T2 EStar * eP) N /
              (sc (eD EStar) N * min 1 U) :=
            div_nonneg (mul_nonneg (mul_nonneg hk0 (div_nonneg hch0 hεpos.le)) hS2.le)
              (mul_nonneg hDg.le (lt_min one_pos hUpos).le)
          have hCC : 0 ≤ Cl * C₁ := (mul_pos hCl (by linarith)).le
          calc (Lst.card : ℝ) ≤ Cl * logScale N ^ ml * (D.k * (charge N / D.ε) *
                sc (S3.T2 EStar * eP) N / (sc (eD EStar) N / (C₁ * logScale N) * min 1 U)) := hLc'
            _ = Cl * logScale N ^ ml * (C₁ * logScale N) * (D.k * (charge N / D.ε) *
                sc (S3.T2 EStar * eP) N / (sc (eD EStar) N * min 1 U)) := by rw [hA_eq]; ring
            _ ≤ Cl * C₁ * logScale N ^ m * (D.k * (charge N / D.ε) * sc (S3.T2 EStar * eP) N /
                (sc (eD EStar) N * min 1 U)) := by
              apply mul_le_mul_of_nonneg_right _ hY0
              have hp : logScale N ^ (ml + 1) ≤ logScale N ^ m := pow_le_pow_right₀ hL1 hmL
              have : Cl * logScale N ^ ml * (C₁ * logScale N) = Cl * C₁ * logScale N ^ (ml + 1) := by
                ring
              rw [this]
              exact mul_le_mul_of_nonneg_left hp hCC
        unfold forestListSize
        rw [hscS]
        exact hLbound
      · -- the tubes, with the width constant `Ks ≥ Kp`
        intro τ hτ
        obtain ⟨⟨z, hz, hpath⟩, h0, hsum, hlen, hB, hU'⟩ := hLp τ hτ
        have hX0 : 0 ≤ theta2 N EStar * sc eW N / J2 N EStar :=
          div_nonneg (mul_nonneg (rch_sc_pos N hN2 _).le (rch_sc_pos N hN2 _).le) (rch_sc_pos N hN2 _).le
        refine ⟨⟨z, le_trans hz (pow_le_pow_right₀ hN1 (by omega)), hpath⟩, ⟨h0, ?_, hsum, ?_⟩,
          ⟨?_, ?_⟩, hU'⟩
        · rw [hlen, hth]
          exact div_nonneg (rch_sc_pos N hN2 _).le (le_trans zero_le_one (le_max_left _ _))
        · rw [hlen, hth]
        · rw [hB, hth, hJ2]
          exact mul_nonneg hKp.le hX0
        · rw [hB, hth, hJ2]
          exact mul_le_mul_of_nonneg_right hKs hX0
      · -- the hits: the chosen member of a group in `J` is hit
        intro j hj ha
        obtain ⟨j₂, hj₂, h1, h2, h3, -, h5, h6⟩ := ha
        have hgrp : D.grp j₂ = D.grp j := rh_grp_eq D hj₂
        have hkind : D.kind j₂ = .primary := (rh_kind_eq D hgrp).trans hj
        have hmem : j₂ ∈ J := by
          rw [hJdef, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, hkind, ?_, ?_, ?_, ?_, ?_⟩
          · rw [pl_t1_grp D H t hj₂]
            exact add_nonneg (pl_cr_nonneg D H t _ ht0 j) (rch_sc_pos N hN2 _).le
          · rw [pl_t1_grp D H t hj₂, pl_t2_grp D H t hj₂]
            exact h1
          · rw [pl_t2_grp D H t hj₂]
            exact h2
          · rw [pl_t2_grp D H t hj₂]
            exact h3
          · rw [pl_t1_grp D H t hj₂, pl_t2_grp D H t hj₂]
            exact h6
        obtain ⟨τ, hτ, u, hu, hhit⟩ := hLh j₂ hmem
        refine ⟨j₂, hj₂, τ, hτ, u, ?_, hhit⟩
        rw [pl_t1_grp D H t hj₂, pl_t2_grp D H t hj₂] at hu
        exact hu
    · exact ⟨∅, fun _ => rfl, fun h => absurd h hU⟩
  choose lists hlist0 hlist1 using hcl
  refine ⟨lists, ?_, ?_⟩
  · unfold ForestLists
    intro l
    dsimp only
    rw [← hUf]
    by_cases hU : (2 : ℝ) ^ l * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5
    · obtain ⟨hc, ht, -⟩ := hlist1 l hU
      refine ⟨ht, fun h => absurd h (not_lt.2 (hU.trans (pow_le_pow_right₀ hN1 hm5))), hc⟩
    · have hl0 := hlist0 l (not_le.1 hU)
      have hfls : 0 ≤ forestListSize D.β N D.k EStar ((2 : ℝ) ^ l * (Uc N false EStar / 2))
          (Cl * C₁ * logScale N ^ m) := by
        unfold forestListSize
        refine mul_nonneg (mul_nonneg (mul_nonneg hCl.le (by linarith)) (pow_nonneg hLpos.le m)) ?_
        exact div_nonneg (mul_nonneg (mul_nonneg hk0 (sq_nonneg _)) (rch_sc_pos N hN2 _).le)
          (mul_nonneg hDg.le (le_min zero_le_one (hUnn l)))
      refine ⟨fun τ hτ => ?_, fun _ => hl0, ?_⟩
      · rw [hl0] at hτ; simp at hτ
      · rw [hl0]; simp only [Finset.card_empty, Nat.cast_zero]; exact hfls
  · intro j hj a ha
    have h5 : (2 : ℝ) ^ a * (Uc N false EStar / 2) ≤ (N : ℝ) ^ 5 := by
      obtain ⟨-, -, -, -, -, -, h5, -⟩ := ha
      exact h5
    obtain ⟨-, htube, hhit⟩ := hlist1 a h5
    obtain ⟨j₂, hj₂, τ, hτ, u, hu, hH⟩ := hhit j hj ha
    refine ⟨j₂, hj₂, τ, hτ, u, hu, ?_⟩
    have hU0 : 0 ≤ τ.U := by rw [(htube τ hτ).speed]; exact hUnn a
    obtain ⟨h1, h2, h3⟩ := hH
    exact ⟨h1, h2, h3.trans (mul_le_mul_of_nonneg_right hKs hU0)⟩

end ChaosF.Proofs
