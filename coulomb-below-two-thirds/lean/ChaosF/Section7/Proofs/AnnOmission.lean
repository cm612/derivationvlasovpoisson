module

public import ChaosF.Section4.Proofs.PrcDeg

/-! # Part F, Section 7: the annulus omission (`annulus_omission`, L7600-7622)

Route of `prc_degree`.  A label `i` within `d₊` of a label `k ∈ D` at some time `u` of the step has
its free flight within `19 d₊` of the free flight of `k` (`prc_flow_err`, `C_f h² ≤ 9 d₊`).  The
free flight of `k` is cut into windows of length `l_k = 10 h L²/(L²+|v_k|)` (the same velocity
`v_k` throughout, so the affine path of `tube_count_proof` is the free flight itself); on each
window the tube count with `r = d₊` applies, and there are at most `2 L² (1+|v_k|)` windows. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset Classical
open scoped ENNReal
open ChaosF

/-- The number of windows of length `h / (L²+v)` over an interval of length at most `h`. -/
theorem ann_window_count {L h ba v : ℝ} (hL : 1 ≤ L) (hh : 0 < h) (hba0 : 0 ≤ ba) (hbah : ba ≤ h)
    (hv : 0 ≤ v) :
    (⌊ba / (10 * h * L ^ 2 / (L ^ 2 + v))⌋₊ : ℝ) + 1 ≤ 2 * L ^ 2 * (1 + v) := by
  have hL2 : 1 ≤ L ^ 2 := one_le_pow₀ hL
  have hpos : 0 < L ^ 2 + v := by linarith
  have hc : 0 < 10 * h * L ^ 2 / (L ^ 2 + v) := by
    apply div_pos _ hpos
    have := mul_pos hh (by linarith : (0 : ℝ) < L ^ 2)
    linarith
  have hx0 : 0 ≤ ba / (10 * h * L ^ 2 / (L ^ 2 + v)) := div_nonneg hba0 hc.le
  have hx : ba / (10 * h * L ^ 2 / (L ^ 2 + v)) ≤ L ^ 2 + v := by
    rw [div_le_iff₀ hc]
    have e : (L ^ 2 + v) * (10 * h * L ^ 2 / (L ^ 2 + v)) = 10 * h * L ^ 2 := by
      field_simp
    rw [e]
    nlinarith [mul_nonneg hh.le (sub_nonneg.2 hL2)]
  have hfl := Nat.floor_le hx0
  nlinarith [mul_nonneg (sub_nonneg.2 hL2) hv]

/-- **Annulus omission** (L7600-7622): on either array, a set `D` of arbitrary labels has at most
`C L^m (p + ∑_{k∈D} (1+|v_k|))` other labels within `d₊` of their reference paths on the step. -/
theorem ann_annulus_omission (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Scales → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∀ D : Finset (Fin N),
        ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N).card : ℝ) ≤ C * logScale N ^ m * (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖)) := by
  rcases lt_or_ge 0 Cf with hCf | hCf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ => absurd hE.data.C_pos (not_lt.2 hCf)⟩
  rcases lt_or_ge 0 cf with hcf | hcf
  swap
  · exact ⟨1, one_pos, 0, 0, fun E hE _ => absurd hE.data.c_pos (not_lt.2 hcf)⟩
  obtain ⟨Ct, hCt, mt, Nt, hNt⟩ := tube_count_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Cs, hCs, Ns, hNs⟩ := speed_tail_proof T pad Cf cf (a + 1) (by linarith)
  obtain ⟨Nb, hNb⟩ := capped_phase_tail T pad Cf cf a hCf hcf ha
  obtain ⟨Nsc, hNsc⟩ := prc_scale_facts hCf
  obtain ⟨Np, hNp⟩ := prc_lik_large
  refine ⟨5 * Ct + Cs, by positivity, mt + 2, max (max (max Nt Ns) Nb) (max Nsc (max Np 4)), ?_⟩
  intro E hE hTE N hN hN2 I hI hIT back
  have h1 : Nt ≤ N := by omega
  have h2 : Ns ≤ N := by omega
  have h3 : Nb ≤ N := by omega
  have h4 : Nsc ≤ N := by omega
  have h5 : Np ≤ N := by omega
  have h6 : 4 ≤ N := by omega
  have hdat : ChaosData T pad Cf cf E.f := by rw [← hTE]; exact hE.data
  have hflow : ReferenceFlow T pad E.f E.φ := by rw [← hTE]; exact hE.flow
  have hs : I.from' back ∈ Icc I.a I.b := by
    cases back <;> simp [Step.from', hIT.order]
  have hs0 : I.from' back ∈ Icc 0 T :=
    ⟨le_trans hIT.start hs.1, le_trans hs.2 hIT.stop⟩
  obtain ⟨x, hhx, hx1, hx2⟩ := prc_scales_exp I hI
  have hF := hNsc N h4 x hx1 hx2
  rw [← hhx] at hF
  obtain ⟨hA, hB, hC, hD, hhT, hdp⟩ := hF
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hh0 : 0 < I.h := by rw [hhx]; exact Real.rpow_pos_of_pos hNpos x
  have hLb : 1 ≤ ChaosF.logScale N := prc_logScale_ge_one_deg h6
  have hp2 : (2 : ℝ) ≤ likelihoodScale N := hNp N h5
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hD2 : (1 + (N : ℝ) * I.h * dPlus I.h N ^ 2) = 2 := by linarith [hD]
  obtain ⟨G₁, hG₁, hG₁P⟩ := hNt E.f hdat N h1 hN2 (I.from' back) hs0 I.h
    (dPlus I.h N) hA hB hhT
  obtain ⟨G₂, hG₂, hG₂P⟩ := hNs E.f hdat N h2 hN2 (I.from' back) hs0
  have hG₃ := hNb E.f hdat N h3 hN2 (I.from' back) hs0
  have hGall := prc_sg_inter (prc_sg_inter hG₁ hG₂ zero_le_one zero_le_one) hG₃
    (by norm_num) zero_le_one
  have hexp : (1 + 1 + 1 : ℝ) ≤ Real.exp (likelihoodScale N) := by
    linarith [Real.add_one_le_exp (likelihoodScale N)]
  have hfin := prc_sg_weaken hGall le_rfl hexp
  refine ⟨(G₁ ∩ G₂) ∩ {Z : Config N | ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 3}, hfin, ?_⟩
  intro Z hZ D
  obtain ⟨⟨hZ1, hZ2⟩, hZ3⟩ := hZ
  obtain ⟨Dt, hDtc, hDtP⟩ := hG₁P Z hZ1
  have hZ2' := hG₂P Z hZ2
  have hZ3' : ∀ i, ‖Z i‖ ≤ (N : ℝ) ^ 3 := hZ3
  have hLpos : 0 < ChaosF.logScale N := by linarith
  have hLm0 : 0 ≤ ChaosF.logScale N ^ mt := pow_nonneg hLpos.le _
  have hLm : 1 ≤ ChaosF.logScale N ^ mt := one_le_pow₀ hLb
  have hL2 : 1 ≤ ChaosF.logScale N ^ 2 := one_le_pow₀ hLb
  -- the fast labels
  obtain ⟨Fast, hFast⟩ : ∃ F : Finset (Fin N),
      F = Finset.univ.filter (fun i => ChaosF.logScale N ^ 2 < ‖(Z i).2‖) := ⟨_, rfl⟩
  have hFsum : ∑ i ∈ Fast, (1 + ‖(Z i).2‖) ≤ Cs * likelihoodScale N := by
    rw [hFast]; exact hZ2'
  have hFc : (Fast.card : ℝ) ≤ Cs * likelihoodScale N := by
    calc (Fast.card : ℝ) = ∑ _i ∈ Fast, (1 : ℝ) := by simp
      _ ≤ ∑ i ∈ Fast, (1 + ‖(Z i).2‖) :=
        sum_le_sum fun i _ => by linarith [norm_nonneg (Z i).2]
      _ ≤ Cs * likelihoodScale N := hFsum
  -- the windows of each label `k ∈ D`
  obtain ⟨lf, hlf⟩ : ∃ lf : Fin N → ℝ, ∀ k, lf k =
      10 * I.h * ChaosF.logScale N ^ 2 / (ChaosF.logScale N ^ 2 + ‖(Z k).2‖) :=
    ⟨fun k => 10 * I.h * ChaosF.logScale N ^ 2 / (ChaosF.logScale N ^ 2 + ‖(Z k).2‖), fun k => rfl⟩
  obtain ⟨nf, hnf⟩ : ∃ nf : Fin N → ℕ, ∀ k, nf k = ⌊(I.b - I.a) / lf k⌋₊ + 1 :=
    ⟨fun k => ⌊(I.b - I.a) / lf k⌋₊ + 1, fun k => rfl⟩
  obtain ⟨Tb, hTb⟩ : ∃ Tb : Fin N → ℕ → Finset (Fin N), ∀ k j, Tb k j =
      Dtᶜ.filter (fun i => ‖(Z i).2‖ ≤ ChaosF.logScale N ^ 2 ∧
        ∃ u ∈ Icc ((I.a - I.from' back) + (j : ℝ) * lf k) ((I.a - I.from' back) + (j : ℝ) * lf k + lf k),
          ‖(((Z k).1 + ((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2) +
              (u - ((I.a - I.from' back) + (j : ℝ) * lf k)) • (Z k).2) - ((Z i).1 + u • (Z i).2)‖ ≤
            20 * dPlus I.h N) :=
    ⟨fun k j => Dtᶜ.filter (fun i => ‖(Z i).2‖ ≤ ChaosF.logScale N ^ 2 ∧
        ∃ u ∈ Icc ((I.a - I.from' back) + (j : ℝ) * lf k) ((I.a - I.from' back) + (j : ℝ) * lf k + lf k),
          ‖(((Z k).1 + ((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2) +
              (u - ((I.a - I.from' back) + (j : ℝ) * lf k)) • (Z k).2) - ((Z i).1 + u • (Z i).2)‖ ≤
            20 * dPlus I.h N), fun k j => rfl⟩
  have hlf_pos : ∀ k, 0 < lf k := fun k => by
    rw [hlf k]
    exact div_pos (mul_pos (mul_pos (by norm_num) hh0) (pow_pos hLpos 2))
      (by linarith [pow_pos hLpos 2, norm_nonneg (Z k).2])
  -- each window of `k` meets at most `2 Ct L^mt` labels outside `Dt`
  have hbd : ∀ k, ∀ j, j < nf k → ((Tb k j).card : ℝ) ≤ Ct * ChaosF.logScale N ^ mt * 2 := by
    intro k j hj
    have hkx : ‖(Z k).1‖ ≤ (N : ℝ) ^ 3 := (norm_fst_le (Z k)).trans (hZ3' k)
    have hkv : ‖(Z k).2‖ ≤ (N : ℝ) ^ 3 := (norm_snd_le (Z k)).trans (hZ3' k)
    have hlpos : 0 < lf k := hlf_pos k
    have hjn : (j : ℝ) ≤ (I.b - I.a) / lf k := by
      have : j ≤ ⌊(I.b - I.a) / lf k⌋₊ := by rw [hnf k] at hj; omega
      exact (Nat.cast_le.2 this).trans (Nat.floor_le (div_nonneg (by linarith [hIT.order]) hlpos.le))
    have hjl : (j : ℝ) * lf k ≤ I.b - I.a := by rwa [le_div_iff₀ hlpos] at hjn
    have hj0 : (0 : ℝ) ≤ (j : ℝ) * lf k := mul_nonneg (Nat.cast_nonneg _) hlpos.le
    have hu0a : -1 ≤ (I.a - I.from' back) + (j : ℝ) * lf k := by
      linarith [hs.1, hs.2, hIT.length, hhT]
    have hu0b : (I.a - I.from' back) + (j : ℝ) * lf k ≤ 1 := by
      linarith [hs.1, hs.2, hIT.length, hhT]
    have hl1 : lf k ∈ Icc (0 : ℝ)
        (10 * I.h * ChaosF.logScale N ^ 2 / (ChaosF.logScale N ^ 2 + ‖(Z k).2‖)) :=
      ⟨hlpos.le, le_of_eq (hlf k)⟩
    have hxN : ‖(Z k).1 + ((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2‖ ≤ 2 * (N : ℝ) ^ 3 := by
      have h1 : ‖((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2‖ ≤ (N : ℝ) ^ 3 := by
        rw [norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (abs_le.2 ⟨hu0a, hu0b⟩)).trans hkv
      have h2 := norm_add_le ((Z k).1) (((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2)
      linarith [hkx, h1, h2]
    have hv2 : ‖(Z k).2‖ ≤ 2 * (N : ℝ) ^ 3 := by linarith [hkv, pow_nonneg hNpos.le 3]
    have hcount := hDtP ((Z k).1 + ((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2) (Z k).2
      hxN hv2 ((I.a - I.from' back) + (j : ℝ) * lf k) ⟨hu0a, hu0b⟩ (lf k) hl1
    rw [hD2] at hcount
    rw [hTb]
    linarith [hcount]
  have hnr : ∀ k, ((nf k : ℕ) : ℝ) ≤ 2 * ChaosF.logScale N ^ 2 * (1 + ‖(Z k).2‖) := by
    intro k
    rw [hnf k]
    push_cast
    rw [hlf k]
    exact ann_window_count hLb hh0 (by linarith [hIT.order]) hIT.length (norm_nonneg _)
  -- the covering
  have hsub : Dᶜ.filter (fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b,
      ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N) ⊆
      (Dt ∪ Fast) ∪ D.biUnion (fun k => (range (nf k)).biUnion (fun j => Tb k j)) := by
    intro i hi
    obtain ⟨-, k, hkD, u, hu, hdist⟩ := Finset.mem_filter.1 hi
    have hdist' : ‖(E.φ u (I.from' back) (Z i)).1 - (E.φ u (I.from' back) (Z k)).1‖ < dPlus I.h N :=
      hdist
    by_cases hiT : i ∈ Dt
    · exact mem_union_left _ (mem_union_left _ hiT)
    by_cases hiS : ‖(Z i).2‖ ≤ ChaosF.logScale N ^ 2
    swap
    · refine mem_union_left _ (mem_union_right _ ?_)
      rw [hFast]
      exact mem_filter.2 ⟨mem_univ _, not_le.1 hiS⟩
    have hua : 0 ≤ u - I.a := by linarith [hu.1]
    have hq0 : 0 ≤ (u - I.a) / lf k := div_nonneg hua (hlf_pos k).le
    obtain ⟨j, hj⟩ : ∃ j : ℕ, j = ⌊(u - I.a) / lf k⌋₊ := ⟨_, rfl⟩
    have hj1 : (j : ℝ) ≤ (u - I.a) / lf k := by rw [hj]; exact Nat.floor_le hq0
    have hj2 : (u - I.a) / lf k < (j : ℝ) + 1 := by rw [hj]; exact Nat.lt_floor_add_one _
    have hjl1 : (j : ℝ) * lf k ≤ u - I.a := by rwa [le_div_iff₀ (hlf_pos k)] at hj1
    have hjl2 : u - I.a < (j : ℝ) * lf k + lf k := by
      rw [div_lt_iff₀ (hlf_pos k)] at hj2
      have e : ((j : ℝ) + 1) * lf k = (j : ℝ) * lf k + lf k := by ring
      linarith
    have hjn : j < nf k := by
      rw [hnf k]
      have hle : (u - I.a) / lf k ≤ (I.b - I.a) / lf k :=
        div_le_div_of_nonneg_right (by linarith [hu.2]) (hlf_pos k).le
      have : j ≤ ⌊(I.b - I.a) / lf k⌋₊ := by
        rw [hj]; exact Nat.floor_le_floor hle
      omega
    refine mem_union_right _ (mem_biUnion.2 ⟨k, hkD, mem_biUnion.2 ⟨j, mem_range.2 hjn, ?_⟩⟩)
    rw [hTb]
    refine mem_filter.2 ⟨mem_compl.2 hiT, hiS, u - I.from' back, ⟨?_, ?_⟩, ?_⟩
    · linarith [hjl1]
    · linarith [hjl2]
    · have hkey : (Z k).1 + ((I.a - I.from' back) + (j : ℝ) * lf k) • (Z k).2 +
          ((u - I.from' back) - ((I.a - I.from' back) + (j : ℝ) * lf k)) • (Z k).2 =
          (Z k).1 + (u - I.from' back) • (Z k).2 := by
        rw [add_assoc, ← add_smul]
        congr 2
        ring
      rw [hkey]
      have e1 := prc_flow_err hdat hflow hIT.start hIT.order hIT.stop hIT.length hh0.le hs (Z i) u hu
      have e2 := prc_flow_err hdat hflow hIT.start hIT.order hIT.stop hIT.length hh0.le hs (Z k) u hu
      have htri := prc_tri4 (E.φ u (I.from' back) (Z k)).1 (E.φ u (I.from' back) (Z i)).1
        ((Z k).1 + (u - I.from' back) • (Z k).2) ((Z i).1 + (u - I.from' back) • (Z i).2)
      have hdist'' : ‖(E.φ u (I.from' back) (Z k)).1 - (E.φ u (I.from' back) (Z i)).1‖ <
          dPlus I.h N := by
        rw [norm_sub_rev]
        exact hdist'
      have hC' : Cf * I.h * I.h ≤ 9 * dPlus I.h N := by
        have : Cf * I.h * I.h = Cf * I.h ^ 2 := by ring
        linarith
      linarith
  -- the count
  have hX : ((D.biUnion fun k => (range (nf k)).biUnion fun j => Tb k j).card : ℝ) ≤
      ∑ k ∈ D, ∑ j ∈ range (nf k), ((Tb k j).card : ℝ) := by
    have h1 := Finset.card_biUnion_le (s := D) (t := fun k => (range (nf k)).biUnion fun j => Tb k j)
    have h2 : ∑ k ∈ D, ((range (nf k)).biUnion fun j => Tb k j).card ≤
        ∑ k ∈ D, ∑ j ∈ range (nf k), (Tb k j).card :=
      sum_le_sum fun k _ => Finset.card_biUnion_le
    exact_mod_cast h1.trans h2
  have hsumT : ∑ k ∈ D, ∑ j ∈ range (nf k), ((Tb k j).card : ℝ) ≤
      4 * Ct * ChaosF.logScale N ^ mt * ChaosF.logScale N ^ 2 * ∑ k ∈ D, (1 + ‖(Z k).2‖) := by
    calc ∑ k ∈ D, ∑ j ∈ range (nf k), ((Tb k j).card : ℝ)
        ≤ ∑ k ∈ D, ((nf k : ℝ) * (2 * (Ct * ChaosF.logScale N ^ mt))) := by
          apply sum_le_sum
          intro k _
          calc ∑ j ∈ range (nf k), ((Tb k j).card : ℝ)
              ≤ ∑ j ∈ range (nf k), (2 * (Ct * ChaosF.logScale N ^ mt)) := by
                apply sum_le_sum
                intro j hj
                have := hbd k j (mem_range.1 hj)
                linarith
            _ = (nf k : ℝ) * (2 * (Ct * ChaosF.logScale N ^ mt)) := by
                simp [sum_const, card_range]
      _ ≤ ∑ k ∈ D, (2 * ChaosF.logScale N ^ 2 * (1 + ‖(Z k).2‖)) * (2 * (Ct * ChaosF.logScale N ^ mt)) := by
          apply sum_le_sum
          intro k _
          exact mul_le_mul_of_nonneg_right (hnr k)
            (mul_nonneg (by norm_num) (mul_nonneg hCt.le hLm0))
      _ = 4 * Ct * ChaosF.logScale N ^ mt * ChaosF.logScale N ^ 2 * ∑ k ∈ D, (1 + ‖(Z k).2‖) := by
          rw [mul_sum]
          apply sum_congr rfl
          intros
          ring
  have hcardle : ((Dᶜ.filter fun i => ∃ k ∈ D, ∃ u ∈ Icc I.a I.b,
      ‖(I.path E back u (Z i)).1 - (I.path E back u (Z k)).1‖ < dPlus I.h N).card : ℝ) ≤
      ((Dt ∪ Fast).card : ℝ) + ((D.biUnion fun k => (range (nf k)).biUnion fun j => Tb k j).card : ℝ) := by
    have h1 : (((Dt ∪ Fast) ∪ D.biUnion fun k => (range (nf k)).biUnion fun j => Tb k j).card : ℝ) ≤
        ((Dt ∪ Fast).card : ℝ) + ((D.biUnion fun k => (range (nf k)).biUnion fun j => Tb k j).card : ℝ) := by
      exact_mod_cast Finset.card_union_le _ _
    have h2 := (Nat.cast_le (α := ℝ)).2 (Finset.card_le_card hsub)
    linarith
  have hU : ((Dt ∪ Fast).card : ℝ) ≤ (Dt.card : ℝ) + (Fast.card : ℝ) := by
    exact_mod_cast Finset.card_union_le _ _
  have hS0 : 0 ≤ ∑ k ∈ D, (1 + ‖(Z k).2‖) := sum_nonneg fun k _ => by linarith [norm_nonneg (Z k).2]
  have ha1 : 0 ≤ Ct * ChaosF.logScale N ^ mt * likelihoodScale N * (5 * ChaosF.logScale N ^ 2 - 1) :=
    mul_nonneg (mul_nonneg (mul_nonneg hCt.le hLm0) hp0) (by linarith [hL2])
  have hb1 : 0 ≤ Cs * likelihoodScale N * (ChaosF.logScale N ^ mt * ChaosF.logScale N ^ 2 - 1) :=
    mul_nonneg (mul_nonneg hCs.le hp0) (by linarith [one_le_mul_of_one_le_of_one_le hLm hL2])
  have hc1 : 0 ≤ (Ct + Cs) * ChaosF.logScale N ^ mt * ChaosF.logScale N ^ 2 * ∑ k ∈ D, (1 + ‖(Z k).2‖) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by linarith) hLm0) (by linarith)) hS0
  have hfinal : (Dt.card : ℝ) + (Fast.card : ℝ) + ∑ k ∈ D, ∑ j ∈ range (nf k), ((Tb k j).card : ℝ) ≤
      (5 * Ct + Cs) * (ChaosF.logScale N ^ mt * ChaosF.logScale N ^ 2) *
        (likelihoodScale N + ∑ k ∈ D, (1 + ‖(Z k).2‖)) := by
    nlinarith [ha1, hb1, hc1, hDtc, hFc, hsumT]
  rw [pow_add]
  linarith [hcardle, hU, hX, hfinal]
end ChaosF.Proofs
