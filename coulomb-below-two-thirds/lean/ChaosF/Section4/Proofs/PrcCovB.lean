module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PrcTwo
public import ChaosF.Section4.Proofs.PrcOmit

/-! # Part F, Section 4: covering of the slow triples, one index (P1, P2)

The triple analogue of `prc_pair_index`.  From the three-copy probability (`prc_pair_tuple_of`) and
the disjoint-tuple lemma (`prc_disjoint`) with `m₀ = 3`, for one quadruple of scales `(r, u, r', u')`
the slow triples `(i, j, k)` with `pr(i,j) ≤ r`, `pu(i,j) ≤ u`, `pr(i,k) ≤ r'`, `pu(i,k) ≤ u'` meet a
label set of the required size, outside an event of probability `e^{-(a+2)p}`.  The union over the
finitely many dyadic indices is not done here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal
open ChaosF

/-- The events of the disjoint-tuple lemma for the triples: only the level `n = 2` is nonempty. -/
def prcTripleEv (E : Env) {N : ℕ} (I : Step N) (back : Bool) (L r u r' u' : ℝ) (n : ℕ) :
    Set (Fin (n + 1) → Phase) :=
  {w | n = 2 ∧ (‖(w 0).2‖ ≤ L ∧ (‖(w 1).2‖ ≤ L ∧ I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u) ∧
    (‖(w 2).2‖ ≤ L ∧ I.pr E back (w 0) (w 2) ≤ r' ∧ I.pu E back (w 0) (w 2) ≤ u'))}

/-- The single-index covering statement for the triples: for `(r, u, r', u')` in the range of one
index, the slow triples with `pr(i,j) ≤ r`, `pu(i,j) ≤ u`, `pr(i,k) ≤ r'`, `pu(i,k) ≤ u'` meet a set
`O` of the required size, outside an event of probability `e^{-(a+2)p}`. -/
theorem prc_triple_index {T pad Cf cf : ℝ} (h : PrcPairProb T pad Cf cf) (a : ℝ) (ha : 0 < a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool, ∀ r u r' u' : ℝ,
        E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
        E.ε N ≤ r' → r' ≤ 1 → r' / I.h ≤ u' → u' ≤ 4 * logScale N ^ 2 →
        ∃ G : Set (Config N), MeasurableSet G ∧
          productLaw E.f (I.from' back) N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N),
            (O.card : ℝ) ≤ C₁ * logScale N ^ m *
              ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) + likelihoodScale N) ∧
            ∀ i j k : Fin N, i ≠ j → i ≠ k → j ≠ k → ‖(Z i).2‖ ≤ logScale N ^ 2 →
              ‖(Z j).2‖ ≤ logScale N ^ 2 → ‖(Z k).2‖ ≤ logScale N ^ 2 →
              I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u →
              I.pr E back (Z i) (Z k) ≤ r' → I.pu E back (Z i) (Z k) ≤ u' → i ∈ O ∨ j ∈ O ∨ k ∈ O := by
  obtain ⟨C₂, hC₂, m, N₀, htup⟩ := prc_pair_tuple_of h
  refine ⟨6 * Real.exp 2 * C₂ ^ 2 + 6 * (a + 2) + 12, ?_, m * 2, N₀,
    fun E hE hT N hN hN2 I hsc hI back r u r' u' hεr hr1 hru hu hεr' hr1' hru' hu' => ?_⟩
  · have h1 : 0 < 6 * Real.exp 2 * C₂ ^ 2 :=
      mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) (pow_pos hC₂ 2)
    linarith
  subst hT
  have hN1 : 1 ≤ N := by omega
  have hmem : I.from' back ∈ paddedWindow E.T pad :=
    prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  obtain ⟨hprob, hprodeq⟩ := dns_markLaw_facts hE.data.toDensData (I.from' back) hmem
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) := hprob
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hp : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by unfold eta; norm_num)
  have hh : 0 < I.h := prc_step_h_pos hN1 hsc
  set P : ℝ := (I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4) with hPdef
  have hP0 : 0 ≤ P := by
    rw [hPdef]
    exact mul_nonneg (mul_nonneg (mul_nonneg hh.le (sq_nonneg r)) (by positivity))
      (mul_nonneg (mul_nonneg hh.le (sq_nonneg r')) (by positivity))
  set M : ℝ := (N : ℝ) ^ 3 * ((C₂ * logScale N ^ m) ^ 2 * P) with hMdef
  have hM0 : 0 ≤ M := by
    rw [hMdef]
    exact mul_nonneg (by positivity) (mul_nonneg (by positivity) hP0)
  -- the events of the disjoint-tuple lemma
  have hsum : ∀ σ : Unit, ∑ n ∈ Finset.range 3,
      (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ)
        (prcTripleEv E I back (logScale N ^ 2) r u r' u' n)).toReal ≤ M := by
    intro _
    have h0 : prcTripleEv E I back (logScale N ^ 2) r u r' u' 0 = ∅ := by
      ext w
      exact ⟨fun hw => absurd hw.1 (by norm_num), fun hw => hw.elim⟩
    have h1 : prcTripleEv E I back (logScale N ^ 2) r u r' u' 1 = ∅ := by
      ext w
      exact ⟨fun hw => absurd hw.1 (by norm_num), fun hw => hw.elim⟩
    have hsub : prcTripleEv E I back (logScale N ^ 2) r u r' u' 2 ⊆
        {w : Fin 3 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧
          (‖(w 1).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u) ∧
          (‖(w 2).2‖ ≤ logScale N ^ 2 ∧ I.pr E back (w 0) (w 2) ≤ r' ∧ I.pu E back (w 0) (w 2) ≤ u')} :=
      fun w hw => hw.2
    have hbd := (measure_mono hsub).trans
      (htup E hE rfl N hN hN2 I hsc hI back r u r' u' hεr hr1 hru hu hεr' hr1' hru' hu')
    have hreal : (Measure.pi (fun _ : Fin (2 + 1) => μ)
        (prcTripleEv E I back (logScale N ^ 2) r u r' u' 2)).toReal ≤ (C₂ * logScale N ^ m) ^ 2 * P :=
      ENNReal.toReal_le_of_le_ofReal (mul_nonneg (sq_nonneg _) hP0) hbd
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, measure_empty,
      ENNReal.toReal_zero, mul_zero, zero_add]
    have hsq : (N : ℝ) ^ (2 + 1) = (N : ℝ) ^ 3 := by norm_num
    rw [hsq, hMdef]
    exact mul_le_mul_of_nonneg_left hreal (by positivity)
  set b : ℕ := ⌈Real.exp 2 * M + (a + 2) * likelihoodScale N⌉₊ + 1 with hbdef
  have hb : 1 ≤ b := Nat.le_add_left 1 _
  have hbx : Real.exp 2 * M + (a + 2) * likelihoodScale N ≤ (b : ℝ) := by
    have h1 := Nat.le_ceil (Real.exp 2 * M + (a + 2) * likelihoodScale N)
    rw [hbdef]
    push_cast
    linarith
  have hbu : (b : ℝ) < Real.exp 2 * M + (a + 2) * likelihoodScale N + 2 := by
    have h1 := Nat.ceil_lt_add_one (show 0 ≤ Real.exp 2 * M + (a + 2) * likelihoodScale N by
      have : 0 ≤ (a + 2) * likelihoodScale N := mul_nonneg (by linarith) (by linarith)
      have := Real.exp_pos 2
      positivity)
    rw [hbdef]
    push_cast
    linarith
  obtain ⟨G, hGm, hGb, hGO⟩ := prc_disjoint μ (Ty := Unit) (N := N) (m₀ := 3) (by norm_num)
    (fun _ n => prcTripleEv E I back (logScale N ^ 2) r u r' u' n) M hM0 hsum b hb
  have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hp0 : 0 ≤ (a + 2) * likelihoodScale N := mul_nonneg (by linarith) (by linarith)
  have hEM : 0 ≤ Real.exp 2 * M := mul_nonneg (Real.exp_pos 2).le hM0
  have hfail : Measure.pi (fun _ : Fin N => μ) Gᶜ ≤
      ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) := by
    refine hGb.trans (ENNReal.ofReal_le_ofReal ?_)
    have hcard : ((Fintype.card Unit : ℕ) : ℝ) = 1 := by simp
    rw [hcard, one_mul]
    have hratio : Real.exp 1 * M / b ≤ Real.exp (-1) := by
      rw [div_le_iff₀ hbpos]
      have he : Real.exp (-1) * Real.exp 2 = Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      calc Real.exp 1 * M = Real.exp (-1) * (Real.exp 2 * M) := by rw [← he]; ring
        _ ≤ Real.exp (-1) * b := mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
    have hnn : 0 ≤ Real.exp 1 * M / b := by positivity
    calc (Real.exp 1 * M / b) ^ b ≤ (Real.exp (-1)) ^ b := pow_le_pow_left₀ hnn hratio b
      _ = Real.exp (-(b : ℝ)) := by rw [← Real.exp_natCast_mul]; congr 1; ring
      _ ≤ Real.exp (-(a + 2) * likelihoodScale N) :=
        Real.exp_le_exp.mpr (by linarith)
  refine ⟨G, hGm, ?_, ?_⟩
  · rw [hprodeq N]
    exact hfail
  · intro Z hZ
    obtain ⟨O, hOc, hOP⟩ := hGO Z hZ ()
    refine ⟨O, ?_, ?_⟩
    · have hOc' : (O.card : ℝ) < 6 * (b : ℝ) := by
        have : O.card < 6 * b := by omega
        exact_mod_cast this
      have hMeq : M = C₂ ^ 2 * (logScale N ^ (m * 2) * ((N : ℝ) ^ 3 * P)) := by
        rw [hMdef, pow_mul]; ring
      have hX0 : 0 ≤ (N : ℝ) ^ 3 * P := mul_nonneg (by positivity) hP0
      have hK0 : 0 ≤ logScale N ^ (m * 2) := by positivity
      have hK1 : 1 ≤ logScale N ^ (m * 2) := one_le_pow₀ hL
      have hQ : 0 ≤ 6 * Real.exp 2 * C₂ ^ 2 := by positivity
      have hR0 : 0 ≤ 6 * (a + 2) + 12 := by linarith
      have hC1 : 0 ≤ 6 * Real.exp 2 * C₂ ^ 2 + 6 * (a + 2) + 12 := by linarith
      have hbound1 : (O.card : ℝ) < 6 * Real.exp 2 * C₂ ^ 2 * (logScale N ^ (m * 2) * ((N : ℝ) ^ 3 * P))
          + 6 * (a + 2) * likelihoodScale N + 12 := by
        have h6 : (6 : ℝ) * (b : ℝ) < 6 * (Real.exp 2 * M + (a + 2) * likelihoodScale N + 2) := by
          linarith
        rw [hMeq] at h6
        nlinarith [h6, hOc']
      nlinarith [hbound1, mul_nonneg hR0 (mul_nonneg hK0 hX0),
        mul_nonneg (mul_nonneg hC1 (sub_nonneg.2 hK1)) (by linarith : (0 : ℝ) ≤ likelihoodScale N),
        mul_nonneg hQ (by linarith : (0 : ℝ) ≤ likelihoodScale N),
        mul_nonneg (sub_nonneg.2 hp) (by norm_num : (0 : ℝ) ≤ 12)]
    · intro i j k hij hik hjk hi hj hk hpr hpu hpr' hpu'
      let x : Fin 3 → Fin N := ![i, j, k]
      have hx : Function.Injective x := by
        intro s t hst
        fin_cases s <;> fin_cases t <;> first
          | rfl
          | (exfalso; apply hij; simpa [x] using hst)
          | (exfalso; apply hik; simpa [x] using hst)
          | (exfalso; apply hjk; simpa [x] using hst)
          | (exfalso; apply hij; simpa [x] using hst.symm)
          | (exfalso; apply hik; simpa [x] using hst.symm)
          | (exfalso; apply hjk; simpa [x] using hst.symm)
      have hmemw : (fun t => Z (x t)) ∈ prcTripleEv E I back (logScale N ^ 2) r u r' u' 2 :=
        ⟨rfl, hi, ⟨hj, hpr, hpu⟩, ⟨hk, hpr', hpu'⟩⟩
      obtain ⟨t, ht⟩ := hOP 2 (by norm_num) x hx hmemw
      fin_cases t
      · left
        simpa [x] using ht
      · right; left
        simpa [x] using ht
      · right; right
        simpa [x] using ht

end ChaosF.Proofs
