module

public import ChaosF.Gen.DensBasicE
public import ChaosF.Section4.Proofs.PrcTwo
public import ChaosF.Section4.Proofs.PrcOmit

/-! # Part F, Section 4: covering of the slow pairs, one index (P1, P2)

From the two-copy pair probability (`prc_pair_two_of`) and the disjoint-tuple lemma (`prc_disjoint`),
for one pair of scales `(r, u)` we get an event of probability at least `1 - e^{-(a+2)p}` on which
every slow pair with `pr ≤ r`, `pu ≤ u` meets a label set of size `C L^m (N² h r² u⁴ + p)`.
The union over the finitely many dyadic indices is not done here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Finset
open scoped ENNReal
open ChaosF

/-- The events of the disjoint-tuple lemma for the pairs: only the second level `n = 1` is nonempty,
and it requires the ordered pair `(w 0, w 1)` to satisfy the pair conditions. -/
def prcPairEv (E : Env) {N : ℕ} (I : Step N) (back : Bool) (L r u : ℝ) (n : ℕ) :
    Set (Fin (n + 1) → Phase) :=
  {w | n = 1 ∧ (‖(w 0).2‖ ≤ L ∧ ‖(w 1).2‖ ≤ L ∧ I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u)}

/-- The single-index covering statement for the pairs: for `(r, u)` in the range of one index, the
slow pairs with `pr ≤ r`, `pu ≤ u` meet a set `O` of the required size, outside an event of
probability `e^{-(a+2)p}`. -/
theorem prc_pair_index {T pad Cf cf : ℝ} (h : PrcPairProb T pad Cf cf) (a : ℝ) (ha : 0 < a) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.Scales → I.InTime T → ∀ back : Bool, ∀ r u : ℝ,
        E.ε N ≤ r → r ≤ 1 → r / I.h ≤ u → u ≤ 4 * logScale N ^ 2 →
        ∃ G : Set (Config N), MeasurableSet G ∧
          productLaw E.f (I.from' back) N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 2) * likelihoodScale N)) ∧
          ∀ Z ∈ G, ∃ O : Finset (Fin N),
            (O.card : ℝ) ≤ C₁ * logScale N ^ m * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) + likelihoodScale N) ∧
            ∀ i j : Fin N, i ≠ j → ‖(Z i).2‖ ≤ logScale N ^ 2 → ‖(Z j).2‖ ≤ logScale N ^ 2 →
              I.pr E back (Z i) (Z j) ≤ r → I.pu E back (Z i) (Z j) ≤ u → i ∈ O ∨ j ∈ O := by
  obtain ⟨C₂, hC₂, m, N₀, hpair⟩ := prc_pair_two_of h
  refine ⟨4 * Real.exp 2 * C₂ + 4 * (a + 2) + 8, ?_, m, N₀,
    fun E hE hT N hN hN2 I hsc hI back r u hr1 hr2 hru hu => ?_⟩
  · have h1 : 0 < 4 * Real.exp 2 * C₂ := mul_pos (mul_pos (by norm_num) (Real.exp_pos 2)) hC₂
    linarith
  subst hT
  have hN1 : 1 ≤ N := by omega
  have hmem : I.from' back ∈ paddedWindow E.T pad :=
    prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  obtain ⟨hprob, hprodeq⟩ := dns_markLaw_facts hE.data.toDensData (I.from' back) hmem
  haveI : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) := hprob
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  have hL : 1 ≤ logScale N := by
    unfold logScale RepulsiveChaos.logScale
    rw [Real.le_log_iff_exp_le (by positivity)]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have he : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9
      linarith
    linarith
  have hLm : 1 ≤ logScale N ^ m := one_le_pow₀ hL
  have hp : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by unfold eta; norm_num)
  have hh : 0 < I.h := prc_step_h_pos hN1 hsc
  set M : ℝ := (N : ℝ) ^ 2 * (C₂ * logScale N ^ m * (I.h * r ^ 2 * u ^ 4)) with hMdef
  have hM0 : 0 ≤ M := by
    have : 0 ≤ C₂ * logScale N ^ m * (I.h * r ^ 2 * u ^ 4) := by
      apply mul_nonneg (mul_nonneg hC₂.le (by positivity))
      positivity
    positivity
  -- the events of the disjoint-tuple lemma
  have hE0 : ∀ w : Fin 1 → Phase, w ∉ prcPairEv E I back (logScale N ^ 2) r u 0 := by
    intro w hw
    exact absurd hw.1 (by norm_num)
  have hsum : ∀ σ : Unit, ∑ n ∈ Finset.range 2,
      (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ) (prcPairEv E I back (logScale N ^ 2) r u n)).toReal ≤ M := by
    intro _
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : prcPairEv E I back (logScale N ^ 2) r u 0 = ∅ := by
      ext w
      exact ⟨fun hw => absurd hw.1 (by norm_num), fun hw => hw.elim⟩
    rw [h0, measure_empty, ENNReal.toReal_zero, mul_zero, zero_add]
    have hsub : prcPairEv E I back (logScale N ^ 2) r u 1 ⊆
        {w : Fin 2 → Phase | ‖(w 0).2‖ ≤ logScale N ^ 2 ∧ ‖(w 1).2‖ ≤ logScale N ^ 2 ∧
          I.pr E back (w 0) (w 1) ≤ r ∧ I.pu E back (w 0) (w 1) ≤ u} := fun w hw => hw.2
    have hbd := (measure_mono hsub).trans (hpair E hE rfl N hN hN2 I hsc hI back r u hr1 hr2 hru hu)
    have hreal : (Measure.pi (fun _ : Fin (1 + 1) => μ) (prcPairEv E I back (logScale N ^ 2) r u 1)).toReal ≤
        C₂ * logScale N ^ m * (I.h * r ^ 2 * u ^ 4) :=
      ENNReal.toReal_le_of_le_ofReal (by
        have : 0 ≤ C₂ * logScale N ^ m * (I.h * r ^ 2 * u ^ 4) := by
          apply mul_nonneg (mul_nonneg hC₂.le (by positivity))
          positivity
        exact this) hbd
    have hsq : (N : ℝ) ^ (1 + 1) = (N : ℝ) ^ 2 := by norm_num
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
  obtain ⟨G, hGm, hGb, hGO⟩ := prc_disjoint μ (Ty := Unit) (N := N) (m₀ := 2) (by norm_num)
    (fun _ n => prcPairEv E I back (logScale N ^ 2) r u n) M hM0 hsum b hb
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
      _ = Real.exp (-(b : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-(a + 2) * likelihoodScale N) :=
        Real.exp_le_exp.mpr (by linarith)
  refine ⟨G, hGm, ?_, ?_⟩
  · rw [hprodeq N]
    exact hfail
  · intro Z hZ
    obtain ⟨O, hOc, hOP⟩ := hGO Z hZ ()
    refine ⟨O, ?_, ?_⟩
    · have hOc' : (O.card : ℝ) < (b : ℝ) * 4 := by
        have : O.card < b * 4 := by omega
        exact_mod_cast this
      set X : ℝ := (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) with hX
      have hX0 : 0 ≤ X := by rw [hX]; positivity
      have hM' : M = C₂ * logScale N ^ m * X := by rw [hMdef, hX]; ring
      rw [hM'] at hbu
      have hLX : 0 ≤ logScale N ^ m * X := mul_nonneg (by linarith) hX0
      have hLp : 0 ≤ logScale N ^ m * likelihoodScale N := mul_nonneg (by linarith) (by linarith)
      have hLp1 : 0 ≤ (logScale N ^ m - 1) * likelihoodScale N :=
        mul_nonneg (by linarith) (by linarith)
      have hLp2 : 0 ≤ (a + 2) * ((logScale N ^ m - 1) * likelihoodScale N) :=
        mul_nonneg (by linarith) hLp1
      have hexp := Real.exp_pos 2
      have hC2e : 0 ≤ Real.exp 2 * C₂ * (logScale N ^ m * X) := by positivity
      have hC2p : 0 ≤ Real.exp 2 * C₂ * (logScale N ^ m * likelihoodScale N) := by positivity
      have hAX : 0 ≤ (a + 2) * (logScale N ^ m * X) := mul_nonneg (by linarith) hLX
      nlinarith [hLX, hLp, hLp1, hLp2, hC2e, hC2p, hAX, hbu, hOc']
    · intro i j hij hi hj hpr hpu
      let x : Fin 2 → Fin N := ![i, j]
      have hx : Function.Injective x := by
        intro p q hpq
        fin_cases p <;> fin_cases q <;> first | rfl | exact absurd hpq hij | exact absurd hpq.symm hij
      have hmemw : (fun k => Z (x k)) ∈ prcPairEv E I back (logScale N ^ 2) r u 1 :=
        ⟨rfl, hi, hj, hpr, hpu⟩
      obtain ⟨k, hk⟩ := hOP 1 (by norm_num) x hx hmemw
      fin_cases k
      · left
        simpa [x] using hk
      · right
        simpa [x] using hk

end ChaosF.Proofs
