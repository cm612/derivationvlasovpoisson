module

public import ChaosF.Final.Proofs.TrjPair
public import ChaosF.Section4.Proofs.PrcCovC

/-! # Part F, `trj_small`: probability of all visits (brief item (3), (b); prefix `trj_`)

Model: `prc_pairCover_of` (Section4/Proofs/PrcCovC.lean) with `prc_disjoint` applied to the pair
event "the two reference paths come within `2r` on `[I.a, I.b]`", whose probability is `trj_pair`.
One index `α` per dyadic scale `r = ε 2^α`; the union over `α ≤ N` costs `(N+1) e^{-(a+3)p}`,
absorbed by `N^8 ≤ e^p`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical

/-- The pair event of `n + 1` labels (only `n = 1` gives pairs): the reference paths come within `2r`. -/
def trjVisitEv {N : ℕ} (E : Env) (I : Step N) (back : Bool) (r : ℝ) (n : ℕ) : Set (Fin (n + 1) → Phase) :=
  {w | n = 1 ∧ ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (w 0)).1 - (I.path E back u (w 1)).1‖ ≤ 2 * r}

/-- `trj_visits`: with probability `1 - e^{-a p}`, for every dyadic scale `r = ε 2^α ≤ h`, the labels
whose reference paths come within `2r` on the step meet a set `O` of at most `C (N² h r² + p)` labels. -/
theorem trj_visits (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ I : Step N, I.h = scH N → I.InTime T → ∀ back : Bool,
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G,
          ∀ α : ℕ, E.ε N * 2 ^ α ≤ I.h → ∃ O : Finset (Fin N),
            (O.card : ℝ) ≤ C * ((N : ℝ) ^ 2 * I.h * (E.ε N * 2 ^ α) ^ 2 + likelihoodScale N) ∧
            ∀ i j : Fin N, i ≠ j →
              (∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z j)).1‖ ≤ 2 * (E.ε N * 2 ^ α)) →
              i ∈ O ∨ j ∈ O := by
  obtain ⟨Cp, hCp, hpair⟩ := trj_pair T pad Cf cf
  obtain ⟨N₁, hN₁⟩ := prc_exp_poly 8
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 4 * Real.exp 2 * Cp + 4 * (a + 3) + 8 := ⟨_, rfl⟩
  have hCpos : 0 < C := by
    rw [hC]
    have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 2)) hCp
    linarith
  refine ⟨C, hCpos, N₁, ?_⟩
  intro E hE hT N hN hN2 I hh hI back
  subst hT
  have hN1 : 1 ≤ N := by omega
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hx0 : (0 : ℝ) < N := by linarith
  have hεN := prc_eps_ge hE hN1
  have hε : 0 < E.ε N := lt_of_lt_of_le (inv_pos.2 (by linarith)) hεN
  have hp1 : 1 ≤ likelihoodScale N := by
    unfold likelihoodScale
    exact Real.one_le_rpow (by exact_mod_cast hN1) (by unfold eta; norm_num)
  have hp0 : 0 ≤ likelihoodScale N := by linarith
  have hH : I.h = (N : ℝ) ^ (-260880 * eta) := by
    rw [hh]; unfold scH powScale; congr 1; push_cast; ring
  have hh0 : 0 < I.h := by rw [hH]; exact Real.rpow_pos_of_pos hx0 _
  have hh1 : I.h ≤ 1 := by
    rw [hH]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by unfold eta; norm_num)
  have hmem : I.from' back ∈ paddedWindow E.T pad :=
    prc_Icc_sub_window hE hI (prc_from'_mem hI back)
  obtain ⟨-, hprodeq⟩ := RepulsiveChaos.markLaw_facts hE.data.toRepulsive (I.from' back) hmem
  have : IsProbabilityMeasure (RepulsiveChaos.markLaw E.f (I.from' back)) := prc_prob_one hE I hI back
  set μ := RepulsiveChaos.markLaw E.f (I.from' back) with hμ
  -- one index α: the union bound over the scales
  have key : ∀ α : ℕ, ∃ G : Set (Config N), MeasurableSet G ∧
      productLaw E.f (I.from' back) N Gᶜ ≤ ENNReal.ofReal (Real.exp (-(a + 3) * likelihoodScale N)) ∧
      (E.ε N * 2 ^ α ≤ I.h → ∀ Z ∈ G, ∃ O : Finset (Fin N),
        (O.card : ℝ) ≤ C * ((N : ℝ) ^ 2 * I.h * (E.ε N * 2 ^ α) ^ 2 + likelihoodScale N) ∧
        ∀ i j : Fin N, i ≠ j →
          (∃ u ∈ Icc I.a I.b, ‖(I.path E back u (Z i)).1 - (I.path E back u (Z j)).1‖ ≤ 2 * (E.ε N * 2 ^ α)) →
          i ∈ O ∨ j ∈ O) := by
    intro α
    by_cases hα : E.ε N * 2 ^ α ≤ I.h
    · set r : ℝ := E.ε N * 2 ^ α with hr
      have hr0 : 0 < r := mul_pos hε (by positivity)
      have hrh : r ≤ I.h := hα
      set M : ℝ := (N : ℝ) ^ 2 * (Cp * I.h * r ^ 2) with hMdef
      have hM0 : 0 ≤ M := by
        rw [hMdef]; have := mul_nonneg (mul_nonneg hCp.le hh0.le) (sq_nonneg r); positivity
      have hsum : ∀ σ : Unit, ∑ n ∈ Finset.range 2,
          (N : ℝ) ^ (n + 1) * (Measure.pi (fun _ : Fin (n + 1) => μ) (trjVisitEv E I back r n)).toReal ≤ M := by
        intro _
        rw [Finset.sum_range_succ, Finset.sum_range_one]
        have h0 : trjVisitEv E I back r 0 = ∅ := by
          ext w
          exact ⟨fun hw => absurd hw.1 (by norm_num), fun hw => hw.elim⟩
        rw [h0, measure_empty, ENNReal.toReal_zero, mul_zero, zero_add]
        have hsub : trjVisitEv E I back r 1 ⊆
            {w : Fin 2 → Phase | ∃ u ∈ Icc I.a I.b, ‖(I.path E back u (w 0)).1 - (I.path E back u (w 1)).1‖ ≤ 2 * r} :=
          fun w hw => hw.2
        have hbd2 := (measure_mono hsub).trans (hpair E hE rfl N hN2 I hI hh0 hh1 back r hr0 hrh)
        have hreal : (Measure.pi (fun _ : Fin (1 + 1) => μ) (trjVisitEv E I back r 1)).toReal ≤
            Cp * I.h * r ^ 2 :=
          ENNReal.toReal_le_of_le_ofReal (by positivity) hbd2
        have hsq : (N : ℝ) ^ (1 + 1) = (N : ℝ) ^ 2 := by norm_num
        rw [hsq, hMdef]
        exact mul_le_mul_of_nonneg_left hreal (by positivity)
      set Y : ℝ := (N : ℝ) ^ 2 * (I.h * r ^ 2) with hY
      have hY0 : 0 ≤ Y := by rw [hY]; positivity
      have hM' : M = Cp * Y := by rw [hMdef, hY]; ring
      set b : ℕ := ⌈Real.exp 2 * M + (a + 3) * likelihoodScale N⌉₊ + 1 with hbdef
      have hb : 1 ≤ b := Nat.le_add_left 1 _
      have hbx : Real.exp 2 * M + (a + 3) * likelihoodScale N ≤ (b : ℝ) := by
        have h1 := Nat.le_ceil (Real.exp 2 * M + (a + 3) * likelihoodScale N)
        rw [hbdef]
        push_cast
        linarith
      have hbu : (b : ℝ) < Real.exp 2 * M + (a + 3) * likelihoodScale N + 2 := by
        have h1 := Nat.ceil_lt_add_one (show 0 ≤ Real.exp 2 * M + (a + 3) * likelihoodScale N by
          have : 0 ≤ (a + 3) * likelihoodScale N := mul_nonneg (by linarith) hp0
          have := Real.exp_pos 2
          positivity)
        rw [hbdef]
        push_cast
        linarith
      obtain ⟨G, hGm, hGb, hGO⟩ := prc_disjoint μ (Ty := Unit) (N := N) (m₀ := 2) (by norm_num)
        (fun _ n => trjVisitEv E I back r n) M hM0 hsum b hb
      have hbpos : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
      have hp0' : 0 ≤ (a + 3) * likelihoodScale N := mul_nonneg (by linarith) hp0
      have hEM : 0 ≤ Real.exp 2 * M := mul_nonneg (Real.exp_pos 2).le hM0
      have hfail : Measure.pi (fun _ : Fin N => μ) Gᶜ ≤
          ENNReal.ofReal (Real.exp (-(a + 3) * likelihoodScale N)) := by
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
          _ ≤ Real.exp (-(a + 3) * likelihoodScale N) :=
            Real.exp_le_exp.mpr (by linarith)
      refine ⟨G, hGm, ?_, ?_⟩
      · rw [hprodeq N]
        exact hfail
      · intro _ Z hZ
        obtain ⟨O, hOc, hOP⟩ := hGO Z hZ ()
        refine ⟨O, ?_, ?_⟩
        · have hOc' : (O.card : ℝ) < (b : ℝ) * 4 := by
            have : O.card < b * 4 := by omega
            exact_mod_cast this
          have hY' : (N : ℝ) ^ 2 * I.h * r ^ 2 = Y := by rw [hY]; ring
          rw [hY']
          have hCY : 4 * Real.exp 2 * Cp * Y ≤ C * Y := by
            rw [hC]; nlinarith [mul_nonneg hY0 (by linarith : (0 : ℝ) ≤ 4 * (a + 3) + 8)]
          have hCp' : 4 * (a + 3) * likelihoodScale N + 8 ≤ C * likelihoodScale N := by
            rw [hC]
            nlinarith [mul_nonneg (mul_nonneg (Real.exp_pos 2).le hCp.le) hp0,
              mul_nonneg (by linarith : (0 : ℝ) ≤ 4 * (a + 3) + 8) (by linarith : (0 : ℝ) ≤ likelihoodScale N - 1)]
          have hMr : Real.exp 2 * M = Real.exp 2 * Cp * Y := by rw [hM']; ring
          rw [hMr] at hbu
          nlinarith [hOc', hbu, hCY, hCp']
        · intro i j hij hvis
          have hinj : Function.Injective (![i, j] : Fin 2 → Fin N) := by
            intro x y hxy
            fin_cases x <;> fin_cases y <;>
              first
              | rfl
              | exact absurd hxy hij
              | exact absurd hxy.symm hij
          obtain ⟨u, hu, hd⟩ := hvis
          have hmemE : (fun k => Z (![i, j] k)) ∈ trjVisitEv E I back r 1 := ⟨rfl, u, hu, hd⟩
          obtain ⟨k, hk⟩ := hOP 1 (by norm_num) ![i, j] hinj hmemE
          fin_cases k
          · exact Or.inl hk
          · exact Or.inr hk
    · refine ⟨univ, MeasurableSet.univ, by rw [compl_univ, measure_empty]; exact zero_le, fun h' => absurd h' hα⟩
  choose Gα hGm hGμ hGO using key
  set S : Finset ℕ := Finset.range (N + 1) with hS
  refine ⟨⋂ α ∈ S, Gα α, ?_, ?_⟩
  · unfold SampleGood
    refine ⟨Finset.measurableSet_biInter S (fun α _ => hGm α), ?_⟩
    refine (prc_union_bound (productLaw E.f (I.from' back) N) S Gα (Real.exp_pos _).le
      (fun q _ => hGμ q)).trans ?_
    apply ENNReal.ofReal_le_ofReal
    have hN8 : (N : ℝ) ^ 8 ≤ Real.exp (likelihoodScale N) := hN₁ N hN hN2
    have hcard : (S.card : ℝ) = (N : ℝ) + 1 := by
      rw [hS, Finset.card_range]; push_cast; ring
    rw [hcard]
    have hN7 : (2 : ℝ) ≤ (N : ℝ) ^ 7 := le_trans hNr (le_self_pow₀ (by linarith) (by norm_num))
    have hN8' : (N : ℝ) + 1 ≤ (N : ℝ) ^ 8 := by
      have h8 : (N : ℝ) ^ 8 = (N : ℝ) * (N : ℝ) ^ 7 := by ring
      nlinarith
    calc ((N : ℝ) + 1) * Real.exp (-(a + 3) * likelihoodScale N)
        ≤ (N : ℝ) ^ 8 * Real.exp (-(a + 3) * likelihoodScale N) :=
          mul_le_mul_of_nonneg_right hN8' (Real.exp_pos _).le
      _ ≤ Real.exp (likelihoodScale N) * Real.exp (-(a + 3) * likelihoodScale N) :=
          mul_le_mul_of_nonneg_right hN8 (Real.exp_pos _).le
      _ = Real.exp (-(a + 2) * likelihoodScale N) := by rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-a * likelihoodScale N) := Real.exp_le_exp.mpr (by nlinarith)
      _ = 1 * Real.exp (-a * likelihoodScale N) := by ring
  · intro Z hZ α hα
    have hαlt : α < N + 1 := by
      by_contra hc
      have hc' : N + 1 ≤ α := not_lt.1 hc
      have h2 : (2 : ℝ) ^ (N + 1) ≤ 2 ^ α := pow_le_pow_right₀ (by norm_num) hc'
      have hlt2 : ∀ n : ℕ, n < 2 ^ n := fun n => by
        induction n with
        | zero => simp
        | succ k ih => rw [pow_succ]; omega
      have hNlt : (N : ℝ) < 2 ^ N := by exact_mod_cast hlt2 N
      have hεinv : (N : ℝ)⁻¹ ≤ E.ε N := prc_eps_ge hE hN1
      have hc2 : (2 : ℝ) ≤ (N : ℝ)⁻¹ * 2 ^ (N + 1) := by
        have hNne : (N : ℝ) ≠ 0 := hx0.ne'
        calc (2 : ℝ) = (N : ℝ)⁻¹ * ((N : ℝ) * 2) := by field_simp
          _ ≤ (N : ℝ)⁻¹ * (2 ^ N * 2) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = (N : ℝ)⁻¹ * 2 ^ (N + 1) := by rw [pow_succ]
      have hbig : (2 : ℝ) ≤ E.ε N * 2 ^ α := by
        calc (2 : ℝ) ≤ (N : ℝ)⁻¹ * 2 ^ (N + 1) := hc2
          _ ≤ (N : ℝ)⁻¹ * 2 ^ α := mul_le_mul_of_nonneg_left h2 (by positivity)
          _ ≤ E.ε N * 2 ^ α := mul_le_mul_of_nonneg_right hεinv (by positivity)
      have hh1' : I.h ≤ 1 := hh1
      linarith
    have hZα := Set.mem_iInter₂.1 hZ α (Finset.mem_range.2 hαlt)
    exact hGO α hα Z hZα

end ChaosF.Proofs
