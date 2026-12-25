module

public import ChaosF.Section4.Proofs.PrcCell
public import ChaosF.Section4.Proofs.PrcCovers
public import ChaosF.Section4.Proofs.PrcNum
public import ChaosF.Section4.Proofs.PrcInnerA
public import ChaosF.Section4.Proofs.PrcInnerB
public import ChaosF.Section4.Proofs.PrcInnerC
public import ChaosF.Section4.Proofs.RunBlockA

/-! # Part F, Section 4: the strengthened prices on inner steps (`S:prices`, `inner_prices`)

`inner_prices_of` follows from the three covering statements at the start of a step.  The
probability part (intersection of three good sets, weakening to confidence `a`) is proved here.
The deterministic part `prc_inn_core` is obtained from the generic cell theorems of `PrcCell`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open ChaosF

/-- The degree and speed statement at one step, for given constants (the body of `PrcDegree`). -/
def PrcDegAt {N : ℕ} (E : Env) (I : Step N) (back : Bool) (Z : Config N) (C : ℝ) (m : ℕ) : Prop :=
  ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
    (∀ i, i ∉ D → ‖(Z i).2‖ ≤ logScale N ^ 2) ∧
    ∀ i, i ∉ D → (((Dᶜ.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤ C * logScale N ^ m

/-- The pair `pr` is symmetric. -/
lemma prc_inn_pr_symm {N : ℕ} (I : Step N) (E : Env) (back : Bool) (z z' : Phase) :
    I.pr E back z z' = I.pr E back z' z := by
  have hfun : (fun u => max (E.ε N) ‖(I.path E back u z).1 - (I.path E back u z').1‖) =
      (fun u => max (E.ε N) ‖(I.path E back u z').1 - (I.path E back u z).1‖) := by
    funext u
    rw [norm_sub_rev]
  unfold Step.pr
  rw [hfun]

/-- `p ≥ 2` for large `N`. -/
lemma prc_p_large : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ likelihoodScale N := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 100315 * eta := ⟨_, rfl⟩
  have hc0 : 0 < c := by rw [hc]; unfold eta; norm_num
  refine ⟨⌈(2 : ℝ) ^ (1 / c)⌉₊, fun N hN => ?_⟩
  have hceil : ((⌈(2 : ℝ) ^ (1 / c)⌉₊ : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
  have hMn : (2 : ℝ) ^ (1 / c) ≤ N := (Nat.le_ceil _).trans hceil
  have hp : likelihoodScale N = (N : ℝ) ^ c := by
    unfold likelihoodScale
    rw [hc]
  rw [hp]
  calc (2 : ℝ) = ((2 : ℝ) ^ (1 / c)) ^ c := by
        rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hc0.ne', Real.rpow_one]
    _ ≤ (N : ℝ) ^ c := Real.rpow_le_rpow (by positivity) hMn hc0.le

/-- `ε = N^{-β} > 0`. -/
lemma prc_eps_pos {N : ℕ} (hN : 2 ≤ N) (E : Env) : 0 < E.ε N := by
  unfold Env.ε coreRadius
  exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _

/-- `ε ≥ N⁻¹` when `β ≤ 1`. -/
lemma prc_eps_lower {N : ℕ} (hN : 2 ≤ N) (E : Env) (hβ : E.β ≤ 1) : (N : ℝ)⁻¹ ≤ E.ε N := by
  unfold Env.ε coreRadius
  have hNp : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  rw [← Real.rpow_neg_one]
  exact Real.rpow_le_rpow_of_exponent_le hNp (by linarith)

/-- Replacing the constant of a pair covering by its absolute value. -/
lemma prc_pairAt_abs {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}
    (hL : 0 ≤ logScale N) (hp : 0 ≤ likelihoodScale N) (hh : 0 ≤ I.h)
    (H : PrcPairAt E I back Z C m) : PrcPairAt E I back Z |C| m := by
  intro r u h1 h2 h3 h4
  obtain ⟨O, hO, hc⟩ := H r u h1 h2 h3 h4
  have hY : 0 ≤ (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) + likelihoodScale N :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hh (by positivity)) (by positivity))) hp
  exact ⟨O, hO.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hL m)) hY), hc⟩

/-- Replacing the constant of a triple covering by its absolute value. -/
lemma prc_tripleAt_abs {N : ℕ} {E : Env} {I : Step N} {back : Bool} {Z : Config N} {C : ℝ} {m : ℕ}
    (hL : 0 ≤ logScale N) (hp : 0 ≤ likelihoodScale N) (hh : 0 ≤ I.h)
    (H : PrcTripleAt E I back Z C m) : PrcTripleAt E I back Z |C| m := by
  intro r u r' u' h1 h2 h3 h4 h5 h6 h7 h8
  obtain ⟨O, hO, hc⟩ := H r u r' u' h1 h2 h3 h4 h5 h6 h7 h8
  have hY : 0 ≤ (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) + likelihoodScale N :=
    add_nonneg (mul_nonneg (by positivity) (mul_nonneg
      (mul_nonneg (mul_nonneg hh (by positivity)) (by positivity))
      (mul_nonneg (mul_nonneg hh (by positivity)) (by positivity)))) hp
  exact ⟨O, hO.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg hL m)) hY), hc⟩

/-- Filtering a smaller set gives fewer elements. -/
lemma prc_filter_erase_card_mono {N : ℕ} (P : Fin N → Prop) [DecidablePred P] {S T : Finset (Fin N)}
    (hST : S ⊆ T) (i : Fin N) : ((S.erase i).filter P).card ≤ ((T.erase i).filter P).card := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_erase] at hx ⊢
  exact ⟨⟨hx.1.1, hST hx.1.2⟩, hx.2⟩

/-- `(q/(xy))/y = q/(xy²)`. -/
lemma prc_pbpu (q x y : ℝ) : q / (x * y) / y = q / (x * y ^ 2) := by
  rw [div_div]
  congr 1
  ring

/-- `u³u'³ ≤ 64 L^{12}` for `u, u' ≤ 2L²`. -/
lemma prc_u3_bound {L u u' : ℝ} (hu : 0 ≤ u) (hu' : 0 ≤ u') (h1 : u ≤ 2 * L ^ 2) (h2 : u' ≤ 2 * L ^ 2) :
    u ^ 3 * u' ^ 3 ≤ 64 * L ^ 12 := by
  have a1 : u ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hu h1 3
  have a2 : u' ^ 3 ≤ (2 * L ^ 2) ^ 3 := pow_le_pow_left₀ hu' h2 3
  calc u ^ 3 * u' ^ 3 ≤ (2 * L ^ 2) ^ 3 * (2 * L ^ 2) ^ 3 :=
        mul_le_mul a1 a2 (pow_nonneg hu' 3) (by positivity)
    _ = 64 * L ^ 12 := by ring

/-- The bad triples of the third kind: `N h³ d♭ < h (q/(ru)) (q/(r'u'))/r · p` forces
`N³ (h r²u⁴)(h r'²u'⁴) ≤ 64 L^{12} p` (using `r' ≤ d♭`). -/
lemma prc_D3_alg {N : ℕ} (hN : 1 ≤ N) {h L r u r' u' dF p : ℝ} (hh : 0 < h) (hL : 1 ≤ L) (hp : 0 ≤ p)
    (hr : 0 < r) (hu : 0 < u) (hr' : 0 < r') (hu' : 0 < u') (hdF : 0 < dF) (hr'd : r' ≤ dF)
    (hu2 : u ≤ 2 * L ^ 2) (hu2' : u' ≤ 2 * L ^ 2)
    (hbad : (N : ℝ) * h ^ 3 * dF < h * (charge N / (r * u)) * (charge N / (r' * u')) / r * p) :
    (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) ≤ 64 * L ^ 12 * p := by
  have hq : (N : ℝ) * charge N = 1 := prc_N_charge hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hr0 := hr.ne'
  have hu0 := hu.ne'
  have hr'0 := hr'.ne'
  have hu'0 := hu'.ne'
  have key : (N : ℝ) * h ^ 3 * dF * (r ^ 2 * u * r' * u') < h * charge N ^ 2 * p := by
    have e : h * (charge N / (r * u)) * (charge N / (r' * u')) / r * p =
        h * charge N ^ 2 * p / (r ^ 2 * u * r' * u') := by
      field_simp
    rw [e, lt_div_iff₀ (by positivity)] at hbad
    exact hbad
  have hY1 : (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) * dF * h <
      h * (p * (u ^ 3 * u' ^ 3 * r')) := by
    have hpos : 0 < (N : ℝ) ^ 2 * u ^ 3 * u' ^ 3 * r' := by positivity
    calc (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) * dF * h
        = ((N : ℝ) ^ 2 * u ^ 3 * u' ^ 3 * r') * ((N : ℝ) * h ^ 3 * dF * (r ^ 2 * u * r' * u')) := by ring
      _ < ((N : ℝ) ^ 2 * u ^ 3 * u' ^ 3 * r') * (h * charge N ^ 2 * p) :=
          mul_lt_mul_of_pos_left key hpos
      _ = h * (p * (u ^ 3 * u' ^ 3 * r')) * ((N : ℝ) * charge N) ^ 2 := by ring
      _ = h * (p * (u ^ 3 * u' ^ 3 * r')) := by rw [hq]; ring
  have hY2 : (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) * dF < p * (u ^ 3 * u' ^ 3 * r') := by
    have h3 : ((N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) * dF) * h <
        (p * (u ^ 3 * u' ^ 3 * r')) * h := by
      linarith [hY1]
    exact lt_of_mul_lt_mul_right h3 hh.le
  have hu3 := prc_u3_bound (L := L) hu.le hu'.le hu2 hu2'
  have hW : u ^ 3 * u' ^ 3 * r' ≤ 64 * L ^ 12 * dF := by
    calc u ^ 3 * u' ^ 3 * r' ≤ (64 * L ^ 12) * r' := mul_le_mul_of_nonneg_right hu3 hr'.le
      _ ≤ (64 * L ^ 12) * dF := mul_le_mul_of_nonneg_left hr'd (by positivity)
  have hfin : (N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4)) * dF ≤ (64 * L ^ 12 * p) * dF := by
    have h1 : p * (u ^ 3 * u' ^ 3 * r') ≤ p * (64 * L ^ 12 * dF) := mul_le_mul_of_nonneg_left hW hp
    linarith [hY2, h1]
  exact le_of_mul_le_mul_right hfin hdF

/-- The bound `N³(h r²u⁴)(h r'²u'⁴) · W ≤ 64 L^{12} N h³ d` of the sum over triples. -/
lemma prc_sum2_bound {N : ℕ} (hN : 1 ≤ N) {h L r u r' u' dF : ℝ} (hh : 0 ≤ h)
    (hr : 0 < r) (hu : 0 < u) (hr' : 0 < r') (hu' : 0 < u') (hdF : 0 ≤ dF) (hr'd : r' ≤ dF)
    (hu2 : u ≤ 2 * L ^ 2) (hu2' : u' ≤ 2 * L ^ 2) :
    h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
        ((N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4))) ≤
      64 * L ^ 12 * ((N : ℝ) * h ^ 3 * dF) := by
  have hNpos : (N : ℝ) ≠ 0 := by exact_mod_cast (show N ≠ 0 by omega)
  have hr0 := hr.ne'
  have hu0 := hu.ne'
  have hr'0 := hr'.ne'
  have hu'0 := hu'.ne'
  have e : h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
      ((N : ℝ) ^ 3 * ((h * r ^ 2 * u ^ 4) * (h * r' ^ 2 * u' ^ 4))) =
      (N : ℝ) * h ^ 3 * (u ^ 3 * u' ^ 3 * r') := by
    rw [prc_charge_eq]
    field_simp
  rw [e]
  have hu3 := prc_u3_bound (L := L) hu.le hu'.le hu2 hu2'
  have hNh : 0 ≤ (N : ℝ) * h ^ 3 := mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hh 3)
  calc (N : ℝ) * h ^ 3 * (u ^ 3 * u' ^ 3 * r') = ((N : ℝ) * h ^ 3 * r') * (u ^ 3 * u' ^ 3) := by ring
    _ ≤ ((N : ℝ) * h ^ 3 * dF) * (64 * L ^ 12) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hr'd hNh) hu3
          (mul_nonneg (pow_nonneg hu.le 3) (pow_nonneg hu'.le 3)) (mul_nonneg hNh hdF)
    _ = 64 * L ^ 12 * ((N : ℝ) * h ^ 3 * dF) := by ring

/-- The constant of `prc_inn_core`. -/
noncomputable def prcInnK (C1 C2 C3 : ℝ) : ℝ :=
  1 + (|C3| + 16 * (2 ^ 18 + 1) * |C1| + 256 * (2 ^ 30 + 1) * |C2| + 256 * (2 ^ 18 + 1) * |C2|
    + 10 ^ 9 * 64 * |C2| * |C3| ^ 2)

/-- The exponent of `L` in `prc_inn_core`. -/
def prcInnM (m1 m2 m3 : ℕ) : ℕ := m1 + m2 + 2 * m3 + 20

lemma prcInnK_pos (C1 C2 C3 : ℝ) : 0 < prcInnK C1 C2 C3 := by
  unfold prcInnK; positivity

lemma prc_term_le {L p c : ℝ} {a M : ℕ} (hL : 1 ≤ L) (hp : 0 ≤ p) (hc : 0 ≤ c) (ha : a ≤ M) :
    c * L ^ a * p ≤ c * L ^ M * p :=
  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL ha) hc) hp

/-- **The deterministic core** (`S:prices` on inner steps).  The removed set is the union of the
degree exceptions `D₀` and the covers of the bad cells: pairs for `max₂`, `omega`, triples for `max₃`
and for the cut `N h³ d♭` of `sum₂`.  Its size is `K L^M p`, and the inner prices hold on the rest. -/
theorem prc_inn_core (C1 C2 C3 : ℝ) (m1 m2 m3 : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∃ M : ℕ, ∀ (N : ℕ) (E : Env) (I : Step N) (back : Bool) (Z : Config N),
      2 ≤ N → 2 * logScale N ^ 2 * scH N ≤ 1 / 2 → 7 / 10 ≤ E.β → E.β ≤ 739 / 1000 →
      I.Inner → I.a ≤ I.b →
      PrcPairAt E I back Z C1 m1 → PrcTripleAt E I back Z C2 m2 → PrcDegAt E I back Z C3 m3 →
      ∃ D : Finset (Fin N), (D.card : ℝ) ≤ K * logScale N ^ M * likelihoodScale N ∧
        I.InnerPrices E back (K * logScale N ^ M) Dᶜ Z := by
  refine ⟨prcInnK C1 C2 C3, prcInnK_pos C1 C2 C3, prcInnM m1 m2 m3, ?_⟩
  intro N E I back Z hN hsmall hβ0 hβ1 hI hab H1 H2 H3
  have hN1 : 1 ≤ N := by omega
  have hL1 : 1 ≤ logScale N := prc_logScale_ge_one hN
  have hL0 : 0 ≤ logScale N := by linarith
  have hIh : I.h = scH N := hI.1
  have hId : I.d = scd N := hI.2
  have hh : 0 < I.h := by rw [hIh]; exact prc_powScale_pos _ hN1
  have hp0 : 0 ≤ likelihoodScale N := by unfold likelihoodScale; positivity
  have hε : 0 < E.ε N := prc_eps_pos hN E
  have hs : PrcCellScales E I :=
    { two_le := hN, h_pos := hh, h_small := by rw [hIh]; exact hsmall,
      eps_lower := prc_eps_lower hN E (by linarith), order := hab }
  have hdp : dPlus I.h N ≤ I.h := by rw [hIh]; exact prc_dPlus_le_h hN1
  have hdle : I.d ≤ I.h := by
    rw [hId, hIh]; exact (prc_scd_le_dPlus_scH hN1).trans (prc_dPlus_le_h hN1)
  have hdF : 0 < Step.dFlat N := by
    unfold Step.dFlat
    exact mul_pos (prc_powScale_pos _ hN1) (prc_powScale_pos _ hN1)
  have hdFle : Step.dFlat N ≤ I.h := by
    rw [hIh]; exact (prc_dFlat_le_scd hN1).trans ((prc_scd_le_dPlus_scH hN1).trans (prc_dPlus_le_h hN1))
  have hdFdP : Step.dFlat N ≤ dPlus I.h N := by
    rw [hIh]; exact (prc_dFlat_le_scd hN1).trans (prc_scd_le_dPlus_scH hN1)
  unfold PrcDegAt at H3
  obtain ⟨D0, hD0c, hD0s, hD0d⟩ := H3
  have hC1 := prc_pairAt_abs hL0 hp0 hh.le H1
  have hC2 := prc_tripleAt_abs hL0 hp0 hh.le H2
  -- pairs: `max₂` and `omega`
  have hbadP : ∀ r u : ℝ, PrcAdm E I I.h r u →
      (powScale (-41400) N < charge N / (r * u ^ 2) ∨ Omega (E.ε N) I.h N < I.h * (charge N / (r * u)) / r) →
      (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) ≤ 4096 * likelihoodScale N := by
    intro r u hadm hb
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    have hr : 0 < r := lt_of_lt_of_le hε hr1
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos hr hh) hru
    have hX0 : 0 ≤ (N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4) :=
      mul_nonneg (by positivity) (mul_nonneg (mul_nonneg hh.le (by positivity)) (by positivity))
    have e : (N : ℝ) ^ 2 * (I.h * (2 * r) ^ 2 * (2 * u) ^ 4) = 64 * ((N : ℝ) ^ 2 * (I.h * r ^ 2 * u ^ 4)) := by
      ring
    have hIa : I.h * powScale 82800 N ≤ likelihoodScale N := by rw [hIh]; exact prc_I_a hN1
    rcases hb with hb | hb
    · have h1 := prc_num_max2 hN1 hh.le hr hu0 hb
      linarith
    · have e1 : I.h * (charge N / (r * u)) / r = I.h * charge N / (r ^ 2 * u) := by
        field_simp
      rw [e1] at hb
      have h1 := prc_num_omega hN1 hh.le hε (show E.ε N / 2 ≤ r by linarith) hu0 hb
      linarith
  obtain ⟨D1, hD1c, hD1⟩ := prc_cell_pairs_bad hs (abs_nonneg C1) hC1
    (fun r u => powScale (-41400) N < charge N / (r * u ^ 2) ∨ Omega (E.ε N) I.h N < I.h * (charge N / (r * u)) / r)
    (4096 * likelihoodScale N) hbadP
  -- triples: `max₃`
  have hbad2 : ∀ r u r' u' : ℝ, PrcAdm E I I.h r u → PrcAdm E I I.d r' u' →
      powScale (-41400) N < I.h * (charge N / (r' * u')) / r →
      (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤
        2 ^ 18 * logScale N ^ 12 * likelihoodScale N := by
    intro r u r' u' hadm hadm' hb
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    obtain ⟨hr1', -, hru', hu2'⟩ := hadm'
    have hr : 0 < r := lt_of_lt_of_le hε hr1
    have hr' : 0 < r' := lt_of_lt_of_le hε hr1'
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos hr hh) hru
    have hu0' : 0 < u' := lt_of_lt_of_le (div_pos hr' hh) hru'
    have e2 : I.h * (charge N / (r' * u')) / r = I.h * charge N / (r * r' * u') := by
      field_simp
    rw [e2] at hb
    have hI3 : (N : ℝ) * I.h ^ 4 * powScale 82800 N ≤ likelihoodScale N := by
      rw [hIh]; exact prc_I_b hN1
    have h1 := prc_num_max3 hN1 hr hu0 hr' hu0' hu2 hu2' hI3 hb
    have hnn : 0 ≤ logScale N ^ 12 * likelihoodScale N := mul_nonneg (pow_nonneg hL0 12) hp0
    have e3 : (N : ℝ) ^ 3 * ((I.h * (2 * r) ^ 2 * (2 * u) ^ 4) * (I.h * (2 * r') ^ 2 * (2 * u') ^ 4)) =
        4096 * ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) := by
      ring
    linarith
  obtain ⟨D2, hD2c, hD2⟩ := prc_cell_triples_bad hs (abs_nonneg C2) hC2 I.d hdle
    (fun r u r' u' => powScale (-41400) N < I.h * (charge N / (r' * u')) / r)
    (2 ^ 18 * logScale N ^ 12 * likelihoodScale N) hbad2
  -- triples: the cut of `sum₂`
  have hbad3 : ∀ r u r' u' : ℝ, PrcAdm E I I.h r u → PrcAdm E I (Step.dFlat N) r' u' →
      (N : ℝ) * I.h ^ 3 * Step.dFlat N <
        I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r * likelihoodScale N →
      (N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4)) ≤
        64 * logScale N ^ 12 * likelihoodScale N := by
    intro r u r' u' hadm hadm' hb
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    obtain ⟨hr1', hr'd, hru', hu2'⟩ := hadm'
    have hr : 0 < r := lt_of_lt_of_le hε hr1
    have hr' : 0 < r' := lt_of_lt_of_le hε hr1'
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos hr hh) hru
    have hu0' : 0 < u' := lt_of_lt_of_le (div_pos hr' hh) hru'
    exact prc_D3_alg hN1 hh hL1 hp0 hr hu0 hr' hu0' hdF hr'd hu2 hu2' hb
  obtain ⟨D3, hD3c, hD3⟩ := prc_cell_triples_bad hs (abs_nonneg C2) hC2 (Step.dFlat N) hdFle
    (fun r u r' u' => (N : ℝ) * I.h ^ 3 * Step.dFlat N <
      I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r * likelihoodScale N)
    (64 * logScale N ^ 12 * likelihoodScale N) hbad3
  -- the exceptional set and its complement
  have n0 : ∀ i, i ∉ D0 ∪ D1 ∪ D2 ∪ D3 → i ∉ D0 := fun i hi h => hi (by simp [h])
  have n1 : ∀ i, i ∉ D0 ∪ D1 ∪ D2 ∪ D3 → i ∉ D1 := fun i hi h => hi (by simp [h])
  have n2 : ∀ i, i ∉ D0 ∪ D1 ∪ D2 ∪ D3 → i ∉ D2 := fun i hi h => hi (by simp [h])
  have n3 : ∀ i, i ∉ D0 ∪ D1 ∪ D2 ∪ D3 → i ∉ D3 := fun i hi h => hi (by simp [h])
  have hsp : ∀ i ∈ (D0 ∪ D1 ∪ D2 ∪ D3)ᶜ, ‖(Z i).2‖ ≤ logScale N ^ 2 :=
    fun i hi => hD0s i (n0 i (Finset.mem_compl.1 hi))
  have hST : (D0 ∪ D1 ∪ D2 ∪ D3)ᶜ ⊆ D0ᶜ :=
    fun i hi => Finset.mem_compl.2 (n0 i (Finset.mem_compl.1 hi))
  have hdegS : ∀ i ∈ (D0 ∪ D1 ∪ D2 ∪ D3)ᶜ,
      ((((D0 ∪ D1 ∪ D2 ∪ D3)ᶜ.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤
        |C3| * logScale N ^ m3 := by
    intro i hi
    have h1 := hD0d i (n0 i (Finset.mem_compl.1 hi))
    have h2 := prc_filter_erase_card_mono (fun j => I.near E back (Z i) (Z j)) hST i
    have h2' : ((((D0 ∪ D1 ∪ D2 ∪ D3)ᶜ.erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) ≤
        ((((D0ᶜ).erase i).filter fun j => I.near E back (Z i) (Z j)).card : ℝ) := by
      exact_mod_cast h2
    have h3 : C3 * logScale N ^ m3 ≤ |C3| * logScale N ^ m3 :=
      mul_le_mul_of_nonneg_right (le_abs_self C3) (pow_nonneg hL0 m3)
    linarith
  set S := (D0 ∪ D1 ∪ D2 ∪ D3)ᶜ with hS
  have hmax2 : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.pb E back (Z i) (Z j) / I.pu E back (Z i) (Z j) ≤ powScale (-41400) N := by
    intro i hi j hj hij hnear
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hnear hdp
    have hnb := hD1 i j (n1 i (Finset.mem_compl.1 hi)) (n1 j (Finset.mem_compl.1 hj)) hij
      (hsp i hi) (hsp j hj) hpr
    simp only [not_or, not_lt] at hnb
    unfold Step.pb
    rw [prc_pbpu]
    exact hnb.1
  have hom : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → I.near E back (Z i) (Z j) →
      I.h * I.pb E back (Z i) (Z j) / I.pr E back (Z i) (Z j) ≤ Omega (E.ε N) I.h N := by
    intro i hi j hj hij hnear
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hnear hdp
    have hnb := hD1 i j (n1 i (Finset.mem_compl.1 hi)) (n1 j (Finset.mem_compl.1 hj)) hij
      (hsp i hi) (hsp j hj) hpr
    simp only [not_or, not_lt] at hnb
    unfold Step.pb
    exact hnb.2
  have hmax3 : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z k) ≤ I.d →
      I.h * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) ≤ powScale (-41400) N := by
    intro i hi j hj k hk hij hik hjk hnear hd
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hnear hdp
    have hnb := hD2 i j k (n2 i (Finset.mem_compl.1 hi)) (n2 j (Finset.mem_compl.1 hj))
      (n2 k (Finset.mem_compl.1 hk)) hij hik hjk (hsp i hi) (hsp j hj) (hsp k hk) hpr hd
    simp only [not_lt] at hnb
    unfold Step.pb
    exact hnb
  have hX : ∀ r u r' u' : ℝ, PrcAdm E I I.h r u → PrcAdm E I (Step.dFlat N) r' u' →
      I.h * (charge N / (r * u)) * (charge N / (r' * u')) / r *
          ((N : ℝ) ^ 3 * ((I.h * r ^ 2 * u ^ 4) * (I.h * r' ^ 2 * u' ^ 4))) ≤
        64 * logScale N ^ 12 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N) := by
    intro r u r' u' hadm hadm'
    obtain ⟨hr1, -, hru, hu2⟩ := hadm
    obtain ⟨hr1', hr'd, hru', hu2'⟩ := hadm'
    have hr : 0 < r := lt_of_lt_of_le hε hr1
    have hr' : 0 < r' := lt_of_lt_of_le hε hr1'
    have hu0 : 0 < u := lt_of_lt_of_le (div_pos hr hh) hru
    have hu0' : 0 < u' := lt_of_lt_of_le (div_pos hr' hh) hru'
    exact prc_sum2_bound hN1 hh.le hr hu0 hr' hu0' hdF.le hr'd hu2 hu2'
  have hB0 : 0 ≤ (N : ℝ) * I.h ^ 3 * Step.dFlat N :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (pow_nonneg hh.le 3)) hdF.le
  have hp : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → I.near E back (Z i) (Z j) →
      I.pr E back (Z i) (Z k) ≤ Step.dFlat N →
      I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j) * likelihoodScale N ≤
        64 * logScale N ^ 12 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N) := by
    intro i hi j hj k hk hij hik hjk hnear hd
    have hpr : I.pr E back (Z i) (Z j) ≤ I.h := le_trans hnear hdp
    have hnb := hD3 i j k (n3 i (Finset.mem_compl.1 hi)) (n3 j (Finset.mem_compl.1 hj))
      (n3 k (Finset.mem_compl.1 hk)) hij hik hjk (hsp i hi) (hsp j hj) (hsp k hk) hpr hd
    simp only [not_lt] at hnb
    have h64 : 1 ≤ 64 * logScale N ^ 12 := by
      have := one_le_pow₀ (n := 12) hL1
      linarith
    exact le_trans hnb (le_mul_of_one_le_left hB0 h64)
  have hsum2 : ∑ i ∈ S, ∑ j ∈ (S.erase i).filter (fun j => I.near E back (Z i) (Z j)),
      ∑ k ∈ ((S.erase i).erase j).filter (fun k => I.pr E back (Z i) (Z k) ≤ Step.dFlat N),
        I.h * I.pb E back (Z i) (Z j) * I.pb E back (Z i) (Z k) / I.pr E back (Z i) (Z j)
      ≤ prcInnK C1 C2 C3 * logScale N ^ prcInnM m1 m2 m3 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N) := by
    have hcs := prc_cell_sum_triples hs (abs_nonneg C2) hC2 hdp (Step.dFlat N) hdFdP S
      (|C3| * logScale N ^ m3) (64 * logScale N ^ 12 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N))
      (mul_nonneg (abs_nonneg _) (pow_nonneg hL0 _))
      (mul_nonneg (by positivity) hB0) hsp hdegS hX hp
    have hc0 : 0 ≤ 10 ^ 9 * 64 * |C2| * |C3| ^ 2 := by positivity
    have hcK : 10 ^ 9 * 64 * |C2| * |C3| ^ 2 ≤ prcInnK C1 C2 C3 := by
      unfold prcInnK
      have : 0 ≤ |C3| + 16 * (2 ^ 18 + 1) * |C1| + 256 * (2 ^ 30 + 1) * |C2| + 256 * (2 ^ 18 + 1) * |C2| := by
        positivity
      linarith
    have hexp : 2 * m3 + m2 + 16 ≤ prcInnM m1 m2 m3 := by unfold prcInnM; omega
    refine le_trans hcs ?_
    calc 10 ^ 9 * |C2| * (|C3| * logScale N ^ m3) ^ 2 * logScale N ^ (m2 + 4) *
          (64 * logScale N ^ 12 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N))
        = (10 ^ 9 * 64 * |C2| * |C3| ^ 2) * logScale N ^ (2 * m3 + m2 + 16) *
            ((N : ℝ) * I.h ^ 3 * Step.dFlat N) := by ring
      _ ≤ (10 ^ 9 * 64 * |C2| * |C3| ^ 2) * logScale N ^ prcInnM m1 m2 m3 *
            ((N : ℝ) * I.h ^ 3 * Step.dFlat N) := prc_term_le hL1 hB0 hc0 hexp
      _ ≤ prcInnK C1 C2 C3 * logScale N ^ prcInnM m1 m2 m3 * ((N : ℝ) * I.h ^ 3 * Step.dFlat N) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcK (pow_nonneg hL0 _)) hB0
  -- the cardinality
  have hp0' : (0 : ℝ) ≤ 4096 * likelihoodScale N := mul_nonneg (by norm_num) hp0
  have hpA : (0 : ℝ) ≤ 2 ^ 18 * logScale N ^ 12 * likelihoodScale N :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0 12)) hp0
  have hpB : (0 : ℝ) ≤ 64 * logScale N ^ 12 * likelihoodScale N :=
    mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg hL0 12)) hp0
  rw [abs_of_nonneg hp0'] at hD1c
  rw [abs_of_nonneg hpA] at hD2c
  rw [abs_of_nonneg hpB] at hD3c
  have hA : (D0.card : ℝ) ≤ |C3| * logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N := by
    have h1 : C3 * logScale N ^ m3 * likelihoodScale N ≤ |C3| * logScale N ^ m3 * likelihoodScale N :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C3) (pow_nonneg hL0 m3)) hp0
    have h2 := prc_term_le hL1 hp0 (abs_nonneg C3) (a := m3) (M := prcInnM m1 m2 m3)
      (by unfold prcInnM; omega)
    linarith
  have hB : (D1.card : ℝ) ≤ 16 * (2 ^ 18 + 1) * |C1| * logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N := by
    have e : 16 * logScale N ^ 2 * (|C1| * logScale N ^ m1 * (64 * (4096 * likelihoodScale N) + likelihoodScale N))
        = 16 * (2 ^ 18 + 1) * |C1| * logScale N ^ (2 + m1) * likelihoodScale N := by ring
    have h2 := prc_term_le hL1 hp0 (c := 16 * (2 ^ 18 + 1) * |C1|) (a := 2 + m1) (M := prcInnM m1 m2 m3)
      (by positivity) (by unfold prcInnM; omega)
    linarith
  have hC : (D2.card : ℝ) ≤ 256 * (2 ^ 30 + 1) * |C2| * logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N := by
    have e : 256 * logScale N ^ 4 * (|C2| * logScale N ^ m2 * (4096 * (2 ^ 18 * logScale N ^ 12 * likelihoodScale N)
        + likelihoodScale N)) =
        256 * 2 ^ 30 * |C2| * logScale N ^ (16 + m2) * likelihoodScale N +
          256 * |C2| * logScale N ^ (4 + m2) * likelihoodScale N := by ring
    have h2 := prc_term_le hL1 hp0 (c := 256 * 2 ^ 30 * |C2|) (a := 16 + m2) (M := prcInnM m1 m2 m3)
      (by positivity) (by unfold prcInnM; omega)
    have h3 := prc_term_le hL1 hp0 (c := 256 * |C2|) (a := 4 + m2) (M := prcInnM m1 m2 m3)
      (by positivity) (by unfold prcInnM; omega)
    linarith
  have hD : (D3.card : ℝ) ≤ 256 * (2 ^ 18 + 1) * |C2| * logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N := by
    have e : 256 * logScale N ^ 4 * (|C2| * logScale N ^ m2 * (4096 * (64 * logScale N ^ 12 * likelihoodScale N)
        + likelihoodScale N)) =
        256 * 2 ^ 18 * |C2| * logScale N ^ (16 + m2) * likelihoodScale N +
          256 * |C2| * logScale N ^ (4 + m2) * likelihoodScale N := by ring
    have h2 := prc_term_le hL1 hp0 (c := 256 * 2 ^ 18 * |C2|) (a := 16 + m2) (M := prcInnM m1 m2 m3)
      (by positivity) (by unfold prcInnM; omega)
    have h3 := prc_term_le hL1 hp0 (c := 256 * |C2|) (a := 4 + m2) (M := prcInnM m1 m2 m3)
      (by positivity) (by unfold prcInnM; omega)
    linarith
  have hcard : (D0 ∪ D1 ∪ D2 ∪ D3).card ≤ D0.card + D1.card + D2.card + D3.card := by
    have c1 := Finset.card_union_le (D0 ∪ D1 ∪ D2) D3
    have c2 := Finset.card_union_le (D0 ∪ D1) D2
    have c3 := Finset.card_union_le D0 D1
    omega
  have hcardR : (((D0 ∪ D1 ∪ D2 ∪ D3).card : ℕ) : ℝ) ≤ (D0.card : ℝ) + D1.card + D2.card + D3.card := by
    exact_mod_cast hcard
  refine ⟨D0 ∪ D1 ∪ D2 ∪ D3, ?_, hsum2, hmax2, hmax3, hom⟩
  unfold prcInnK
  have hnnM : 0 ≤ logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N := mul_nonneg (pow_nonneg hL0 _) hp0
  have hnn2 : 0 ≤ (10 ^ 9 * 64 * |C2| * |C3| ^ 2) * (logScale N ^ prcInnM m1 m2 m3 * likelihoodScale N) :=
    mul_nonneg (by positivity) hnnM
  linarith

/-- **`inner_prices`** (L3569-3600), from the three covering statements at confidence `a + 1`. -/
theorem inner_prices_of (T pad Cf cf a : ℝ) (ha : 0 < a) (h1 : PrcPairCover T pad Cf cf (a + 1))
    (h2 : PrcTripleCover T pad Cf cf (a + 1)) (h3 : PrcDegree T pad Cf cf (a + 1)) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f (I.from' back) N) G ∧ ∀ Z ∈ G, ∃ D : Finset (Fin N),
        (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ I.InnerPrices E back (C * logScale N ^ m) Dᶜ Z := by
  obtain ⟨C1, hC1, m1, M1, H1⟩ := h1
  obtain ⟨C2, hC2, m2, M2, H2⟩ := h2
  obtain ⟨C3, hC3, m3, M3, H3⟩ := h3
  obtain ⟨K, hK, M, hcore⟩ := prc_inn_core C1 C2 C3 m1 m2 m3
  obtain ⟨NL, hNL⟩ := prc_L_sq_h_small
  obtain ⟨Np, hNp⟩ := prc_p_large
  refine ⟨K, hK, M, max (max (max M1 M2) (max M3 NL)) (max Np 2), fun E hE hTE N hN hN2 I hI hIT back => ?_⟩
  simp only [max_le_iff] at hN
  obtain ⟨⟨⟨hN1, hN2'⟩, hN3, hNL'⟩, hNp', -⟩ := hN
  have hsmall := hNL N hNL'
  have hp2 := (show (2 : ℝ) ≤ likelihoodScale N from hNp N hNp')
  have hIs : I.Scales := Or.inl hI
  obtain ⟨G1, hG1, hc1⟩ := H1 E hE hTE N hN1 hN2 I hIs hIT back
  obtain ⟨G2, hG2, hc2⟩ := H2 E hE hTE N hN2' hN2 I hIs hIT back
  obtain ⟨G3, hG3, hc3⟩ := H3 E hE hTE N hN3 hN2 I hIs hIT back
  have hsg := run_sg_inter (run_sg_inter hG1 hG2 (by norm_num) (by norm_num)) hG3
    (by norm_num) (by norm_num)
  have hexp : (1 + 1 + 1 : ℝ) ≤ Real.exp (likelihoodScale N) := by
    have h2e : (3 : ℝ) ≤ Real.exp 2 := by linarith [Real.add_one_le_exp 2]
    linarith [Real.exp_le_exp.2 hp2]
  refine ⟨G1 ∩ G2 ∩ G3, run_sg_weaken hsg le_rfl hexp, fun Z hZ => ?_⟩
  obtain ⟨hZ12, hZ3⟩ := hZ
  obtain ⟨hZ1, hZ2⟩ := hZ12
  obtain ⟨D, hDcard, hDi⟩ := hcore N E I back Z hN2 hsmall (show (7 / 10 : ℝ) ≤ E.β from hE.beta.1)
    (show E.β ≤ 739 / 1000 from hE.beta.2) hI hIT.order
    (hc1 Z hZ1) (hc2 Z hZ2) (hc3 Z hZ3)
  exact ⟨D, hDcard, hDi⟩

end ChaosF.Proofs
