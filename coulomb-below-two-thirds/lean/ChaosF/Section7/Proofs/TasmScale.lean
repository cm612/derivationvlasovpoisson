module

public import ChaosF.Section7.Proofs.TclClass
public import ChaosF.Section7.Proofs.ArrCoarse

/-! # Assembly lemmas, part 1 (prefix `tasm_`)

* `tasm_logScale`, `tasm_pow_le`, `tasm_level`, `tasm_window`, `tasm_dyadic`: logarithms, scales, classes;
* `tasm_onArray`: constants of `OnArray`, the coarse list, the good sets and the exceptional sets;
* `tasm_shell`, `tasm_sum_shell`: from an arbitrary `z ∈ [ε, ρ]` to a shell `z' ∈ [z, 2z]`, `z' ≤ ρ`;
* `tasm_card_triples`, `tasm_weighted_triple`: from the weighted sum to cards of finite sets of triples. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF ChaosF.S6 ChaosF.S7
open Set MeasureTheory Classical
open scoped ENNReal

/-! ## Logarithms, scales, dyadic classes -/

/-- `L = log(2N)` compared with `log N`. -/
theorem tasm_logScale (N : ℕ) (h3 : 3 ≤ N) :
    1 ≤ logScale N ∧ Real.log N ≤ logScale N ∧ logScale N ≤ 2 * Real.log N := by
  have hN : (3 : ℝ) ≤ N := by exact_mod_cast h3
  have h1 := tcl_log_ge_one N h3
  have he : logScale N = Real.log 2 + Real.log N := by
    change Real.log (2 * (N : ℝ)) = _
    exact Real.log_mul (by norm_num) (by positivity)
  have h2 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
  have h0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A smaller exponent beats any constant for large `N`. -/
theorem tasm_pow_le (c : ℝ) (j k : ℤ) (hjk : j < k) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → c * powScale j N ≤ powScale k N := by
  have hd : (0 : ℝ) < ((k - j : ℤ) : ℝ) * eta := by
    have h1 : (0 : ℝ) < ((k - j : ℤ) : ℝ) := by exact_mod_cast sub_pos.2 hjk
    exact mul_pos h1 (by norm_num [eta])
  have ht := (tendsto_rpow_atTop hd).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (ht.eventually_ge_atTop c)
  refine ⟨max M 1, fun N hN => ?_⟩
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (le_max_right M 1).trans hN
  have h1 : c ≤ (N : ℝ) ^ (((k - j : ℤ) : ℝ) * eta) := hM N ((le_max_left M 1).trans hN)
  have h2 : powScale k N = (N : ℝ) ^ (((k - j : ℤ) : ℝ) * eta) * powScale j N := by
    unfold powScale
    rw [← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  rw [h2]
  exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hN0.le _)

/-- The scales of a restart at either level, for large `N`: `h ≤ h'`, `8 h' ≤ τ`, `R ≤ h'`, `c h' τ ≤ 1`. -/
theorem tasm_level (c : ℝ) : ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N) (Λ : ℝ), N₀ ≤ N → L.Ok F Λ →
    0 < L.h' ∧ L.I.h ≤ L.h' ∧ 8 * L.h' ≤ scTau N ∧ scRf N ≤ L.h' ∧ c * L.h' * scTau N ≤ 1 := by
  obtain ⟨N₁, h1⟩ := tasm_pow_le 8 (-204288) (-100194) (by norm_num)
  obtain ⟨N₂, h2⟩ := tasm_pow_le 8 (-260880) (-100194) (by norm_num)
  obtain ⟨N₃, h3⟩ := tasm_pow_le 1 (-501919) (-260880) (by norm_num)
  obtain ⟨N₄, h4⟩ := tasm_pow_le |c| (-304482) 0 (by norm_num)
  obtain ⟨N₅, h5⟩ := tasm_pow_le |c| (-361074) 0 (by norm_num)
  refine ⟨N₁ + N₂ + N₃ + N₄ + N₅ + 1, fun F N L Λ hN hL => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hN0 : (0 : ℝ) < N := by linarith
  have hpos : ∀ j : ℤ, 0 < powScale j N := fun j => Real.rpow_pos_of_pos hN0 _
  have hadd : ∀ i j : ℤ, powScale i N * powScale j N = powScale (i + j) N := by
    intro i j
    unfold powScale
    rw [← Real.rpow_add hN0]
    congr 1
    push_cast
    ring
  have h0 : powScale 0 N = 1 := by simp [powScale]
  have hmono : ∀ i j : ℤ, i ≤ j → powScale i N ≤ powScale j N := by
    intro i j hij
    refine Real.rpow_le_rpow_of_exponent_le hN1 (mul_le_mul_of_nonneg_right ?_ (by norm_num [eta]))
    exact_mod_cast hij
  have hc : ∀ x : ℝ, 0 ≤ x → c * x ≤ |c| * x := fun x hx => mul_le_mul_of_nonneg_right (le_abs_self c) hx
  have hR : scRf N = powScale (-501919) N := rfl
  have hτ : scTau N = powScale (-100194) N := rfl
  rcases hL.level with ⟨hh, -, -, hh'⟩ | ⟨hh, -, -, hh'⟩
  · have e : L.h' = powScale (-204288) N := by
      rw [hh']
      change powScale 15295 N * powScale (-219583) N = _
      rw [hadd]; norm_num
    have eh : L.I.h = powScale (-219583) N := hh
    rw [e, eh, hR, hτ]
    refine ⟨hpos _, hmono _ _ (by norm_num), h1 N (by omega), ?_, ?_⟩
    · exact (hmono (-501919) (-204288) (by norm_num))
    · rw [mul_assoc, hadd]
      have := h4 N (by omega)
      rw [h0] at this
      exact (hc _ (hpos _).le).trans (by simpa using this)
  · have e : L.h' = powScale (-260880) N := hh'
    have eh : L.I.h = powScale (-260880) N := hh
    rw [e, eh, hR, hτ]
    refine ⟨hpos _, le_rfl, h2 N (by omega), ?_, ?_⟩
    · simpa using h3 N (by omega)
    · rw [mul_assoc, hadd]
      have := h5 N (by omega)
      rw [h0] at this
      exact (hc _ (hpos _).le).trans (by simpa using this)

/-- The window `[t₁, t₁ + 8h']` inside `[α, α+τ]` which contains every time of a marked encounter. -/
theorem tasm_window {N : ℕ} (F : Pred) (L : Restart N) (Λ : ℝ) (hL : L.Ok F Λ) (h8 : 8 * L.h' ≤ scTau N)
    (hh : L.I.h ≤ L.h') (hθ : F.θ - F.α ≤ scTau N) (hh0 : 0 < L.h') :
    ∃ t₁ : ℝ, F.α ≤ t₁ ∧ t₁ + 8 * L.h' ≤ F.α + scTau N ∧
      ∀ t ∈ Icc F.α F.θ, L.I.a - 3 * L.h' ≤ t → t ≤ L.I.b + 3 * L.h' → t ∈ Icc t₁ (t₁ + 8 * L.h') := by
  refine ⟨min (max F.α (L.I.a - 3 * L.h')) (F.α + scTau N - 8 * L.h'),
    le_min (le_max_left _ _) (by linarith), ?_, ?_⟩
  · linarith [min_le_right (max F.α (L.I.a - 3 * L.h')) (F.α + scTau N - 8 * L.h')]
  · intro t ht hta htb
    refine ⟨(min_le_left _ _).trans (max_le ht.1 hta), ?_⟩
    have hb : L.I.b ≤ L.I.a + L.h' := by linarith [hL.len]
    rcases min_choice (max F.α (L.I.a - 3 * L.h')) (F.α + scTau N - 8 * L.h') with h | h <;> rw [h]
    · linarith [le_max_right F.α (L.I.a - 3 * L.h')]
    · linarith [ht.2]

/-- **Dyadic classes**: `[lo, lo N^c]` is covered by at most `(2c+2) log N` classes `[lo 2^m, lo 2^{m+1}]`. -/
theorem tasm_dyadic (N : ℕ) (h3 : 3 ≤ N) (c lo u : ℝ) (hlo : 0 < lo) (h1 : lo ≤ u)
    (h2 : u ≤ lo * (N : ℝ) ^ c) :
    ∃ m < ⌈2 * c * Real.log N⌉₊ + 1, lo * 2 ^ m ≤ u ∧ u ≤ lo * 2 ^ (m + 1) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hu : 0 < u := hlo.trans_le h1
  have hx1 : 1 ≤ u / lo := (one_le_div hlo).2 h1
  have hx0 : 0 < u / lo := zero_lt_one.trans_le hx1
  have hl2 : (0.5 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this ⊢; linarith
  have hlb0 : 0 ≤ Real.logb 2 (u / lo) := Real.logb_nonneg (by norm_num) hx1
  have hlb1 : Real.logb 2 (u / lo) ≤ 2 * c * Real.log N := by
    have h4 : Real.log (u / lo) ≤ c * Real.log N := by
      rw [← Real.log_rpow hN0]
      exact Real.log_le_log hx0 ((div_le_iff₀ hlo).2 (by rwa [mul_comm]))
    have h5 : 0 ≤ c * Real.log N := (Real.log_nonneg hx1).trans h4
    change Real.log (u / lo) / Real.log 2 ≤ _
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg h5 (by linarith : (0 : ℝ) ≤ Real.log 2 - 0.5)]
  have hpow : (2 : ℝ) ^ Real.logb 2 (u / lo) = u / lo := Real.rpow_logb (by norm_num) (by norm_num) hx0
  refine ⟨⌊Real.logb 2 (u / lo)⌋₊, ?_, ?_, ?_⟩
  · have : ⌊Real.logb 2 (u / lo)⌋₊ ≤ ⌈2 * c * Real.log N⌉₊ :=
      (Nat.floor_le_floor hlb1).trans (Nat.floor_le_ceil _)
    omega
  · have h6 : (2 : ℝ) ^ ⌊Real.logb 2 (u / lo)⌋₊ ≤ u / lo := by
      refine le_trans (le_of_eq (Real.rpow_natCast _ _).symm) (le_trans ?_ hpow.le)
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.floor_le hlb0)
    calc lo * 2 ^ ⌊Real.logb 2 (u / lo)⌋₊ ≤ lo * (u / lo) := mul_le_mul_of_nonneg_left h6 hlo.le
      _ = u := mul_div_cancel₀ u hlo.ne'
  · have h6 : u / lo ≤ (2 : ℝ) ^ (⌊Real.logb 2 (u / lo)⌋₊ + 1) := by
      refine le_trans hpow.ge (le_trans ?_ (le_of_eq (Real.rpow_natCast _ _)))
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      push_cast
      exact (Nat.lt_floor_add_one _).le
    calc u = lo * (u / lo) := (mul_div_cancel₀ u hlo.ne').symm
      _ ≤ lo * 2 ^ (⌊Real.logb 2 (u / lo)⌋₊ + 1) := mul_le_mul_of_nonneg_left h6 hlo.le

/-- The number of dyadic classes is logarithmic. -/
theorem tasm_dyadic_card (N : ℕ) (h3 : 3 ≤ N) (c : ℝ) (hc : 0 ≤ c) :
    ((⌈2 * c * Real.log N⌉₊ + 1 : ℕ) : ℝ) ≤ (2 * c + 2) * Real.log N := by
  have h1 := tcl_log_ge_one N h3
  have h2 := Nat.ceil_lt_add_one (show 0 ≤ 2 * c * Real.log N by positivity)
  push_cast
  linarith

/-! ## The coarse list and the constants of `OnArray` -/

/-- Two good sets of probability `1 - exp(-(a+1)p)` give one of probability `1 - exp(-a p)`. -/
theorem tasm_sampleGood_inter {N : ℕ} (a : ℝ) (hp : 1 ≤ likelihoodScale N) (μ : Measure (Config N))
    (G₁ G₂ : Set (Config N)) (h1 : SampleGood (a + 1) 1 μ G₁) (h2 : SampleGood (a + 1) 1 μ G₂) :
    SampleGood a 1 μ (G₁ ∩ G₂) := by
  unfold SampleGood at h1 h2 ⊢
  refine ⟨h1.1.inter h2.1, ?_⟩
  have hx : Real.exp (-(a + 1) * likelihoodScale N)
      = Real.exp (-a * likelihoodScale N) * Real.exp (-likelihoodScale N) := by
    rw [← Real.exp_add]; congr 1; ring
  have hep : 2 ≤ Real.exp (likelihoodScale N) := by
    have h1 := Real.add_one_le_exp 1
    have h2 := Real.exp_le_exp.2 hp
    linarith
  have hinv : Real.exp (-likelihoodScale N) * Real.exp (likelihoodScale N) = 1 := by
    rw [← Real.exp_add]; simp
  have h2e : 2 * Real.exp (-likelihoodScale N) ≤ 1 := by
    nlinarith [mul_le_mul_of_nonneg_left hep (Real.exp_pos (-likelihoodScale N)).le]
  have hy := Real.exp_pos (-a * likelihoodScale N)
  have hkey : 1 * Real.exp (-(a + 1) * likelihoodScale N) + 1 * Real.exp (-(a + 1) * likelihoodScale N)
      ≤ 1 * Real.exp (-a * likelihoodScale N) := by
    rw [hx]; nlinarith [mul_nonneg hy.le (sub_nonneg.2 h2e)]
  rw [Set.compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add h1.2 h2.2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  exact ENNReal.ofReal_le_ofReal hkey

/-- **Assembly**: it suffices to treat the labels of a coarse list outside an exceptional set `O`, which may depend on
the frozen list `S₀` (for clauses with labels in `S₀`).  The coarse list
`S' ⊇ S` (constants `C₀, m₀`), the intersection of the good sets and the union of the exceptional sets are done here.
The result must hold for every `Λ₁ ≥ C L^m`. -/
theorem tasm_onArray (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a)
    (Q : ∀ {N : ℕ}, Pred → Restart N → Bool → Config N → (Λ Λ₁ c : ℝ) → (S₀ S : Finset (Fin N)) → Prop)
    (H : ∀ (Cl : ℝ) (ml : ℕ) (C₀ : ℝ) (m₀ : ℕ), 0 < C₀ → ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ,
      ∀ (F : Pred) (N : ℕ) (L : Restart N) (back : Bool), N₀ ≤ N → F.Setup (L.I.from' back) P Bs T pad Cf cf N →
        L.Ok F (Cl * logScale N ^ ml) →
        ∃ G : Set (Config N), SampleGood (a + 1) 1 (productLaw F.E.f (L.I.from' back) N) G ∧ ∀ Z ∈ G,
          ∀ S₀ : Finset (Fin N), L.I.Prices F.E back (Cl * logScale N ^ ml) S₀ Z →
          (∀ i, ∑ l ∈ S₀.erase i, min 1 (L.I.Bker F.E back L.I.d (Z i) (Z l)) ≤ Cl * logScale N ^ ml) →
          ∃ O : Finset (Fin N), (O.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ S S' : Finset (Fin N), S ⊆ S₀ → (∀ i ∈ S, i ∉ O) → S ⊆ S' →
              F.Coarse (L.I.from' back) Z 20 (C₀ * logScale N ^ m₀) S' →
              ∀ (Λ Λ₁ c : ℝ), C * logScale N ^ m ≤ Λ₁ → Q F L back Z Λ Λ₁ c S₀ S) :
    OnArray P Bs T pad Cf cf a Q := by
  intro Cl ml Ct mt
  obtain ⟨C₀, c₀, hC₀, hc₀, m₀, N₁, hco⟩ := arr_coarse P hP Bs T pad Cf cf (a + 1) (by linarith) Cl ml Ct mt
  obtain ⟨C, hC, m, N₂, h⟩ := H Cl ml C₀ m₀ hC₀
  refine ⟨C + C₀, c₀, by positivity, hc₀, m + m₀, max N₁ (max N₂ 3), fun F N L back hN hS hL => ?_⟩
  have hN1 : N₁ ≤ N := (le_max_left _ _).trans hN
  have hN2 : N₂ ≤ N := ((le_max_left N₂ 3).trans (le_max_right _ _)).trans hN
  have h3 : 3 ≤ N := ((le_max_right N₂ 3).trans (le_max_right _ _)).trans hN
  have hp1 : 1 ≤ likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hL1 := (tasm_logScale N h3).1
  obtain ⟨G₁, hG₁, h1⟩ := hco F N L back hN1 hS hL
  obtain ⟨G₂, hG₂, h2⟩ := h F N L back hN2 hS hL
  refine ⟨G₁ ∩ G₂, tasm_sampleGood_inter a hp1 _ _ _ hG₁ hG₂, fun Z hZ S₀ hpr hB => ?_⟩
  obtain ⟨O₁, hO₁, hco'⟩ := h1 Z hZ.1 S₀ hpr hB
  obtain ⟨O₂, hO₂, hq⟩ := h2 Z hZ.2 S₀ hpr hB
  have hm1 : C * logScale N ^ m ≤ C * logScale N ^ (m + m₀) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hC.le
  have hm0 : C₀ * logScale N ^ m₀ ≤ C₀ * logScale N ^ (m + m₀) :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL1 (by omega)) hC₀.le
  have hsum : C * logScale N ^ (m + m₀) + C₀ * logScale N ^ (m + m₀) = (C + C₀) * logScale N ^ (m + m₀) := by ring
  refine ⟨O₁ ∪ O₂, ?_, fun S hS' => ?_⟩
  · have hu : ((O₁ ∪ O₂).card : ℝ) ≤ (O₁.card : ℝ) + O₂.card := by exact_mod_cast Finset.card_union_le O₁ O₂
    have e1 := mul_le_mul_of_nonneg_right hm1 (zero_le_one.trans hp1)
    have e0 := mul_le_mul_of_nonneg_right hm0 (zero_le_one.trans hp1)
    rw [← hsum]
    linarith [add_mul (C * logScale N ^ (m + m₀)) (C₀ * logScale N ^ (m + m₀)) (likelihoodScale N)]
  · have hsub1 : S ⊆ S₀ \ O₁ := fun i hi => by
      have := Finset.mem_sdiff.1 (hS' hi)
      exact Finset.mem_sdiff.2 ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h)⟩
    obtain ⟨S', hSS', hcoarse⟩ := hco' S hsub1
    refine hq S S' (fun i hi => (Finset.mem_sdiff.1 (hS' hi)).1)
      (fun i hi h => (Finset.mem_sdiff.1 (hS' hi)).2 (Finset.mem_union_right _ h)) hSS' hcoarse _ _ _ ?_
    exact hm1.trans (by
      have := mul_nonneg hC₀.le (pow_nonneg (zero_le_one.trans hL1) (m + m₀))
      linarith [hsum])

/-! ## Shells -/

/-- A shell `z' ∈ [z, 2z]` with `z' ≤ ρ`. -/
theorem tasm_shell (E : Env) (N : ℕ) (hN : 1 ≤ N) (z : ℝ) (hz : z ∈ Icc (E.ε N) (scRho N)) :
    ∃ z' ∈ shells E N, 0 < z ∧ z ≤ z' ∧ z' ≤ 2 * z ∧ z' ≤ scRho N := by
  have hε : 0 < E.ε N := by
    have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    change 0 < coreRadius E.β N
    unfold coreRadius
    exact Real.rpow_pos_of_pos hN0 _
  obtain ⟨z', hz', h1, h2⟩ := tut_shell E N hε z hz
  refine ⟨z', hz', hε.trans_le hz.1, h1, h2, ?_⟩
  unfold shells at hz'
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hz'
  have hρ : 0 ≤ scRho N := (hε.trans_le (hz.1.trans hz.2)).le
  exact max_le (hz.1.trans hz.2) (div_le_self hρ (one_le_pow₀ (by norm_num)))

/-- The weighted sum at `z` is at most `2 q / z'` times the sum over the fine pairs at the shell `z'`. -/
theorem tasm_sum_shell {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N) (κ : ℝ) (hκ : 0 ≤ κ)
    (y : Fin N → Fin N → ℝ → Pos) (z z' : ℝ) (hz : 0 < z) (J : Set ℝ) (hzz : z ≤ z') (hz'z : z' ≤ 2 * z)
    (S : Finset (Fin N)) (X : Fin N → Fin N → ℝ) (hX : ∀ i j, 0 ≤ X i j) :
    ∑ i ∈ S, ∑ j ∈ S.erase i, Uw F L back Z y κ z J i j * X i j ≤
      2 * (charge N / z') * ∑ i ∈ S, ∑ j ∈ S.erase i, if Fine F L back Z y κ z' J i j then X i j else 0 := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  have h := tut_shell_fine F N L back Z κ hκ y z z' hz J hzz hz'z i j
  have hq : 0 ≤ 2 * (charge N / z') := by
    have : charge N = (N : ℝ)⁻¹ := rfl
    have hz' : 0 ≤ z' := (hz.trans_le hzz).le
    rw [this]; positivity
  by_cases hF : Fine F L back Z y κ z J i j
  · rw [ite_eq_left (h.1 hF)]
    exact mul_le_mul_of_nonneg_right h.2 (hX i j)
  · have h0 : Uw F L back Z y κ z J i j = 0 := by unfold Uw; rw [ite_eq_right hF]
    rw [h0, zero_mul]
    refine mul_nonneg hq ?_
    split_ifs
    exacts [hX i j, le_rfl]

/-! ## From sums to sets of triples -/

/-- The injective triples of labels of `S` with `p` on the first two and `r` on the three. -/
noncomputable def tasm_tri {N : ℕ} (S : Finset (Fin N)) (p : Fin N → Fin N → Prop) (r : Fin N → Fin N → Fin N → Prop) :
    Finset (Fin 3 → Fin N) :=
  Finset.univ.filter fun τ => Function.Injective τ ∧ (∀ i, τ i ∈ S) ∧ p (τ 0) (τ 1) ∧ r (τ 0) (τ 1) (τ 2)

theorem tasm_mem_tri {N : ℕ} {S : Finset (Fin N)} {p : Fin N → Fin N → Prop} {r : Fin N → Fin N → Fin N → Prop}
    {τ : Fin 3 → Fin N} : τ ∈ tasm_tri S p r ↔
      Function.Injective τ ∧ (∀ i, τ i ∈ S) ∧ p (τ 0) (τ 1) ∧ r (τ 0) (τ 1) (τ 2) := by
  unfold tasm_tri
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem tasm_card_triples {N : ℕ} (S : Finset (Fin N)) (p : Fin N → Fin N → Prop)
    (r : Fin N → Fin N → Fin N → Prop) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then (((S.erase i).erase j).filter (r i j)).card else 0) =
      (tasm_tri S p r).card := by
  have h : (S.sigma fun i => (S.erase i).sigma fun j =>
      if p i j then ((S.erase i).erase j).filter (r i j) else ∅).card = (tasm_tri S p r).card := by
    refine Finset.card_bij (fun x _ => ![x.1, x.2.1, x.2.2]) ?_ ?_ ?_
    · rintro ⟨i, j, k⟩ hx
      simp only [Finset.mem_sigma, Finset.mem_erase] at hx
      obtain ⟨hi, ⟨hji, hj⟩, hk⟩ := hx
      split_ifs at hk with hp
      · simp only [Finset.mem_filter, Finset.mem_erase] at hk
        obtain ⟨⟨hkj, hki, hk⟩, hr⟩ := hk
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_, ?_, hp, hr⟩
        · intro a b hab
          fin_cases a <;> fin_cases b <;> first
            | rfl
            | exact absurd hab (Ne.symm hji)
            | exact absurd hab hji
            | exact absurd hab (Ne.symm hki)
            | exact absurd hab hki
            | exact absurd hab (Ne.symm hkj)
            | exact absurd hab hkj
        · intro a
          fin_cases a
          exacts [hi, hj, hk]
      · simp at hk
    · rintro ⟨i, j, k⟩ _ ⟨i', j', k'⟩ _ h
      have h0 : i = i' := congrFun h 0
      have h1 : j = j' := congrFun h 1
      have h2 : k = k' := congrFun h 2
      subst h0 h1 h2
      rfl
    · intro τ hτ
      obtain ⟨-, hinj, hmem, hp, hr⟩ := Finset.mem_filter.1 hτ
      have h10 : τ 1 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
      have h20 : τ 2 ≠ τ 0 := fun h => absurd (hinj h) (by decide)
      have h21 : τ 2 ≠ τ 1 := fun h => absurd (hinj h) (by decide)
      refine ⟨⟨τ 0, τ 1, τ 2⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_erase, ite_eq_left hp, Finset.mem_filter]
        exact ⟨hmem 0, ⟨h10, hmem 1⟩, ⟨h21, h20, hmem 2⟩, hr⟩
      · funext a; fin_cases a <;> rfl
  rw [← h, Finset.card_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

/-- **Classes**: if every marked triple lies in a class `e ∈ E` with `w ≤ W e`, the weighted sum is at most
`∑ e, W e · card (triples of the class)`. -/
theorem tasm_weighted_triple {N : ℕ} {ι : Type*} (E : Finset ι) (S : Finset (Fin N)) (p : Fin N → Fin N → Prop)
    (m : Fin N → Fin N → Fin N → Prop) (c : ι → Fin N → Fin N → Fin N → Prop) (w : Fin N → Fin N → Fin N → ℝ)
    (W : ι → ℝ) (hW : ∀ e ∈ E, 0 ≤ W e)
    (hcov : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → k ≠ i → k ≠ j → p i j → m i j k → ∃ e ∈ E, c e i j k ∧ w i j k ≤ W e) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then ∑ k ∈ ((S.erase i).erase j).filter (m i j), w i j k else 0) ≤
      ∑ e ∈ E, W e * (tasm_tri S p fun i j k => m i j k ∧ c e i j k).card := by
  have hR : ∀ e ∈ E, W e * ((tasm_tri S p fun i j k => m i j k ∧ c e i j k).card : ℝ) =
      ∑ i ∈ S, ∑ j ∈ S.erase i, if p i j then
        ∑ k ∈ ((S.erase i).erase j).filter (m i j), (if c e i j k then W e else 0) else 0 := by
    intro e _
    rw [← tasm_card_triples]
    push_cast
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs
    · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.filter_filter, mul_comm]
      congr!
    · simp
  rw [Finset.sum_congr rfl hR, Finset.sum_comm]
  refine Finset.sum_le_sum fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun j hj => ?_
  obtain ⟨hji, hj⟩ := Finset.mem_erase.1 hj
  split_ifs with hp
  · rw [Finset.sum_comm]
    refine Finset.sum_le_sum fun k hk => ?_
    obtain ⟨hk, hm⟩ := Finset.mem_filter.1 hk
    obtain ⟨hkj, hk⟩ := Finset.mem_erase.1 hk
    obtain ⟨hki, hk⟩ := Finset.mem_erase.1 hk
    obtain ⟨e, he, hc, hw⟩ := hcov i hi j hj k hk (Ne.symm hji) hki hkj hp hm
    have h1 := Finset.single_le_sum (f := fun e => if c e i j k then W e else 0)
      (fun e he => by split_ifs; exacts [hW e he, le_rfl]) he
    simp only [ite_eq_left hc] at h1
    exact hw.trans h1
  · simp

end ChaosF.Proofs
