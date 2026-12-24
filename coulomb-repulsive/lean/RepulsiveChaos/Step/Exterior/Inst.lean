module

public import RepulsiveChaos.Step.Exterior.Main

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory

/-- Union bound factor of the separated-tuple event, with exponent `-s/(2b)` at `v = s b/2`. -/
lemma card_exp_bound {N q : ℕ} (p a s b : ℝ) (hN : 2 ≤ N) (hp : 0 ≤ p) (hpq : p ≤ q)
    (ha : 0 ≤ a) (hb : 0 < b) (hs : 0 ≤ s)
    (hexp : (q : ℝ) * (a + 6) * (Real.log (2 * N)) ^ 2 ≤ s / (2 * b)) :
    (Fintype.card ((Fin q → Fin N) × (Fin q → Fin 3 × Bool)) : ENNReal) *
        ENNReal.ofReal (Real.exp (-(s / (2 * b)))) ≤
      ENNReal.ofReal (Real.exp (-((a + 1) * p))) := by
  set L := Real.log (2 * (N : ℝ)) with hLdef
  have hN1 : (2 : ℝ) ≤ 2 * N := by
    have : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hexpL : Real.exp L = 2 * N := Real.exp_log (by linarith)
  have hL1 : 1 ≤ L := by
    have h4 : (4 : ℝ) ≤ 2 * N := by
      have : (2 : ℝ) ≤ N := by exact_mod_cast hN
      linarith
    have he : Real.exp 1 ≤ 2 * N := by
      have := Real.exp_one_lt_d9
      norm_num at this ⊢
      linarith
    have := Real.log_le_log (Real.exp_pos 1) he
    rw [Real.log_exp] at this
    exact this
  have hcard : (Fintype.card ((Fin q → Fin N) × (Fin q → Fin 3 × Bool)) : ℝ) =
      ((6 : ℝ) * N) ^ q := by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
    push_cast
    rw [← mul_pow]
    ring
  have h6N : (6 : ℝ) * N ≤ Real.exp (3 * L) := by
    have : Real.exp (3 * L) = Real.exp L * Real.exp L * Real.exp L := by
      rw [← Real.exp_add, ← Real.exp_add]; ring_nf
    rw [this, hexpL]
    have : (6 : ℝ) * N ≤ 2 * N * (2 * N) * (2 * N) := by
      have hN' : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
      nlinarith
    linarith
  have hkey : ((6 : ℝ) * N) ^ q * Real.exp (-(s / (2 * b))) ≤ Real.exp (-((a + 1) * p)) := by
    have h1 : ((6 : ℝ) * N) ^ q ≤ Real.exp (q * (3 * L)) := by
      rw [Real.exp_natCast_mul]
      exact pow_le_pow_left₀ (by positivity) h6N q
    have h3 : (q : ℝ) * (3 * L) + -(s / (2 * b)) ≤ -((a + 1) * p) := by
      have hq0 : (0 : ℝ) ≤ q := by
        have : (0 : ℝ) ≤ p := hp
        exact le_trans this hpq
      have hL2 : 3 * L ≤ 3 * L ^ 2 := by nlinarith
      have hq3 : (q : ℝ) * (3 * L) ≤ (q : ℝ) * (3 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hL2 hq0
      have hL3 : (q : ℝ) * (3 * L ^ 2) + -((q : ℝ) * (a + 6) * L ^ 2) ≤ -((a + 3) * q) := by
        have : (q : ℝ) * (3 * L ^ 2) + -((q : ℝ) * (a + 6) * L ^ 2) =
            -(q : ℝ) * (a + 3) * L ^ 2 := by ring
        rw [this]
        have hL2' : 1 ≤ L ^ 2 := by nlinarith
        have : (q : ℝ) * (a + 3) ≤ (q : ℝ) * (a + 3) * L ^ 2 := by
          have hpos : (0 : ℝ) ≤ (q : ℝ) * (a + 3) := by positivity
          nlinarith
        linarith
      have hpq' : (a + 1) * p ≤ (a + 3) * q := by
        have : (a + 1) * p ≤ (a + 3) * p := by nlinarith
        have : (a + 3) * p ≤ (a + 3) * q := mul_le_mul_of_nonneg_left hpq (by linarith)
        linarith
      nlinarith
    calc ((6 : ℝ) * N) ^ q * Real.exp (-(s / (2 * b)))
        ≤ Real.exp (q * (3 * L)) * Real.exp (-(s / (2 * b))) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (q * (3 * L) + -(s / (2 * b))) := by rw [Real.exp_add]
      _ ≤ Real.exp (-((a + 1) * p)) := Real.exp_le_exp.mpr h3
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hcard]
  exact hkey

/-- E5 instance: on a measurable event of probability `≤ exp(-(a+1)p)`, every separated
`q`-tuple of centres has some member whose centred sum is at most `τ`. -/
lemma sep_event_inst {χ : ℝ → ℝ} {Cd cd T pad : ℝ} {f : ℝ → Phase → ℝ} (hχ : RadialCutoff χ)
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ r ρs : ℝ} (hε : ε ≤ r) (hr0 : 0 < r) (hρ : 2 * r < ρs) (c : ℝ)
    {N q : ℕ} (J : Finset (Fin N)) (a p τ s b V : ℝ) (hN : 2 ≤ N)
    (ha : 0 ≤ a) (hp : 0 ≤ p) (hpq : p ≤ q) (hb : 0 < b) (hs : s = q * τ / 6) (hs0 : 0 ≤ s)
    (hb_ge : sepB Cd cd r ρs c q ≤ b) (hV_ge : sepV Cd cd r ρs c q ≤ V)
    (hVN : (N : ℝ) * V ≤ s * b / 2)
    (hexp : (q : ℝ) * (a + 6) * (Real.log (2 * N)) ^ 2 ≤ s / (2 * b))
    (hq : (q : ℝ) * (|c| * ((ρs ^ 2)⁻¹ + (rhoBound Cd cd * (3 * ballVol) + 1))) ≤ τ / 6) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * p))) ∧
      ∀ Z ∈ G, ∀ i : Fin q → Fin N, SepTuple i ρs Z →
        ∃ k, ‖cenSum χ ε σ r f t c J Z (i k)‖ ≤ τ := by
  have hbsep : ∀ (d : Fin q → Fin 3 × Bool) (x : Fin q → Pos),
      (∀ k l, k ≠ l → ρs < ‖x k - x l‖) → ∀ z : Phase, |phiFn χ ε σ r f t c x d z| ≤ b :=
    fun d x hsep z => (phiFn_bound hχ hf ht hε hr0 hρ c x hsep d z).trans hb_ge
  have hVsep : ∀ (d : Fin q → Fin 3 × Bool) (x : Fin q → Pos),
      (∀ k l, k ≠ l → ρs < ‖x k - x l‖) →
        ∫ z, phiFn χ ε σ r f t c x d z ^ 2 ∂(phaseLaw f t) ≤ V :=
    fun d x hsep =>
      le_trans (phiFn_sq_integral_le hχ hf ht hε hr0 hρ c x hsep d) hV_ge
  have hv0 : 0 ≤ s * b / 2 := by positivity
  obtain ⟨G, hGm, hGp, hG⟩ := sep_good_event hχ hf ht hε hr0 c (N := N) (q := q) J hb hv0 hVN
    hbsep hVsep (s := s)
  refine ⟨G, hGm, ?_, ?_⟩
  · have he : -(b⁻¹ * s) + b⁻¹ ^ 2 * (s * b / 2) = -(s / (2 * b)) := by
      field_simp
      ring
    rw [he] at hGp
    exact hGp.trans (card_exp_bound p a s b hN hp hpq ha hb hs0 hexp)
  · intro Z hZ i hsep
    by_contra hcon
    have hbad : ∀ k, τ < ‖cenSum χ ε σ r f t c J Z (i k)‖ :=
      fun k => not_le.1 (fun h => hcon ⟨k, h⟩)
    obtain ⟨d, hd⟩ := bad_tuple_sum hχ hf ht hε hr0 hρ c i J Z hsep hbad hq
    have hlt := hG Z hZ i d hsep
    linarith

/-- Closeness count from a strict count at radius `2ρs`. -/
lemma close_count {N : ℕ} (ρs : ℝ) (hρ : 0 < ρs) (Z : Fin N → Phase) (a : Fin N) (B : ℝ)
    (hB : ((Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs)).card : ℝ) ≤ B) :
    ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤ 1 + B := by
  classical
  have hsub : Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs) ⊆
      insert a (Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs)) := by
    intro k hk
    rw [Finset.mem_filter] at hk
    by_cases hka : k = a
    · rw [hka]; exact Finset.mem_insert_self _ _
    · apply Finset.mem_insert_of_mem
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, hka, ?_⟩
      rw [norm_sub_rev]
      exact lt_of_le_of_lt hk.2 (by linarith)
  have hc := Finset.card_le_card hsub
  have hins := Finset.card_insert_le a (Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs))
  have hc' : ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤
      ((insert a (Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs))).card : ℝ) := by
    exact_mod_cast hc
  have hins' : ((insert a (Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs))).card : ℝ) ≤
      ((Finset.univ.filter (fun j => j ≠ a ∧ ‖(Z a).1 - (Z j).1‖ < 2 * ρs)).card : ℝ) + 1 := by
    exact_mod_cast hins
  linarith

/-- E6 deterministic step: the set of bad centres has at most `q · Cnt` elements. -/
lemma bad_card_inst {N q : ℕ} (ρs τ Cnt : ℝ) (hρ : 0 < ρs) (hCnt0 : 0 ≤ Cnt)
    (Z : Fin N → Phase) (w : Fin N → ℝ)
    (hw : ∀ i : Fin q → Fin N, SepTuple i ρs Z → ∃ k, w (i k) ≤ τ)
    (hcnt : ∀ a, ((Finset.univ.filter (fun k => ‖(Z k).1 - (Z a).1‖ ≤ ρs)).card : ℝ) ≤ Cnt) :
    ((Finset.univ.filter (fun k => τ < w k)).card : ℝ) ≤ (q : ℝ) * Cnt := by
  classical
  have hno : ∀ i : Fin q → Fin N, SepTuple i ρs Z →
      (∀ k, i k ∈ Finset.univ.filter (fun k => τ < w k)) → False := by
    intro i hsep hall
    obtain ⟨k, hk⟩ := hw i hsep
    have := (Finset.mem_filter.1 (hall k)).2
    linarith
  obtain ⟨M, _, hMc, hcov⟩ := bad_cover ρs hρ Z (Finset.univ.filter (fun k => τ < w k)) hno
  exact bad_card_le ρs Z _ M hMc.le hcov hCnt0 hcnt

/-- Probability of the row event (E3) is at most `exp(-(a+1)p)` once `6M ≤ exp p`. -/
lemma row_event_prob (M : ℕ) (hM1 : 1 ≤ M) (p a : ℝ) (hp : 0 ≤ p)
    (hlog : Real.log (6 * (M : ℝ)) ≤ p) :
    (M : ENNReal) * ENNReal.ofReal (6 * Real.exp (-((a + 2) * p))) ≤
      ENNReal.ofReal (Real.exp (-((a + 1) * p))) := by
  have hM0 : (0 : ℝ) < 6 * (M : ℝ) := by
    have : (1 : ℝ) ≤ M := by exact_mod_cast hM1
    linarith
  have h6 : 6 * (M : ℝ) ≤ Real.exp p := (Real.log_le_iff_le_exp hM0).1 hlog
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have e : Real.exp (-((a + 1) * p)) = Real.exp p * Real.exp (-((a + 2) * p)) := by
    rw [← Real.exp_add]; ring_nf
  rw [e]
  have hE : 0 ≤ Real.exp (-((a + 2) * p)) := (Real.exp_pos _).le
  have : (M : ℝ) * (6 * Real.exp (-((a + 2) * p))) = (6 * (M : ℝ)) * Real.exp (-((a + 2) * p)) := by
    ring
  rw [this]
  exact mul_le_mul_of_nonneg_right h6 hE

/-- Probability of a strict-count event with `K` radii, at `P0 = (a+2)p + log(K(N+1))`. -/
lemma count_prob (N K : ℕ) (hK : 1 ≤ K) (p a : ℝ) (hp : 0 ≤ p) (ha : 0 ≤ a) :
    (K : ENNReal) * ENNReal.ofReal (((N : ℝ) + 1) *
        Real.exp (-((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1))))) ≤
      ENNReal.ofReal (Real.exp (-((a + 1) * p))) := by
  have hy : (0 : ℝ) < (K : ℝ) * ((N : ℝ) + 1) := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK
    positivity
  have key : Real.exp (-((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))) *
      ((K : ℝ) * ((N : ℝ) + 1)) = Real.exp (-((a + 2) * p)) := by
    rw [show -((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1))) =
        -((a + 2) * p) + -(Real.log ((K : ℝ) * ((N : ℝ) + 1))) by ring, Real.exp_add,
      Real.exp_neg (Real.log ((K : ℝ) * ((N : ℝ) + 1))), Real.exp_log hy]
    field_simp
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  calc (K : ℝ) * (((N : ℝ) + 1) *
        Real.exp (-((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))))
      = Real.exp (-((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))) *
          ((K : ℝ) * ((N : ℝ) + 1)) := by ring
    _ = Real.exp (-((a + 2) * p)) := key
    _ ≤ Real.exp (-((a + 1) * p)) := Real.exp_le_exp.mpr (by nlinarith)

lemma geom_two_sum (r : ℝ) (K : ℕ) : ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r = ((2 : ℝ) ^ K - 1) * r := by
  induction K with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

lemma geom_quarter_sum (K : ℕ) : ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m) ^ 2)⁻¹ ≤ 4 / 3 := by
  have hu : ∀ m : ℕ, (((2 : ℝ) ^ m) ^ 2)⁻¹ = (1 / 4 : ℝ) ^ m := by
    intro m
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
    rw [one_div, inv_pow]
  simp only [hu]
  have h : ∀ K : ℕ, ∑ m ∈ Finset.range K, (1 / 4 : ℝ) ^ m = (4 / 3) * (1 - (1 / 4) ^ K) := by
    intro K
    induction K with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ, ih]; ring
  rw [h K]
  have : (0 : ℝ) ≤ (1 / 4 : ℝ) ^ K := by positivity
  nlinarith

/-- E4 deterministic step: the exterior neighbour sum (conjunct 3) is bounded by a constant
plus a term of size `N⁻¹ r⁻² log N`, given the dyadic count bounds. -/
lemma conj3_det (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {ε σ r : ℝ} (hε : ε ≤ r) (hr0 : 0 < r)
    {N : ℕ} (hN : 2 ≤ N) (Z : Fin N → Phase) (J : Finset (Fin N)) (i : Fin N)
    (K : ℕ) (hK1 : 1 ≤ 2 ^ K * r) (hK2 : 2 ^ K * r ≤ 2)
    (rb vol P0 : ℝ) (hrb : 0 ≤ rb) (hvol : 0 ≤ vol) (hP0 : 0 ≤ P0)
    (hcount : ∀ m < K,
      ((Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r)).card : ℝ) ≤
        1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
          Real.log N + P0) :
    ∑ j ∈ J.filter (fun j => j ≠ i), (N : ℝ)⁻¹ * ‖nearCut χ ε σ r ((Z i).1 - (Z j).1)‖ ≤
      1 + 128 * Real.exp 2 * rb * vol + (N : ℝ)⁻¹ * (r ^ 2)⁻¹ * (4 / 3) * (1 + Real.log N + P0) := by
  classical
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hNi : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by linarith)
  have hA0 : 0 ≤ 1 + Real.log N + P0 := by linarith
  -- Step A: pointwise nearCut bound
  have hA : ∑ j ∈ J.filter (fun j => j ≠ i), (N : ℝ)⁻¹ * ‖nearCut χ ε σ r ((Z i).1 - (Z j).1)‖ ≤
      (N : ℝ)⁻¹ * ∑ j ∈ J.filter (fun j => j ≠ i),
        (if r < ‖(Z i).1 - (Z j).1‖ then (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ else 0) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    exact mul_le_mul_of_nonneg_left (nearCut_norm_le hχ hε hr0 _) hNi
  -- Step B: dyadic neighbour counts
  have hBm : ∀ m < K,
      (((J.filter (fun j => j ≠ i)).filter (fun j => ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r)).card : ℝ) ≤
        1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
          Real.log N + P0 := by
    intro m hm
    refine le_trans ?_ (hcount m hm)
    have hsub : (J.filter (fun j => j ≠ i)).filter (fun j => ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r) ⊆
        Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r) := by
      intro j hj
      rw [Finset.mem_filter, Finset.mem_filter] at hj
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hj.1.2, hj.2⟩
    exact_mod_cast Finset.card_le_card hsub
  have hB := neighbour_sum_bound (J.filter (fun j => j ≠ i)) (fun j => ‖(Z i).1 - (Z j).1‖)
    (fun j => norm_nonneg _) hr0 K hK1
    (fun m => 1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
        Real.log N + P0) hBm
  have hcardS : ((J.filter (fun j => j ≠ i)).card : ℝ) ≤ N := by
    have h1 := Finset.card_le_univ (J.filter (fun j => j ≠ i))
    have h2 : (J.filter (fun j => j ≠ i)).card ≤ N := by simpa using h1
    exact_mod_cast h2
  -- Step C: algebra on the dyadic sum
  have hu : ∀ m : ℕ, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ = (r ^ 2)⁻¹ * (((2 : ℝ) ^ m) ^ 2)⁻¹ :=
    fun m => by rw [mul_pow, mul_inv]; ring
  have hv : ∀ m : ℕ, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
      (Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol)))) =
      (N : ℝ) * Real.exp 2 * rb * vol * (64 * (2 ^ m * r)) := by
    intro m
    have hr' : r ≠ 0 := hr0.ne'
    rw [pow_add]
    field_simp
    ring
  have hterm : ∀ m : ℕ, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
      (1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
        Real.log N + P0) =
      (1 + Real.log N + P0) * ((r ^ 2)⁻¹ * (((2 : ℝ) ^ m) ^ 2)⁻¹) +
        (N : ℝ) * Real.exp 2 * rb * vol * (64 * (2 ^ m * r)) := by
    intro m
    have h1 := hv m
    have h2 := hu m
    linear_combination h1 + (1 + Real.log N + P0) * h2
  have hsumB : ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
      (1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
        Real.log N + P0) =
      (1 + Real.log N + P0) * ((r ^ 2)⁻¹ * ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m) ^ 2)⁻¹) +
        (N : ℝ) * Real.exp 2 * rb * vol * (64 * ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r) := by
    rw [Finset.sum_congr rfl (fun m _ => hterm m), Finset.sum_add_distrib]
    simp only [Finset.mul_sum]
  -- Combine
  have hquart := geom_quarter_sum K
  have hgeo := geom_two_sum r K
  have hgeo_le : (64 : ℝ) * (((2 : ℝ) ^ K - 1) * r) ≤ 128 := by
    have : ((2 : ℝ) ^ K - 1) * r ≤ 2 := by nlinarith
    nlinarith
  have hrr : (0 : ℝ) ≤ (r ^ 2)⁻¹ := by positivity
  have hpart1 : (1 + Real.log N + P0) * ((r ^ 2)⁻¹ * ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m) ^ 2)⁻¹) ≤
      (1 + Real.log N + P0) * ((r ^ 2)⁻¹ * (4 / 3)) := by
    apply mul_le_mul_of_nonneg_left _ hA0
    exact mul_le_mul_of_nonneg_left hquart hrr
  have hpart2 : (N : ℝ) * Real.exp 2 * rb * vol * (64 * ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r) ≤
      (N : ℝ) * (128 * Real.exp 2 * rb * vol) := by
    rw [hgeo]
    have hcoef : (0 : ℝ) ≤ (N : ℝ) * Real.exp 2 * rb * vol := by positivity
    have := mul_le_mul_of_nonneg_left hgeo_le hcoef
    nlinarith
  -- Final assembly
  have hfinal : (N : ℝ)⁻¹ * ((J.filter (fun j => j ≠ i)).card : ℝ) ≤ 1 := by
    rw [inv_mul_le_iff₀ hN0]; linarith
  have hsumfull : (N : ℝ)⁻¹ * ∑ j ∈ J.filter (fun j => j ≠ i),
        (if r < ‖(Z i).1 - (Z j).1‖ then (‖(Z i).1 - (Z j).1‖ ^ 2)⁻¹ else 0) ≤
      (N : ℝ)⁻¹ * (((J.filter (fun j => j ≠ i)).card : ℝ) +
        ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m * r) ^ 2)⁻¹ *
          (1 + Real.exp 2 * ((N : ℝ) * (rb * ((2 ^ (m + 2) * r) ^ 3 * vol))) / 1 +
            Real.log N + P0)) :=
    mul_le_mul_of_nonneg_left hB hNi
  rw [hsumB] at hsumfull
  have hNN : (N : ℝ)⁻¹ * ((N : ℝ) * (128 * Real.exp 2 * rb * vol)) = 128 * Real.exp 2 * rb * vol := by
    field_simp
  have eq1 : (N : ℝ)⁻¹ * (((J.filter (fun j => j ≠ i)).card : ℝ) +
      ((1 + Real.log N + P0) * ((r ^ 2)⁻¹ * ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m) ^ 2)⁻¹) +
        (N : ℝ) * Real.exp 2 * rb * vol * (64 * ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r))) =
      (N : ℝ)⁻¹ * ((J.filter (fun j => j ≠ i)).card : ℝ) +
        (N : ℝ)⁻¹ * ((1 + Real.log N + P0) * ((r ^ 2)⁻¹ * ∑ m ∈ Finset.range K, (((2 : ℝ) ^ m) ^ 2)⁻¹)) +
        (N : ℝ)⁻¹ * ((N : ℝ) * Real.exp 2 * rb * vol * (64 * ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r)) := by
    ring
  have eq2 : (N : ℝ)⁻¹ * ((1 + Real.log N + P0) * ((r ^ 2)⁻¹ * (4 / 3))) =
      (N : ℝ)⁻¹ * (r ^ 2)⁻¹ * (4 / 3) * (1 + Real.log N + P0) := by ring
  have hYle : (N : ℝ)⁻¹ * ((N : ℝ) * Real.exp 2 * rb * vol * (64 * ∑ m ∈ Finset.range K, (2 : ℝ) ^ m * r)) ≤
      128 * Real.exp 2 * rb * vol := by
    have h1 := mul_le_mul_of_nonneg_left hpart2 hNi
    have h2 : (N : ℝ)⁻¹ * ((N : ℝ) * (128 * Real.exp 2 * rb * vol)) = 128 * Real.exp 2 * rb * vol := by
      field_simp
    linarith
  have hfin2 := mul_le_mul_of_nonneg_left hpart1 hNi
  linarith [hA, hsumfull, eq1, eq2, hYle, hfin2, hfinal]

lemma nat_lt_two_pow' (n : ℕ) : n < 2 ^ n := by
  induction n with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- E4 event: the exterior neighbour sum is bounded on a good event of probability
`≤ exp(-(a+1)p)`, with a constant independent of `t`, `f`, `J` and `N`. -/
lemma conj3_event (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {Cd cd T pad : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    {ε σ r : ℝ} (hε : ε ≤ r) {N : ℕ} (hN : 2 ≤ N) (J : Finset (Fin N))
    (c₀ a D p L L1 : ℝ) (hc₀ : 0 < c₀) (ha : 0 ≤ a) (hp : 0 < p) (hD0 : 0 < D) (hD1 : D ≤ 1)
    (hND : (N : ℝ) * D ^ 3 = 1) (hr : r = c₀ * D / 4) (hr1 : r ≤ 1)
    (hpD : p * D ≤ 1) (hLN : Real.log N ≤ p) (hLN1 : Real.log ((N : ℝ) + 1) ≤ p) :
    ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
      Measure.pi (fun _ : Fin N => phaseLaw f t) Gᶜ ≤ ENNReal.ofReal (Real.exp (-((a + 1) * p))) ∧
      ∀ Z ∈ G, ∀ i : Fin N,
        ∑ j ∈ J.filter (fun j => j ≠ i), (N : ℝ)⁻¹ * ‖nearCut χ ε σ r ((Z i).1 - (Z j).1)‖ ≤
          1 + 128 * Real.exp 2 * rhoBound Cd cd * ballVol +
            64 / (3 * c₀ ^ 2) * (a + 6 + 4 / c₀) := by
  classical
  have hr0 : 0 < r := by rw [hr]; positivity
  have hrpos : 0 < 1 / r := by positivity
  have hone : (1 : ℝ) ≤ 1 / r := by rw [le_div_iff₀ hr0]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hone (by norm_num : (1 : ℝ) < 2)
  set K := n + 1 with hKdef
  have hK1 : 1 ≤ (2 : ℝ) ^ K * r := by
    have h := (div_lt_iff₀ hr0).1 hn2
    rw [hKdef]
    nlinarith
  have hK2 : (2 : ℝ) ^ K * r ≤ 2 := by
    have h := (le_div_iff₀ hr0).1 hn1
    rw [hKdef, pow_succ]
    nlinarith
  have hKle : (K : ℝ) ≤ 1 / r := by
    have h1' : n + 1 ≤ 2 ^ n := nat_lt_two_pow' n
    have h1 : (n : ℝ) + 1 ≤ (2 : ℝ) ^ n := by exact_mod_cast h1'
    have h2 : (K : ℝ) ≤ (2 : ℝ) ^ n := by rw [hKdef]; push_cast; linarith
    linarith
  have hK0 : (1 : ℝ) ≤ K := by rw [hKdef]; push_cast; linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hPpos : 0 < (a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)) := by
    have hlog : 0 ≤ Real.log ((K : ℝ) * ((N : ℝ) + 1)) := by
      apply Real.log_nonneg
      have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith [(Nat.cast_nonneg N : (0:ℝ) ≤ N)]
      nlinarith
    nlinarith
  obtain ⟨G, hGm, hGp, hG⟩ := count_good_event hf ht hN hr0.le K hPpos
  refine ⟨G, hGm, ?_, ?_⟩
  · refine hGp.trans ?_
    exact count_prob N K (by omega) p a hp.le ha
  · intro Z hZ i
    have hcount : ∀ m < K,
        ((Finset.univ.filter (fun j => j ≠ i ∧ ‖(Z i).1 - (Z j).1‖ < 2 ^ (m + 2) * r)).card : ℝ) ≤
          1 + Real.exp 2 * ((N : ℝ) * (rhoBound Cd cd * ((2 ^ (m + 2) * r) ^ 3 * ballVol))) / 1 +
            Real.log N + ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1))) :=
      fun m hm => hG Z hZ i m hm
    have hb := conj3_det χ hχ (σ := σ) hε hr0 hN Z J i K hK1 hK2 (rhoBound Cd cd) ballVol
      ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))
      (rhoBound_nonneg hf.C_pos.le) (ballVol_nonneg) hPpos.le hcount
    refine hb.trans ?_
    -- numeric bound on the remaining term
    have hNinv : (N : ℝ)⁻¹ = D ^ 3 := inv_eq_of_mul_eq_one_right hND
    have hA0 : D * (1 + Real.log N + ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))) ≤
        a + 6 + 4 / c₀ := by
      have hlogK : Real.log ((K : ℝ) * ((N : ℝ) + 1)) =
          Real.log K + Real.log ((N : ℝ) + 1) := by
        rw [Real.log_mul (by linarith) (by positivity)]
      have hlogKle : Real.log (K : ℝ) ≤ (K : ℝ) := by
        have := Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < K)
        linarith
      have hDK : D * (K : ℝ) ≤ 4 / c₀ := by
        have h := mul_le_mul_of_nonneg_left hKle hD0.le
        have e : D * (1 / r) = 4 / c₀ := by
          rw [hr]; field_simp
        linarith
      have hDp : D * p ≤ 1 := by linarith [hpD, mul_comm D p]
      rw [hlogK]
      have h1 : D * Real.log N ≤ D * p := mul_le_mul_of_nonneg_left hLN hD0.le
      have h2 : D * Real.log ((N : ℝ) + 1) ≤ D * p := mul_le_mul_of_nonneg_left hLN1 hD0.le
      have h3 : D * Real.log K ≤ D * K := mul_le_mul_of_nonneg_left hlogKle hD0.le
      have h4 : (a + 2) * (D * p) ≤ (a + 2) * 1 := mul_le_mul_of_nonneg_left hDp (by linarith)
      nlinarith
    have hterm : (N : ℝ)⁻¹ * (r ^ 2)⁻¹ * (4 / 3) * (1 + Real.log N + ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1)))) =
        64 / (3 * c₀ ^ 2) * (D * (1 + Real.log N + ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1))))) := by
      rw [hNinv, hr]
      field_simp
      ring
    have hfin : 64 / (3 * c₀ ^ 2) * (D * (1 + Real.log N + ((a + 2) * p + Real.log ((K : ℝ) * ((N : ℝ) + 1))))) ≤
        64 / (3 * c₀ ^ 2) * (a + 6 + 4 / c₀) :=
      mul_le_mul_of_nonneg_left hA0 (by positivity)
    rw [hterm]
    linarith

/-- Bias term of `row_norm_bound` is at most `C_β · D`. -/
lemma bias_term_le (rb vol Cd c₀ D : ℝ) (N : ℕ) (hN : 2 ≤ N) (hND : (N : ℝ) * D ^ 3 = 1)
    (hD : 0 < D) (hD1 : D ≤ 1) (hc₀ : 0 < c₀) (hrb : 0 ≤ rb) (hvol : 0 ≤ vol) (hCd : 0 ≤ Cd) :
    (N : ℝ) * ((N : ℝ)⁻¹ * (rb * (3 * vol * (2 * (c₀ * D / 4)))) +
        (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) * Cd) ≤ (rb * (3 * vol * c₀ / 2) + 2 * Cd) * D := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  have hNinv : (N : ℝ)⁻¹ = D ^ 3 := inv_eq_of_mul_eq_one_right hND
  have e1 : (N : ℝ) * ((N : ℝ)⁻¹ * (rb * (3 * vol * (2 * (c₀ * D / 4))))) =
      rb * (3 * vol * c₀ / 2) * D := by
    field_simp
    ring
  have e2 : (N : ℝ) * (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) = ((N : ℝ) - 1)⁻¹ := by
    field_simp
    ring
  have hinv : ((N : ℝ) - 1)⁻¹ ≤ 2 * D ^ 3 := by
    have h := inv_anti₀ (by positivity : (0 : ℝ) < (N : ℝ) / 2) (by linarith : (N : ℝ) / 2 ≤ (N : ℝ) - 1)
    have e : ((N : ℝ) / 2)⁻¹ = 2 * (N : ℝ)⁻¹ := by
      rw [inv_div]; ring
    rw [e, hNinv] at h
    exact h
  have hD3 : D ^ 3 ≤ D := by
    have : D ^ 3 = D * D ^ 2 := by ring
    rw [this]
    exact mul_le_of_le_one_right hD.le (by nlinarith)
  have hsplit : (N : ℝ) * ((N : ℝ)⁻¹ * (rb * (3 * vol * (2 * (c₀ * D / 4)))) +
        (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹) * Cd) =
      (N : ℝ) * ((N : ℝ)⁻¹ * (rb * (3 * vol * (2 * (c₀ * D / 4))))) +
        ((N : ℝ) * (((N : ℝ) - 1)⁻¹ - (N : ℝ)⁻¹)) * Cd := by ring
  rw [hsplit, e1, e2]
  have h3 : ((N : ℝ) - 1)⁻¹ * Cd ≤ 2 * D * Cd := by
    have := mul_le_mul_of_nonneg_right (hinv.trans (by nlinarith : 2 * D ^ 3 ≤ 2 * D)) hCd
    linarith
  nlinarith

/-- Sum-of-squares split: good centres contribute at most `τ²`, bad ones at most `thr²`. -/
lemma sum_sq_split {N : ℕ} (u : Fin N → ℝ) (τ thr : ℝ) (hu0 : ∀ k, 0 ≤ u k) (hu : ∀ k, u k ≤ thr)
    (hτ : 0 ≤ τ) (hthr : 0 ≤ thr) :
    ∑ k, u k ^ 2 ≤ (N : ℝ) * τ ^ 2 +
      ((Finset.univ.filter (fun k => τ < u k)).card : ℝ) * thr ^ 2 := by
  classical
  have hpt : ∀ k, u k ^ 2 ≤ τ ^ 2 + (if τ < u k then thr ^ 2 else 0) := by
    intro k
    by_cases h : τ < u k
    · simp only [h, ↓reduceIte]
      have : u k ^ 2 ≤ thr ^ 2 := pow_le_pow_left₀ (hu0 k) (hu k) 2
      nlinarith [sq_nonneg τ]
    · simp only [h, ↓reduceIte]
      have : u k ≤ τ := not_lt.1 h
      have := pow_le_pow_left₀ (hu0 k) this 2
      linarith
  calc ∑ k, u k ^ 2 ≤ ∑ k, (τ ^ 2 + (if τ < u k then thr ^ 2 else 0)) :=
        Finset.sum_le_sum fun k _ => hpt k
    _ = (N : ℝ) * τ ^ 2 + ∑ k, (if τ < u k then thr ^ 2 else 0) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
    _ = (N : ℝ) * τ ^ 2 + ((Finset.univ.filter (fun k => τ < u k)).card : ℝ) * thr ^ 2 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]

end RepulsiveChaos
