module

public import CoulombCutoff.Long.S5Paths.PartnerStatement

/-!
# rev3 §5.3: ingredients of the deduction of `eq:pathcount` (node B.5.7)

Helper file for `pathcount_net` and `pathcount_det` (`Pathcount.lean`, rev3 L1720-1750).

The net estimate (`pathcount_net`): the possible errors `e` (Lipschitz `λ = C_c' η`, `e(0) = 0`)
have a finite net at precision `4g` (`lip_path_net`: sample at step `g/λ`, round each coordinate
at scale `g`, keep one representative per class; `g = Hξ`); for a fixed representative and a fixed
centre the count of marks in the tube `tubeRel` is binomial (`pi_rel_count_tail`: conditioning on
`z_i`, `P(Bin(N,p) > m) ≤ e^{-m}` for `m ≥ e² N p`); `tube_fixed_start` combines both over a finite
family of radii; `net_start_bound` is the per-start bound with the exponents of
`pathcount_net_exp` and `net_arith`.

The deterministic reduction (`pathcount_det`): stability from a start (`pathcount_stab`), the
error `e_j` is Lipschitz (`pathcount_errPos_lip`), the marks of an encounter are at distance
`≍ U` (`pathcount_encounter_dist`), and the exponents (`pathcount_det_exp`).

Differs from the paper: the net precision is `4Hξ` (the printed `cHξ` with `c = 4`); the binomial
tail is the crude `C(N,m) p^m ≤ (eNp/m)^m`; `log N ≤ 42000 L^{0.001}` is used for `log² N`.

Main declarations: `pi_rel_count_tail`, `tubeRel`, `isClosed_tubeRel`, `lip_path_net`,
`tube_fixed_start`, `dyadic_cover`, `net_start_bound`, `pathcount_stab`, `pathcount_errPos_lip`,
`pathcount_encounter_dist`, `pathcount_det_exp`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-! ### The binomial tail -/

/-- `x^k/k! ≤ e^{-k}` when `e² x ≤ k` (`k^k/k! ≤ e^k`). -/
theorem pow_div_factorial_le_exp_neg {x : ℝ} {k : ℕ} (hx : 0 ≤ x) (hk : Real.exp 2 * x ≤ k) :
    x ^ k / (k.factorial : ℝ) ≤ Real.exp (-(k : ℝ)) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · simp
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  have he2 := Real.exp_pos 2
  have h1 : x / k ≤ Real.exp (-2) := by
    rw [div_le_iff₀ hk0', Real.exp_neg, inv_mul_eq_div, le_div_iff₀ he2]; linarith
  have h2 : (x / k) ^ k ≤ Real.exp (-2) ^ k := pow_le_pow_left₀ (div_nonneg hx hk0'.le) h1 k
  have h3 := Real.pow_div_factorial_le_exp (k : ℝ) hk0'.le k
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have e1 : x ^ k / (k.factorial : ℝ) = (x / k) ^ k * ((k : ℝ) ^ k / k.factorial) := by
    rw [div_pow]; field_simp
  rw [e1]
  calc (x / k) ^ k * ((k : ℝ) ^ k / k.factorial) ≤ Real.exp (-2) ^ k * Real.exp k :=
        mul_le_mul h2 h3 (by positivity) (by positivity)
    _ = Real.exp (-(k : ℝ)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_add]; congr 1; ring

open Classical in
/-- Inserting `z` at `i`: the labels `j ≠ i` with `(z, Z_j) ∈ R` correspond to the labels of `Y`. -/
theorem card_erase_filter_insertNth {M : ℕ} (i : Fin (M + 1)) (z : Phase) (Y : Fin M → Phase)
    (R : Set (Phase × Phase)) :
    ((Finset.univ.erase i).filter
        (fun j => (Fin.insertNth (α := fun _ => Phase) i z Y i,
          Fin.insertNth (α := fun _ => Phase) i z Y j) ∈ R)).card =
      (Finset.univ.filter (fun a : Fin M => Y a ∈ {z' | (z, z') ∈ R})).card := by
  symm
  refine Finset.card_bij (fun a _ => i.succAbove a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at ha
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
      Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
    exact ⟨Fin.succAbove_ne i a, ha⟩
  · intro a₁ _ a₂ _ h
    exact Fin.succAbove_right_injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true] at hb
    obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq hb.1
    refine ⟨a, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    simpa [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] using hb.2

open Classical in
/-- **Binomial tail** (rev3 L1733-1736): for i.i.d. marks `Z ∼ μ^{⊗N}` and a measurable relation
`R` with `μ(R(z, ·)) ≤ p` for every `z`, conditionally on `z_i` the count of `j ≠ i` with
`(Z_i, Z_j) ∈ R` exceeds `m ≥ e² N p` with probability `≤ e^{-m}`. -/
theorem pi_rel_count_tail {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (R : Set (Phase × Phase)) (hR : MeasurableSet R) {p m : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ z, μ {z' | (z, z') ∈ R} ≤ ENNReal.ofReal p) (hm : Real.exp 2 * ((N : ℝ) * p) ≤ m)
    (i : Fin N) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | m < (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ R)).card : ℝ)} ≤
      ENNReal.ofReal (Real.exp (-m)) := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by have := i.pos; omega⟩
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  have hmeas : MeasurableSet {Z : Fin (M + 1) → Phase |
      m < (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ R)).card : ℝ)} := by
    have hf : Measurable (fun Z : Fin (M + 1) → Phase =>
        (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ R)).card : ℝ)) := by
      simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      refine Finset.measurable_sum _ fun j _ => ?_
      have hj : MeasurableSet {Z : Fin (M + 1) → Phase | (Z i, Z j) ∈ R} :=
        hR.preimage ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
      exact Measurable.ite hj measurable_const measurable_const
    exact measurableSet_lt measurable_const hf
  refine pi_cond μ i _ hmeas _ fun z => ?_
  set T : Set Phase := {z' | (z, z') ∈ R} with hT
  set m₀ : ℕ := ⌊m⌋₊ + 1 with hm₀
  have hsub : {Y : Fin M → Phase | Fin.insertNth i z Y ∈ {Z : Fin (M + 1) → Phase |
      m < (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ R)).card : ℝ)}} ⊆
      {Y | m₀ ≤ (Finset.univ.filter (fun a : Fin M => Y a ∈ T)).card} := by
    intro Y hY
    simp only [Set.mem_ofPred_eq] at hY ⊢
    rw [card_erase_filter_insertNth] at hY
    exact Nat.succ_le_of_lt ((Nat.floor_lt hm0).2 hY)
  refine (measure_mono hsub).trans ((pi_count_ge μ T m₀).trans ?_)
  have hμT : μ T ≤ ENNReal.ofReal p := hp z
  calc (M.choose m₀ : ENNReal) * μ T ^ m₀ ≤ (M.choose m₀ : ENNReal) * ENNReal.ofReal p ^ m₀ := by
        gcongr
    _ = ENNReal.ofReal ((M.choose m₀ : ℝ) * p ^ m₀) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hp0, ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (Real.exp (-m)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc := Nat.choose_le_pow_div (α := ℝ) m₀ M
        have hm₀m : m < m₀ := by rw [hm₀]; push_cast; exact Nat.lt_floor_add_one m
        have hx : Real.exp 2 * ((M : ℝ) * p) ≤ m₀ := by
          have h1 : (M : ℝ) * p ≤ ((M + 1 : ℕ) : ℝ) * p := by push_cast; nlinarith
          nlinarith [Real.exp_pos 2]
        have key := pow_div_factorial_le_exp_neg (mul_nonneg (Nat.cast_nonneg M) hp0) hx
        calc (M.choose m₀ : ℝ) * p ^ m₀ ≤ (M : ℝ) ^ m₀ / m₀.factorial * p ^ m₀ := by gcongr
          _ = ((M : ℝ) * p) ^ m₀ / m₀.factorial := by rw [mul_pow]; ring
          _ ≤ Real.exp (-(m₀ : ℝ)) := key
          _ ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)

/-! ### The tube around a displaced reference path -/

/-- The pairs `(z, z')` with `d(z, z') ≤ D` whose reference paths (from the start `a`) satisfy
`|x_s(z) + e(s) - x_s(z')| ≤ r` at some `s ∈ [0, L_J]` (the event of `eq:pathtube`). -/
def tubeRel (φ : ℝ → ℝ → Phase → Phase) (a LJ : ℝ) (e : ℝ → Pos) (D r : ℝ) :
    Set (Phase × Phase) :=
  {q | phaseDist q.1 q.2 ≤ D ∧
    ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s q.1 + e s - refPos φ a s q.2‖ ≤ r}

/-- `tubeRel` is closed for a continuous path `e` (continuity of the flow, compactness of
`[0, L_J]`). -/
theorem isClosed_tubeRel {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    (a LJ : ℝ) {e : ℝ → Pos} (he : Continuous e) (D r : ℝ) :
    IsClosed (tubeRel φ a LJ e D r) := by
  have hc := IsVlasovCharacteristic.continuous hω hf hφ
  have hcont : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
      ‖refPos φ a p.1 p.2.1 + e p.1 - refPos φ a p.1 p.2.2‖) := by
    unfold refPos
    have h1 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.1) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.1))
    have h2 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        φ (a + (p.1 : ℝ)) a p.2.2) :=
      hc.comp (by fun_prop : Continuous fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) =>
        (a + (p.1 : ℝ), a, p.2.2))
    have h3 : Continuous (fun p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) => e p.1) :=
      he.comp (continuous_subtypeVal.comp continuous_fst)
    exact (((continuous_fst.comp h1).add h3).sub (continuous_fst.comp h2)).norm
  have hcl : IsClosed {p : Set.Icc (0 : ℝ) LJ × (Phase × Phase) |
      ‖refPos φ a p.1 p.2.1 + e p.1 - refPos φ a p.1 p.2.2‖ ≤ r} :=
    isClosed_le hcont continuous_const
  have hex : IsClosed {q : Phase × Phase | ∃ s ∈ Set.Icc (0 : ℝ) LJ,
      ‖refPos φ a s q.1 + e s - refPos φ a s q.2‖ ≤ r} := by
    have := (isClosedMap_snd_of_compactSpace (X := Set.Icc (0 : ℝ) LJ) (Y := Phase × Phase)) _ hcl
    convert this using 1
    ext q
    constructor
    · rintro ⟨s, hs, h⟩
      exact ⟨(⟨s, hs⟩, q), h, rfl⟩
    · rintro ⟨⟨⟨s, hs⟩, q'⟩, h, rfl⟩
      exact ⟨s, hs, h⟩
  have hd : Continuous (fun q : Phase × Phase => phaseDist q.1 q.2) := by
    unfold phaseDist; fun_prop
  exact (isClosed_le hd continuous_const).inter hex

/-! ### The net of possible errors -/

/-- A `λ`-Lipschitz path is continuous. -/
theorem continuous_of_lip {lam : ℝ} (hlam : 0 ≤ lam) {e : ℝ → Pos}
    (he : ∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) : Continuous e := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨lam, hlam⟩) fun x y => ?_).continuous
  rw [dist_eq_norm, Real.dist_eq]
  exact he x y

/-- Coordinates within `g` give norm `≤ 2g` in `ℝ³`. -/
theorem norm_le_two_of_coord {v : Pos} {g : ℝ} (hg : 0 ≤ g) (hv : ∀ c : Fin 3, |v c| ≤ g) :
    ‖v‖ ≤ 2 * g := by
  rw [EuclideanSpace.norm_eq]
  have hs : ∑ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ (2 * g) ^ 2 := by
    have hc : ∀ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ g ^ 2 := fun c => by
      rw [Real.norm_eq_abs, sq_abs]
      have := hv c
      nlinarith [abs_nonneg (v c), sq_abs (v c)]
    calc ∑ c : Fin 3, ‖v.ofLp c‖ ^ 2 ≤ ∑ _c : Fin 3, g ^ 2 := Finset.sum_le_sum fun c _ => hc c
      _ = 3 * g ^ 2 := by simp
      _ ≤ (2 * g) ^ 2 := by nlinarith [sq_nonneg g]
  calc √(∑ c : Fin 3, ‖v.ofLp c‖ ^ 2) ≤ √((2 * g) ^ 2) := Real.sqrt_le_sqrt hs
    _ = 2 * g := Real.sqrt_sq (by linarith)

open Classical in
/-- **The net of the possible errors** (rev3 L1720-1724): the `λ`-Lipschitz paths `e` with
`e(0) = 0` have a net at precision `4g` on `[0, L_J]` with at most `(2m+1)^{3(m+1)}` members,
`m = ⌈λ L_J/g⌉`, each member again `λ`-Lipschitz with value `0` at `0` (sample at step `g/λ`,
round each coordinate at scale `g`, one representative per class). -/
theorem lip_path_net {lam g LJ : ℝ} (hlam : 0 < lam) (hg : 0 < g) (hLJ : 0 ≤ LJ) :
    ∃ F : Finset (ℝ → Pos),
      (F.card : ℝ) ≤ (2 * (⌈lam * LJ / g⌉₊ : ℝ) + 1) ^ (3 * (⌈lam * LJ / g⌉₊ + 1)) ∧
      (∀ e' ∈ F, e' 0 = 0 ∧ ∀ s s', ‖e' s - e' s'‖ ≤ lam * |s - s'|) ∧
      ∀ e : ℝ → Pos, e 0 = 0 → (∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) →
        ∃ e' ∈ F, ∀ s ∈ Set.Icc (0 : ℝ) LJ, ‖e s - e' s‖ ≤ 4 * g := by
  set m : ℕ := ⌈lam * LJ / g⌉₊ with hm
  set τ : ℝ := g / lam with hτ
  have hτ0 : 0 < τ := div_pos hg hlam
  have hlτ : lam * τ = g := by rw [hτ]; field_simp
  set smp : Fin (m + 1) → ℝ := fun k => min ((k : ℕ) * τ) LJ with hsmp
  set rnd : (ℝ → Pos) → (Fin (m + 1) → Fin 3 → ℤ) := fun e k c => ⌊(e (smp k)) c / g⌋ with hrnd
  set P : (ℝ → Pos) → Prop := fun e => e 0 = 0 ∧ ∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'| with hP
  set S : Finset (Fin (m + 1) → Fin 3 → ℤ) :=
    Fintype.piFinset (fun _ => Fintype.piFinset (fun _ => Finset.Icc (-(m : ℤ)) m)) with hS
  set pick : (Fin (m + 1) → Fin 3 → ℤ) → (ℝ → Pos) := fun d =>
    if h : ∃ e, P e ∧ rnd e = d then Classical.choose h else fun _ => 0 with hpick
  have hpickP : ∀ d, P (pick d) := by
    intro d
    by_cases h : ∃ e, P e ∧ rnd e = d
    · simp only [hpick, h, dite_true]; exact (Classical.choose_spec h).1
    · simp only [hpick, h, dite_false]
      exact ⟨rfl, fun s s' => by simp only [sub_self, norm_zero]; positivity⟩
  refine ⟨S.image pick, ?_, fun e' he' => ?_, ?_⟩
  · have hS : S.card = (2 * m + 1) ^ (3 * (m + 1)) := by
      rw [hS, Fintype.card_piFinset]
      simp only [Fintype.card_piFinset, Int.card_Icc, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      have : ((m : ℤ) + 1 - -(m : ℤ)).toNat = 2 * m + 1 := by omega
      rw [this, ← pow_mul]
    have h1 : ((S.image pick).card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast Finset.card_image_le
    rw [hS] at h1; push_cast at h1; exact h1
  · obtain ⟨d, -, rfl⟩ := Finset.mem_image.1 he'
    exact hpickP d
  · intro e he0 hel
    have hPe : P e := ⟨he0, hel⟩
    have hsmp0 : ∀ k, 0 ≤ smp k ∧ smp k ≤ LJ := fun k =>
      ⟨le_min (by positivity) hLJ, min_le_right _ _⟩
    have hmem : rnd e ∈ S := by
      rw [hS, Fintype.mem_piFinset]
      intro k
      rw [Fintype.mem_piFinset]
      intro c
      rw [Finset.mem_Icc]
      have hb : |(e (smp k)) c| ≤ m * g := by
        have h1 : |(e (smp k)) c| ≤ ‖e (smp k)‖ := by
          have := PiLp.norm_apply_le (e (smp k)) c
          rwa [Real.norm_eq_abs] at this
        have h2 : ‖e (smp k)‖ ≤ lam * LJ := by
          have := hel (smp k) 0
          rw [he0, sub_zero, sub_zero, abs_of_nonneg (hsmp0 k).1] at this
          exact this.trans (mul_le_mul_of_nonneg_left (hsmp0 k).2 hlam.le)
        have h3 : lam * LJ ≤ m * g := by
          have := Nat.le_ceil (lam * LJ / g)
          rw [div_le_iff₀ hg] at this; rw [hm]; linarith
        linarith
      have hb' : |(e (smp k)) c / g| ≤ m := by
        rw [abs_div, abs_of_pos hg, div_le_iff₀ hg]; exact hb
      constructor
      · show -(m : ℤ) ≤ ⌊(e (smp k)) c / g⌋
        exact Int.le_floor.2 (by push_cast; linarith [neg_abs_le ((e (smp k)) c / g)])
      · show ⌊(e (smp k)) c / g⌋ ≤ (m : ℤ)
        have := Int.floor_mono ((le_abs_self ((e (smp k)) c / g)).trans hb')
        rwa [Int.floor_natCast] at this
    have hex : ∃ e', P e' ∧ rnd e' = rnd e := ⟨e, hPe, rfl⟩
    refine ⟨pick (rnd e), Finset.mem_image_of_mem _ hmem, ?_⟩
    have hpe : pick (rnd e) = Classical.choose hex := by simp only [hpick, hex, dite_true]
    obtain ⟨⟨-, hel'⟩, hrr⟩ := Classical.choose_spec hex
    rw [hpe]
    set e' := Classical.choose hex with he'
    intro s hs
    set k : ℕ := ⌊s / τ⌋₊ with hk
    have hk1 : (k : ℝ) * τ ≤ s := by
      have := Nat.floor_le (div_nonneg hs.1 hτ0.le)
      rw [le_div_iff₀ hτ0] at this; exact this
    have hk2 : s - (k : ℝ) * τ < τ := by
      have := Nat.lt_floor_add_one (s / τ)
      rw [div_lt_iff₀ hτ0] at this; nlinarith
    have hkm : k ≤ m := by
      have h1 : s / τ ≤ lam * LJ / g := by
        rw [hτ, div_div_eq_mul_div, div_le_div_iff_of_pos_right hg]
        exact mul_le_mul_of_nonneg_right hs.2 hlam.le |>.trans_eq (mul_comm _ _)
      exact (Nat.floor_mono h1).trans (Nat.floor_le_ceil _)
    set kk : Fin (m + 1) := ⟨k, Nat.lt_succ_of_le hkm⟩ with hkk
    have hsk : smp kk = (k : ℝ) * τ := min_eq_left (hk1.trans hs.2)
    have hd1 : ‖e s - e (smp kk)‖ ≤ g := by
      refine (hel _ _).trans ?_
      rw [hsk, abs_of_nonneg (by linarith), ← hlτ]
      exact mul_le_mul_of_nonneg_left hk2.le hlam.le
    have hd2 : ‖e' (smp kk) - e' s‖ ≤ g := by
      refine (hel' _ _).trans ?_
      rw [hsk, abs_sub_comm, abs_of_nonneg (by linarith), ← hlτ]
      exact mul_le_mul_of_nonneg_left hk2.le hlam.le
    have hd3 : ‖e (smp kk) - e' (smp kk)‖ ≤ 2 * g := by
      refine norm_le_two_of_coord hg.le fun c => ?_
      have hfl : ⌊(e' (smp kk)) c / g⌋ = ⌊(e (smp kk)) c / g⌋ := congrFun (congrFun hrr kk) c
      have := Int.abs_sub_lt_one_of_floor_eq_floor hfl.symm
      rw [← sub_div, abs_div, abs_of_pos hg, div_lt_one hg] at this
      rw [PiLp.sub_apply]; exact this.le
    calc ‖e s - e' s‖ = ‖(e s - e (smp kk)) + (e (smp kk) - e' (smp kk)) + (e' (smp kk) - e' s)‖ := by
          congr 1; abel
      _ ≤ ‖e s - e (smp kk)‖ + ‖e (smp kk) - e' (smp kk)‖ + ‖e' (smp kk) - e' s‖ :=
          norm_add₃_le
      _ ≤ g + 2 * g + g := by linarith
      _ = 4 * g := by ring

open Classical in
/-- **The count at a fixed start and centre** (rev3 L1720-1736): for i.i.d. marks `Z ∼ μ^{⊗N}`,
if every `λ`-Lipschitz path `e` with `e(0) = 0` has tube masses `μ(tubeRel(z, ·)) ≤ C_t r²` for
`0 < r ≤ r_max`, then for a finite family `ls` of radii `rad l` with thresholds
`thr l ≥ e² N C_t (rad l + 4g)²`, the probability that some `l ∈ ls` and some such `e` have more
than `thr l` labels `j ≠ i` in the tube of radius `rad l` is `≤ |net| ∑_l e^{-thr l}`
(`lip_path_net`, `pi_rel_count_tail`). -/
theorem tube_fixed_start {ω : ℝ} {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hω : ω = 1 ∨ ω = -1) (hf : IsClassicalVPSolution ω f) (hφ : IsVlasovCharacteristic ω f φ)
    {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ] {a LJ lam g D Ct rmax : ℝ}
    (hLJ : 0 ≤ LJ) (hlam : 0 < lam) (hg : 0 < g) (hCt : 0 ≤ Ct)
    (hmass : ∀ z (e : ℝ → Pos), e 0 = 0 → (∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) →
      ∀ r, 0 < r → r ≤ rmax →
        μ {z' | (z, z') ∈ tubeRel φ a LJ e D r} ≤ ENNReal.ofReal (Ct * r ^ 2))
    (ls : Finset ℝ) (rad thr : ℝ → ℝ) (hrad : ∀ l ∈ ls, 0 < rad l ∧ rad l + 4 * g ≤ rmax)
    (hthr : ∀ l ∈ ls, Real.exp 2 * ((N : ℝ) * (Ct * (rad l + 4 * g) ^ 2)) ≤ thr l)
    (i : Fin N) :
    Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ l ∈ ls, ∃ e : ℝ → Pos, e 0 = 0 ∧ (∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) ∧
        thr l < (((Finset.univ.erase i).filter
          (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e D (rad l))).card : ℝ)} ≤
      ENNReal.ofReal ((2 * (⌈lam * LJ / g⌉₊ : ℝ) + 1) ^ (3 * (⌈lam * LJ / g⌉₊ + 1)) *
        ∑ l ∈ ls, Real.exp (-thr l)) := by
  obtain ⟨F, hFc, hFP, hFnet⟩ := lip_path_net hlam hg hLJ
  set Ev : ℝ → (ℝ → Pos) → Set (Fin N → Phase) := fun l e' => {Z | thr l <
      (((Finset.univ.erase i).filter
        (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e' D (rad l + 4 * g))).card : ℝ)} with hEv
  have hsub : {Z : Fin N → Phase | ∃ l ∈ ls, ∃ e : ℝ → Pos, e 0 = 0 ∧
      (∀ s s', ‖e s - e s'‖ ≤ lam * |s - s'|) ∧
        thr l < (((Finset.univ.erase i).filter
          (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e D (rad l))).card : ℝ)} ⊆
      ⋃ l ∈ ls, ⋃ e' ∈ F, Ev l e' := by
    rintro Z ⟨l, hl, e, he0, hel, hlt⟩
    obtain ⟨e', he'F, hclose⟩ := hFnet e he0 hel
    refine Set.mem_iUnion₂.2 ⟨l, hl, Set.mem_iUnion₂.2 ⟨e', he'F, ?_⟩⟩
    refine lt_of_lt_of_le hlt ?_
    rw [Nat.cast_le]
    refine Finset.card_le_card fun j hj => ?_
    rw [Finset.mem_filter] at hj ⊢
    obtain ⟨hj1, hd, s, hs, hss⟩ := hj
    refine ⟨hj1, hd, s, hs, ?_⟩
    calc ‖refPos φ a s (Z i) + e' s - refPos φ a s (Z j)‖
        = ‖(refPos φ a s (Z i) + e s - refPos φ a s (Z j)) + (e' s - e s)‖ := by
          congr 1; abel
      _ ≤ ‖refPos φ a s (Z i) + e s - refPos φ a s (Z j)‖ + ‖e' s - e s‖ := norm_add_le _ _
      _ ≤ rad l + 4 * g := by
          have := hclose s hs
          rw [norm_sub_rev] at this
          linarith
  have hterm : ∀ l ∈ ls, ∀ e' ∈ F, Measure.pi (fun _ : Fin N => μ) (Ev l e') ≤
      ENNReal.ofReal (Real.exp (-thr l)) := by
    intro l hl e' he'
    obtain ⟨he'0, he'l⟩ := hFP e' he'
    have hr0 : 0 < rad l + 4 * g := by linarith [(hrad l hl).1]
    have hR : MeasurableSet (tubeRel φ a LJ e' D (rad l + 4 * g)) :=
      (isClosed_tubeRel hω hf hφ a LJ (continuous_of_lip hlam.le he'l) D _).measurableSet
    exact pi_rel_count_tail μ _ hR (by positivity)
      (fun z => hmass z e' he'0 he'l _ hr0 (hrad l hl).2) (hthr l hl) i
  refine (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans ?_)
  refine (Finset.sum_le_sum fun l hl => (measure_biUnion_finset_le _ _).trans
    (Finset.sum_le_sum fun e' he' => hterm l hl e' he')).trans ?_
  simp only [Finset.sum_const, nsmul_eq_mul]
  have hcast : ∀ l ∈ ls, (F.card : ENNReal) * ENNReal.ofReal (Real.exp (-thr l)) =
      ENNReal.ofReal ((F.card : ℝ) * Real.exp (-thr l)) := fun l _ => by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl hcast, ← ENNReal.ofReal_sum_of_nonneg (fun l _ => by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_right hFc (Finset.sum_nonneg fun l _ => by positivity)

/-- Dyadic radii: for `0 < ε ≤ l` there is `n` with `2^n ≤ l/ε` and `l ≤ ε 2^{n+1} ≤ 2l`. -/
theorem dyadic_cover {ε l : ℝ} (hε : 0 < ε) (hl : ε ≤ l) :
    ∃ n : ℕ, (2 : ℝ) ^ n ≤ l / ε ∧ l ≤ ε * 2 ^ (n + 1) ∧ ε * 2 ^ (n + 1) ≤ 2 * l := by
  have h1 : 1 ≤ l / ε := by rw [le_div_iff₀ hε]; linarith
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near h1 (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, hn1, ?_, ?_⟩
  · rw [div_lt_iff₀ hε] at hn2; linarith
  · rw [le_div_iff₀ hε] at hn1; rw [pow_succ]; linarith

/-! ### The exponents and the arithmetic of the net estimate -/

/-- **Exponents of the net estimate** (rev3 L1734-1750; B.5.12): for `N` large and every path
scale, `0 ≤ θ ≤ 4`, `L^{θ + 1.4} ≤ ℳ` (`θ < 𝒫`-exponent `- z_*` with margin `≥ 1.44`,
`theta_add_z_lt_std/ext`), `2b + Hξ ≤ HU` (`b, ξ ≪ L^{-eSlow} ≤ HU`) and `b ≤ N ε`. -/
theorem pathcount_net_exp {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ T Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
      0 ≤ (rangeOf β).theta N H U ∧ (rangeOf β).theta N H U ≤ 4 ∧
      lScale N ^ ((rangeOf β).theta N H U + 1.4) ≤ (rangeOf β).Mcal N H U ∧
      2 * (rangeOf β).bsc N + H * (rangeOf β).xi β N H U ≤ H * U ∧
      (rangeOf β).bsc N ≤ N * cutoffScale β N := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → (3 : ℝ) ≤ lScale N := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ)
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 h2
    exact ⟨N₃, fun N hN => hN₃ N hN⟩
  refine ⟨max N₃ 2, ?_⟩
  intro N hN T Δ U H a LJ hs
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hL3 := hN₃ N ((le_max_left _ _).trans hN)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hrel⟩ := scale_exponents hr hN2 hs
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  have hθ : (rangeOf β).theta N H U = (rangeOf β).thetaE h z := PathRange.theta_eq _ _ _ _
  have hQ : 9.24 ≤ QExp β := by unfold QExp; linarith [hβ.2]
  have key : 0 ≤ (rangeOf β).thetaE h z ∧ (rangeOf β).thetaE h z ≤ 4 ∧
      (rangeOf β).thetaE h z + 1.4 ≤ (rangeOf β).eP - z ∧ (rangeOf β).eSlow ≤ 4.77 ∧
      (rangeOf β).eb = -12.5 := by
    rcases hr with hr | hr <;> rw [hr] at h1 z1 ⊢ <;>
      simp only [PathRange.thetaE, stdRange, extRange] at h1 z1 ⊢ <;>
      refine ⟨by linarith, by linarith, by linarith, by norm_num, by norm_num⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  rw [hθ]
  have hHL : H = lScale N ^ (-h) := by
    rw [hh, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hH1 : H ≤ 1 := by rw [hHL]; exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hξ : (rangeOf β).xi β N H U = lScale N ^ (-QExp β) * lScale N ^ (-(rangeOf β).thetaE h z) := by
    unfold PathRange.xi; rw [hη, hθ]
  refine ⟨k1, k2, ?_, ?_, ?_⟩
  · -- `L^{θ+1.4} ≤ ℳ`
    unfold PathRange.Mcal PathRange.Pcal
    rw [← hz, ← Real.rpow_add hL0]
    calc lScale N ^ ((rangeOf β).thetaE h z + 1.4) ≤ lScale N ^ ((rangeOf β).eP + -z) :=
          mono _ _ (by linarith)
      _ = lScale N ^ ((rangeOf β).eP + -z) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)
  · -- `2b + Hξ ≤ HU`
    have hHU : lScale N ^ (-(4.77 : ℝ)) ≤ H * U := by
      have hm0 : 0 < min U 1 := lt_min hU0 one_pos
      have e1 : H * min U 1 = lScale N ^ (-(z + (rangeOf β).zOff)) := by
        rw [hHL]
        conv_lhs => rw [← Real.rpow_logb hL0 hL.ne' hm0]
        rw [← Real.rpow_add hL0, ← hrel]; congr 1; ring
      have e2 : lScale N ^ (-(4.77 : ℝ)) ≤ lScale N ^ (-(z + (rangeOf β).zOff)) :=
        mono _ _ (by linarith)
      calc lScale N ^ (-(4.77 : ℝ)) ≤ H * min U 1 := e2.trans e1.ge
        _ ≤ H * U := mul_le_mul_of_nonneg_left (min_le_left _ _) hH0.le
    have hb : (rangeOf β).bsc N ≤ lScale N ^ (-(9.24 : ℝ)) := by
      unfold PathRange.bsc; rw [k5]; exact mono _ _ (by norm_num)
    have hHξ : H * (rangeOf β).xi β N H U ≤ lScale N ^ (-(9.24 : ℝ)) := by
      rw [hξ]
      have e1 : lScale N ^ (-(rangeOf β).thetaE h z) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hL.le (by linarith)
      have e2 : lScale N ^ (-QExp β) ≤ lScale N ^ (-(9.24 : ℝ)) := mono _ _ (by linarith)
      have e3 : 0 ≤ lScale N ^ (-QExp β) := by positivity
      have e4 : 0 ≤ lScale N ^ (-(rangeOf β).thetaE h z) := by positivity
      calc H * (lScale N ^ (-QExp β) * lScale N ^ (-(rangeOf β).thetaE h z))
          ≤ 1 * (lScale N ^ (-QExp β) * 1) :=
            mul_le_mul hH1 (mul_le_mul_of_nonneg_left e1 e3) (by positivity) zero_le_one
        _ ≤ _ := by linarith
    have h3 : 3 * lScale N ^ (-(9.24 : ℝ)) ≤ lScale N ^ (-(4.77 : ℝ)) := by
      have e1 : lScale N ^ (-(4.77 : ℝ)) = lScale N ^ (4.47 : ℝ) * lScale N ^ (-(9.24 : ℝ)) := by
        rw [← Real.rpow_add hL0]; norm_num
      have e2 : (3 : ℝ) ≤ lScale N ^ (4.47 : ℝ) := by
        calc (3 : ℝ) ≤ lScale N := hL3
          _ = lScale N ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ _ := mono _ _ (by norm_num)
      rw [e1]; exact mul_le_mul_of_nonneg_right e2 (by positivity)
    linarith
  · -- `b ≤ N ε`
    have hb1 : (rangeOf β).bsc N ≤ 1 := by
      unfold PathRange.bsc; rw [k5]
      exact Real.rpow_le_one_of_one_le_of_nonpos hL.le (by norm_num)
    have hNε : 1 ≤ (N : ℝ) * cutoffScale β N := by
      unfold cutoffScale
      have : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
        rw [Real.rpow_sub hN0, Real.rpow_one, Real.rpow_neg hN0.le]; ring
      rw [this]
      exact Real.one_le_rpow (by exact_mod_cast (by omega : 1 ≤ N)) (by linarith [hβ.2])
    linarith

/-- **The size of the net is absorbed** (rev3 L1749-1750): for `N` large,
`N (N+1) (2m+1)^{3(m+1)} e^{-M/2} ≤ N^{-(D+2)}` whenever `m ≤ C_n L^θ + 1`, `0 ≤ θ ≤ 4` and
`M ≥ L^{θ+1.4}` (`(m+1) log N ≲ L^{θ + 0.2} ≪ M`). -/
theorem net_arith {Cn D : ℝ} (hCn : 0 ≤ Cn) (hD : 0 < D) :
    ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N → ∀ θ M : ℝ, 0 ≤ θ → θ ≤ 4 → lScale N ^ (θ + 1.4) ≤ M →
      ∀ m : ℕ, (m : ℝ) ≤ Cn * lScale N ^ θ + 1 →
        (N : ℝ) * ((N : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (3 * (m + 1)) * Real.exp (-(M / 2)) ≤
          (N : ℝ) ^ (-(D + 2)) := by
  set X : ℝ := max (420 * (3 * Cn + 11 + D)) (2 * Cn + 3) with hX
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → X ≤ lScale N := by
    have h1 : Filter.Tendsto (fun x : ℝ => x ^ (1 / 42 : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_rpow_atTop (by norm_num)
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 h2
    exact ⟨N₃, fun N hN => hN₃ N hN⟩
  refine ⟨max N₃ 2, ?_⟩
  intro N hN θ M hθ0 hθ4 hM m hm
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hLX := hN₃ N ((le_max_left _ _).trans hN)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hLθ1 : 1 ≤ lScale N ^ θ := Real.one_le_rpow hL.le hθ0
  have hLθ4 : lScale N ^ θ ≤ lScale N ^ (4 : ℝ) := mono _ _ hθ4
  have hX1 : 420 * (3 * Cn + 11 + D) ≤ lScale N := (le_max_left _ _).trans hLX
  have hX2 : 2 * Cn + 3 ≤ lScale N := (le_max_right _ _).trans hLX
  -- `2m + 1 ≤ N`
  have h2m : 2 * (m : ℝ) + 1 ≤ N := by
    have h1 : 2 * (m : ℝ) + 1 ≤ (2 * Cn + 3) * lScale N ^ (4 : ℝ) := by
      have : 1 ≤ lScale N ^ (4 : ℝ) := hLθ1.trans hLθ4
      nlinarith [mul_le_mul_of_nonneg_left hLθ4 hCn]
    have h2 : (2 * Cn + 3) * lScale N ^ (4 : ℝ) ≤ lScale N * lScale N ^ (4 : ℝ) :=
      mul_le_mul_of_nonneg_right hX2 (by positivity)
    have h3 : lScale N * lScale N ^ (4 : ℝ) = lScale N ^ (5 : ℝ) := by
      rw [show (5 : ℝ) = 1 + 4 by norm_num, Real.rpow_add hL0, Real.rpow_one]
    have h4 : lScale N ^ (5 : ℝ) ≤ lScale N ^ (42 : ℝ) := mono _ _ (by norm_num)
    rw [hNL]
    calc 2 * (m : ℝ) + 1 ≤ lScale N * lScale N ^ (4 : ℝ) := h1.trans h2
      _ = lScale N ^ (5 : ℝ) := h3
      _ ≤ _ := h4
  -- `log N ≤ 210 L^{0.2}`
  have hlog : Real.log N ≤ 210 * lScale N ^ (0.2 : ℝ) := by
    have h1 : Real.log N = 42 * Real.log (lScale N) := by
      rw [hNL, Real.log_rpow hL0]
    have h2 := Real.log_le_rpow_div hL0.le (show (0 : ℝ) < 0.2 by norm_num)
    rw [h1]
    have : lScale N ^ (0.2 : ℝ) / 0.2 = 5 * lScale N ^ (0.2 : ℝ) := by ring
    linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg hN1
  -- the exponent count
  have hcount : (3 * (m : ℝ) + 8 + D) * Real.log N ≤ M / 2 := by
    have h1 : 3 * (m : ℝ) + 8 + D ≤ (3 * Cn + 11 + D) * lScale N ^ θ := by
      have : (11 + D) ≤ (11 + D) * lScale N ^ θ := le_mul_of_one_le_right (by linarith) hLθ1
      nlinarith
    have h2 : (3 * (m : ℝ) + 8 + D) * Real.log N ≤
        ((3 * Cn + 11 + D) * lScale N ^ θ) * (210 * lScale N ^ (0.2 : ℝ)) :=
      mul_le_mul h1 hlog hlog0 (by positivity)
    have h3 : lScale N ^ (θ + 1.4) = lScale N ^ θ * lScale N ^ (0.2 : ℝ) * lScale N ^ (1.2 : ℝ) := by
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1; ring
    have h4 : lScale N ≤ lScale N ^ (1.2 : ℝ) := by
      calc lScale N = lScale N ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := mono _ _ (by norm_num)
    have h5 : 0 ≤ lScale N ^ θ * lScale N ^ (0.2 : ℝ) := by positivity
    have h6 : 420 * (3 * Cn + 11 + D) * (lScale N ^ θ * lScale N ^ (0.2 : ℝ)) ≤
        lScale N ^ (θ + 1.4) := by
      rw [h3]; nlinarith [mul_le_mul_of_nonneg_left (hX1.trans h4) h5]
    nlinarith
  -- conclude
  have hA : (N : ℝ) * ((N : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (3 * (m + 1)) ≤
      (N : ℝ) ^ (3 * (m + 1) + 3) := by
    have h1 : (2 * (m : ℝ) + 1) ^ (3 * (m + 1)) ≤ (N : ℝ) ^ (3 * (m + 1)) :=
      pow_le_pow_left₀ (by positivity) h2m _
    have h2 : (N : ℝ) * ((N : ℝ) + 1) ≤ (N : ℝ) ^ 3 := by
      have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
      have : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
      nlinarith
    calc (N : ℝ) * ((N : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (3 * (m + 1))
        ≤ (N : ℝ) ^ 3 * (N : ℝ) ^ (3 * (m + 1)) := mul_le_mul h2 h1 (by positivity) (by positivity)
      _ = (N : ℝ) ^ (3 * (m + 1) + 3) := by rw [← pow_add]; ring_nf
  have hpow : (N : ℝ) ^ (3 * (m + 1) + 3) = Real.exp (((3 * (m + 1) + 3 : ℕ) : ℝ) * Real.log N) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hN0, mul_comm]
  calc (N : ℝ) * ((N : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (3 * (m + 1)) * Real.exp (-(M / 2))
      ≤ (N : ℝ) ^ (3 * (m + 1) + 3) * Real.exp (-(M / 2)) :=
        mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le
    _ = Real.exp (((3 * (m + 1) + 3 : ℕ) : ℝ) * Real.log N + -(M / 2)) := by
        rw [hpow, Real.exp_add]
    _ ≤ Real.exp (Real.log N * -(D + 2)) := by
        refine Real.exp_le_exp.2 ?_
        push_cast
        nlinarith
    _ = (N : ℝ) ^ (-(D + 2)) := by rw [Real.rpow_def_of_pos hN0]

open Classical in
/-- **The net estimate at a fixed start, product law** (rev3 L1720-1750; B.5.7): for i.i.d.
marks `Z ∼ μ^{⊗N}` with `μ ≤ (1 + C_g) g_a dz` (`μ = g_a dz` at a local start, `μ = f_in dz` at
time `0`), at a path scale with `L_J ≤ max(T,1) H`, `a + L_J ≤ T`: the probability that some
centre `i`, some `l ∈ [ε, b]` and some `C_c' η`-Lipschitz path `e` (`e(0) = 0`) have more than
`C₂ (N H U min(U³,1)(l + Hξ)² + ℳ)` labels in the tube `tubeRel` of radius `C_c'(l + Hξ)` is
`≤ N^{-(D+2)} e^{-(C₂ - 1/2) ℳ}`, for every `C₂ ≥ K₀`.  Route: dyadic `l` (`dyadic_cover`),
`tube_fixed_start` with `eq:pathtube` (`hpt`, radius `≤ (C_c' + 4)(l + Hξ) ≤ C_p H U`), the net
size and the union over `i` absorbed by `net_arith`. -/
theorem net_start_bound {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hP : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg)
    (hpt : PathtubeStatement) {Cc₂ D : ℝ} (hCc₂ : 1 ≤ Cc₂) (hD : 0 < D) :
    ∃ K₀ : ℝ, ∃ N₁ : ℕ, ∀ C₂ : ℝ, K₀ ≤ C₂ →
      ∀ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (N : ℕ) (Kε : Pos → Pos),
      PairSol ω T β c C₀ fin f φ N Kε → N₁ ≤ N → ∀ Δ U H a LJ₀ : ℝ,
      IsPathScale (rangeOf β) N T Δ U H a LJ₀ → a ∈ Set.Icc (0 : ℝ) T → ∀ LJ : ℝ, 0 ≤ LJ →
      LJ ≤ max T 1 * H → a + LJ ≤ T → ∀ μ : Measure Phase, IsProbabilityMeasure μ →
      (∀ S, μ S ≤ ENNReal.ofReal (1 + Cg) *
        vlasovMeasure (referenceDensity ϕ Cg W fin φ N) a S) →
        Measure.pi (fun _ : Fin N => μ) {Z | ∃ i : Fin N, ∃ l : ℝ, cutoffScale β N ≤ l ∧
          l ≤ (rangeOf β).bsc N ∧ ∃ e : ℝ → Pos, e 0 = 0 ∧
          (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * etaScale β N * |s - s'|) ∧
          C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
              (rangeOf β).Mcal N H U) <
            (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e (Cc₂ * U)
              (Cc₂ * (l + H * (rangeOf β).xi β N H U)))).card : ℝ)} ≤
        ENNReal.ofReal ((N : ℝ) ^ (-(D + 2)) *
          Real.exp (-((C₂ - 1 / 2) * (rangeOf β).Mcal N H U))) := by
  have hT := hP.T_pos
  have hCg := hP.moll_const.1
  have hω : ω = 1 ∨ ω = -1 := by simpa using hP.ω_mem
  set Cp : ℝ := max (Cc₂ + 4) (max T 1) with hCp
  have hCp1 : 1 ≤ Cp := le_trans (by linarith) (le_max_left _ _)
  have hCcCp : Cc₂ + 4 ≤ Cp := le_max_left _ _
  have hTCp : max T 1 ≤ Cp := le_max_right _ _
  obtain ⟨Cpt, hCpt⟩ := hpt ω T β c C₀ κ χ W n fin ϕ Cg hP Cp hCp1
  set Cq : ℝ := (1 + Cg) * max Cpt 0 * (Cc₂ + 4) ^ 2 with hCq
  have hCq0 : 0 ≤ Cq := by positivity
  obtain ⟨N₁, hN₁⟩ := pathcount_net_exp hP.β_mem
  obtain ⟨N₂, hN₂⟩ := net_arith (Cn := Cc₂ * max T 1) (D := D) (by positivity) hD
  refine ⟨4 * Real.exp 2 * Cq + 1, max (max N₁ N₂) 2, ?_⟩
  intro C₂ hC₂ f φ N Kε hS hN Δ U H a LJ₀ hs ha LJ hLJ0 hLJH hLJT μ hμ hμle
  have hN1 : N₁ ≤ N := (le_max_left _ _ |>.trans (le_max_left _ _)).trans hN
  have hN2' : N₂ ≤ N := (le_max_right _ _ |>.trans (le_max_left _ _)).trans hN
  have hN2 := hS.two_le
  have hC₂0 : 0 ≤ C₂ := le_trans (by positivity) hC₂
  obtain ⟨hH0, hH1, hU0, hηU, -, -, -, -⟩ := slow_path_exp hP.β_mem hN2 hs
  obtain ⟨hθ0, hθ4, hMθ, hbHU, hbNε⟩ := hN₁ N hN1 T Δ U H a LJ₀ hs
  set η := etaScale β N with hη
  set θ := (rangeOf β).theta N H U with hθ
  set ξ := (rangeOf β).xi β N H U with hξ
  set M := (rangeOf β).Mcal N H U with hM
  set b := (rangeOf β).bsc N with hb
  set ε := cutoffScale β N with hε
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hη0 : 0 < η := by
    rw [hη]; unfold etaScale cutoffScale; exact Real.rpow_pos_of_pos (by positivity) _
  have hLθ : 0 < lScale N ^ (-θ) := Real.rpow_pos_of_pos hL0 _
  have hξ0 : 0 < ξ := by
    rw [hξ]; unfold PathRange.xi; rw [← hη, ← hθ]; exact mul_pos hη0 hLθ
  have hε0 : 0 < ε := by rw [hε]; unfold cutoffScale; exact Real.rpow_pos_of_pos hN0 _
  have hM0 : 0 ≤ M := le_trans (Real.rpow_nonneg hL0.le _) hMθ
  have hmin0 : 0 ≤ min (U ^ 3) 1 := le_min (by positivity) zero_le_one
  have hHξ0 : 0 < H * ξ := mul_pos hH0 hξ0
  -- the tube masses (`eq:pathtube`)
  set Ct : ℝ := (1 + Cg) * max Cpt 0 * H * U * min (U ^ 3) 1 with hCt
  have hCt0 : 0 ≤ Ct := by positivity
  have hmass : ∀ z (e : ℝ → Pos), e 0 = 0 → (∀ s s', ‖e s - e s'‖ ≤ (Cc₂ * η) * |s - s'|) →
      ∀ r, 0 < r → r ≤ Cp * H * U →
        μ {z' | (z, z') ∈ tubeRel φ a LJ e (Cc₂ * U) r} ≤ ENNReal.ofReal (Ct * r ^ 2) := by
    intro z e he0 hel r hr hrmax
    have hLJCp : LJ ≤ Cp * H := hLJH.trans (mul_le_mul_of_nonneg_right hTCp hH0.le)
    have hel' : ∀ s s', ‖e s - e s'‖ ≤ Cp * etaScale β N * |s - s'| := fun s s' =>
      (hel s s').trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) hη0.le) (abs_nonneg _))
    have h1 := hCpt f φ N Kε hS a ha H LJ U r hH0 hH1 hLJ0 hLJCp hLJT hηU hr hrmax z e he0 hel'
    have hsub : {z' | (z, z') ∈ tubeRel φ a LJ e (Cc₂ * U) r} ⊆ {z' | phaseDist z z' ≤ Cp * U ∧
        ∃ s ∈ Set.Icc (0 : ℝ) LJ, ‖refPos φ a s z + e s - refPos φ a s z'‖ ≤ r} := by
      rintro z' ⟨hd, hex⟩
      exact ⟨hd.trans (mul_le_mul_of_nonneg_right (by linarith) hU0.le), hex⟩
    refine (hμle _).trans ?_
    refine (mul_le_mul_right ((measure_mono hsub).trans h1) _).trans ?_
    rw [← ENNReal.ofReal_mul (by linarith)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 : Cpt * H * U * min (U ^ 3) 1 * r ^ 2 ≤ max Cpt 0 * H * U * min (U ^ 3) 1 * r ^ 2 := by
      have : 0 ≤ H * U * min (U ^ 3) 1 * r ^ 2 := by positivity
      nlinarith [le_max_left Cpt 0]
    calc (1 + Cg) * (Cpt * H * U * min (U ^ 3) 1 * r ^ 2)
        ≤ (1 + Cg) * (max Cpt 0 * H * U * min (U ^ 3) 1 * r ^ 2) :=
          mul_le_mul_of_nonneg_left h2 (by linarith)
      _ = Ct * r ^ 2 := by rw [hCt]; ring
  -- the dyadic radii
  obtain ⟨ls, hls⟩ : ∃ ls : Finset ℝ,
      ls = ((Finset.range (N + 1)).image (fun k : ℕ => ε * 2 ^ k)).filter (fun l => l ≤ 2 * b) :=
    ⟨_, rfl⟩
  obtain ⟨rad, hrad⟩ : ∃ rad : ℝ → ℝ, rad = fun l => Cc₂ * (l + H * ξ) := ⟨_, rfl⟩
  obtain ⟨thr, hthr⟩ : ∃ thr : ℝ → ℝ,
      thr = fun l => C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 / 4 + M) := ⟨_, rfl⟩
  have hlsP : ∀ l ∈ ls, 0 < l ∧ l ≤ 2 * b := by
    intro l hl
    rw [hls, Finset.mem_filter, Finset.mem_image] at hl
    obtain ⟨⟨k, -, rfl⟩, hk⟩ := hl
    exact ⟨by positivity, hk⟩
  have hradok : ∀ l ∈ ls, 0 < rad l ∧ rad l + 4 * (H * ξ) ≤ Cp * H * U := by
    intro l hl
    obtain ⟨hl0, hl2⟩ := hlsP l hl
    refine ⟨by simp only [hrad]; positivity, ?_⟩
    calc rad l + 4 * (H * ξ) ≤ (Cc₂ + 4) * (l + H * ξ) := by
          have e : (Cc₂ + 4) * (l + H * ξ) = Cc₂ * (l + H * ξ) + 4 * (H * ξ) + 4 * l := by ring
          rw [e, hrad]; linarith
      _ ≤ (Cc₂ + 4) * (H * U) := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith); linarith
      _ ≤ Cp * H * U := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hCcCp (by positivity)
  have hthrok : ∀ l ∈ ls, Real.exp 2 * ((N : ℝ) * (Ct * (rad l + 4 * (H * ξ)) ^ 2)) ≤ thr l := by
    intro l hl
    obtain ⟨hl0, -⟩ := hlsP l hl
    have h1 : (rad l + 4 * (H * ξ)) ^ 2 ≤ (Cc₂ + 4) ^ 2 * (l + H * ξ) ^ 2 := by
      have h0 : 0 ≤ rad l + 4 * (H * ξ) := by simp only [hrad]; positivity
      have : rad l + 4 * (H * ξ) ≤ (Cc₂ + 4) * (l + H * ξ) := by
        have e : (Cc₂ + 4) * (l + H * ξ) = Cc₂ * (l + H * ξ) + 4 * (H * ξ) + 4 * l := by ring
        rw [e, hrad]; linarith
      calc (rad l + 4 * (H * ξ)) ^ 2 ≤ ((Cc₂ + 4) * (l + H * ξ)) ^ 2 := pow_le_pow_left₀ h0 this 2
        _ = _ := by ring
    have hA : 0 ≤ (N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 := by positivity
    have h2 : Real.exp 2 * ((N : ℝ) * (Ct * (rad l + 4 * (H * ξ)) ^ 2)) ≤
        Real.exp 2 * Cq * ((N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2) := by
      have hB : 0 ≤ Real.exp 2 * (N : ℝ) * Ct := by positivity
      calc Real.exp 2 * ((N : ℝ) * (Ct * (rad l + 4 * (H * ξ)) ^ 2))
          = (Real.exp 2 * (N : ℝ) * Ct) * (rad l + 4 * (H * ξ)) ^ 2 := by ring
        _ ≤ (Real.exp 2 * (N : ℝ) * Ct) * ((Cc₂ + 4) ^ 2 * (l + H * ξ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hB
        _ = _ := by rw [hCt, hCq]; ring
    have h3 : Real.exp 2 * Cq * ((N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2) ≤
        C₂ / 4 * ((N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2) :=
      mul_le_mul_of_nonneg_right (by linarith) hA
    simp only [hthr]
    nlinarith [mul_nonneg hC₂0 hM0]
  set m : ℕ := ⌈Cc₂ * η * LJ / (H * ξ)⌉₊ with hm
  have hmle : (m : ℝ) ≤ Cc₂ * max T 1 * lScale N ^ θ + 1 := by
    have hx0 : 0 ≤ Cc₂ * η * LJ / (H * ξ) := by positivity
    have h1 := Nat.ceil_lt_add_one hx0
    have h2 : Cc₂ * η * LJ / (H * ξ) ≤ Cc₂ * max T 1 * lScale N ^ θ := by
      rw [div_le_iff₀ hHξ0]
      have e1 : ξ = η * lScale N ^ (-θ) := by rw [hξ]; unfold PathRange.xi; rw [← hη, ← hθ]
      have e2 : lScale N ^ θ * lScale N ^ (-θ) = 1 := by
        rw [← Real.rpow_add hL0]; simp
      rw [e1]
      calc Cc₂ * η * LJ ≤ Cc₂ * η * (max T 1 * H) :=
            mul_le_mul_of_nonneg_left hLJH (by positivity)
        _ = Cc₂ * max T 1 * (lScale N ^ θ * lScale N ^ (-θ)) * (H * η) := by rw [e2]; ring
        _ = _ := by ring
    rw [hm]; linarith
  have hper : ∀ i : Fin N, Measure.pi (fun _ : Fin N => μ)
      {Z | ∃ l : ℝ, ε ≤ l ∧ l ≤ b ∧ ∃ e : ℝ → Pos, e 0 = 0 ∧
        (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * η * |s - s'|) ∧
        C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 + M) <
          (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e (Cc₂ * U)
            (Cc₂ * (l + H * ξ)))).card : ℝ)} ≤
      ENNReal.ofReal ((2 * (m : ℝ) + 1) ^ (3 * (m + 1)) * (((N : ℝ) + 1) *
        Real.exp (-(C₂ * M)))) := by
    intro i
    refine (measure_mono ?_).trans ((tube_fixed_start hω hS.sol hS.char μ hLJ0
      (lam := Cc₂ * η) (by positivity) hHξ0 hCt0 hmass ls rad thr hradok hthrok i).trans ?_)
    · rintro Z ⟨l, hεl, hlb, e, he0, hel, hlt⟩
      obtain ⟨k, hk1, hk2, hk3⟩ := dyadic_cover hε0 hεl
      have hkN : k + 1 < N + 1 := by
        have h1 : (2 : ℝ) ^ k ≤ N := by
          refine hk1.trans ?_
          rw [div_le_iff₀ hε0]; linarith
        have h2 : 2 ^ k ≤ N := by exact_mod_cast h1
        have h3 : k < N := lt_of_lt_of_le Nat.lt_two_pow_self h2
        exact Nat.succ_lt_succ h3
      refine ⟨ε * 2 ^ (k + 1), ?_, e, he0, hel, ?_⟩
      · rw [hls, Finset.mem_filter, Finset.mem_image]
        exact ⟨⟨k + 1, Finset.mem_range.2 hkN, rfl⟩, by linarith⟩
      · refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hlt ?_)
        · simp only [hthr]
          refine mul_le_mul_of_nonneg_left ?_ hC₂0
          have h1 : (ε * 2 ^ (k + 1) + H * ξ) ^ 2 ≤ 4 * (l + H * ξ) ^ 2 := by
            have h0 : 0 ≤ ε * 2 ^ (k + 1) + H * ξ := by positivity
            have : ε * 2 ^ (k + 1) + H * ξ ≤ 2 * (l + H * ξ) := by linarith
            calc (ε * 2 ^ (k + 1) + H * ξ) ^ 2 ≤ (2 * (l + H * ξ)) ^ 2 :=
                  pow_le_pow_left₀ h0 this 2
              _ = 4 * (l + H * ξ) ^ 2 := by ring
          have hA : 0 ≤ (N : ℝ) * H * U * min (U ^ 3) 1 := by positivity
          have h2 := mul_le_mul_of_nonneg_left h1 hA
          have e1 : (N : ℝ) * H * U * min (U ^ 3) 1 * (ε * 2 ^ (k + 1) + H * ξ) ^ 2 / 4 =
              ((N : ℝ) * H * U * min (U ^ 3) 1) * (ε * 2 ^ (k + 1) + H * ξ) ^ 2 / 4 := rfl
          have e2 : (N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 =
              ((N : ℝ) * H * U * min (U ^ 3) 1) * (4 * (l + H * ξ) ^ 2) / 4 := by ring
          rw [e2]
          have h3 := div_le_div_of_nonneg_right h2 (by norm_num : (0 : ℝ) ≤ 4)
          linarith
        · rw [Nat.cast_le]
          refine Finset.card_le_card fun j hj => ?_
          rw [Finset.mem_filter] at hj ⊢
          obtain ⟨hj1, hd, s, hs, hss⟩ := hj
          refine ⟨hj1, hd, s, hs, hss.trans ?_⟩
          rw [hrad]
          exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    · refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by positivity))
      have hcard : (ls.card : ℝ) ≤ N + 1 := by
        have : ls.card ≤ N + 1 := by
          rw [hls]
          exact (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans (by simp))
        exact_mod_cast this
      calc ∑ l ∈ ls, Real.exp (-thr l) ≤ ∑ _l ∈ ls, Real.exp (-(C₂ * M)) := by
            refine Finset.sum_le_sum fun l _ => Real.exp_le_exp.2 ?_
            have h0 : 0 ≤ (N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 / 4 := by
              positivity
            have : 0 ≤ C₂ * ((N : ℝ) * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 / 4) :=
              mul_nonneg hC₂0 h0
            simp only [hthr]; rw [mul_add]; linarith
        _ = (ls.card : ℝ) * Real.exp (-(C₂ * M)) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ _ := mul_le_mul_of_nonneg_right hcard (by positivity)
  have hunion : {Z : Fin N → Phase | ∃ i : Fin N, ∃ l : ℝ, ε ≤ l ∧ l ≤ b ∧ ∃ e : ℝ → Pos,
      e 0 = 0 ∧ (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * η * |s - s'|) ∧
        C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 + M) <
          (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e (Cc₂ * U)
            (Cc₂ * (l + H * ξ)))).card : ℝ)} =
      ⋃ i : Fin N, {Z | ∃ l : ℝ, ε ≤ l ∧ l ≤ b ∧ ∃ e : ℝ → Pos, e 0 = 0 ∧
        (∀ s s', ‖e s - e s'‖ ≤ Cc₂ * η * |s - s'|) ∧
        C₂ * (N * H * U * min (U ^ 3) 1 * (l + H * ξ) ^ 2 + M) <
          (((Finset.univ.erase i).filter (fun j => (Z i, Z j) ∈ tubeRel φ a LJ e (Cc₂ * U)
            (Cc₂ * (l + H * ξ)))).card : ℝ)} := by
    ext Z; simp only [Set.mem_iUnion, Set.mem_ofPred_eq]
  rw [hunion]
  refine (measure_iUnion_fintype_le _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ _ (fun i _ => hper i)).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul hN0.le]
  refine ENNReal.ofReal_le_ofReal ?_
  have hA := hN₂ N hN2' θ M hθ0 hθ4 hMθ m hmle
  have hsplit : Real.exp (-(C₂ * M)) = Real.exp (-(M / 2)) * Real.exp (-((C₂ - 1 / 2) * M)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit]
  have hE := Real.exp_pos (-((C₂ - 1 / 2) * M))
  calc (N : ℝ) * ((2 * (m : ℝ) + 1) ^ (3 * (m + 1)) * (((N : ℝ) + 1) *
        (Real.exp (-(M / 2)) * Real.exp (-((C₂ - 1 / 2) * M)))))
      = ((N : ℝ) * ((N : ℝ) + 1) * (2 * (m : ℝ) + 1) ^ (3 * (m + 1)) * Real.exp (-(M / 2))) *
          Real.exp (-((C₂ - 1 / 2) * M)) := by ring
    _ ≤ (N : ℝ) ^ (-(D + 2)) * Real.exp (-((C₂ - 1 / 2) * M)) :=
        mul_le_mul_of_nonneg_right hA hE.le

/-! ### Deterministic ingredients of the reduction (`pathcount_det`) -/

/-- `d` is symmetric. -/
theorem pathcount_dist_comm (z z' : Phase) : phaseDist z z' = phaseDist z' z := by
  unfold phaseDist; rw [norm_sub_rev z.1, norm_sub_rev z.2]

/-- Triangle inequality for `d`. -/
theorem pathcount_dist_triangle (z z' z'' : Phase) :
    phaseDist z z'' ≤ phaseDist z z' + phaseDist z' z'' := by
  unfold phaseDist
  have h1 : ‖z.1 - z''.1‖ ≤ ‖z.1 - z'.1‖ + ‖z'.1 - z''.1‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  have h2 : ‖z.2 - z''.2‖ ≤ ‖z.2 - z'.2‖ + ‖z'.2 - z''.2‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
  linarith

/-- `‖z - z'‖ ≤ d(z, z') ≤ 2 ‖z - z'‖` (the product norm is the maximum). -/
theorem pathcount_norm_dist (z z' : Phase) :
    ‖z - z'‖ ≤ phaseDist z z' ∧ phaseDist z z' ≤ 2 * ‖z - z'‖ := by
  rw [Prod.norm_def, phaseDist, Prod.fst_sub, Prod.snd_sub]
  refine ⟨max_le (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)),
    ?_⟩
  have := le_max_left ‖z.1 - z'.1‖ ‖z.2 - z'.2‖
  have := le_max_right ‖z.1 - z'.1‖ ‖z.2 - z'.2‖
  linarith

/-- The flow is `2 Lip`-Lipschitz for `d`. -/
theorem pathcount_flow_dist {φ : ℝ → ℝ → Phase → Phase} {T Lip : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    {s t : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T) (z z' : Phase) :
    phaseDist (φ s t z) (φ s t z') ≤ 2 * Lip * phaseDist z z' := by
  have h1 := (pathcount_norm_dist (φ s t z) (φ s t z')).2
  have h2 := hLip s ⟨by linarith [hs.1], by linarith [hs.2]⟩ t
    ⟨by linarith [ht.1], by linarith [ht.2]⟩ z z'
  have h3 := (pathcount_norm_dist z z').1
  nlinarith

/-- **Stability from a start** (rev3 L1693-1702): up to the stop (`d(Z_j(t), φ_{t,0} Z_j(0)) ≤ C_s η`
on `[0, ts]`), the particles stay within `(1 + 2 Lip) C_s η` of the reference paths started at the
actual marks at `a`: `φ_{t,0} = φ_{t,a} ∘ φ_{a,0}` and the flow is Lipschitz. -/
theorem pathcount_stab {N : ℕ} {φ : ℝ → ℝ → Phase → Phase} {Φ : ℝ → Config N → Config N}
    {Z₀ : Config N} {T Lip c ts a t : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z)
    (hstop : ∀ t ∈ Set.Icc (0 : ℝ) ts, ∀ j, phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) ≤ c)
    (hts : ts ≤ T) (ha : 0 ≤ a) (hat : a ≤ t) (htts : t ≤ ts) (j : Fin N) :
    phaseDist (Φ t Z₀ j) (φ t a (Φ a Z₀ j)) ≤ (1 + 2 * Lip) * c := by
  have h1 := hstop t ⟨by linarith, htts⟩ j
  have h2 := hstop a ⟨ha, by linarith⟩ j
  have hc : φ t 0 (Z₀ j) = φ t a (φ a 0 (Z₀ j)) := (hcomp t a 0 (Z₀ j)).symm
  have h3 := pathcount_flow_dist hLip hLip0 (s := t) (t := a) ⟨by linarith, by linarith⟩
    ⟨ha, by linarith⟩ (φ a 0 (Z₀ j)) (Φ a Z₀ j)
  rw [pathcount_dist_comm (φ a 0 (Z₀ j))] at h3
  calc phaseDist (Φ t Z₀ j) (φ t a (Φ a Z₀ j))
      ≤ phaseDist (Φ t Z₀ j) (φ t 0 (Z₀ j)) + phaseDist (φ t 0 (Z₀ j)) (φ t a (Φ a Z₀ j)) :=
        pathcount_dist_triangle _ _ _
    _ ≤ c + 2 * Lip * c := by
        rw [← hc] at h3
        have := mul_le_mul_of_nonneg_left h2 (by positivity : (0 : ℝ) ≤ 2 * Lip)
        linarith
    _ = (1 + 2 * Lip) * c := by ring

/-- **The error is Lipschitz** (rev3 L1700-1702: `e_j(0) = 0`, `|\dot e_j| ≲ η`): if the actual
phase point stays within `C` of the reference path from the mark at `a` for elapsed times in
`[0, σ]`, then `s ↦ e_j(s)` is `C`-Lipschitz there (its derivative is `\dot e_j`, the velocity
error, mean value theorem). -/
theorem pathcount_errPos_lip {N : ℕ} (pd : PathData N) (hΦ : IsParticleFlow pd.Kε pd.Φ)
    {ω : ℝ} {f : ℝ → Phase → ℝ} (hφ : IsVlasovCharacteristic ω f pd.φ) (Z₀ : Config N)
    (a σ C : ℝ) (j : Fin N)
    (hbd : ∀ s ∈ Set.Icc (0 : ℝ) σ,
      phaseDist (pd.Φ (a + s) Z₀ j) (pd.φ (a + s) a (pd.Φ a Z₀ j)) ≤ C) :
    ∀ s ∈ Set.Icc (0 : ℝ) σ, ∀ s' ∈ Set.Icc (0 : ℝ) σ,
      ‖pd.errPos Z₀ a s j - pd.errPos Z₀ a s' j‖ ≤ C * |s - s'| := by
  intro s hs s' hs'
  have hder : ∀ r ∈ Set.Icc (0 : ℝ) σ, HasDerivWithinAt (fun r => pd.errPos Z₀ a r j)
      ((pd.Φ (a + r) Z₀ j).2 - refVel pd.φ a r (pd.Φ a Z₀ j)) (Set.Icc (0 : ℝ) σ) r := by
    intro r _
    have h1 : HasDerivAt (fun r => pd.Φ (a + r) Z₀)
        (particleField pd.Kε (pd.Φ (a + r) Z₀)) r :=
      (hΦ.deriv Z₀ (a + r)).comp_const_add a r
    have h2 : HasDerivAt (fun r => (pd.Φ (a + r) Z₀ j).1) ((pd.Φ (a + r) Z₀ j).2) r := by
      have h1j := hasDerivAt_pi.1 h1 j
      exact (hasFDerivAt_fst (𝕜 := ℝ) (p := pd.Φ (a + r) Z₀ j)).comp_hasDerivAt r h1j
    have h3 := pathAux_refPos_hasDerivAt hφ a (pd.Φ a Z₀ j) r
    exact (h2.sub h3).hasDerivWithinAt
  have hbd' : ∀ r ∈ Set.Icc (0 : ℝ) σ,
      ‖(pd.Φ (a + r) Z₀ j).2 - refVel pd.φ a r (pd.Φ a Z₀ j)‖ ≤ C := by
    intro r hr
    refine le_trans ?_ (hbd r hr)
    unfold phaseDist refVel
    exact le_add_of_nonneg_left (norm_nonneg _)
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hder hbd' (convex_Icc _ _) hs' hs
  rwa [Real.norm_eq_abs] at this

/-- **Distance of the marks of an encounter** (rev3 L1708-1712): if `Z_i, Z_j` are within `c` of
the reference paths `φ_{t,a} z_i, φ_{t,a} z_j`, then `d(Z_i, Z_j) ≤ 2c + 2 Lip d(z_i, z_j)` and
`d(z_i, z_j) ≤ 2 Lip (2c + d(Z_i, Z_j))` (`φ_{a,t} ∘ φ_{t,a} = id`). -/
theorem pathcount_encounter_dist {φ : ℝ → ℝ → Phase → Phase} {T Lip : ℝ}
    (hLip : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ t ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ z z' : Phase, ‖φ s t z - φ s t z'‖ ≤ Lip * ‖z - z'‖) (hLip0 : 0 ≤ Lip)
    (hcomp : ∀ s t r z, φ s t (φ t r z) = φ s r z) (hself : ∀ t z, φ t t z = z)
    {a t : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) T) (ht : t ∈ Set.Icc (0 : ℝ) T)
    {zi zj Zi Zj : Phase} {c : ℝ} (hi : phaseDist Zi (φ t a zi) ≤ c)
    (hj : phaseDist Zj (φ t a zj) ≤ c) :
    phaseDist Zi Zj ≤ 2 * c + 2 * Lip * phaseDist zi zj ∧
      phaseDist zi zj ≤ 2 * Lip * (2 * c + phaseDist Zi Zj) := by
  have hf := pathcount_flow_dist hLip hLip0 ht ha zi zj
  have hb := pathcount_flow_dist hLip hLip0 ha ht (φ t a zi) (φ t a zj)
  rw [hcomp, hcomp, hself, hself] at hb
  have hj' : phaseDist (φ t a zj) Zj ≤ c := by rw [pathcount_dist_comm]; exact hj
  have hi' : phaseDist (φ t a zi) Zi ≤ c := by rw [pathcount_dist_comm]; exact hi
  have t1a := pathcount_dist_triangle Zi (φ t a zj) Zj
  have t1b := pathcount_dist_triangle Zi (φ t a zi) (φ t a zj)
  have t2a := pathcount_dist_triangle (φ t a zi) Zj (φ t a zj)
  have t2b := pathcount_dist_triangle (φ t a zi) Zi Zj
  have t2 : phaseDist (φ t a zi) (φ t a zj) ≤ phaseDist (φ t a zi) Zi + phaseDist Zi Zj +
      phaseDist Zj (φ t a zj) := by linarith
  refine ⟨by linarith, ?_⟩
  have := mul_le_mul_of_nonneg_left t2 (by positivity : (0 : ℝ) ≤ 2 * Lip)
  nlinarith


/-- Elementary facts on a path scale: `0 ≤ a`, `0 ≤ L_J`, `a + L_J ≤ T` and `L_J ≤ max(T,1) H`. -/
theorem pathcount_scale_basic {r : PathRange} {N : ℕ} {T Δ U H a LJ : ℝ}
    (hs : IsPathScale r N T Δ U H a LJ) (hH : 0 < H) (hΔ : 0 < Δ) (hT : 0 < T) :
    0 ≤ a ∧ 0 ≤ LJ ∧ a + LJ ≤ T ∧ LJ ≤ max T 1 * H := by
  rcases hs with ⟨hH1, ha, hLJ, -, -⟩ | ⟨-, -, -, ⟨q, p, ha, -, -⟩, hLJ0, hLJH, haT⟩
  · subst hH1 ha hLJ
    exact ⟨le_rfl, hT.le, by linarith, by rw [mul_one]; exact le_max_left _ _⟩
  · refine ⟨?_, hLJ0, haT, ?_⟩
    · rw [ha]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hΔ.le) (mul_nonneg (Nat.cast_nonneg _) hH.le)
    · calc LJ ≤ H := hLJH
        _ = 1 * H := (one_mul H).symm
        _ ≤ max T 1 * H := mul_le_mul_of_nonneg_right (le_max_right _ _) hH.le

/-- **Exponents of the deterministic reduction** (rev3 L1739-1750; B.5.12): for `N` large, every
path scale and `l ∈ [ε, b]`: `K η ≤ U` and
`C₁ ℳ log² N + C₂ (N H U min(U³,1)(l + Hξ)² + ℳ) ≤ L^{-δ} N l U H η` (`C₁, C₂` replaced by their
positive parts).  From `ℳ η ≤ L^{-0.007} U H` (`pathcount_M_term_std/ext`),
`N η H² min(U³,1) ξ² ≤ L^{-0.04}` (`pathcount_theta_term_std/ext`), `b ≤ L^{-2} η`
(`b_over_eta`), `N ε η² = 1` (so `U H ≤ N l U H η²`) and `log N ≤ 42000 L^{0.001}`. -/
theorem pathcount_det_exp {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) (C₁ C₂ K : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ T Δ U H a LJ : ℝ, IsPathScale (rangeOf β) N T Δ U H a LJ →
      K * etaScale β N ≤ U ∧ ∀ l : ℝ, cutoffScale β N ≤ l → l ≤ (rangeOf β).bsc N →
        max C₁ 0 * (rangeOf β).Mcal N H U * Real.log N ^ 2 +
          max C₂ 0 * (N * H * U * min (U ^ 3) 1 * (l + H * (rangeOf β).xi β N H U) ^ 2 +
            (rangeOf β).Mcal N H U) ≤
        lScale N ^ (-deltaPath) * N * l * U * H * etaScale β N := by
  have hr : rangeOf β = stdRange ∨ rangeOf β = extRange := by
    unfold rangeOf; split_ifs <;> simp
  have hA₁0 : 0 ≤ max C₁ 0 := le_max_right _ _
  have hA₂0 : 0 ≤ max C₂ 0 := le_max_right _ _
  obtain ⟨X, hXdef⟩ : ∃ X : ℝ, X = 4 * 42000 ^ 2 * max C₁ 0 + 8 * max C₂ 0 + |K| + 1 :=
    ⟨_, rfl⟩
  obtain ⟨N₃, hN₃⟩ : ∃ N₃ : ℕ, ∀ N : ℕ, N₃ ≤ N → X ≤ lScale N ^ (0.001 : ℝ) := by
    have h1 : Filter.Tendsto (fun x : ℝ => (x ^ (1 / 42 : ℝ)) ^ (0.001 : ℝ)) Filter.atTop
        Filter.atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp (tendsto_rpow_atTop (by norm_num))
    have h2 := (h1.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop X
    obtain ⟨N₃, hN₃⟩ := Filter.eventually_atTop.1 h2
    exact ⟨N₃, fun N hN => hN₃ N hN⟩
  refine ⟨max N₃ 2, ?_⟩
  intro N hN T Δ U H a LJ hs
  have hN2 : 2 ≤ N := (le_max_right _ _).trans hN
  have hLX := hN₃ N ((le_max_left _ _).trans hN)
  have hL : 1 < lScale N := one_lt_lScale hN2
  have hL0 : 0 < lScale N := by linarith
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have mono : ∀ x y : ℝ, x ≤ y → lScale N ^ x ≤ lScale N ^ y :=
    fun x y h => Real.rpow_le_rpow_of_exponent_le hL.le h
  have hpos : ∀ x : ℝ, 0 < lScale N ^ x := fun x => Real.rpow_pos_of_pos hL0 x
  obtain ⟨hH0, hU0, h0, h1, z0, z1, -, hrel⟩ := scale_exponents hr hN2 hs
  set h := hExpo N H with hh
  set z := (rangeOf β).zStar N H U with hz
  set u := Real.logb (lScale N) U with hu
  have hUu : U = lScale N ^ u := by rw [hu, Real.rpow_logb hL0 hL.ne' hU0]
  have hHh : H = lScale N ^ (-h) := by
    rw [hh, hExpo, neg_neg, Real.rpow_logb hL0 hL.ne' hH0]
  have hm : h - min u 0 = z + (rangeOf β).zOff := by
    rw [← hrel]
    congr 1
    rcases le_total U 1 with hU1 | hU1
    · rw [min_eq_left hU1, min_eq_left]
      rw [hu, ← Real.logb_one (b := lScale N)]
      exact Real.logb_le_logb_of_le hL hU0 hU1
    · rw [min_eq_right hU1, Real.logb_one, min_eq_right]
      rw [hu, ← Real.logb_one (b := lScale N)]
      exact Real.logb_le_logb_of_le hL one_pos hU1
  have hη : etaScale β N = lScale N ^ (-QExp β) := etaScale_eq β (by omega)
  have hθ : (rangeOf β).theta N H U = (rangeOf β).thetaE h z := PathRange.theta_eq _ _ _ _
  have hξ : (rangeOf β).xi β N H U = lScale N ^ (-QExp β + -(rangeOf β).thetaE h z) := by
    unfold PathRange.xi; rw [hη, hθ, Real.rpow_add hL0]
  have hmin3 : min (U ^ 3) 1 = lScale N ^ (3 * min u 0) := by
    rcases le_total U 1 with hU1 | hU1
    · have hu0 : u ≤ 0 := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL hU0 hU1
      rw [min_eq_left (pow_le_one₀ hU0.le hU1), min_eq_left hu0, hUu, ← Real.rpow_natCast,
        ← Real.rpow_mul hL0.le]
      congr 1; push_cast; ring
    · have hu0 : 0 ≤ u := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL one_pos hU1
      rw [min_eq_right (one_le_pow₀ hU1), min_eq_right hu0, mul_zero, Real.rpow_zero]
  have hmax : max U 1 = lScale N ^ (max u 0) := by
    rcases le_total U 1 with hU1 | hU1
    · have hu0 : u ≤ 0 := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL hU0 hU1
      rw [max_eq_right hU1, max_eq_right hu0]; simp
    · have hu0 : 0 ≤ u := by
        rw [hu, ← Real.logb_one (b := lScale N)]
        exact Real.logb_le_logb_of_le hL one_pos hU1
      rw [max_eq_left hU1, max_eq_left hu0, hUu]
  have hM : (rangeOf β).Mcal N H U = lScale N ^ ((rangeOf β).eP - z + max u 0) := by
    unfold PathRange.Mcal PathRange.Pcal
    rw [hmax, ← Real.rpow_add hL0, ← Real.rpow_add hL0]; congr 1
  have key : (rangeOf β).eP - z + max u 0 - QExp β - u + h ≤ -0.007 ∧
      42 - 3 * QExp β - 2 * h + 3 * min u 0 - 2 * (rangeOf β).thetaE h z ≤ -0.04 ∧
      (rangeOf β).eb + QExp β ≤ -2 ∧ 9.24 ≤ QExp β ∧ (rangeOf β).eSlow ≤ 4.77 := by
    rcases hr with hr | hr
    · have hβ' : β ≤ 67 / 120 := by
        by_contra hb
        have he : rangeOf β = extRange := by simp [rangeOf, hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_std hβ.1 hβ'
      rw [hr] at hm ⊢
      exact ⟨(pathcount_M_term_std q0 hm).1, (pathcount_theta_term_std q0 hm).trans (by norm_num),
        (b_over_eta q1).1, by linarith, by norm_num [stdRange]⟩
    · have hβ' : 67 / 120 < β := by
        by_contra hb
        have he : rangeOf β = stdRange := by simp [rangeOf, not_lt.mp hb]
        rw [hr] at he
        exact absurd (congrArg PathRange.eP he) (by norm_num [stdRange, extRange])
      obtain ⟨q0, q1⟩ := QExp_ext hβ' hβ.2
      rw [hr] at hm ⊢
      exact ⟨(pathcount_M_term_ext q0 hm).1.trans (by norm_num), pathcount_theta_term_ext q0 hm,
        (b_over_eta (by linarith)).2, q0, by norm_num [extRange]⟩
  obtain ⟨k1, k2, k3, k4, k5⟩ := key
  have hp : ∀ (x : ℝ) (n : ℕ), (lScale N ^ x) ^ n = lScale N ^ (x * n) := fun x n => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le]
  have hNL : (N : ℝ) = lScale N ^ (42 : ℝ) := by
    unfold lScale
    rw [← Real.rpow_mul hN0.le]; norm_num
  -- the exponent facts
  have R1 : (rangeOf β).Mcal N H U * etaScale β N ≤ lScale N ^ (-0.007 : ℝ) * (U * H) := by
    rw [hM, hη, hUu, hHh, ← Real.rpow_add hL0, ← Real.rpow_add hL0, ← Real.rpow_add hL0]
    exact mono _ _ (by linarith)
  have R2 : (N : ℝ) * etaScale β N * H ^ 2 * min (U ^ 3) 1 * (rangeOf β).xi β N H U ^ 2 ≤
      lScale N ^ (-0.04 : ℝ) := by
    rw [hNL, hη, hξ, hHh, hmin3]
    simp only [hp, ← Real.rpow_add hL0]
    exact mono _ _ (by push_cast; linarith)
  have R3 : (rangeOf β).bsc N ≤ lScale N ^ (-2 : ℝ) * etaScale β N := by
    unfold PathRange.bsc; rw [hη, ← Real.rpow_add hL0]; exact mono _ _ (by linarith)
  have hε0 : 0 < cutoffScale β N := Real.rpow_pos_of_pos hN0 _
  have hNε : 0 < (N : ℝ) * cutoffScale β N := mul_pos hN0 hε0
  have R4 : (N : ℝ) * cutoffScale β N * etaScale β N ^ 2 = 1 := by
    have e1 : etaScale β N ^ 2 = ((N : ℝ) * cutoffScale β N)⁻¹ := by
      unfold etaScale
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNε.le, ← Real.rpow_neg_one]
      norm_num
    rw [e1, mul_inv_cancel₀ hNε.ne']
  have hlog0 : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  have R5 : Real.log N ≤ 42000 * lScale N ^ (0.001 : ℝ) := by
    have e1 : (N : ℝ) ^ (1 / 42000 : ℝ) = lScale N ^ (0.001 : ℝ) := by
      unfold lScale; rw [← Real.rpow_mul hN0.le]; norm_num
    have h1 := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 42000)
    rw [e1] at h1
    have e2 : lScale N ^ (0.001 : ℝ) / (1 / 42000) = 42000 * lScale N ^ (0.001 : ℝ) := by ring
    linarith
  have hη0 : 0 < etaScale β N := by rw [hη]; exact hpos _
  have hUlow : lScale N ^ (-4.77 : ℝ) ≤ U := by
    rw [hUu]; refine mono _ _ ?_
    have := min_le_left u 0
    linarith
  -- `X` absorbs small powers of `L`
  have G : ∀ p : ℝ, 0.002 ≤ p → lScale N ^ (-p) * X ≤ lScale N ^ (-deltaPath) := by
    intro p hp'
    calc lScale N ^ (-p) * X ≤ lScale N ^ (-p) * lScale N ^ (0.001 : ℝ) :=
          mul_le_mul_of_nonneg_left hLX (hpos _).le
      _ = lScale N ^ (-p + 0.001) := (Real.rpow_add hL0 _ _).symm
      _ ≤ lScale N ^ (-deltaPath) := mono _ _ (by unfold deltaPath; linarith)
  have hKX : |K| ≤ X := by rw [hXdef]; linarith
  have hX1 : 4 * 42000 ^ 2 * max C₁ 0 ≤ X := by rw [hXdef]; linarith [abs_nonneg K]
  have hX2 : 8 * max C₂ 0 ≤ X := by rw [hXdef]; linarith [abs_nonneg K]
  refine ⟨?_, ?_⟩
  · -- `K η ≤ U`
    calc K * etaScale β N ≤ |K| * etaScale β N :=
          mul_le_mul_of_nonneg_right (le_abs_self K) hη0.le
      _ ≤ X * lScale N ^ (-QExp β) := by rw [hη]; exact mul_le_mul_of_nonneg_right hKX (hpos _).le
      _ ≤ lScale N ^ (0.001 : ℝ) * lScale N ^ (-QExp β) :=
          mul_le_mul_of_nonneg_right hLX (hpos _).le
      _ = lScale N ^ (0.001 + -QExp β) := (Real.rpow_add hL0 _ _).symm
      _ ≤ lScale N ^ (-4.77 : ℝ) := mono _ _ (by linarith)
      _ ≤ U := hUlow
  intro l hεl hlb
  -- abbreviations
  obtain ⟨D, hD⟩ : ∃ D, D = lScale N ^ (-deltaPath) := ⟨_, rfl⟩
  obtain ⟨η, hηd⟩ : ∃ η, η = etaScale β N := ⟨_, rfl⟩
  obtain ⟨M, hMd⟩ : ∃ M, M = (rangeOf β).Mcal N H U := ⟨_, rfl⟩
  obtain ⟨ξ, hξd⟩ : ∃ ξ, ξ = (rangeOf β).xi β N H U := ⟨_, rfl⟩
  obtain ⟨m, hmd⟩ : ∃ m, m = min (U ^ 3) 1 := ⟨_, rfl⟩
  rw [← hD, ← hηd, ← hMd, ← hξd, ← hmd]
  rw [← hD] at G
  rw [← hηd] at R1 R3 R4 hη0
  rw [← hMd] at R1
  rw [← hηd, ← hmd, ← hξd] at R2
  have hl0 : 0 < l := hε0.trans_le hεl
  have hD0 : 0 ≤ D := by rw [hD]; exact (hpos _).le
  have hM0 : 0 ≤ M := by rw [hMd, hM]; exact (hpos _).le
  have hξ0 : 0 ≤ ξ := by rw [hξd, hξ]; exact (hpos _).le
  have hm0 : 0 ≤ m := by rw [hmd]; exact le_min (by positivity) zero_le_one
  have hm1 : m ≤ 1 := by rw [hmd]; exact min_le_right _ _
  have hlη : l ≤ lScale N ^ (-2 : ℝ) * η := hlb.trans R3
  have hY : U * H ≤ N * l * U * H * η ^ 2 := by
    have h1 : 1 ≤ (N : ℝ) * l * η ^ 2 := by
      rw [← R4]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεl hN0.le) (sq_nonneg _)
    have h2 : 0 ≤ U * H := mul_nonneg hU0.le hH0.le
    calc U * H = U * H * 1 := (mul_one _).symm
      _ ≤ U * H * (N * l * η ^ 2) := mul_le_mul_of_nonneg_left h1 h2
      _ = N * l * U * H * η ^ 2 := by ring
  have hYP := mul_le_mul_of_nonneg_left hY hD0
  have hUH0 : 0 ≤ U * H := mul_nonneg hU0.le hH0.le
  have hP0 : 0 ≤ (N : ℝ) * l * U * H * η ^ 2 :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hN0.le hl0.le) hU0.le) hH0.le) (sq_nonneg _)
  -- term `C₁ ℳ log² N`
  have F1 : max C₁ 0 * (M * η) * Real.log N ^ 2 ≤ D / 4 * (U * H) := by
    have hlg2 : Real.log N ^ 2 ≤ (42000 * lScale N ^ (0.001 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlog0 R5 2
    have e : lScale N ^ (-0.007 : ℝ) * (lScale N ^ (0.001 : ℝ)) ^ 2 = lScale N ^ (-0.005 : ℝ) := by
      rw [hp, ← Real.rpow_add hL0]; norm_num
    have g := G 0.005 (by norm_num)
    have g' := mul_le_mul_of_nonneg_left hX1 (hpos (-0.005 : ℝ)).le
    have hMη0 : 0 ≤ M * η := mul_nonneg hM0 hη0.le
    calc max C₁ 0 * (M * η) * Real.log N ^ 2
        ≤ max C₁ 0 * (lScale N ^ (-0.007 : ℝ) * (U * H)) *
            (42000 * lScale N ^ (0.001 : ℝ)) ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left R1 hA₁0) hlg2 (sq_nonneg _)
            (mul_nonneg hA₁0 (mul_nonneg (hpos _).le hUH0))
      _ = (max C₁ 0 * 42000 ^ 2 *
            (lScale N ^ (-0.007 : ℝ) * (lScale N ^ (0.001 : ℝ)) ^ 2)) * (U * H) := by ring
      _ = (max C₁ 0 * 42000 ^ 2 * lScale N ^ (-0.005 : ℝ)) * (U * H) := by rw [e]
      _ ≤ D / 4 * (U * H) := by
          refine mul_le_mul_of_nonneg_right ?_ hUH0
          linarith
  -- term `C₂ ℳ`
  have F2 : max C₂ 0 * (M * η) ≤ D / 8 * (U * H) := by
    have g := G 0.007 (by norm_num)
    have g' := mul_le_mul_of_nonneg_left hX2 (hpos (-0.007 : ℝ)).le
    calc max C₂ 0 * (M * η) ≤ max C₂ 0 * (lScale N ^ (-0.007 : ℝ) * (U * H)) :=
          mul_le_mul_of_nonneg_left R1 hA₂0
      _ = (max C₂ 0 * lScale N ^ (-0.007 : ℝ)) * (U * H) := by ring
      _ ≤ D / 8 * (U * H) := by
          refine mul_le_mul_of_nonneg_right ?_ hUH0
          linarith
  -- term `C₂ N H U min(U³,1) (l + Hξ)²`
  have F3 : (l + H * ξ) ^ 2 ≤ 2 * l ^ 2 + 2 * (H * ξ) ^ 2 := by
    nlinarith only [sq_nonneg (l - H * ξ)]
  have hc0 : 0 ≤ max C₂ 0 * N * H * U * m * η :=
    mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA₂0 hN0.le) hH0.le) hU0.le) hm0)
      hη0.le
  have F3' := mul_le_mul_of_nonneg_left F3 hc0
  have F4 : max C₂ 0 * N * H * U * m * η * l ^ 2 ≤ D / 8 * (N * l * U * H * η ^ 2) := by
    have h1 : m * l ≤ lScale N ^ (-2 : ℝ) * η := by
      calc m * l ≤ 1 * l := mul_le_mul_of_nonneg_right hm1 hl0.le
        _ ≤ _ := by rw [one_mul]; exact hlη
    have h2 : 0 ≤ max C₂ 0 * N * H * U * η * l :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hA₂0 hN0.le) hH0.le) hU0.le)
        hη0.le) hl0.le
    have h3 := mul_le_mul_of_nonneg_left h1 h2
    have g := G 2 (by norm_num)
    have g' := mul_le_mul_of_nonneg_left hX2 (hpos (-2 : ℝ)).le
    have h4 : max C₂ 0 * lScale N ^ (-2 : ℝ) ≤ D / 8 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hP0
    calc max C₂ 0 * N * H * U * m * η * l ^ 2 = max C₂ 0 * N * H * U * η * l * (m * l) := by
          ring
      _ ≤ max C₂ 0 * N * H * U * η * l * (lScale N ^ (-2 : ℝ) * η) := h3
      _ = max C₂ 0 * lScale N ^ (-2 : ℝ) * (N * l * U * H * η ^ 2) := by ring
      _ ≤ D / 8 * (N * l * U * H * η ^ 2) := h5
  have F5 : max C₂ 0 * N * H * U * m * η * (H * ξ) ^ 2 ≤ D / 8 * (U * H) := by
    have h1 := mul_le_mul_of_nonneg_left R2 (mul_nonneg hA₂0 hUH0)
    have g := G 0.04 (by norm_num)
    have g' := mul_le_mul_of_nonneg_left hX2 (hpos (-0.04 : ℝ)).le
    have h4 : max C₂ 0 * lScale N ^ (-0.04 : ℝ) ≤ D / 8 := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hUH0
    calc max C₂ 0 * N * H * U * m * η * (H * ξ) ^ 2
        = max C₂ 0 * (U * H) * (N * η * H ^ 2 * m * ξ ^ 2) := by ring
      _ ≤ max C₂ 0 * (U * H) * lScale N ^ (-0.04 : ℝ) := h1
      _ = max C₂ 0 * lScale N ^ (-0.04 : ℝ) * (U * H) := by ring
      _ ≤ D / 8 * (U * H) := h5
  -- the sum
  have hsum : (max C₁ 0 * M * Real.log N ^ 2 +
      max C₂ 0 * (N * H * U * m * (l + H * ξ) ^ 2 + M)) * η ≤
      D * N * l * U * H * η * η := by
    have e1 : (max C₁ 0 * M * Real.log N ^ 2 +
        max C₂ 0 * (N * H * U * m * (l + H * ξ) ^ 2 + M)) * η =
        max C₁ 0 * (M * η) * Real.log N ^ 2 +
          max C₂ 0 * N * H * U * m * η * (l + H * ξ) ^ 2 + max C₂ 0 * (M * η) := by ring
    have e2 : max C₂ 0 * N * H * U * m * η * (2 * l ^ 2 + 2 * (H * ξ) ^ 2) =
        2 * (max C₂ 0 * N * H * U * m * η * l ^ 2) +
          2 * (max C₂ 0 * N * H * U * m * η * (H * ξ) ^ 2) := by ring
    have e3 : D * N * l * U * H * η * η = D * (N * l * U * H * η ^ 2) := by ring
    rw [e1, e3]
    linarith only [F1, F2, F3', F4, F5, hYP, e2, mul_nonneg hD0 hP0]
  exact le_of_mul_le_mul_right hsum hη0

end CoulombCutoff
