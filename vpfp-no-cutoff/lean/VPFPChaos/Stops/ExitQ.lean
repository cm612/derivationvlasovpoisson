module

public import VPFPChaos.Stops.ExitQRow
public import VPFPChaos.Stops.ExitM
public import VPFPChaos.Stops.ExitMass
public import VPFPChaos.Stops.Mesh
public import VPFPChaos.Stops.Reductions

/-! # The matching-row exit estimate `exit_Q`

Statement: blueprint `Stops.lean`, `exit_Q`. Proof idea: `STOPS.md` section X2, as decomposed in
`scratch/audit/ExitQPlan.lean`. The deterministic lemmas (row split, exclusion, greedy count,
pointwise Markov bound, the star integral) are in `Stops/ExitQRow.lean`.

Here: the operator `E` on good configurations (`E_mono_good`, `E_const_mul`, `E_finset_sum`),
the dual bound for `starH` (`exitQ_dual_bound`), the packing of constants, the per-label bound
(`exitQ_label_bound`), the mesh reduction (`exitQ_mesh_sum`, with the time-zero trap handled by
`exitQ_exitMass_zero`) and the arithmetic. -/

@[expose] public section

open VPFPChaos VPFPChaos.Hierarchy VPFPChaos.Dynkin CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

namespace VPFPChaos.Stops

variable {I : Interaction}

/-! ## 1. The operator `E` -/

section Eop

variable (D : ExitData I)

/-- Measurability of the integrand of `E` for a measurable `h`. -/
theorem measurable_Eint_gen (t : ℝ≥0) {h : Config D.N → ℝ≥0∞} (hh : Measurable h) :
    Measurable (fun p : Samp (UH D.N) D.N =>
      if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * h (D.Zr t p) else 0) := by
  have hZt : Measurable (D.Zr t) := (D.hZ.adapted t).mono (filt_le t) le_rfl
  exact Measurable.ite (measurableSet_lt measurable_const D.measurable_z1)
    ((ENNReal.measurable_ofReal.comp (D.measurable_surv t)).mul (hh.comp hZt)) measurable_const

/-- `E` is monotone for functions compared on good configurations. -/
theorem E_mono_good {t : ℝ≥0} {h1 h2 : Config D.N → ℝ≥0∞}
    (h : ∀ z, (∃ B0, Good I.ε I.geom D.N D.M D.A B0 z) → h1 z ≤ h2 z) : D.E t h1 ≤ D.E t h2 := by
  unfold ExitData.E
  refine lintegral_mono fun p => ?_
  split_ifs with ht
  · refine mul_le_mul_of_nonneg_left (h _ ⟨p.1.2, ?_⟩) (zero_le)
    exact good_of_lt_zeta1 D.N I.ε D.A0 D.A D.M I.geom D.Zr p t ht
  · exact le_rfl

/-- Constant factors pass through `E`. -/
theorem E_const_mul {t : ℝ≥0} {c : ℝ≥0∞} (hc : c ≠ ⊤) (h : Config D.N → ℝ≥0∞) :
    D.E t (fun z => c * h z) = c * D.E t h := by
  unfold ExitData.E
  rw [← lintegral_const_mul' c _ hc]
  refine lintegral_congr fun p => ?_
  split_ifs
  · ring
  · simp

/-- Additivity of `E` over finite sums of measurable functions. -/
theorem E_finset_sum {t : ℝ≥0} {J : Type} (s : Finset J) {h : J → Config D.N → ℝ≥0∞}
    (hm : ∀ j ∈ s, Measurable (h j)) :
    D.E t (fun z => ∑ j ∈ s, h j z) = ∑ j ∈ s, D.E t (h j) := by
  unfold ExitData.E
  have hsum : ∀ p : Samp (UH D.N) D.N,
      (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * (∑ j ∈ s, h j (D.Zr t p)) else 0) =
        ∑ j ∈ s, (if (t : ℝ≥0∞) < D.z1 p then ENNReal.ofReal (D.surv t p) * h j (D.Zr t p) else 0) := by
    intro p
    split_ifs
    · rw [Finset.mul_sum]
    · simp
  simp only [hsum]
  rw [lintegral_finsetSum]
  intro j hj
  exact measurable_Eint_gen D t (hm j hj)

/-- `E` of the zero function. -/
theorem E_zero {t : ℝ≥0} : D.E t (fun _ => 0) = 0 := by
  unfold ExitData.E
  simp

end Eop

/-! ## 2. The dual bound for one tuple -/

/-- **Dual bound for `starH`.** For injective `ι`: `E[starH(Z∘ι)] ≤ C0^{(l+1)/256} e^{l0/256} (K a^l)^{255/256}`
under the potential bound on separated configurations (`B = 1`). -/
theorem exitQ_dual_bound (D : ExitData I) (l : ℕ) (ι : Fin (l + 1) → Fin D.N) (hι : Function.Injective ι)
    {t : ℝ≥0} (ht : t ≤ D.T)
    (hpot : ∀ z : Fin (l + 1) → Phase, z ∈ sepSet I.geom D.N (l + 1) →
      -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1) :
    D.E t (fun z => starH I.geom D.N l (fun a => z (ι a))) ≤
      ENNReal.ofReal (D.C0 ^ (l + 1)) ^ (1 / 256 : ℝ) * ENNReal.ofReal (Real.exp (D.l0 * 1 / 256)) *
        (starK D.l0 * starA D.l0 ^ l) ^ (255 / 256 : ℝ) := by
  haveI : NeZero D.N := D.hN
  have hk : 0 < l + 1 := Nat.succ_pos l
  have hl0 : 0 < D.l0 := D.hl0
  rw [E_indicator_Aset D hk ι hι ht (measurable_starH I.geom D.N l) (starH_translate I.geom D.N l)]
  set h : (Fin (l + 1) → Phase) → ℝ≥0∞ :=
    (Aset I.ε I.geom D.N D.A (l + 1)).indicator (starH I.geom D.N l) with hh
  have hmeas : Measurable h := (measurable_starH I.geom D.N l).indicator (measurableSet_Aset _ _ _ _ _)
  have hinv : ∀ a z, h (translate a z) = h z := fun a z => indicator_Aset_translate I.ε I.geom D.N D.A (l + 1)
    (starH_translate I.geom D.N l) a z
  have hS : (sepSet I.geom D.N (l + 1) ∩ Aset I.ε I.geom D.N D.A (l + 1)) ⊆
      Aset I.ε I.geom D.N D.A (l + 1) := Set.inter_subset_right
  have hB : ∀ z ∈ sepSet I.geom D.N (l + 1) ∩ Aset I.ε I.geom D.N D.A (l + 1),
      -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1 :=
    fun z hz => hpot z hz.1
  have hS0 : ∀ z, z ∉ sepSet I.geom D.N (l + 1) ∩ Aset I.ε I.geom D.N D.A (l + 1) → h z = 0 := by
    intro z hz
    by_cases hA : z ∈ Aset I.ε I.geom D.N D.A (l + 1)
    · have hs : z ∉ sepSet I.geom D.N (l + 1) := fun hs => hz ⟨hs, hA⟩
      rw [hh, Set.indicator_of_mem hA]
      unfold starH
      exact Set.indicator_of_notMem hs _
    · rw [hh, Set.indicator_of_notMem hA]
  have hdual := dual_free_bound D hk ι hι ht hmeas hinv
    (sepSet I.geom D.N (l + 1) ∩ Aset I.ε I.geom D.N D.A (l + 1)) hS 1 zero_le_one hB hS0
  refine hdual.trans ?_
  have hint : ∫⁻ z, h z ^ (256 / 255 : ℝ) * ENNReal.ofReal (freeW I.geom D.l0 hk z) ≤
      starK D.l0 * starA D.l0 ^ l := by
    refine le_trans (lintegral_mono fun z => ?_) (starH_integral I.geom D.N l hl0)
    gcongr
    rw [hh]
    unfold Set.indicator
    split_ifs
    · exact le_rfl
    · exact zero_le
  gcongr

/-! ## 3. Packing of the constants -/

/-- Real algebra: `X^{l+1} E k b^l ≤ C1^{l+1}` with `C1 = max(1,X) max(1,Ek) max(1,b)`. -/
theorem pack_real (X E k b : ℝ) (hX : 0 ≤ X) (hE : 0 ≤ E) (hk : 0 ≤ k) (hb : 0 ≤ b) (l : ℕ) :
    X ^ (l + 1) * E * k * b ^ l ≤ (max 1 X * max 1 (E * k) * max 1 b) ^ (l + 1) := by
  set Xm := max 1 X with hXm
  set P := max 1 (E * k) with hP
  set Q := max 1 b with hQ
  have h1X : 1 ≤ Xm := le_max_left _ _
  have h1P : 1 ≤ P := le_max_left _ _
  have h1Q : 1 ≤ Q := le_max_left _ _
  have hXm' : X ≤ Xm := le_max_right _ _
  have hP' : E * k ≤ P := le_max_right _ _
  have hQ' : b ≤ Q := le_max_right _ _
  have hXm0 : 0 ≤ Xm := by linarith
  have hP0 : 0 ≤ P := by linarith
  have hQ0 : 0 ≤ Q := by linarith
  calc X ^ (l + 1) * E * k * b ^ l = X ^ (l + 1) * (E * k) * b ^ l := by ring
    _ ≤ Xm ^ (l + 1) * P * Q ^ l := by
        apply mul_le_mul _ (pow_le_pow_left₀ hb hQ' l) (by positivity) (by positivity)
        exact mul_le_mul (pow_le_pow_left₀ hX hXm' (l + 1)) hP' (by positivity) (by positivity)
    _ = Xm * P * (Xm * Q) ^ l := by ring
    _ ≤ Xm * P * (Xm * P * Q) ^ l := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply pow_le_pow_left₀ (by positivity)
        nlinarith [mul_nonneg (mul_nonneg hXm0 hQ0) (sub_nonneg.2 h1P)]
    _ ≤ (Xm * P * Q) * (Xm * P * Q) ^ l := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        nlinarith [mul_nonneg hXm0 hP0]
    _ = (Xm * P * Q) ^ (l + 1) := by ring

/-- `(x^l)^c = (x^c)^l` for `x ≥ 0`. -/
theorem rpow_pow_comm' (x : ℝ) (hx : 0 ≤ x) (c : ℝ) (l : ℕ) : (x ^ l) ^ c = (x ^ c) ^ l := by
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hx, ← Real.rpow_mul hx]
  congr 1
  ring

/-- **Packing of constants.** -/
theorem exitQ_const_pack (C0 l0 : ℝ) (hC0 : 0 ≤ C0) (K a : ℝ≥0∞) (hK : K < ⊤) (ha : a < ⊤) :
    ∃ C1 : ℝ, 1 ≤ C1 ∧ ∀ l : ℕ, ENNReal.ofReal (C0 ^ (l + 1)) ^ (1 / 256 : ℝ) *
      ENNReal.ofReal (Real.exp (l0 * 1 / 256)) * (K * a ^ l) ^ (255 / 256 : ℝ) ≤ ENNReal.ofReal C1 ^ (l + 1) := by
  set X := C0 ^ (1 / 256 : ℝ) with hXdef
  set E := Real.exp (l0 * 1 / 256) with hEdef
  set Kt := K.toReal with hKt
  set at' := a.toReal with hat
  have hKt0 : 0 ≤ Kt := ENNReal.toReal_nonneg
  have hat0 : 0 ≤ at' := ENNReal.toReal_nonneg
  have hX0 : 0 ≤ X := Real.rpow_nonneg hC0 _
  have hE0 : 0 ≤ E := (Real.exp_pos _).le
  set k := Kt ^ (255 / 256 : ℝ) with hkdef
  set b := at' ^ (255 / 256 : ℝ) with hbdef
  have hk0 : 0 ≤ k := Real.rpow_nonneg hKt0 _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hat0 _
  refine ⟨max 1 X * max 1 (E * k) * max 1 b, ?_, fun l => ?_⟩
  · have h1 : 1 ≤ max 1 X := le_max_left _ _
    have h2 : 1 ≤ max 1 (E * k) := le_max_left _ _
    have h3 : 1 ≤ max 1 b := le_max_left _ _
    have := mul_le_mul h1 h2 zero_le_one (by linarith)
    nlinarith
  · -- rewrite each factor as an ofReal of a real
    have hstep1 : ENNReal.ofReal (C0 ^ (l + 1)) ^ (1 / 256 : ℝ) = ENNReal.ofReal (X ^ (l + 1)) := by
      rw [ENNReal.ofReal_rpow_of_nonneg (pow_nonneg hC0 _) (by norm_num)]
      congr 1
      rw [hXdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul hC0, ← Real.rpow_mul hC0]
      congr 1
      push_cast
      ring
    have hstep2 : (K * a ^ l) ^ (255 / 256 : ℝ) = ENNReal.ofReal (k * b ^ l) := by
      have hK' : K = ENNReal.ofReal Kt := (ENNReal.ofReal_toReal hK.ne).symm
      have ha' : a = ENNReal.ofReal at' := (ENNReal.ofReal_toReal ha.ne).symm
      rw [hK', ha', ← ENNReal.ofReal_pow hat0, ← ENNReal.ofReal_mul hKt0,
        ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hKt0 (pow_nonneg hat0 _)) (by norm_num)]
      congr 1
      rw [hkdef, hbdef, Real.mul_rpow hKt0 (pow_nonneg hat0 _), rpow_pow_comm' at' hat0]
    rw [hstep1, hstep2, ← ENNReal.ofReal_mul (pow_nonneg hX0 _), ← ENNReal.ofReal_mul (by positivity)]
    have hC1nn : 0 ≤ max 1 X * max 1 (E * k) * max 1 b :=
      mul_nonneg (mul_nonneg (zero_le_one.trans (le_max_left _ _)) (zero_le_one.trans (le_max_left _ _)))
        (zero_le_one.trans (le_max_left _ _))
    rw [← ENNReal.ofReal_pow hC1nn]
    apply ENNReal.ofReal_le_ofReal
    have := pack_real X E k b hX0 hE0 hk0 hb0 l
    calc X ^ (l + 1) * E * (k * b ^ l) = X ^ (l + 1) * E * k * b ^ l := by ring
      _ ≤ (max 1 X * max 1 (E * k) * max 1 b) ^ (l + 1) := this

/-! ## 3b. The potential on separated configurations -/

/-- `(L + 2)^2 ≤ 324 N^{1/8}`. -/
theorem log_sq_le_pow (N : ℕ) (hN : 1 ≤ N) : (Lg N + 2) ^ 2 ≤ 324 * (N : ℝ) ^ (1 / 8 : ℝ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  set t : ℝ := (N : ℝ) ^ (1 / 16 : ℝ) with ht
  have ht1 : 1 ≤ t := Real.one_le_rpow hN1 (by norm_num)
  have hlog : Lg N ≤ 16 * t := by
    have h := Real.log_le_rpow_div hN0.le (by norm_num : (0 : ℝ) < 1 / 16)
    rw [← ht] at h
    unfold Lg
    have : t / (1 / 16 : ℝ) = 16 * t := by ring
    linarith
  have hL0 : 0 ≤ Lg N := Real.log_nonneg hN1
  have ht2 : t ^ 2 = (N : ℝ) ^ (1 / 8 : ℝ) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    norm_num
  calc (Lg N + 2) ^ 2 ≤ (18 * t) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    _ = 324 * (N : ℝ) ^ (1 / 8 : ℝ) := by rw [← ht2]; ring

/-- **The potential is `≤ 1` on separated configurations** for `k ≤ L + 2` points and `N` large. -/
theorem exitQ_potential_small : ∃ N0 : ℕ, ∀ (N : ℕ) [NeZero N], N0 ≤ N → ∀ k : ℕ, (k : ℝ) ≤ Lg N + 2 →
    ∀ z : Fin k → Phase, z ∈ sepSet I.geom N k →
      -(2 / (N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1 := by
  obtain ⟨Cg, hCg0, hsep⟩ := potential_separated (I := I)
  set K : ℝ := 324 * (|I.c| + Cg) + 1 with hK
  have hK1 : 1 ≤ K := by
    have := abs_nonneg I.c
    linarith
  refine ⟨⌈K ^ (40 / 9 : ℝ)⌉₊ + 2, fun N _ hN k hk z hz => ?_⟩
  have hN1 : 1 ≤ N := by omega
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNK : K ≤ (N : ℝ) ^ (9 / 40 : ℝ) := by
    have h1 : K ^ (40 / 9 : ℝ) ≤ (N : ℝ) := by
      have h0 := Nat.le_ceil (K ^ (40 / 9 : ℝ))
      have h2 : ((⌈K ^ (40 / 9 : ℝ)⌉₊ : ℕ) : ℝ) ≤ N := by
        exact_mod_cast (show ⌈K ^ (40 / 9 : ℝ)⌉₊ ≤ N by omega)
      linarith
    calc K = (K ^ (40 / 9 : ℝ)) ^ (9 / 40 : ℝ) := by
          rw [← Real.rpow_mul (by linarith)]
          norm_num
      _ ≤ (N : ℝ) ^ (9 / 40 : ℝ) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (by norm_num)
  have hpot := hsep N k z hz
  refine hpot.trans ?_
  -- the potential factor
  have hNR : (N : ℝ) * Rr N = (N : ℝ) ^ (7 / 20 : ℝ) := by
    have h7 : (N : ℝ) ^ (7 / 20 : ℝ) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-(13 / 20 : ℝ)) := by
      rw [← Real.rpow_add hN0]
      norm_num
    rw [h7, Real.rpow_one]
    rfl
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hk2 : (k : ℝ) ^ 2 ≤ 324 * (N : ℝ) ^ (1 / 8 : ℝ) :=
    (pow_le_pow_left₀ hk0 hk 2).trans (log_sq_le_pow N hN1)
  set a : ℝ := (N : ℝ) ^ (-(7 / 20 : ℝ)) with ha
  set b : ℝ := (N : ℝ) ^ (-(1 : ℝ)) with hb
  set p : ℝ := (N : ℝ) ^ (1 / 8 : ℝ) with hp
  set q : ℝ := (N : ℝ) ^ (-(9 / 40 : ℝ)) with hq
  have hp0 : 0 ≤ p := Real.rpow_nonneg hN0.le _
  have ha0 : 0 ≤ a := Real.rpow_nonneg hN0.le _
  have hb0 : 0 ≤ b := Real.rpow_nonneg hN0.le _
  have hq0 : 0 ≤ q := Real.rpow_nonneg hN0.le _
  have hpa : p * a = q := by
    rw [hp, ha, hq, ← Real.rpow_add hN0]
    norm_num
  have hpb : p * b ≤ q := by
    rw [hp, hb, hq, ← Real.rpow_add hN0]
    exact Real.rpow_le_rpow_of_exponent_le hN1r (by norm_num)
  have hqK : K * q ≤ 1 := by
    have hC : (N : ℝ) ^ (-(9 / 40 : ℝ)) * (N : ℝ) ^ (9 / 40 : ℝ) = 1 := by
      rw [← Real.rpow_add hN0]
      norm_num
    rw [hq]
    calc K * (N : ℝ) ^ (-(9 / 40 : ℝ)) ≤ (N : ℝ) ^ (9 / 40 : ℝ) * (N : ℝ) ^ (-(9 / 40 : ℝ)) :=
          mul_le_mul_of_nonneg_right hNK (Real.rpow_nonneg hN0.le _)
      _ = 1 := by rw [mul_comm, hC]
  -- the bound of the potential factor
  have hcR : I.c / ((N : ℝ) * Rr N) = I.c * a := by
    rw [hNR, div_eq_mul_inv, ha, Real.rpow_neg hN0.le]
  have hcN : Cg / (N : ℝ) = Cg * b := by
    rw [hb, Real.rpow_neg_one, div_eq_mul_inv]
  have hX : I.c / ((N : ℝ) * Rr N) + Cg / (N : ℝ) ≤ |I.c| * a + Cg * b := by
    rw [hcR, hcN]
    have h1 : I.c * a ≤ |I.c| * a := mul_le_mul_of_nonneg_right (le_abs_self _) ha0
    linarith
  have hX0 : 0 ≤ |I.c| * a + Cg * b := by
    have := abs_nonneg I.c
    positivity
  calc (k : ℝ) ^ 2 * (I.c / ((N : ℝ) * Rr N) + Cg / (N : ℝ))
      ≤ (k : ℝ) ^ 2 * (|I.c| * a + Cg * b) := mul_le_mul_of_nonneg_left hX (by positivity)
    _ ≤ (324 * p) * (|I.c| * a + Cg * b) := by
        apply mul_le_mul_of_nonneg_right _ hX0
        linarith
    _ = 324 * (|I.c| * q + Cg * (p * b)) := by
        rw [← hpa]
        ring
    _ ≤ 324 * (|I.c| * q + Cg * q) := by
        have := mul_le_mul_of_nonneg_left hpb hCg0
        nlinarith [abs_nonneg I.c]
    _ = 324 * (|I.c| + Cg) * q := by ring
    _ ≤ K * q := by
        apply mul_le_mul_of_nonneg_right _ hq0
        linarith
    _ ≤ 1 := hqK

/-! ## 4. The one-tuple and per-label bounds -/

/-- **One tuple.** For every label map `ι` (injective or not), `E[starH(Z∘ι)] ≤ C1^{l+1}`. -/
theorem exitQ_one_tuple (l0 C0 : ℝ) : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∃ N1 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 →
    N1 ≤ D.N → ∀ {t : ℝ≥0}, t ≤ D.T → ∀ l : ℕ, (l : ℝ) + 1 ≤ Lg D.N + 2 → ∀ ι : Fin (l + 1) → Fin D.N,
      D.E t (fun z => starH I.geom D.N l (fun a => z (ι a))) ≤ ENNReal.ofReal C1 ^ (l + 1) := by
  by_cases hl0 : 0 < l0
  swap
  · exact ⟨1, le_rfl, 0, fun D hl _ _ _ _ _ _ _ => absurd (hl ▸ D.hl0) hl0⟩
  obtain ⟨C1, hC1, hpack⟩ := exitQ_const_pack |C0| l0 (abs_nonneg _) (starK l0) (starA l0)
    (starK_lt_top hl0) (starA_lt_top hl0)
  obtain ⟨N0, hN0⟩ := exitQ_potential_small (I := I)
  refine ⟨C1, hC1, N0, fun D hl hC hN t ht l hl2 ι => ?_⟩
  haveI : NeZero D.N := D.hN
  have hCa : D.C0 = |C0| := by
    rw [hC, abs_of_nonneg]
    have := D.hC0
    rw [hC] at this
    linarith
  by_cases hι : Function.Injective ι
  · have hpot : ∀ z : Fin (l + 1) → Phase, z ∈ sepSet I.geom D.N (l + 1) →
        -(2 / (D.N : ℝ)) * ∑ i, ∑ j, (if i < j then I.g ((z i).1 - (z j).1) else 0) ≤ 1 := by
      intro z hz
      exact hN0 D.N hN (l + 1) (by push_cast; exact hl2) z hz
    refine (exitQ_dual_bound D l ι hι ht hpot).trans ?_
    rw [hCa, hl]
    exact hpack l
  · have hfun : (fun z : Config D.N => starH I.geom D.N l (fun a => z (ι a))) = fun _ => 0 :=
      funext fun z => starH_comp_noninj I.geom D.N l ι hι z
    rw [hfun, E_zero]
    exact zero_le

/-! ## 5. The per-label bound -/

/-- `Q_i` is measurable in the configuration. -/
theorem measurable_Qi_fun (G : Geometry) (N : ℕ) (i : Fin N) :
    Measurable (fun z : Config N => Qi G N z i) := by
  unfold Qi
  exact measurable_const.mul (Finset.measurable_sum _ fun k _ =>
    (Stops.measurable_Qf N).comp (measurable_rdW G i k))

/-- **Per-label bound.** For `A ≥ 32`, `t ≤ T`, `N` large:
`E_t[1_{Q_i ≥ A/4}] ≤ C1 (8 C1/A)^l` with `l = ⌈L⌉`. -/
theorem exitQ_label_bound (l0 C0 : ℝ) : ∃ C1 : ℝ, 1 ≤ C1 ∧ ∃ N1 : ℕ, ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 →
    N1 ≤ D.N → 32 ≤ D.A → ∀ {t : ℝ≥0}, t ≤ D.T → ∀ i : Fin D.N,
      D.E t (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) ≤
        ENNReal.ofReal (C1 * (8 * C1 / D.A) ^ lCeil D.N) := by
  obtain ⟨C1, hC1, N1', hone⟩ := exitQ_one_tuple (I := I) l0 C0
  obtain ⟨Ns, hNs⟩ := exitQ_small_N
  have hC1nn : 0 ≤ C1 := by linarith
  refine ⟨C1, hC1, max N1' Ns, fun D hl hc hN hA32 t ht i => ?_⟩
  obtain ⟨h2, hN14, hη⟩ := hNs D.N ((le_max_right _ _).trans hN)
  haveI : NeZero D.N := D.hN
  have hN1 : N1' ≤ D.N := (le_max_left _ _).trans hN
  have hlb := lCeil_bounds D.N h2
  have hN0 : (0 : ℝ) < D.N := by exact_mod_cast (show 0 < D.N by omega)
  have hA0 : 0 < D.A := by linarith
  have hpt : ∀ z : Config D.N, (∃ B0, Good I.ε I.geom D.N D.M D.A B0 z) →
      (if D.A / 4 ≤ Qi I.geom D.N z i then (1 : ℝ≥0∞) else 0) ≤
        ENNReal.ofReal (((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N) *
          ∑ tup : Fin (lCeil D.N) → Fin D.N,
            starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a)) := by
    intro z hG
    obtain ⟨B0, hG⟩ := hG
    split_ifs with hQ
    · have hm : Matched I.geom D.N z := hG.2.2.2
      exact exitQ_pointwise I.geom D.N z hm i D.A hA32 hQ (lCeil D.N) hN14 hη
    · exact zero_le
  have hE1 := E_mono_good D (t := t) (fun z hG => hpt z hG)
  have hmeas : ∀ tup : Fin (lCeil D.N) → Fin D.N, Measurable (fun z : Config D.N =>
      starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a))) :=
    fun tup => (measurable_starH I.geom D.N _).comp (measurable_pi_iff.2 fun a => measurable_pi_apply _)
  have hE2 := E_const_mul D (t := t) (c := ENNReal.ofReal (((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N))
    ENNReal.ofReal_ne_top (fun z => ∑ tup : Fin (lCeil D.N) → Fin D.N,
      starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a)))
  have hE3 := E_finset_sum D (t := t) (Finset.univ : Finset (Fin (lCeil D.N) → Fin D.N))
    (h := fun tup z => starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a)))
    (fun tup _ => hmeas tup)
  have hE4 : ∀ tup : Fin (lCeil D.N) → Fin D.N, D.E t (fun z =>
      starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a))) ≤
        ENNReal.ofReal C1 ^ (lCeil D.N + 1) := by
    intro tup
    exact hone D hl hc hN1 ht (lCeil D.N) (by linarith [hlb.2]) (Fin.cons i tup)
  have hsumle : ∑ tup : Fin (lCeil D.N) → Fin D.N, D.E t (fun z =>
      starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a))) ≤
      ∑ _tup : Fin (lCeil D.N) → Fin D.N, ENNReal.ofReal C1 ^ (lCeil D.N + 1) :=
    Finset.sum_le_sum fun tup _ => hE4 tup
  have hNl : ((D.N : ℝ)⁻¹) ^ lCeil D.N * (D.N : ℝ) ^ lCeil D.N = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ hN0.ne', one_pow]
  have hreal : ((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N * ((D.N : ℝ) ^ lCeil D.N * C1 ^ (lCeil D.N + 1))
      = C1 * (8 * C1 / D.A) ^ lCeil D.N := by
    have e1 : ((D.A / 8) ^ lCeil D.N)⁻¹ = (8 / D.A) ^ lCeil D.N := by
      rw [← inv_pow, inv_div]
    have e2 : (8 * C1 / D.A) = (8 / D.A) * C1 := by ring
    calc ((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N * ((D.N : ℝ) ^ lCeil D.N * C1 ^ (lCeil D.N + 1))
        = ((D.A / 8) ^ lCeil D.N)⁻¹ * (((D.N : ℝ)⁻¹) ^ lCeil D.N * (D.N : ℝ) ^ lCeil D.N) * C1 ^ (lCeil D.N + 1) := by
          ring
      _ = (8 / D.A) ^ lCeil D.N * C1 ^ (lCeil D.N + 1) := by rw [hNl, mul_one, e1]
      _ = C1 * (8 * C1 / D.A) ^ lCeil D.N := by rw [e2, mul_pow]; ring
  calc D.E t (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0)
      ≤ D.E t (fun z => ENNReal.ofReal (((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N) *
          ∑ tup : Fin (lCeil D.N) → Fin D.N,
            starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a))) := hE1
    _ = ENNReal.ofReal (((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N) * ∑ tup : Fin (lCeil D.N) → Fin D.N,
          D.E t (fun z => starH I.geom D.N (lCeil D.N) (fun a => z ((Fin.cons i tup : Fin (lCeil D.N + 1) → Fin D.N) a))) := by
          rw [hE2, hE3]
    _ ≤ ENNReal.ofReal (((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N) *
          ∑ _tup : Fin (lCeil D.N) → Fin D.N, ENNReal.ofReal C1 ^ (lCeil D.N + 1) :=
          mul_le_mul_of_nonneg_left hsumle (by exact zero_le)
    _ = ENNReal.ofReal (C1 * (8 * C1 / D.A) ^ lCeil D.N) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_pow hC1nn, ← ENNReal.ofReal_natCast, ← hreal]
          have hX0 : 0 ≤ ((D.A / 8) ^ lCeil D.N)⁻¹ * ((D.N : ℝ)⁻¹) ^ lCeil D.N :=
            mul_nonneg (inv_nonneg.2 (pow_nonneg (by linarith) _)) (pow_nonneg (inv_nonneg.2 hN0.le) _)
          rw [← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_mul hX0]
          congr 1
          push_cast
          ring

/-! ## 6. Mesh reduction and arithmetic -/

/-- `(8C1/A)^l ≤ e^{-8l} ≤ e^{-8L} = N^{-8}` for `A ≥ 8 C1 e^8`, `l ≥ L`. -/
theorem exitQ_geom_decay (C1 A : ℝ) (hC1 : 0 < C1) (hA : 8 * C1 * Real.exp 8 ≤ A) (N : ℕ) (hN : 2 ≤ N)
    (l : ℕ) (hl : Lg N ≤ (l : ℝ)) : (8 * C1 / A) ^ l ≤ (N : ℝ) ^ (-(8 : ℝ)) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hApos : 0 < A := lt_of_lt_of_le (by positivity) hA
  have he : Real.exp (-8) * Real.exp 8 = 1 := by
    rw [← Real.exp_add]
    norm_num
  have hx : 8 * C1 / A ≤ Real.exp (-8) := by
    rw [div_le_iff₀ hApos]
    have h1 := mul_le_mul_of_nonneg_left hA (Real.exp_pos (-8)).le
    have h2 : Real.exp (-8) * (8 * C1 * Real.exp 8) = 8 * C1 := by
      calc Real.exp (-8) * (8 * C1 * Real.exp 8) = 8 * C1 * (Real.exp (-8) * Real.exp 8) := by ring
        _ = 8 * C1 := by rw [he, mul_one]
    linarith
  have hx0 : 0 ≤ 8 * C1 / A := by positivity
  calc (8 * C1 / A) ^ l ≤ (Real.exp (-8)) ^ l := pow_le_pow_left₀ hx0 hx l
    _ = Real.exp ((l : ℝ) * -8) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (Lg N * -8) := Real.exp_le_exp.2 (by linarith)
    _ = (N : ℝ) ^ (-(8 : ℝ)) := by
        rw [Real.rpow_def_of_pos hN0]
        unfold Lg
        ring_nf

/-- Mesh times are `≤ T`. -/
theorem mesh_time_le' (T : ℝ≥0) (δ : ℝ) (hδ : 0 < δ) (m : ℕ) (hm : (m : ℝ) ≤ (T : ℝ) / δ) :
    ((m : ℝ) * δ).toNNReal ≤ T := by
  rw [Real.toNNReal_le_iff_le_coe]
  have := mul_le_mul_of_nonneg_right hm hδ.le
  rwa [div_mul_cancel₀ _ hδ.ne'] at this

/-- **Counting and arithmetic.** `(⌊T/δ⌋ + 1) N C1 N^{-8} ≤ C N^{-5}` with `δ = R/(10 M √L)`. -/
theorem exitQ_arith (C1 : ℝ) (hC1 : 1 ≤ C1) (M T0 : ℝ) (hM : 1 ≤ M) (hT0 : 0 ≤ T0) :
    ∃ C : ℝ, ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ T : ℝ, 0 ≤ T → T ≤ T0 →
      ((⌊T / (Rr N / (10 * M * Real.sqrt (Lg N)))⌋₊ : ℝ) + 1) * (N : ℝ) * (C1 * (N : ℝ) ^ (-(8 : ℝ))) ≤
        C * (N : ℝ) ^ (-(5 : ℝ)) := by
  refine ⟨(10 * T0 * M + 1) * 6 * C1, 3, fun N hN T hT hTT0 => ?_⟩
  have hN3 : 3 ≤ N := hN
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hLge : 1 ≤ Lg N := by
    have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN3
    unfold Lg
    exact (Real.le_log_iff_exp_le hN0).2 ((le_of_lt Real.exp_one_lt_three).trans h3)
  have hs1 : 1 ≤ Real.sqrt (Lg N) := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hLge
  have hs6 : Real.sqrt (Lg N) ≤ 6 * (N : ℝ) ^ (11 / 640 : ℝ) := sqrtL_le N (by omega)
  set s := Real.sqrt (Lg N) with hs
  set P : ℝ := (N : ℝ) ^ (13 / 20 : ℝ) with hP
  have hP1 : 1 ≤ P := Real.one_le_rpow hN1 (by norm_num)
  have hRinv : 1 / Rr N = P := by
    unfold Rr
    rw [hP, one_div, ← Real.rpow_neg hN0.le]
    norm_num
  have hM0 : 0 ≤ M := by linarith
  have hT0' : 0 ≤ (10 * M * s) := by
    have : 0 ≤ s := by linarith
    positivity
  have hx : T / (Rr N / (10 * M * s)) = 10 * T * M * s * P := by
    rw [div_div_eq_mul_div, div_eq_mul_one_div (T * (10 * M * s)) (Rr N), hRinv]
    ring
  have hsP : 1 ≤ s * P := by nlinarith
  have hfl : ((⌊T / (Rr N / (10 * M * s))⌋₊ : ℝ) + 1) ≤ (10 * T0 * M + 1) * (6 * (N : ℝ) ^ (11 / 640 : ℝ)) * P := by
    have hx0 : 0 ≤ T / (Rr N / (10 * M * s)) := by rw [hx]; positivity
    have hfloor := Nat.floor_le hx0
    rw [hx] at hfloor hx0
    rw [hx]
    have hTM : T * M ≤ T0 * M := mul_le_mul_of_nonneg_right hTT0 (by linarith)
    have h10 : 10 * T * M * s * P ≤ 10 * T0 * M * s * P := by
      have := mul_le_mul_of_nonneg_right hTM (by positivity : (0 : ℝ) ≤ 10 * s * P)
      nlinarith
    calc ((⌊10 * T * M * s * P⌋₊ : ℝ) + 1) ≤ 10 * T * M * s * P + 1 := by linarith
      _ ≤ 10 * T0 * M * s * P + s * P := by nlinarith
      _ = (10 * T0 * M + 1) * s * P := by ring
      _ ≤ (10 * T0 * M + 1) * (6 * (N : ℝ) ^ (11 / 640 : ℝ)) * P := by
          have h6 : s ≤ 6 * (N : ℝ) ^ (11 / 640 : ℝ) := hs6
          have hTM0 : 0 ≤ 10 * T0 * M + 1 := by nlinarith
          have : (10 * T0 * M + 1) * s ≤ (10 * T0 * M + 1) * (6 * (N : ℝ) ^ (11 / 640 : ℝ)) :=
            mul_le_mul_of_nonneg_left h6 hTM0
          nlinarith
  have hpow : (N : ℝ) ^ (11 / 640 : ℝ) * P * (N : ℝ) * (N : ℝ) ^ (-(8 : ℝ)) ≤ (N : ℝ) ^ (-(5 : ℝ)) := by
    have e : (N : ℝ) ^ (11 / 640 : ℝ) * P * (N : ℝ) * (N : ℝ) ^ (-(8 : ℝ)) =
        (N : ℝ) ^ (11 / 640 + 13 / 20 + 1 - 8 : ℝ) := by
      rw [hP, show (11 / 640 + 13 / 20 + 1 - 8 : ℝ) = 11 / 640 + 13 / 20 + 1 + (-8) by ring,
        Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_add hN0, Real.rpow_one]
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hC0 : 0 ≤ (10 * T0 * M + 1) * 6 * C1 := by
    have : 0 ≤ 10 * T0 * M + 1 := by nlinarith
    nlinarith
  calc ((⌊T / (Rr N / (10 * M * s))⌋₊ : ℝ) + 1) * (N : ℝ) * (C1 * (N : ℝ) ^ (-(8 : ℝ)))
      ≤ ((10 * T0 * M + 1) * (6 * (N : ℝ) ^ (11 / 640 : ℝ)) * P) * (N : ℝ) * (C1 * (N : ℝ) ^ (-(8 : ℝ))) := by
        apply mul_le_mul_of_nonneg_right _ (by nlinarith [Real.rpow_nonneg hN0.le (-(8 : ℝ))])
        exact mul_le_mul_of_nonneg_right hfl hN0.le
    _ = ((10 * T0 * M + 1) * 6 * C1) * ((N : ℝ) ^ (11 / 640 : ℝ) * P * (N : ℝ) * (N : ℝ) ^ (-(8 : ℝ))) := by ring
    _ ≤ ((10 * T0 * M + 1) * 6 * C1) * (N : ℝ) ^ (-(5 : ℝ)) := mul_le_mul_of_nonneg_left hpow hC0

/-- **Zero time (the trap).** `exitMass` already excludes the initial discard `Disc(Zr 0 p)`, and
`Zr 0 p = p.1.1`, so the two exit masses coincide. -/
theorem exitQ_exitMass_zero (D : ExitData I) :
    D.exitMass (fun _ z => BadQ I.geom D.N D.A z) =
      D.exitMass (fun u z => BadQ I.geom D.N D.A z ∧ ¬ Disc I.geom D.N D.A0 u.1) := by
  unfold ExitData.exitMass
  refine lintegral_congr fun p => ?_
  have hs : D.Zr 0 p = p.1.1 := D.hZ.start p
  simp only [hs]
  by_cases h1 : D.z1 p ≤ (D.T : ℝ≥0∞) <;> by_cases h2 : Disc I.geom D.N D.A0 p.1.1 <;> simp [h1, h2]

/-- `Q_i ≥ A` at time zero is impossible on `¬Disc` (since `A0 < A`), so the time-zero set is empty. -/
theorem exitQ_zero_set_empty (D : ExitData I) :
    D.ν {u | BadQ I.geom D.N D.A u.1 ∧ ¬ Disc I.geom D.N D.A0 u.1} = 0 := by
  have hempty : {u : UH D.N | BadQ I.geom D.N D.A u.1 ∧ ¬ Disc I.geom D.N D.A0 u.1} = ∅ := by
    ext u
    constructor
    · rintro ⟨hB, hD⟩
      obtain ⟨i, hi⟩ := hB
      exact absurd (Or.inl ⟨i, by linarith [D.hA]⟩) hD
    · intro h
      exact h.elim
  rw [hempty, measure_empty]

/-- `Q_i` is measurable (for the indicator sets). -/
theorem measurableSet_Qi_ge (G : Geometry) (N : ℕ) (A : ℝ) (i : Fin N) :
    MeasurableSet {z : Config N | A / 4 ≤ Qi G N z i} :=
  measurableSet_le measurable_const (measurable_Qi_fun G N i)

/-- **Reduction to mesh points** (`exitMass_mesh` with `J = Fin N`, `F i z = (A/4 ≤ Q_i)`, `Nn = ∅`,
the time-zero term killed by `exitQ_zero_set_empty`). -/
theorem exitQ_mesh_sum (D : ExitData I) (hN : Classical.choose Qf_move ≤ D.N) (h2 : 2 ≤ D.N) :
    D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤
      ∑ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ i : Fin D.N,
        D.E ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal
          (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) := by
  haveI : NeZero D.N := D.hN
  rw [exitQ_exitMass_zero D]
  set δ : ℝ := Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)) with hδ
  have hδpos : 0 < δ := by
    have hR : 0 < Rr D.N := Rr_pos_aux D.N
    have hM : 0 < D.M := by linarith [D.hM]
    have hL : 0 < Lg D.N := by
      unfold Lg
      exact Real.log_pos (by exact_mod_cast (show 1 < D.N by omega))
    have hs : 0 < Real.sqrt (Lg D.N) := Real.sqrt_pos.2 hL
    rw [hδ]
    exact div_pos hR (by positivity)
  have hEx0 : MeasurableSet {u : UH D.N | BadQ I.geom D.N D.A u.1 ∧ ¬ Disc I.geom D.N D.A0 u.1} := by
    have hset : MeasurableSet {z : Config D.N | BadQ I.geom D.N D.A z ∧ ¬ Disc I.geom D.N D.A0 z} :=
      (measurableSet_BadQ I.geom D.N D.A).inter (measurableSet_Disc I.geom D.N D.A0).compl
    exact measurable_fst hset
  have hF : ∀ j : Fin D.N, MeasurableSet {z : Config D.N | (fun z => D.A / 4 ≤ Qi I.geom D.N z j) z} :=
    fun j => measurableSet_Qi_ge I.geom D.N D.A j
  have hmesh : ∀ᵐ p ∂D.P, p ∉ (∅ : Set (Samp (UH D.N) D.N)) → 0 < D.z1 p → D.z1 p ≤ (D.T : ℝ≥0∞) →
      (fun (u : UH D.N) (z : Config D.N) => BadQ I.geom D.N D.A z ∧ ¬ Disc I.geom D.N D.A0 u.1) p.1
        (D.Zr (D.z1 p).toNNReal p) →
      ∃ m : ℕ, m ≤ ⌊(D.T : ℝ) / δ⌋₊ ∧ (((m : ℝ) * δ).toNNReal : ℝ≥0∞) < D.z1 p ∧
        ∃ j : Fin D.N, (fun z => D.A / 4 ≤ Qi I.geom D.N z j) (D.Zr ((m : ℝ) * δ).toNNReal p) := by
    filter_upwards [exitQ_mesh D hN] with p hp _ hpos hle hbad
    obtain ⟨m, hm, hlt, i, hi⟩ := hp hpos hle hbad.1
    exact ⟨m, Nat.le_floor hm, hlt, i, hi⟩
  have hE := exitMass_mesh D (fun (u : UH D.N) (z : Config D.N) => BadQ I.geom D.N D.A z ∧ ¬ Disc I.geom D.N D.A0 u.1)
    hEx0 (fun (j : Fin D.N) (z : Config D.N) => D.A / 4 ≤ Qi I.geom D.N z j) hF
    (∅ : Set (Samp (UH D.N) D.N)) MeasurableSet.empty δ ⌊(D.T : ℝ) / δ⌋₊ hmesh
  rw [exitQ_zero_set_empty D, measure_empty, zero_add, zero_add] at hE
  exact hE

/-- A double sum of a constant: `∑_{k<n} ∑_{i<m} ofReal x = ofReal (n m x)`. -/
theorem sum_sum_ofReal_const (n m : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    ∑ _k ∈ Finset.range n, ∑ _i : Fin m, ENNReal.ofReal x = ENNReal.ofReal ((n : ℝ) * (m : ℝ) * x) := by
  simp only [Finset.sum_const, Finset.card_range, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.ofReal_mul (mul_nonneg (Nat.cast_nonneg n) (Nat.cast_nonneg m)),
    ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast, mul_assoc]

/-- **`exit_Q`** (blueprint `Stops.lean`). -/
theorem exit_Q (l0 C0 : ℝ) : ∃ A1 : ℝ, ∀ M : ℝ, 1 ≤ M → ∀ T0 : ℝ≥0, ∃ C : ℝ, ∃ N0 : ℕ,
    ∀ D : ExitData I, D.l0 = l0 → D.C0 = C0 → D.M = M → D.T ≤ T0 → A1 ≤ D.A → N0 ≤ D.N →
      D.exitMass (fun _ z => BadQ I.geom D.N D.A z) ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by
  obtain ⟨C1, hC1, N1, hlab⟩ := exitQ_label_bound (I := I) l0 C0
  refine ⟨max 32 (8 * C1 * Real.exp 8), fun M hM T0 => ?_⟩
  obtain ⟨C, Na, harith⟩ := exitQ_arith C1 hC1 M (T0 : ℝ) hM T0.coe_nonneg
  obtain ⟨Ns, hNs⟩ := exitQ_small_N
  refine ⟨C, max (max N1 Na) (max Ns (Classical.choose Qf_move)), fun D hl hc hMD hT hA hN => ?_⟩
  have hN1 : N1 ≤ D.N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNa : Na ≤ D.N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNs' : Ns ≤ D.N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNc : Classical.choose Qf_move ≤ D.N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  have h2 : 2 ≤ D.N := (hNs D.N hNs').1
  have hA32 : 32 ≤ D.A := (le_max_left _ _).trans hA
  have hAC : 8 * C1 * Real.exp 8 ≤ D.A := (le_max_right _ _).trans hA
  have hC1pos : 0 < C1 := by linarith
  have hdecay : ∀ l : ℕ, Lg D.N ≤ (l : ℝ) → (8 * C1 / D.A) ^ l ≤ (D.N : ℝ) ^ (-(8 : ℝ)) :=
    fun l hl => exitQ_geom_decay C1 D.A hC1pos hAC D.N h2 l hl
  have hT' : (D.T : ℝ) ≤ (T0 : ℝ) := NNReal.coe_le_coe.2 hT
  have hh := harith D.N hNa (D.T : ℝ) D.T.coe_nonneg hT'
  rw [← hMD] at hh
  have hδpos : 0 < Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)) := by
    have hR : 0 < Rr D.N := Rr_pos_aux D.N
    have hM0 : 0 < D.M := by linarith [D.hM]
    have hL : 0 < Lg D.N := by
      unfold Lg
      exact Real.log_pos (by exact_mod_cast (show 1 < D.N by omega))
    exact div_pos hR (by have := Real.sqrt_pos.2 hL; positivity)
  have hsum := exitQ_mesh_sum D hNc h2
  have hlc := lCeil_bounds D.N h2
  have hC1nn : 0 ≤ C1 := by linarith
  have h8A : 0 ≤ 8 * C1 / D.A := div_nonneg (by linarith) (by linarith)
  have hnn : (0 : ℝ) ≤ C1 * (8 * C1 / D.A) ^ lCeil D.N :=
    mul_nonneg (by linarith) (pow_nonneg h8A _)
  have hmt : ∀ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1),
      ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal ≤ D.T := by
    intro m hm
    apply mesh_time_le' D.T _ hδpos m
    exact (Nat.cast_le.2 (Nat.lt_succ_iff.1 (Finset.mem_range.1 hm))).trans
      (Nat.floor_le (div_nonneg D.T.coe_nonneg hδpos.le))
  calc D.exitMass (fun _ z => BadQ I.geom D.N D.A z)
      ≤ ∑ m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ i : Fin D.N,
          D.E ((m : ℝ) * (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))).toNNReal
            (fun z => if D.A / 4 ≤ Qi I.geom D.N z i then 1 else 0) := hsum
    _ ≤ ∑ _m ∈ Finset.range (⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1), ∑ _i : Fin D.N,
          ENNReal.ofReal (C1 * (8 * C1 / D.A) ^ lCeil D.N) :=
        Finset.sum_le_sum fun m hm => Finset.sum_le_sum fun i _ =>
          hlab D hl hc hN1 hA32 (hmt m hm) i
    _ = ENNReal.ofReal (((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
          (C1 * (8 * C1 / D.A) ^ lCeil D.N)) :=
        sum_sum_ofReal_const _ _ _ hnn
    _ ≤ ENNReal.ofReal (C * (D.N : ℝ) ^ (-(5 : ℝ))) := by
        apply ENNReal.ofReal_le_ofReal
        have hdec := hdecay (lCeil D.N) hlc.1
        have hn0 : (0 : ℝ) ≤ ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) :=
          mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        have hmul : ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
            (C1 * (8 * C1 / D.A) ^ lCeil D.N) ≤
            ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1 : ℕ) : ℝ) * (D.N : ℝ) *
              (C1 * (D.N : ℝ) ^ (-(8 : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdec hC1nn) hn0
        have hcast : ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ + 1 : ℕ) : ℝ) =
            ((⌊D.T / (Rr D.N / (10 * D.M * Real.sqrt (Lg D.N)))⌋₊ : ℝ) + 1) := by
          push_cast
          ring
        rw [hcast] at hmul ⊢
        linarith [hh]

end VPFPChaos.Stops

end
