module

public import ChaosF.Section3.Proofs.SparseSum6
public import ChaosF.Section3.Proofs.SparseCells2
public import ChaosF.Section3.Proofs.SparseNum2

/-! # Part F, Section 3: the high part of the sparse sum, first part (cases (a) and (b)) -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Sparse MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The high part of the sparse sum at radius `R`: the pairs with `K_ij ≤ R` and `K_ij < u_ij`, integrand `F/K`. -/
noncomputable def shHigh (ζ : ℝ → ℝ) (P : Params) (A : Finset (Fin N)) (entry : Fin N → ℝ) (γ : ℝ → Config N)
    (tf R : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ pairLevel P A entry γ t i j ≤ R ∧
      pairLevel P A entry γ t i j < relSize P.H (γ t i) (γ t j)),
    pairF ζ P.ε (γ t) i j / pairLevel P A entry γ t i j

/-- Force bound for a pair at distance at least `ρ`: `F ≤ 8 q/ρ²`. -/
lemma sh_far (ζ : ℝ → ℝ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (Z : Config N) (i j : Fin N)
    {ρ : ℝ} (hρ : 0 < ρ) (hr : ρ ≤ ‖(Z i).1 - (Z j).1‖) :
    pairF ζ ε Z i j ≤ 8 * charge N / ρ ^ 2 := by
  unfold pairF
  have h1 := coreForce_le_softened_proof ζ hζ hε ((Z i).1 - (Z j).1)
  have h2 : ρ ^ 2 ≤ (ε + ‖(Z i).1 - (Z j).1‖) ^ 2 := by
    have : ρ ≤ ε + ‖(Z i).1 - (Z j).1‖ := by linarith
    exact pow_le_pow_left₀ hρ.le this 2
  have hc := st_charge_nonneg N
  have hpos : 0 < (ε + ‖(Z i).1 - (Z j).1‖) ^ 2 :=
    pow_pos (by linarith [norm_nonneg ((Z i).1 - (Z j).1)]) 2
  have h3 : 8 / (ε + ‖(Z i).1 - (Z j).1‖) ^ 2 ≤ 8 / ρ ^ 2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) h2
  calc charge N * ‖coreForce ζ ε ((Z i).1 - (Z j).1)‖ ≤ charge N * (8 / ρ ^ 2) :=
        mul_le_mul_of_nonneg_left (h1.trans h3) hc
    _ = 8 * charge N / ρ ^ 2 := by ring

/-- Pointwise split of one high pair (real form): `F/K` is at most the far bound `32 q/(H² W_r³)` when
`H W_r/2 ≤ |Δx|`, at most `F x/(W_r R_0)` when `R_0 ≤ x`, and otherwise stays itself. -/
lemma sh_real_split (Wr H R0 K x d F c : ℝ) (hWr : 0 < Wr) (hH : 0 < H) (hR0 : 0 < R0)
    (hF : 0 ≤ F) (hc : 0 ≤ c) (hx : 0 ≤ x) (hK : Wr ≤ K)
    (hfar : ∀ ρ : ℝ, 0 < ρ → ρ ≤ d → F ≤ 8 * c / ρ ^ 2) :
    F / K ≤ (if H * Wr / 2 ≤ d then 32 * c / (H ^ 2 * Wr ^ 3) else 0) +
      (if R0 ≤ x then F * x / (Wr * R0) else 0) +
      (if ¬ (H * Wr / 2 ≤ d) ∧ x < R0 then F / K else 0) := by
  have hK0 : 0 < K := lt_of_lt_of_le hWr hK
  have hFK : F / K ≤ F / Wr := div_le_div_of_nonneg_left hF hWr hK
  have hbn : 0 ≤ F * x / (Wr * R0) := div_nonneg (mul_nonneg hF hx) (mul_pos hWr hR0).le
  have hHW : 0 < H * Wr / 2 := by have := mul_pos hH hWr; linarith
  by_cases ha : H * Wr / 2 ≤ d
  · have h1 : F ≤ 8 * c / (H * Wr / 2) ^ 2 := hfar _ hHW ha
    have h3 : F / Wr ≤ 8 * c / (H * Wr / 2) ^ 2 / Wr := div_le_div_of_nonneg_right h1 hWr.le
    have h4 : 8 * c / (H * Wr / 2) ^ 2 / Wr = 32 * c / (H ^ 2 * Wr ^ 3) := by
      field_simp
      ring
    rw [if_pos ha, if_neg (show ¬ (¬ (H * Wr / 2 ≤ d) ∧ x < R0) from fun h => h.1 ha)]
    split_ifs
    · linarith
    · linarith
  · rcases lt_or_ge x R0 with hxR | hxR
    · rw [if_neg ha, if_neg (not_le.2 hxR), if_pos ⟨ha, hxR⟩]
      linarith
    · rw [if_neg ha, if_pos hxR, if_neg (fun h => (not_le.2 h.2) hxR)]
      have h5 : F / Wr ≤ F * x / (Wr * R0) := by
        rw [div_le_div_iff₀ hWr (mul_pos hWr hR0)]
        have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hxR hF) hWr.le
        nlinarith [this]
      linarith

/-- An indicator of a closed condition on a continuous function is integrable on `Icc a b`. -/
lemma sh_ite_int {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) (Q : ℝ → Prop) [DecidablePred Q]
    (hQ : IsClosed (Icc a b ∩ {t | Q t})) :
    IntegrableOn (fun t => if Q t then g t else 0) (Icc a b) := by
  have hI : IntegrableOn g (Icc a b) := hg.integrableOn_Icc
  have h1 := hI.indicator hQ.measurableSet
  refine h1.congr_fun (fun t ht => ?_) measurableSet_Icc
  by_cases h : Q t <;> simp [Set.indicator, h, ht]

/-- The set `{t ∈ Icc a b | p ∧ ρ ≤ g t}` is closed when `g` is continuous on `Icc a b`. -/
lemma sh_closed_ge {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Icc a b)) (ρ : ℝ) (p : Prop) :
    IsClosed (Icc a b ∩ {t | p ∧ ρ ≤ g t}) := by
  by_cases hp : p
  · have := hg.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Ici (a := ρ))
    convert this using 1
    ext t
    simp [hp]
  · have h : {t | p ∧ ρ ≤ g t} = ∅ := by
      ext t
      simp [hp]
    rw [h, Set.inter_empty]
    exact isClosed_empty

/-- The far-pair indicator sum of case (a) is integrable. -/
lemma sh_Ua_int {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A 0 tf γ f) (ρ c0 : ℝ) :
    IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A,
      if i < j ∧ ρ ≤ ‖(γ t i).1 - (γ t j).1‖ then c0 else 0) (Icc 0 tf) := by
  refine integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj => ?_
  have hc : ContinuousOn (fun t => ‖(γ t i).1 - (γ t j).1‖) (Icc 0 tf) :=
    ((sci_pos hsys hi).1.sub (sci_pos hsys hj).1).norm
  exact sh_ite_int (g := fun _ => c0) continuousOn_const (fun t => i < j ∧ ρ ≤ ‖(γ t i).1 - (γ t j).1‖)
    (sh_closed_ge hc ρ (i < j))

/-- Case (a), integrated: the far pairs contribute at most `64 k N^{-ν}`. -/
lemma sh_a_bound {ζ : ℝ → ℝ} {ε : ℝ} {A : Finset (Fin N)} {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos}
    (hsys : IsSystem ζ ε A 0 tf γ f) (H Wr k c Nnu : ℝ) (hH : 0 < H) (hWr : 0 < Wr) (hc : 0 ≤ c)
    (hk : 0 ≤ k) (hcard : (A.card : ℝ) ≤ k) (hsp : k * c / (H * Wr ^ 3) ≤ Nnu)
    (h0 : 0 ≤ tf) (htf : tf ≤ 2 * H) :
    ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ H * Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖ then 32 * c / (H ^ 2 * Wr ^ 3) else 0) ≤
      64 * k * Nnu := by
  set c0 := 32 * c / (H ^ 2 * Wr ^ 3) with hc0def
  have hc0 : 0 ≤ c0 := div_nonneg (mul_nonneg (by norm_num) hc) (mul_pos (pow_pos hH 2) (pow_pos hWr 3)).le
  have hpt : ∀ t : ℝ, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ H * Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖ then c0 else 0) ≤
      (A.card : ℝ) * ((A.card : ℝ) * c0) := by
    intro t
    calc _ ≤ ∑ i ∈ A, ∑ j ∈ A, c0 :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by split_ifs <;> linarith
      _ = _ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hint : IntervalIntegrable (fun t => ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ H * Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖ then c0 else 0)) volume 0 tf := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le h0]
    exact sh_Ua_int hsys _ c0
  have h1 : ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ H * Wr / 2 ≤ ‖(γ t i).1 - (γ t j).1‖ then c0 else 0) ≤
      ∫ t in (0 : ℝ)..tf, (A.card : ℝ) * ((A.card : ℝ) * c0) :=
    intervalIntegral.integral_mono_on h0 hint intervalIntegrable_const fun t _ => hpt t
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at h1
  have hcard0 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  have h2 : tf * ((A.card : ℝ) * ((A.card : ℝ) * c0)) ≤ (2 * H) * (k * (k * c0)) := by
    have hA2 : (A.card : ℝ) * (A.card : ℝ) ≤ k * k := mul_le_mul hcard hcard hcard0 hk
    have : (A.card : ℝ) * ((A.card : ℝ) * c0) ≤ k * (k * c0) := by
      have := mul_le_mul_of_nonneg_right hA2 hc0
      nlinarith [this]
    exact mul_le_mul htf this (mul_nonneg hcard0 (mul_nonneg hcard0 hc0)) (by linarith)
  have h3 : (2 * H) * (k * (k * c0)) = 64 * k * (k * c / (H * Wr ^ 3)) := by
    rw [hc0def]
    field_simp
    ring
  have h4 : 64 * k * (k * c / (H * Wr ^ 3)) ≤ 64 * k * Nnu :=
    mul_le_mul_of_nonneg_left hsp (by positivity)
  linarith

/-- `W_r ≤ W ≤ R_0`: `R_1 = N^ν W ≥ W` and `R_1 ≤ R_0` (from `W_R0`). -/
lemma sh_W_le_R0 (P : Params) (N : ℕ) (hN : 2 ≤ N) {c C₁ : ℝ} {m : ℕ} (hc : 0 ≤ c) (hν : 0 ≤ P.ν)
    (hA : P.Admissible N c C₁ m) : P.W ≤ P.R0 N := by
  have hW := hA.pos.2.2.2.2.2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  have hA1 : (N : ℝ) ^ P.ν ≤ (N : ℝ) ^ (2 * P.ν) :=
    Real.rpow_le_rpow_of_exponent_le hNr (by linarith)
  have hc1 : (N : ℝ) ^ (-c) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hNr (by linarith)
  have hNc : 0 < (N : ℝ) ^ (-c) := Real.rpow_pos_of_pos hN0 _
  have hWR := hA.W_R0
  have hR0nn : 0 ≤ P.R0 N := by
    by_contra hneg
    push Not at hneg
    have h1 : (N : ℝ) ^ (-c) * P.R0 N < 0 := mul_neg_of_pos_of_neg hNc hneg
    have h2 : 0 ≤ (N : ℝ) ^ (2 * P.ν) * P.W := mul_nonneg (Real.rpow_nonneg hN0.le _) hW.le
    linarith
  have hone : (1 : ℝ) ≤ (N : ℝ) ^ P.ν := Real.one_le_rpow hNr hν
  calc P.W ≤ (N : ℝ) ^ P.ν * P.W := le_mul_of_one_le_left hW.le hone
    _ ≤ (N : ℝ) ^ (2 * P.ν) * P.W := mul_le_mul_of_nonneg_right hA1 hW.le
    _ ≤ (N : ℝ) ^ (-c) * P.R0 N := hWR
    _ ≤ P.R0 N := mul_le_of_le_one_left hR0nn hc1

/-- Case (b), integrated: the pairs with `R_0 ≤ |Δv|` are bounded by `(W_r R_0)^{-1}` times the fast integral. -/
lemma sh_b_int {ζ : ℝ → ℝ} (hζ : ContinuousOn ζ (Ici 0)) {ε : ℝ} (hε : 0 < ε) {A : Finset (Fin N)}
    {tf : ℝ} {γ : ℝ → Config N} {f : ℝ → Fin N → Pos} (hsys : IsSystem ζ ε A 0 tf γ f)
    (h0 : 0 ≤ tf) (Wr W R0 : ℝ) (hWR : W ≤ R0) (hR0 : 0 < R0) (hWr : 0 < Wr) :
    IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (Wr * R0)
        else 0)) (Icc 0 tf) ∧
    ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (Wr * R0)
        else 0) ≤
    (1 / (Wr * R0)) * ∫ t in (0 : ℝ)..tf, ∑ i ∈ A, ∑ j ∈ A.filter (fun j => i < j ∧ W ≤ ‖(γ t i).2 - (γ t j).2‖),
      pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ := by
  have hFx : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖)
      (Icc 0 tf) := fun i hi j hj =>
    (sci_pairF hζ hε hsys hi hj).mul ((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm
  have hcv : ∀ i ∈ A, ∀ j ∈ A, ContinuousOn (fun t => ‖(γ t i).2 - (γ t j).2‖) (Icc 0 tf) :=
    fun i hi j hj => ((sci_pos hsys hi).2.sub (sci_pos hsys hj).2).norm
  have hIW : IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ W ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ else 0))
      (Icc 0 tf) :=
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      sh_ite_int (hFx i hi j hj) (fun t => i < j ∧ W ≤ ‖(γ t i).2 - (γ t j).2‖)
        (sh_closed_ge (hcv i hi j hj) W (i < j))
  have hIb : IntegrableOn (fun t => ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (Wr * R0)
        else 0)) (Icc 0 tf) :=
    integrable_finsetSum _ fun i hi => integrable_finsetSum _ fun j hj =>
      sh_ite_int ((hFx i hi j hj).div_const (Wr * R0)) (fun t => i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖)
        (sh_closed_ge (hcv i hi j hj) R0 (i < j))
  refine ⟨hIb, ?_⟩
  have hpos : 0 ≤ 1 / (Wr * R0) := (one_div_pos.2 (mul_pos hWr hR0)).le
  have hpw : ∀ t : ℝ, ∑ i ∈ A, ∑ j ∈ A,
      (if i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ / (Wr * R0)
        else 0) ≤
      (1 / (Wr * R0)) * ∑ i ∈ A, ∑ j ∈ A,
        (if i < j ∧ W ≤ ‖(γ t i).2 - (γ t j).2‖ then pairF ζ ε (γ t) i j * ‖(γ t i).2 - (γ t j).2‖ else 0) := by
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj => ?_
    by_cases h : i < j ∧ R0 ≤ ‖(γ t i).2 - (γ t j).2‖
    · have hW' : i < j ∧ W ≤ ‖(γ t i).2 - (γ t j).2‖ := ⟨h.1, hWR.trans h.2⟩
      rw [if_pos h, if_pos hW']
      exact le_of_eq (by ring)
    · rw [if_neg h]
      have hF : 0 ≤ pairF ζ ε (γ t) i j := mul_nonneg (st_charge_nonneg N) (norm_nonneg _)
      have hx := norm_nonneg ((γ t i).2 - (γ t j).2)
      split_ifs
      · exact mul_nonneg hpos (mul_nonneg hF hx)
      · simp
  have hint := intervalIntegral.integral_mono_on h0
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h0).2 hIb)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le h0).2 hIW |>.const_mul (1 / (Wr * R0)))
    (fun t _ => hpw t)
  rw [intervalIntegral.integral_const_mul] at hint
  simp only [Finset.sum_filter]
  exact hint

end ChaosF.Proofs
