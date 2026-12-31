module

public import RieszChaos.ProofsB.CutM1.DerivTrial
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly

/-!
# Polynomial-in-`N` base-time derivative bound for the tested paths

The sequence constants of `DerivTs` are polynomial in `N`; this file makes
that explicit and gives the polynomial form of
`m1_derivWithin_testedPath_bound_trial`, matching the `CutTsDerivativeBound`
shape consumed by the crude `cut_LT` bound.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_PolyBounded_max {A B : ℕ → ℝ} (hA : PolyBounded A) (hB : PolyBounded B) :
    PolyBounded (fun N => max (A N) (B N)) := by
  obtain ⟨CA, KA, hCA0, hAev⟩ := hA
  obtain ⟨CB, KB, hCB0, hBev⟩ := hB
  refine ⟨CA + CB, max KA KB, by positivity, ?_⟩
  filter_upwards [hAev, hBev, eventually_ge_atTop 1] with N hAN hBN hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hKA : (N : ℝ) ^ KA ≤ (N : ℝ) ^ max KA KB :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_left _ _)
  have hKB : (N : ℝ) ^ KB ≤ (N : ℝ) ^ max KA KB :=
    Real.rpow_le_rpow_of_exponent_le hN1 (le_max_right _ _)
  have hpow : 0 ≤ (N : ℝ) ^ max KA KB := Real.rpow_nonneg (Nat.cast_nonneg N) _
  have h1 : |A N| ≤ (CA + CB) * (N : ℝ) ^ max KA KB := by
    calc |A N| ≤ CA * (N : ℝ) ^ KA := hAN
      _ ≤ CA * (N : ℝ) ^ max KA KB := mul_le_mul_of_nonneg_left hKA hCA0
      _ ≤ (CA + CB) * (N : ℝ) ^ max KA KB :=
          mul_le_mul_of_nonneg_right (by linarith) hpow
  have h2 : |B N| ≤ (CA + CB) * (N : ℝ) ^ max KA KB := by
    calc |B N| ≤ CB * (N : ℝ) ^ KB := hBN
      _ ≤ CB * (N : ℝ) ^ max KA KB := mul_le_mul_of_nonneg_left hKB hCB0
      _ ≤ (CA + CB) * (N : ℝ) ^ max KA KB :=
          mul_le_mul_of_nonneg_right (by linarith) hpow
  have hlow1 := (abs_le.mp h1).1
  have hlow2 := (abs_le.mp h2).1
  exact abs_le.mpr ⟨le_trans hlow1 (le_max_left _ _),
    max_le (le_trans (le_abs_self _) h1) (le_trans (le_abs_self _) h2)⟩

lemma m1_PolyBounded_KbgSeq {K0 : ℝ} {Cstep : ℕ → ℝ}
    (hC : PolyBounded Cstep) :
    ∀ t : ℕ, PolyBounded (fun N => KBgSeq K0 (Cstep N) t) := by
  intro t
  induction t with
  | zero =>
    simpa [KBgSeq] using (PolyBounded.const K0 : PolyBounded (fun _ : ℕ => K0))
  | succ t ih =>
    have hmax := m1_PolyBounded_max (PolyBounded.const K0) (hC.mul ih)
    have heq : (fun N => KBgSeq K0 (Cstep N) (t + 1)) =
        fun N => max K0 (Cstep N * KBgSeq K0 (Cstep N) t) := by
      funext N
      simp [KBgSeq]
    rw [heq]
    exact hmax

lemma m1_PolyBounded_KtsSeq {K0 : ℝ} {Cstep B : ℕ → ℝ}
    (hC : PolyBounded Cstep) (hB : PolyBounded B) :
    ∀ t : ℕ, PolyBounded (fun N => KTsSeq K0 (Cstep N) (B N) t) := by
  intro t
  induction t with
  | zero =>
    simpa [KTsSeq] using (PolyBounded.const K0 : PolyBounded (fun _ : ℕ => K0))
  | succ t ih =>
    have hmax := m1_PolyBounded_max (PolyBounded.const K0) (hC.mul (ih.add hB))
    have heq : (fun N => KTsSeq K0 (Cstep N) (B N) (t + 1)) =
        fun N => max K0 (Cstep N * (KTsSeq K0 (Cstep N) (B N) t + B N)) := by
      funext N
      simp [KTsSeq]
    rw [heq]
    exact hmax

/-- Polynomial-in-`N` form of the uniform base-time derivative bound for the
tested paths of an arbitrary trial `D`. -/
theorem m1_derivWithin_testedPath_bound_trial_poly (D : CutTrial) (n : ℕ) :
    ∃ C K : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ (i j : Fin N), i ≠ j → ∀ (start : Fin N) (u : ℝ),
        u ∈ Set.Icc (0 : ℝ) (signH D.row N) → ∀ Z : Config N,
          ∀ s ∈ Set.Icc (0 : ℝ) D.T,
            ‖derivWithin
              (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
              (profileTimeInterval D.T) s‖ ≤
              C * (N : ℝ) ^ K * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
  obtain ⟨hT, hfield, ⟨CE, hCE0, hCEbound⟩, ⟨M, hM0, hM⟩⟩ := profileCore_of_trial D
  let K0 : ℝ := (1 + M) * (1 + CE)
  have hK00 : 0 ≤ K0 := by dsimp [K0]; positivity
  let Cstep : ℕ → ℝ := fun N => 2 * qLipConst D.α D.row D.χ D.hχ N * signH D.row N
  have hCstep_nonneg : ∀ N, 1 ≤ N → 0 ≤ Cstep N := by
    intro N hN
    have hLq := (predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hN).1
    have hH := (signH_pos'' D.row hN).le
    dsimp [Cstep]
    positivity
  have hCstep_poly : PolyBounded Cstep := by
    have hLqpoly : PolyBounded (fun N => qLipConst D.α D.row D.χ D.hχ N) :=
      qLipConst_poly D.α (row := D.row) D.hχ
    refine PolyBounded.of_bound (B := fun N => 2 * qLipConst D.α D.row D.χ D.hχ N)
      (hLqpoly.const_mul 2) ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hLq0 := (predictionQ_lipschitz_lval_const (α := D.α) (χ := D.χ) (row := D.row) D.hα D.hχ D.hrow hN).1
    have hH1 := signH_le_one'' D.row D.hrow hN
    have hnn : 0 ≤ Cstep N := hCstep_nonneg N hN
    rw [abs_of_nonneg hnn, abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hLq0)]
    dsimp [Cstep]
    calc 2 * qLipConst D.α D.row D.χ D.hχ N * signH D.row N
        ≤ 2 * qLipConst D.α D.row D.χ D.hχ N * 1 :=
          mul_le_mul_of_nonneg_left hH1 (by positivity)
      _ = 2 * qLipConst D.α D.row D.χ D.hχ N := by ring
  have hBpoly : PolyBounded (fun N => KBgSeq K0 (Cstep N) n) :=
    m1_PolyBounded_KbgSeq (K0 := K0) hCstep_poly n
  have hTsPoly : PolyBounded
      (fun N => KTsSeq K0 (Cstep N) (KBgSeq K0 (Cstep N) n) n) :=
    m1_PolyBounded_KtsSeq (K0 := K0) (B := fun N => KBgSeq K0 (Cstep N) n)
      hCstep_poly hBpoly n
  obtain ⟨C, K, hC0, hCev⟩ := hTsPoly
  refine ⟨C, K, hC0, ?_⟩
  filter_upwards [hCev, eventually_ge_atTop 2] with N hCN hN2
  have hN : 1 ≤ N := by omega
  intro i j hij start u hu Z s hs
  let H : ℝ := signH D.row N
  have hHpos : 0 < H := signH_pos'' D.row hN
  have hHle : H ≤ 1 := signH_le_one'' D.row D.hrow hN
  have hHlt : H < 1 := signH_lt_one_of_two_le D.row D.hrow hN2
  have hsGap : s ∈ m1Gap D.T H := by
    refine ⟨hs.1, ?_⟩
    have hhalf : (1 - H) / 2 ≥ 0 := by linarith
    dsimp [H]
    linarith [hs.2]
  have hts := m1_deriv_bounds_tested_S (α := D.α) (T := D.T) (f := D.g)
    (Φ := D.flow.Φ) D.hT D.flow.characteristic D.hα D.hχ D.hrow hN hN2 n i j Z
    hCE0 hCEbound hM0 hM hfield
  have hts' := hts start n u hu s hsGap
  have hsP : s ∈ profileTimeInterval D.T := m1Gap_subset_profile hHpos.le hHle hsGap
  have huniqP : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s := by
    have hpos : (0 : ℝ) < D.T + 1 := by linarith
    exact (uniqueDiffOn_Icc (a := (0 : ℝ)) (b := D.T + 1) hpos) s
      ⟨hs.1, by linarith [hs.2]⟩
  have hmem : m1Gap D.T H ∈ 𝓝[profileTimeInterval D.T] s :=
    m1Gap_mem_nhdsWithin D.hT hHpos.le hHlt hs
  have hderP := hts'.1.mono_of_mem_nhdsWithin hmem
  have hderiv_eq : derivWithin
      (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
      (profileTimeInterval D.T) s =
      derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
        (m1Gap D.T H) s := by
    rw [hderP.derivWithin huniqP]
  have hseq_nn : 0 ≤ KTsSeq K0 (Cstep N) (KBgSeq K0 (Cstep N) n) n :=
    KTsSeq_nonneg hK00 (hCstep_nonneg N hN)
      (KBgSeq_nonneg hK00 (hCstep_nonneg N hN) n) n
  have hseq_le : KTsSeq K0 (Cstep N) (KBgSeq K0 (Cstep N) n) n ≤ C * (N : ℝ) ^ K := by
    have h := hCN
    rwa [abs_of_nonneg hseq_nn] at h
  have hsum0 : 0 ≤ 1 + ∑ l : Fin N, ‖velocity (Z l)‖ := by
    have hsum := Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
      (f := fun l : Fin N => ‖velocity (Z l)‖) (fun l _ => norm_nonneg _)
    linarith
  rw [hderiv_eq]
  calc ‖derivWithin
        (fun σ => testedPath D.α D.χ D.row D.flow.Φ n σ N i j start n u Z)
        (m1Gap D.T H) s‖
      ≤ KTsSeq K0 (Cstep N) (KBgSeq K0 (Cstep N) n) n *
          (1 + ∑ l : Fin N, ‖velocity (Z l)‖) := by
        simpa [K0, Cstep, H] using hts'.2
    _ ≤ C * (N : ℝ) ^ K * (1 + ∑ l : Fin N, ‖velocity (Z l)‖) :=
        mul_le_mul_of_nonneg_right hseq_le hsum0

end RieszChaos.ProofsB.CutM1
