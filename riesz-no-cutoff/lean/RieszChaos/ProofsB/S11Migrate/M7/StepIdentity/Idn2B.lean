module

public import RieszChaos.ProofsB.S11Migrate.M7.StepIdentity.Idn2A
public import RieszChaos.Estimates.SignDefsPart2
public import RieszChaos.ProofsB.S4.S4S1First
public import RieszChaos.ProofsB.S4.S4Aux

/-! # Joint `C¹` regularity and boundary values of the background and tested paths (IDN part B, file B)

Induction over the number of updates: every `backgroundPath t k` and `testedPath t start`
is jointly `C¹` in `(σ, r, Z)` once the independent flow is jointly `C¹`, and both vanish
into the initial configuration at offset `r = 0`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S10Corrected

/-- The integrand of one background update (the sum in `backgroundPath`). -/
noncomputable def idnb_rhsB (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (n N : ℕ) (i j : Fin N) (t : ℕ) (k : Fin N) (σ r : ℝ) (Z : Config N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ p' ∈ (predictionIndexSet i j).erase k,
    predictionQ α χ row N (if t + 1 = n then signBPrime row N else signB row N)
      (position (backgroundPath α χ row Φ n σ N i j t k r Z -
        backgroundPath α χ row Φ n σ N i j t p' r Z))
      (velocity (backgroundPath α χ row Φ n σ N i j t k r Z -
        backgroundPath α χ row Φ n σ N i j t p' r Z))

/-- The integrand of one tested update (the sum in `testedPath`). -/
noncomputable def idnb_rhsT (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (Φ : ℝ → ℝ → Phase → Phase)
    (n N : ℕ) (i j start : Fin N) (t : ℕ) (σ r : ℝ) (Z : Config N) : Pos :=
  ((N : ℝ)⁻¹) • ∑ k ∈ predictionIndexSet i j,
    predictionQ α χ row N (signB row N)
      (position (testedPath α χ row Φ n σ N i j start t r Z -
        backgroundPath α χ row Φ n σ N i j n k r Z))
      (velocity (testedPath α χ row Φ n σ N i j start t r Z -
        backgroundPath α χ row Φ n σ N i j n k r Z))

/-- `predictionQ` is `C¹` on phase space for a positive prediction radius. -/
lemma idnb_predictionQ_contDiff {α : ℝ} {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval) :
    ContDiff ℝ 1 (fun q : Phase => predictionQ α χ row N lval q.1 q.2) :=
  (contDiff_predictionQ' hχ row hN hl).of_le (by norm_cast)

lemma idnb_position_contDiff : ContDiff ℝ 1 (fun q : Phase => position q) := contDiff_fst

lemma idnb_velocity_contDiff : ContDiff ℝ 1 (fun q : Phase => velocity q) := contDiff_snd

/-- The `k`-th mark's velocity, as a function of the joint variable. -/
lemma idnb_vel_mark_contDiff {N : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => velocity (p.2.2 k)) :=
  idnb_velocity_contDiff.comp (by fun_prop)

lemma idnb_pos_mark_contDiff {N : ℕ} (k : Fin N) :
    ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N => position (p.2.2 k)) :=
  idnb_position_contDiff.comp (by fun_prop)

/-- Background paths are jointly `C¹` in `(σ, r, Z)`, for all levels and marks. -/
theorem idnb_background_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j : Fin N) :
    ∀ (t : ℕ) (k : Fin N),
      ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
        backgroundPath α χ row Φ n p.1 N i j t k p.2.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    intro k
    have h : (fun p : ℝ × ℝ × Config N => backgroundPath α χ row Φ n p.1 N i j 0 k p.2.1 p.2.2) =
        fun p => independentPath Φ p.1 p.2.1 (p.2.2 k) := rfl
    rw [h]
    exact hΦ.comp (f := fun p : ℝ × ℝ × Config N => ((p.1, p.2.1, p.2.2 k) : ℝ × ℝ × Phase))
      (by fun_prop)
  | succ t ih =>
    intro k
    by_cases hk : k = i ∨ k = j
    · have h : (fun p : ℝ × ℝ × Config N =>
          backgroundPath α χ row Φ n p.1 N i j (t + 1) k p.2.1 p.2.2) =
          fun p => independentPath Φ p.1 p.2.1 (p.2.2 k) := by
        funext p
        simp only [backgroundPath, dif_pos hk]
      rw [h]
      exact hΦ.comp (f := fun p : ℝ × ℝ × Config N => ((p.1, p.2.1, p.2.2 k) : ℝ × ℝ × Phase))
        (by fun_prop)
    · have h : (fun p : ℝ × ℝ × Config N =>
          backgroundPath α χ row Φ n p.1 N i j (t + 1) k p.2.1 p.2.2) =
          fun p => integralUpdate (fun r => idnb_rhsB α χ row Φ n N i j t k p.1 r p.2.2)
            (p.2.2 k) p.2.1 := by
        funext p
        simp only [backgroundPath, dif_neg hk, idnb_rhsB]
      rw [h]
      have hrhs : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
          idnb_rhsB α χ row Φ n N i j t k p.1 p.2.1 p.2.2) := by
        unfold idnb_rhsB
        refine ContDiff.const_smul _ ?_
        refine ContDiff.sum (fun p' _ => ?_)
        have hl : 0 < (if t + 1 = n then signBPrime row N else signB row N) := by
          split_ifs
          · exact signBPrime_pos' row hN
          · exact signB_pos' row hN
        have hQ := idnb_predictionQ_contDiff (α := α) hχ row hN hl
        have hD : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
            backgroundPath α χ row Φ n p.1 N i j t k p.2.1 p.2.2 -
              backgroundPath α χ row Φ n p.1 N i j t p' p.2.1 p.2.2) :=
          (ih k).sub (ih p')
        exact hQ.comp hD
      have hW : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
          ∫ q in (0 : ℝ)..p.2.1, idnb_rhsB α χ row Φ n N i j t k p.1 q p.2.2) :=
        idnb_primitive_contDiff (g := fun σ r Z => idnb_rhsB α χ row Φ n N i j t k σ r Z) hrhs
      have hV : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
          velocity (p.2.2 k) + ∫ q in (0 : ℝ)..p.2.1, idnb_rhsB α χ row Φ n N i j t k p.1 q p.2.2) :=
        (idnb_vel_mark_contDiff k).add hW
      have hP : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
          ∫ r in (0 : ℝ)..p.2.1, (velocity (p.2.2 k) +
            ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row Φ n N i j t k p.1 q p.2.2)) :=
        idnb_primitive_contDiff
          (g := fun σ r Z => velocity (Z k) + ∫ q in (0 : ℝ)..r, idnb_rhsB α χ row Φ n N i j t k σ q Z)
          hV
      unfold integralUpdate
      exact ((idnb_pos_mark_contDiff k).add hP).prodMk ((idnb_vel_mark_contDiff k).add hW)

/-- Tested paths are jointly `C¹` in `(σ, r, Z)`. -/
theorem idnb_testedPath_contDiff {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {Φ : ℝ → ℝ → Phase → Phase}
    (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (hΦ : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => independentPath Φ p.1 p.2.1 p.2.2))
    (n : ℕ) (i j start : Fin N) :
    ∀ t : ℕ, ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
        testedPath α χ row Φ n p.1 N i j start t p.2.1 p.2.2) := by
  intro t
  induction t with
  | zero =>
    have h : (fun p : ℝ × ℝ × Config N => testedPath α χ row Φ n p.1 N i j start 0 p.2.1 p.2.2) =
        fun p => independentPath Φ p.1 p.2.1 (p.2.2 start) := rfl
    rw [h]
    exact hΦ.comp (f := fun p : ℝ × ℝ × Config N => ((p.1, p.2.1, p.2.2 start) : ℝ × ℝ × Phase))
      (by fun_prop)
  | succ t ih =>
    have h : (fun p : ℝ × ℝ × Config N =>
        testedPath α χ row Φ n p.1 N i j start (t + 1) p.2.1 p.2.2) =
        fun p => integralUpdate (fun r => idnb_rhsT α χ row Φ n N i j start t p.1 r p.2.2)
          (p.2.2 start) p.2.1 := rfl
    rw [h]
    have hrhs : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
        idnb_rhsT α χ row Φ n N i j start t p.1 p.2.1 p.2.2) := by
      unfold idnb_rhsT
      refine ContDiff.const_smul _ ?_
      refine ContDiff.sum (fun k _ => ?_)
      have hQ := idnb_predictionQ_contDiff (α := α) hχ row hN (signB_pos' row hN)
      have hD : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
          testedPath α χ row Φ n p.1 N i j start t p.2.1 p.2.2 -
            backgroundPath α χ row Φ n p.1 N i j n k p.2.1 p.2.2) :=
        (ih).sub (idnb_background_contDiff hχ hrow hN hΦ n i j n k)
      exact hQ.comp hD
    have hW : ContDiff ℝ 1 (fun p : ℝ × ℝ × Config N =>
        ∫ q in (0 : ℝ)..p.2.1, idnb_rhsT α χ row Φ n N i j start t p.1 q p.2.2) :=
      idnb_primitive_contDiff (g := fun σ r Z => idnb_rhsT α χ row Φ n N i j start t σ r Z) hrhs
    unfold integralUpdate
    exact ((idnb_pos_mark_contDiff start).add
      (idnb_primitive_contDiff (g := fun σ r Z => velocity (Z start) +
        ∫ q in (0 : ℝ)..r, idnb_rhsT α χ row Φ n N i j start t σ q Z)
        ((idnb_vel_mark_contDiff start).add hW)
        )).prodMk
      ((idnb_vel_mark_contDiff start).add hW)

end RieszChaos.ProofsB.S11Migrate.M7
