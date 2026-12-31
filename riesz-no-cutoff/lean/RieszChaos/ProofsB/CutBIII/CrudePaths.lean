module

public import RieszChaos.ProofsB.CutBIII.Defs
public import RieszChaos.ProofsB.S11.GoodComplement.Crude7
public import RieszChaos.ProofsB.S11.GoodComplement.CrudePoly
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase

/-!
# Elementary size bounds for tested paths and predicted paths
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.CutBIII

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma japaneseBracket_le_one_add (z : Phase) :
    japaneseBracket z ≤ 1 + ‖position z‖ + ‖velocity z‖ := by
  have hsq : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
    unfold japaneseBracket
    exact Real.sq_sqrt (add_nonneg zero_le_one (phaseNormSq_nonneg z))
  have hjb0 : 0 ≤ japaneseBracket z := by
    linarith [RieszChaos.Proofs.pr_jb_one_le z]
  have hrhs0 : 0 ≤ 1 + ‖position z‖ + ‖velocity z‖ := by positivity
  have hle : japaneseBracket z ^ 2 ≤ (1 + ‖position z‖ + ‖velocity z‖) ^ 2 := by
    rw [hsq]
    unfold phaseNormSq
    have hp : position z = z.1 := rfl
    have hv : velocity z = z.2 := rfl
    rw [hp, hv]
    nlinarith [norm_nonneg z.1, norm_nonneg z.2, sq_nonneg ‖z.1‖, sq_nonneg ‖z.2‖]
  nlinarith

lemma japaneseBracket_le_two_mul_phaseNorm_add_one (z : Phase) :
    japaneseBracket z ≤ 2 * (1 + ‖position z‖ + ‖velocity z‖) := by
  have h := japaneseBracket_le_one_add z
  have hA : 0 ≤ 1 + ‖position z‖ + ‖velocity z‖ := by positivity
  linarith

/-- Position bound for a tested path at stage `t`. -/
lemma norm_position_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N))
    (Z : Config N) :
    ‖position (testedPath α χ row Φ n s N i j start t r Z)‖ ≤
      ‖position (Z start)‖ +
        r * (‖velocity (Z start)‖ +
          max (profileFieldBound hbase) (qValBound α hα hχ row N)) := by
  classical
  let CE : ℝ := profileFieldBound hbase
  let Qb : ℝ := qValBound α hα hχ row N
  let Cmax : ℝ := max CE Qb
  have hCmax0 : 0 ≤ Cmax := le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
  have hCEle : CE ≤ Cmax := le_max_left _ _
  have hQble : Qb ≤ Cmax := le_max_right _ _
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  have hr0 : 0 ≤ r := hr.1
  have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
  induction t generalizing r with
  | zero =>
    have hpos := independentPath_position_eq_integral hΦ hs hbase.hT.le hr0 hr1 (Z start)
    have hvel := norm_velocity_independentPath_le (α := α) (T := T)
      hα hbase hΦ hs hr0 hr1 (Z start)
    have hint_bound : ‖∫ q in (0 : ℝ)..r,
          velocity (independentPath Φ s q (Z start))‖ ≤
        r * (‖velocity (Z start)‖ + CE) := by
      have hcont : ContinuousOn (fun q : ℝ => velocity (independentPath Φ s q (Z start)))
          (Set.Icc (0 : ℝ) r) := by
        have hpath := continuousOn_independentPath hΦ hs hbase.hT.le hr1 (Z start)
        exact (continuous_snd : Continuous (fun p : Phase => velocity p)).comp_continuousOn hpath
      have hbound : ∀ q ∈ Set.Icc (0 : ℝ) r,
          ‖velocity (independentPath Φ s q (Z start))‖ ≤ ‖velocity (Z start)‖ + CE := by
        intro q hq
        have hq1 : q ≤ 1 := le_trans hq.2 hr1
        exact norm_velocity_independentPath_le (α := α) (T := T)
          hα hbase hΦ hs hq.1 hq1 (Z start)
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := r) (C := ‖velocity (Z start)‖ + CE)
        (f := fun q => velocity (independentPath Φ s q (Z start)))
        (fun q hq => by
          have hq' : q ∈ Set.Ioc (0 : ℝ) r := by simpa [Set.uIoc_of_le hr0] using hq
          exact hbound q ⟨hq'.1.le, hq'.2⟩)
      rw [sub_zero, abs_of_nonneg hr0] at h
      simpa [mul_comm] using h
    have hmain : ‖position (independentPath Φ s r (Z start))‖ ≤
        ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + CE) := by
      rw [hpos]
      refine (norm_add_le _ _).trans (add_le_add le_rfl hint_bound)
    calc ‖position (testedPath α χ row Φ n s N i j start 0 r Z)‖
        = ‖position (independentPath Φ s r (Z start))‖ := by simp [testedPath]
      _ ≤ ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + CE) := hmain
      _ ≤ ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + Cmax) := by
          gcongr
  | succ t ih =>
    have hrepr : position (testedPath α χ row Φ n s N i j start (t + 1) r Z) =
        position (Z start) +
          ∫ q in (0 : ℝ)..r, (velocity (Z start) +
            ∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p) := by
      simp [testedPath, testedRhs, integralUpdate, position]
    have hrhs : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖testedRhs α χ row Φ n s N i j start t Z q‖ ≤ Qb := by
      intro q hq
      exact norm_testedRhs_le (α := α) (χ := χ) (row := row) hα hχ hrow
        (hN := hN) (i := i) (j := j) (start := start) (t := t) (Z := Z)
        (n := n) (s := s) (q := q) ⟨hq.1, le_trans hq.2 hr.2⟩
    have hinner : ∀ q ∈ Set.Icc (0 : ℝ) r,
        ‖velocity (Z start) +
            ∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p‖ ≤
          ‖velocity (Z start)‖ + Qb := by
      intro q hq
      have hq0 : 0 ≤ q := hq.1
      have hq1 : q ≤ 1 := le_trans hq.2 hr1
      have hint : ‖∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p‖ ≤
          Qb * q := by
        have h := intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := q) (C := Qb)
          (f := fun p => testedRhs α χ row Φ n s N i j start t Z p)
          (fun p hp => hrhs p (by
            have hp' : p ∈ Set.Ioc (0 : ℝ) q := by simpa [Set.uIoc_of_le hq0] using hp
            exact ⟨hp'.1.le, le_trans hp'.2 hq.2⟩))
        rw [sub_zero, abs_of_nonneg hq0] at h
        exact h
      have hint' : ‖∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p‖ ≤ Qb := by
        calc _ ≤ Qb * q := hint
          _ ≤ Qb * 1 := mul_le_mul_of_nonneg_left hq1 hQb0
          _ = Qb := by ring
      calc ‖velocity (Z start) +
            ∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p‖
          ≤ ‖velocity (Z start)‖ +
              ‖∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p‖ :=
            norm_add_le _ _
        _ ≤ ‖velocity (Z start)‖ + Qb := add_le_add le_rfl hint'
    have hint_bound : ‖∫ q in (0 : ℝ)..r, (velocity (Z start) +
          ∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p)‖ ≤
        r * (‖velocity (Z start)‖ + Qb) := by
      have h := intervalIntegral.norm_integral_le_of_norm_le_const
        (a := (0 : ℝ)) (b := r) (C := ‖velocity (Z start)‖ + Qb)
        (f := fun q => velocity (Z start) +
          ∫ p in (0 : ℝ)..q, testedRhs α χ row Φ n s N i j start t Z p)
        (fun q hq => by
          have hq' : q ∈ Set.Ioc (0 : ℝ) r := by simpa [Set.uIoc_of_le hr0] using hq
          exact hinner q ⟨hq'.1.le, hq'.2⟩)
      rw [sub_zero, abs_of_nonneg hr0] at h
      simpa [mul_comm] using h
    have hmain : ‖position (testedPath α χ row Φ n s N i j start (t + 1) r Z)‖ ≤
        ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + Qb) := by
      rw [hrepr]
      refine (norm_add_le _ _).trans (add_le_add le_rfl hint_bound)
    calc ‖position (testedPath α χ row Φ n s N i j start (t + 1) r Z)‖
        ≤ ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + Qb) := hmain
      _ ≤ ‖position (Z start)‖ + r * (‖velocity (Z start)‖ + Cmax) := by
          gcongr


/-- Japanese-bracket bound for a tested path in terms of the starting mark. -/
lemma japaneseBracket_testedPath_le
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {Φ : ℝ → ℝ → Phase → Phase}
    (hbase : BaseProfile α T f) (hΦ : IsVlasovCharacteristicFamily α T f Φ)
    {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) (n : ℕ) (i j : Fin N)
    (start : Fin N) (t : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (signH row N))
    (Z : Config N) :
    japaneseBracket (testedPath α χ row Φ n s N i j start t r Z) ≤
      5 * (1 + max (profileFieldBound hbase) (qValBound α hα hχ row N)) *
        japaneseBracket (Z start) := by
  let CE : ℝ := profileFieldBound hbase
  let Qb : ℝ := qValBound α hα hχ row N
  let Cmax : ℝ := max CE Qb
  have hQb0 : 0 ≤ Qb := qValBound_nonneg α hα hχ row N
  have hCmax0 : 0 ≤ Cmax := le_trans (profileFieldBound_nonneg hbase) (le_max_left _ _)
  have hQble : Qb ≤ Cmax := le_max_right _ _
  have hr1 : r ≤ 1 := le_trans hr.2 (signH_le_one'' row hrow hN)
  have hvel := norm_velocity_testedPath_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) hα hχ hrow hbase hΦ hN hs n i j start t r hr Z
  have hpos := norm_position_testedPath_le (α := α) (T := T) (f := f) (χ := χ)
    (row := row) hα hχ hrow hbase hΦ hN hs n i j start t hr Z
  have hvel' : ‖velocity (testedPath α χ row Φ n s N i j start t r Z)‖ ≤
      ‖velocity (Z start)‖ + Cmax := by
    simpa [Cmax, CE, Qb] using hvel
  have hrle1 : r ≤ 1 := hr1
  have hpos' : ‖position (testedPath α χ row Φ n s N i j start t r Z)‖ ≤
      ‖position (Z start)‖ + (‖velocity (Z start)‖ + Cmax) := by
    refine hpos.trans ?_
    have hr0 : 0 ≤ r := hr.1
    have hvr0 : 0 ≤ ‖velocity (Z start)‖ + Cmax := by positivity
    have : r * (‖velocity (Z start)‖ + Cmax) ≤
        1 * (‖velocity (Z start)‖ + Cmax) :=
      mul_le_mul_of_nonneg_right hrle1 hvr0
    linarith
  have hjb := japaneseBracket_le_one_add (testedPath α χ row Φ n s N i j start t r Z)
  have hjbZ : 1 ≤ japaneseBracket (Z start) := RieszChaos.Proofs.pr_jb_one_le (Z start)
  have hx : ‖position (Z start)‖ ≤ japaneseBracket (Z start) := by
    have h2 : ‖position (Z start)‖ ^ 2 ≤ japaneseBracket (Z start) ^ 2 := by
      have hsq : japaneseBracket (Z start) ^ 2 = 1 + phaseNormSq (Z start) := by
        unfold japaneseBracket
        exact Real.sq_sqrt (add_nonneg zero_le_one (phaseNormSq_nonneg (Z start)))
      have hpos2 : ‖position (Z start)‖ ^ 2 = ‖(Z start).1‖ ^ 2 := rfl
      rw [hsq, hpos2]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖(Z start).2‖]
    have h1 := Real.sqrt_le_sqrt h2
    have hZ0 : 0 ≤ japaneseBracket (Z start) := by linarith
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hZ0] using h1
  have hv : ‖velocity (Z start)‖ ≤ japaneseBracket (Z start) := by
    have h2 : ‖velocity (Z start)‖ ^ 2 ≤ japaneseBracket (Z start) ^ 2 := by
      have hsq : japaneseBracket (Z start) ^ 2 = 1 + phaseNormSq (Z start) := by
        unfold japaneseBracket
        exact Real.sq_sqrt (add_nonneg zero_le_one (phaseNormSq_nonneg (Z start)))
      have hvel2 : ‖velocity (Z start)‖ ^ 2 = ‖(Z start).2‖ ^ 2 := rfl
      rw [hsq, hvel2]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖(Z start).1‖]
    have h1 := Real.sqrt_le_sqrt h2
    have hZ0 : 0 ≤ japaneseBracket (Z start) := by linarith
    simpa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hZ0] using h1
  have hCmax_le : Cmax ≤ Cmax * japaneseBracket (Z start) := by
    calc Cmax = Cmax * 1 := (mul_one _).symm
      _ ≤ Cmax * japaneseBracket (Z start) :=
          mul_le_mul_of_nonneg_left hjbZ hCmax0
  calc japaneseBracket (testedPath α χ row Φ n s N i j start t r Z)
      ≤ 1 + ‖position (testedPath α χ row Φ n s N i j start t r Z)‖ +
          ‖velocity (testedPath α χ row Φ n s N i j start t r Z)‖ := hjb
    _ ≤ 1 + (‖position (Z start)‖ + (‖velocity (Z start)‖ + Cmax)) +
          (‖velocity (Z start)‖ + Cmax) := by gcongr
    _ ≤ 1 + (japaneseBracket (Z start) + (japaneseBracket (Z start) + Cmax)) +
          (japaneseBracket (Z start) + Cmax) := by gcongr
    _ = 1 + 3 * japaneseBracket (Z start) + 2 * Cmax := by ring
    _ ≤ 5 * (1 + Cmax) * japaneseBracket (Z start) := by
        have h1 : (1 : ℝ) ≤ japaneseBracket (Z start) := hjbZ
        nlinarith [h1, hCmax0, hCmax_le]

/-- The predicted path of the left tested endpoint is the tested path. -/
lemma predictedPath_left_eq_testedPath
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T g) {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) :
    predictedPath α χ row flow.Φ n s N i j i u Z =
      testedPath α χ row flow.Φ n s N i j i n u Z := by
  simp [predictedPath, hij]

/-- The predicted path of the right tested endpoint is the tested path. -/
lemma predictedPath_right_eq_testedPath
    {α T : ℝ} {g : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (flow : IndependentVlasovFlow α T g) {n : ℕ} {s : ℝ} {N : ℕ} {i j : Fin N}
    (hij : i ≠ j) (u : ℝ) (Z : Config N) :
    predictedPath α χ row flow.Φ n s N i j j u Z =
      testedPath α χ row flow.Φ n s N i j j n u Z := by
  have hji : j ≠ i := Ne.symm hij
  simp [predictedPath, hij, hji]

end RieszChaos.ProofsB.CutBIII
