module

public import RieszChaos.ProofsB.SwiMin

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- `C_ik = 1` when `|Y| ≤ 2B` (TeX 1508). -/
theorem swi_C_eq_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (hN : 1 ≤ N) (zi zk : Phase)
    (h : ‖position zi - position zk‖ ≤
      2 * predictionRadius row N (signB row N) (velocity zi - velocity zk)) :
    switchC χ row N zi zk = 1 := by
  have hB := swi_radius_pos row hN (velocity zi - velocity zk)
  have hmin0 := swi_minimum_nonneg row N (position zi - position zk) (velocity zi - velocity zk)
  have hle := swi_minimum_le_zero row hN (position zi - position zk) (velocity zi - velocity zk)
  have h4 : ‖position zi - position zk‖ ^ 2 ≤
      4 * predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 := by
    nlinarith [norm_nonneg (position zi - position zk)]
  have hq : ‖position zi - position zk‖ ^ 2 /
      predictionRadius row N (signB row N) (velocity zi - velocity zk) ^ 2 ≤ 4 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  unfold switchC
  apply hχ.eq_one
  · linarith
  · linarith

/-- `0 ≤ C_ik`. -/
theorem swi_C_nonneg {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) : 0 ≤ switchC χ row N zi zk := by
  unfold switchC
  have hmin0 := swi_minimum_nonneg row N (position zi - position zk) (velocity zi - velocity zk)
  set r := (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
    (velocity zi - velocity zk) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  rcases le_total r 2 with h | h
  · have h1 : χ 2 ≤ χ r := hχ.antitoneOn (by simpa using hr0) (by simp) h
    rw [hχ.eq_zero 2 le_rfl] at h1
    linarith
  · rw [hχ.eq_zero r (by linarith)]

/-- `C_ik ≤ 1`. -/
theorem swi_C_le_one {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) : switchC χ row N zi zk ≤ 1 := by
  unfold switchC
  have hmin0 := swi_minimum_nonneg row N (position zi - position zk) (velocity zi - velocity zk)
  set r := (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
    (velocity zi - velocity zk) with hr
  have hr0 : 0 ≤ r := by rw [hr]; positivity
  have h1 : χ r ≤ χ 0 := hχ.antitoneOn (by simp) (by simpa using hr0) hr0
  rw [hχ.eq_one 0 le_rfl (by norm_num)] at h1
  exact h1

/-- `C_ik ≤ S_ik`: the cutoff vanishes off the support `S_ik = 1` (TeX 1505–1508). -/
theorem swi_C_le_S {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) : switchC χ row N zi zk ≤ switchS row N zi zk := by
  unfold switchS
  split_ifs with h
  · exact swi_C_le_one hχ row N zi zk
  · unfold switchC
    have hgt : (2 : ℝ) ≤ (1 / 4 : ℝ) * switchMinimum row N (position zi - position zk)
        (velocity zi - velocity zk) := by
      have := not_le.mp h
      linarith
    rw [hχ.eq_zero _ hgt]

/-- `C_ik = 0` off the support (TeX 1505–1508). -/
theorem swi_C_eq_zero_of_S {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) (N : ℕ)
    (zi zk : Phase) (hS : switchS row N zi zk = 0) : switchC χ row N zi zk = 0 := by
  have h := swi_C_le_S hχ row N zi zk
  have h0 := swi_C_nonneg hχ row N zi zk
  rw [hS] at h
  linarith

/-- The switch minimum is smooth in the relative variables `(Y, W)`. -/
theorem swi_minimum_contDiff (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => switchMinimum row N q.1 q.2) := by
  have hθ : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN (lengthScale_pos _ hN)
  have hBc : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos =>
      predictionRadius row N (signB row N) q.2) :=
    (contDiff_predictionRadius row N (signB row N) hθ).comp contDiff_snd
  have hBne : ∀ q : Pos × Pos, predictionRadius row N (signB row N) q.2 ≠ 0 :=
    fun q => (swi_radius_pos row hN q.2).ne'
  have hm : 0 < signm row N := swi_m_pos row hN
  have hY : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖q.1‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).comp contDiff_fst
  have hYW : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ⟪q.1, q.2⟫_ℝ) :=
    contDiff_fst.inner ℝ contDiff_snd
  have hW : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos => ‖q.2‖ ^ 2) :=
    (contDiff_norm_sq ℝ (n := (⊤ : ℕ∞))).comp contDiff_snd
  have hD : ContDiff ℝ (⊤ : ℕ∞) (fun q : Pos × Pos =>
      predictionRadius row N (signB row N) q.2 ^ 2 *
        (‖q.2‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) q.2 ^ 2)) :=
    (hBc.pow 2).mul ((hW.mul contDiff_const).add (hBc.pow 2))
  have hDne : ∀ q : Pos × Pos, predictionRadius row N (signB row N) q.2 ^ 2 *
      (‖q.2‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) q.2 ^ 2) ≠ 0 := by
    intro q
    have := swi_radius_pos row hN q.2
    positivity
  have heq : (fun q : Pos × Pos => switchMinimum row N q.1 q.2) = fun q : Pos × Pos =>
      ‖q.1‖ ^ 2 / predictionRadius row N (signB row N) q.2 ^ 2 -
        ⟪q.1, q.2⟫_ℝ ^ 2 * signm row N ^ 2 /
          (predictionRadius row N (signB row N) q.2 ^ 2 *
            (‖q.2‖ ^ 2 * signm row N ^ 2 + predictionRadius row N (signB row N) q.2 ^ 2)) := by
    funext q
    exact swi_minimum_formula row hN q.1 q.2
  rw [heq]
  refine ContDiff.sub (hY.div (hBc.pow 2) (fun q => pow_ne_zero 2 (hBne q))) ?_
  exact ((hYW.pow 2).mul contDiff_const).div hD hDne

/-- Composition of the switch minimum with a smooth map into `Pos × Pos`. -/
theorem swi_minimum_comp_contDiff (row : ScalesRow) {N : ℕ} (hN : 1 ≤ N)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : E → Pos × Pos}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) :
    ContDiff ℝ (⊤ : ℕ∞) (fun e : E => switchMinimum row N (g e).1 (g e).2) :=
  (swi_minimum_contDiff row hN).comp hg

/-- The switch cutoff `C_ik` is smooth (`C¹`, indeed `C^∞`) in the phase variables
`(z_i, z_k)` (TeX 1508). -/
theorem swi_C_contDiff {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) (row : ScalesRow) {N : ℕ}
    (hN : 1 ≤ N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase => switchC χ row N p.1 p.2) := by
  have hC : (fun p : Phase × Phase => switchC χ row N p.1 p.2) =
      (smoothExtend χ) ∘ (fun p : Phase × Phase =>
        (1 / 4 : ℝ) * switchMinimum row N (p.1.1 - p.2.1) (p.1.2 - p.2.2)) := by
    funext p
    unfold switchC
    simp only [Function.comp, position, velocity]
    have h0 := swi_minimum_nonneg row N (p.1.1 - p.2.1) (p.1.2 - p.2.2)
    rw [smoothExtend_eq_chi_of_nonneg hχ (by linarith)]
  have a1 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase => p.1.1) :=
    contDiff_fst.comp contDiff_fst
  have a2 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase => p.2.1) :=
    contDiff_fst.comp contDiff_snd
  have a3 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase => p.1.2) :=
    contDiff_snd.comp contDiff_fst
  have a4 : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase => p.2.2) :=
    contDiff_snd.comp contDiff_snd
  have hΦ : ContDiff ℝ (⊤ : ℕ∞) (fun p : Phase × Phase =>
      ((p.1.1 - p.2.1, p.1.2 - p.2.2) : Pos × Pos)) :=
    (a1.sub a2).prodMk (a3.sub a4)
  have hmin := swi_minimum_comp_contDiff row hN hΦ
  rw [hC]
  exact (contDiff_smoothExtend hχ).comp (contDiff_const.mul hmin)

end RieszChaos.ProofsB
