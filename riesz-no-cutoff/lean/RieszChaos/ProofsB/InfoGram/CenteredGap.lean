module

public import RieszChaos.ProofsB.InfoGram.CenteredSchatten
public import RieszChaos.ProofsB.InfoGram.GapStable
public import RieszChaos.ProofsB.SchattenClosure

/-! # From oscillatory kernel entries to the exact transported score gap -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set Metric
open scoped InnerProductSpace RealInnerProductSpace

noncomputable def infoGram_bumpMatrix (μ : Measure Phase) [IsFiniteMeasure μ]
    (R : ℝ) (m : ℕ) (X : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    Matrix (Fin (Fintype.card {x // x ∈ tbCentres R m})) (Fin (Fintype.card {x // x ∈ tbCentres R m})) ℝ :=
  fun i j => ⟪infoGram_bumpLp μ m (tbCen R m i), X (infoGram_bumpLp μ m (tbCen R m j))⟫_ℝ

theorem infoGram_bumpMatrix_sq (μ : Measure Phase) [IsFiniteMeasure μ]
    (R : ℝ) (m : ℕ) (X : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) :
    matrixHSSq (infoGram_bumpMatrix μ R m X) =
      ∑ a ∈ tbCentres R m, ∑ b ∈ tbCentres R m,
        (⟪infoGram_bumpLp μ m a, X (infoGram_bumpLp μ m b)⟫_ℝ)^2 := by
  unfold matrixHSSq infoGram_bumpMatrix
  simp_rw [sum_tbCen]

/-- With fixed profile and frequency, the Hilbert--Schmidt remainder is
absorbed by increasing the mesh threshold, without changing the uniform
coefficient of (L^2 t\log m) in the parameter-score coordinates. -/
theorem infoGram_centered_gap {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) (h : PathLossProfile T f)
    (R F f₀ c L : ℝ) (hR : 0 ≤ R) (hF : 0 < F) (hf₀ : 0 < f₀)
    (hc : 0 < c) (hL : 0 < L)
    (hupper : ∀ q ∈ closedBall (0:Phase) (2*R+5), f 0 q ≤ F)
    (hlow : ∀ q ∈ closedBall (0:Phase) (2*R+5), f₀ ≤ f 0 q) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ t ∈ Ioc (0:ℝ) T, t ≤ 1 →
      c*L^2*t*Real.log m ≤ ∑ a ∈ tbCentres R m, ∑ b ∈ tbCentres R m, (tbEntry D m t a b)^2 →
      (c/4)*L^2*t*Real.log m ≤ matrixHSSq
        (infoGram_bumpMatrix (vlasovMeasure f 0) R m
          (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  obtain ⟨m₁,hComp⟩ := infoGram_centered_schatten h R hR F f₀ hF hf₀ hupper hlow
  obtain ⟨_,hS,_,C,hC,_,hSbound⟩ := lemma_schatten_c2 (α := 2) (by norm_num) le_rfl h.toC2 D
  let dp := F*tbW^2/64
  let A := 4*(dp*C)^2/(c*L^2)
  refine ⟨m₁+⌈Real.exp A⌉₊+1,?_⟩
  intro m hm t ht ht1 hEntry
  let μ := vlasovMeasure f 0
  let J := infoGram_bumpMatrix μ R m (-J_t D.Tfam t)
  let B := infoGram_bumpMatrix μ R m (tubeOperator D.Tfam D.Ufam TubeOperatorChoice.adjoint t)
  let Q := schattenAdjointRemainder D t
  have htI : t ∈ Icc (0:ℝ) T := ⟨ht.1.le,ht.2⟩
  have htP : t ∈ profileTimeInterval T := ⟨ht.1.le,by linarith [ht.2]⟩
  have hA : A ≤ Real.log m := by
    have hme : Real.exp A ≤ m :=
      (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈Real.exp A⌉₊ ≤ m by omega))
    rw [← Real.log_exp A]
    exact Real.log_le_log (Real.exp_pos _) hme
  have hD (a : Phase) (ha : a ∈ tbCentres R m) : 0 < tbDen μ m a := by
    have h1 := tb_bumpSq_lower h hR hf₀ hlow (show 1 ≤ m by omega)
      (tb_centres_mem_ball hR (show 1 ≤ m by omega) ha)
    have h2 : 0 < f₀*tbW^2/4096 := by have := tbW_pos; positivity
    exact h2.trans_le h1
  have hJ : c*L^2*t*Real.log m ≤ matrixHSSq J := by
    rw [infoGram_bumpMatrix_sq]
    refine hEntry.trans (Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun b hb => ?_)
    change (tbEntry D m t a b)^2 ≤
      (⟪infoGram_bumpLp μ m a,(-J_t D.Tfam t) (infoGram_bumpLp μ m b)⟫_ℝ)^2
    have hneg (x : Lp ℝ 2 μ) : (-J_t D.Tfam t) x = -(J_t D.Tfam t x) := rfl
    rw [hneg,inner_neg_right,neg_sq,infoGram_centered_entry h D htP ht.1.le m a b (hD a ha) (hD b hb)]
  have hQmat : B-J = infoGram_bumpMatrix μ R m Q := by
    ext i j
    have hadd (x : Lp ℝ 2 μ) : (-J_t D.Tfam t + schattenAdjointRemainder D t) x =
        (-J_t D.Tfam t) x + schattenAdjointRemainder D t x := rfl
    simp only [B,J,Matrix.sub_apply,infoGram_bumpMatrix,tubeOperator_adjoint_eq D t,
      hadd,inner_add_right,add_sub_cancel_left]
    rfl
  have hQ := (hS t htI).1
  have hH := hComp m (by omega) Q hQ
  have hQt : hsNorm Q hQ ≤ C*t^2 := by
    have H := hSbound t htI
    exact (le_add_of_nonneg_right (hsNorm_nonneg _ _)).trans H
  have hQsq : hsNormSq Q hQ ≤ (C*t^2)^2 := by
    rw [← hsNorm_sq Q hQ]
    exact pow_le_pow_left₀ (hsNorm_nonneg _ _) hQt 2
  have hBudget : dp^2*(C*t^2)^2 ≤ (c*L^2*t*Real.log m)/4 := by
    have ht4 : t^4 ≤ t := by
      have h₃ := pow_le_one₀ ht.1.le ht1 (n := 3)
      have h := mul_le_mul_of_nonneg_right h₃ ht.1.le
      simpa only [← pow_succ,one_mul] using h
    have hLog : 4*(dp*C)^2 ≤ Real.log m*(c*L^2) :=
      (div_le_iff₀ (by positivity)).mp hA
    have h1 := mul_le_mul_of_nonneg_right ht4 (sq_nonneg (dp*C))
    have h2 := mul_le_mul_of_nonneg_right hLog ht.1.le
    nlinarith
  have hErr : matrixHSSq (B-J) ≤ (c*L^2*t*Real.log m)/4 := by
    rw [hQmat,infoGram_bumpMatrix_sq]
    exact hH.trans ((mul_le_mul_of_nonneg_left hQsq (sq_nonneg dp)).trans hBudget)
  have H := infoGram_gap_stable B J (c*L^2*t*Real.log m) hJ hErr
  convert H using 1 <;> ring

end RieszChaos
