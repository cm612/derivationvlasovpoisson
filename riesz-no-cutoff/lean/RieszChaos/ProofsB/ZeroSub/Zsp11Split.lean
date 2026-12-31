module

public import RieszChaos.ProofsB.ZeroSub.Zsp11Add2
public import RieszChaos.ProofsB.ZeroSub.Zsp11Int2

/-!
# zsp_11: splitting `beErr Q = beErr QT + beErr (Q - QT)`

For a `C¹` kernel `Q` and a truncation `QT` (bounded, `C¹`), with `|Q - QT| ≤ MD · F^(-1/32) F'^(-1/32)`,
the static error functional splits additively. The integrability of all pieces is supplied by the
product lemmas of `Zsp11Int2`.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

theorem zsp11_split {α : ℝ} {F : ℕ → ℝ → Phase → ℝ} {I : Set ℝ} (S : Zsp11Setting α F I)
    (hα0 : 0 < α) (hα3 : α < 3) {N : ℕ} (hN : 1 ≤ N) {s : ℝ} (hs : s ∈ I)
    {Q QT : Phase → Phase → ℝ}
    (hQT : ContDiff ℝ 1 (fun p : Phase × Phase => QT p.1 p.2))
    (hDC : ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2 - QT p.1 p.2))
    {Wt MD : ℝ} (hWt : 0 ≤ Wt) (hMD : 0 ≤ MD)
    (hQTb : ∀ z z', |QT z z'| ≤ Wt)
    (hDb : ∀ z z', |Q z z' - QT z z'| ≤
      MD * (F N s z ^ (-(1 / 32 : ℝ)) * F N s z' ^ (-(1 / 32 : ℝ)))) (Z : Config N) :
    beErr α (F N) s Q N Z =
      beErr α (F N) s QT N Z + beErr α (F N) s (fun p q => Q p q - QT p q) N Z := by
  haveI := S.prob N hN s hs
  have hpos : ∀ z, 0 < F N s z := fun z => S.pos N hN s hs z
  have hQTc : Continuous (fun p : Phase × Phase => QT p.1 p.2) := hQT.continuous
  have hDcont : Continuous (fun p : Phase × Phase => Q p.1 p.2 - QT p.1 p.2) := hDC.continuous
  have hAi : Integrable (fun p : Phase × Phase =>
      QT p.1 p.2 * linearisedKernel α (F N) s p.1 p.2)
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    zsp11_mul_lin_int S hα0 hα3 (q1 := 0) (q2 := 0) (M := Wt) (le_refl _) (by norm_num)
      (le_refl _) (by norm_num) hWt N hN s hs QT hQTc.measurable
      (fun z z' => by simpa using hQTb z z')
  have hBi : Integrable (fun p : Phase × Phase =>
      (Q p.1 p.2 - QT p.1 p.2) * linearisedKernel α (F N) s p.1 p.2)
      ((vlasovMeasure (F N) s).prod (vlasovMeasure (F N) s)) :=
    zsp11_mul_lin_int S hα0 hα3 (q1 := 1 / 32) (q2 := 1 / 32) (M := MD) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) hMD N hN s hs (fun z z' => Q z z' - QT z z')
      hDcont.measurable hDb
  have hAr : ∀ j k : Fin N, Integrable
      (fun w : Phase => QT (Z j) w * linearisedKernel α (F N) s w (Z k)) (vlasovMeasure (F N) s) :=
    fun j k => zsp11_row_lin_int S hα0 hα3 (q := 0) (M := Wt) (le_refl _) (by norm_num) hWt N hN
      s hs (Z k) (fun w => QT (Z j) w)
      (hQTc.comp (continuous_const.prodMk continuous_id)).measurable
      (fun w => by simpa using hQTb (Z j) w)
  have hBr : ∀ j k : Fin N, Integrable
      (fun w : Phase => (Q (Z j) w - QT (Z j) w) * linearisedKernel α (F N) s w (Z k))
      (vlasovMeasure (F N) s) :=
    fun j k => zsp11_row_lin_int S hα0 hα3 (q := 1 / 32) (M := MD * F N s (Z j) ^ (-(1 / 32 : ℝ)))
      (by norm_num) (by norm_num) (mul_nonneg hMD (Real.rpow_nonneg (hpos _).le _)) N hN s hs
      (Z k) (fun w => Q (Z j) w - QT (Z j) w)
      (hDcont.comp (continuous_const.prodMk continuous_id)).measurable
      (fun w => by rw [mul_assoc]; exact hDb (Z j) w)
  have h := zsp11_beErr_add (F := F) (N := N) (s := s) (A := QT)
    (B := fun p q => Q p q - QT p q) hQT hDC hAi hBi Z hAr hBr
  have hQeq : (fun p q => QT p q + (Q p q - QT p q)) = Q := by
    funext p q
    ring
  exact (congrArg (fun R : Phase → Phase → ℝ => beErr α (F N) s R N Z) hQeq.symm).trans h

end RieszChaos.ProofsB
