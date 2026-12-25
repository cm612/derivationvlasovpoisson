module
public import ChaosF.Section7.Proofs.MatrixGridSelect
public import ChaosF.Section7.Proofs.ArrRepeatedSum
public import ChaosF.Section7.Proofs.ArrJoin

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

def matrixExtQuery (χ : ℝ→ℝ) (κ : ℝ) : arr_Query :=
  fun F L back Z _ A _ _ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
    ∑ i∈S,∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*
      ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k*(extA F L χ back Z i+extA F L χ back Z k)≤
        A*(L.nn*scTau L.nn^3*L.sq)

def matrixNearQuery (κ : ℝ) : arr_Query :=
  fun F L back Z _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
    ∑ i∈S,∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*
      ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k*
        ∑ l∈((S₀.erase i).erase j).erase k,(bn F L back Z S₀ i l+bn F L back Z S₀ k l)≤
        A*(L.nn*scTau L.nn^3*L.sq)

def matrixRepeatQuery (κ : ℝ) : arr_Query :=
  fun F L back Z _ A _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
    (∑ i∈S,∑ j∈(S.erase i).filter (fun j=>scRdir L.nn≤L.I.pr F.E back (Z i) (Z j)),
      Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*bn F L back Z S₀ i j*
        ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k≤A*scTau L.nn^2) ∧
    (∑ i∈S,∑ j∈S.erase i,Ww F L back Z (ypos F L back Z) κ z (Icc L.I.b L.T') i j*
      ∑ k∈(S.erase i).erase j,Tw F L back Z (Icc F.α F.θ) i k*(bn F L back Z S₀ i k+bn F L back Z S₀ j k)≤
        A*(scTau L.nn*(scTau L.nn+scTau L.nn*L.I.h/scRf L.nn)))

def matrixOldQuery (χ : ℝ→ℝ) (κ : ℝ) : arr_Query :=
  fun F L back Z Λ A c S₀ S=>matrixExtQuery χ κ F L back Z Λ A c S₀ S ∧
    matrixNearQuery κ F L back Z Λ A c S₀ S ∧ matrixRepeatQuery κ F L back Z Λ A c S₀ S

theorem matrix_ext_mono (χ : ℝ→ℝ) (κ : ℝ) {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Λ A B c c' : ℝ) (S₀ S : Finset (Fin N)) (hAB : A≤B)
    (h : matrixExtQuery χ κ F L back Z Λ A c S₀ S) :
    matrixExtQuery χ κ F L back Z Λ B c' S₀ S := by
  intro z hz
  have H := h z hz
  exact H.trans (mul_le_mul_of_nonneg_right hAB (by unfold Restart.sq scTau powScale; positivity))

theorem matrix_near_mono (κ : ℝ) {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Λ A B c c' : ℝ) (S₀ S : Finset (Fin N)) (hAB : A≤B)
    (h : matrixNearQuery κ F L back Z Λ A c S₀ S) :
    matrixNearQuery κ F L back Z Λ B c' S₀ S := by
  intro z hz
  exact (h z hz).trans (mul_le_mul_of_nonneg_right hAB (by unfold Restart.sq scTau powScale; positivity))

theorem matrix_repeat_mono (κ : ℝ) {N : ℕ} (F : Pred) (L : Restart N) (back : Bool) (Z : Config N)
    (Λ A B c c' : ℝ) (S₀ S : Finset (Fin N)) (hh : 0≤L.I.h) (hAB : A≤B)
    (h : matrixRepeatQuery κ F L back Z Λ A c S₀ S) :
    matrixRepeatQuery κ F L back Z Λ B c' S₀ S := by
  intro z hz
  have H := h z hz
  exact ⟨H.1.trans (mul_le_mul_of_nonneg_right hAB (sq_nonneg _)),
    H.2.trans (mul_le_mul_of_nonneg_right hAB (by unfold scTau scRf powScale; positivity))⟩

theorem matrix_old_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ) (χ : ℝ→ℝ)
    (hκ : 1≤κ) (ha : 0<a)
    (hext : ∀ a>0,OnArray P Bs T pad Cf cf a (matrixExtQuery χ κ))
    (hnear : ∀ a>0,OnArray P Bs T pad Cf cf a (matrixNearQuery κ)) :
    OnArray P Bs T pad Cf cf a (matrixOldQuery χ κ) := by
  have H : OnArray P Bs T pad Cf cf (a+1)
      (fun F L back Z Λ A c S₀ S=>matrixExtQuery χ κ F L back Z Λ A c S₀ S ∧
        matrixNearQuery κ F L back Z Λ A c S₀ S) := by
    refine arr_join (hext (a+1+1) (by linarith)) (hnear (a+1+1) (by linarith)) ?_
    intro N _ F L back Z Λ A B C c d S₀ S _ _ _ _ _ _ _ _ _ hA hB hE hNear
    exact ⟨matrix_ext_mono χ κ F L back Z Λ A C c _ S₀ S hA hE,
      matrix_near_mono κ F L back Z Λ B C d _ S₀ S hB hNear⟩
  have H' : OnArray P Bs T pad Cf cf (a+1) (matrixRepeatQuery κ) :=
    arr_repeated_sum P hP Bs T pad Cf cf κ (a+1) hκ (by linarith)
  refine arr_join H H' ?_
  intro N _ F L back Z Λ A B C c d S₀ S _ hh _ _ _ _ _ _ _ hA hB hEN hR
  exact ⟨matrix_ext_mono χ κ F L back Z Λ A C c _ S₀ S hA hEN.1,
    matrix_near_mono κ F L back Z Λ A C c _ S₀ S hA hEN.2,
    matrix_repeat_mono κ F L back Z Λ B C d _ S₀ S hh hB hR⟩

end ChaosF.Proofs
