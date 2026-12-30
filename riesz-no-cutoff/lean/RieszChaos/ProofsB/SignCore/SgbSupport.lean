module

public import RieszChaos.ProofsB.S4.S4Defs
public import RieszChaos.ProofsB.Sign.G1GraphMajorant
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section

open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The arguments to a mixed derivative, one labelled direction per slot.
Repeated labels are allowed. -/
def sgbMarkDirections {N m : ℕ} (labels : Fin m → Fin N)
    (dirs : Fin m → Phase) : Fin m → Config N :=
  fun a => Pi.single (labels a) (dirs a)

/-- In scaled configuration coordinates, a path ignores every mark outside
its dependence set. If a derivative tests any such mark, it vanishes. -/
theorem sgb_iteratedFDeriv_eq_zero_of_agree
    {N m : ℕ} (S : Finset (Fin N)) {P : Config N → Phase}
    (hP : ContDiff ℝ (m : ℕ∞) P)
    (hagree : ∀ W W' : Config N, (∀ l ∈ S, W l = W' l) → P W = P W')
    (W : Config N) (labels : Fin m → Fin N) (dirs : Fin m → Phase)
    {a : Fin m} (ha : labels a ∉ S) :
    iteratedFDeriv ℝ m P W (sgbMarkDirections labels dirs) = 0 := by
  let L : Config N →L[ℝ] Config N :=
    ContinuousLinearMap.pi fun l =>
      if l ∈ S then ContinuousLinearMap.proj l else 0
  have hL (l : Fin N) (X : Config N) :
      L X l = if l ∈ S then X l else 0 := by
    by_cases hl : l ∈ S <;> simp [L, hl]
  have hPL : P = P ∘ L := by
    funext X
    apply hagree
    intro l hl
    simp [hL, hl]
  have hLa : L (sgbMarkDirections labels dirs a) = 0 := by
    funext l
    rw [hL]
    by_cases hl : l ∈ S
    · have hne : l ≠ labels a := fun he => ha (he ▸ hl)
      simp [hl, sgbMarkDirections, Pi.single_eq_of_ne hne]
    · simp [hl]
  conv_lhs => rw [hPL]
  rw [L.iteratedFDeriv_comp_right hP W (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact ContinuousMultilinearMap.map_coord_zero _ a hLa

#print axioms sgb_iteratedFDeriv_eq_zero_of_agree

/-- At update zero of the actual background iteration, every mixed
derivative with an external mark vanishes. Its graph majorant is empty. -/
theorem sgb_backgroundPath_zero_external
    {N m : ℕ} (α b h : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s u : ℝ)
    (i j k : Fin N) (W : Config N) (labels : Fin m → Fin N)
    (dirs : Fin m → Phase)
    (hΦ : ContDiff ℝ (m : ℕ∞) (scaledPath b h (independentPath Φ s) u))
    {a : Fin m} (ha : labels a ≠ k) (w : Fin N → Fin N → ℝ) :
    G.GraphMajorizes (Fin N) w k (Finset.univ.image labels)
      ‖iteratedFDeriv ℝ m
        (fun X : Config N => scalePhase b h
          (backgroundPath α χ row Φ n s N i j 0 k u
            (fun l => unscalePhase b h (X l)))) W
        (sgbMarkDirections labels dirs)‖ := by
  let L : Config N →L[ℝ] Phase := ContinuousLinearMap.proj k
  change G.GraphMajorizes (Fin N) w k (Finset.univ.image labels)
    ‖iteratedFDeriv ℝ m (scaledPath b h (independentPath Φ s) u ∘ L)
      W (sgbMarkDirections labels dirs)‖
  rw [L.iteratedFDeriv_comp_right hΦ W (by simp),
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hLa : L (sgbMarkDirections labels dirs a) = 0 := by
    simp [L, sgbMarkDirections, Pi.single_eq_of_ne ha.symm]
  rw [ContinuousMultilinearMap.map_coord_zero _ a hLa, norm_zero]
  exact G.GraphMajorizes.zero le_rfl

#print axioms sgb_backgroundPath_zero_external

/-- For the final tested paths, a derivative containing the other member
of the pair vanishes at every order for which the path is smooth. -/
theorem sgb_predictedPath_partner_external
    {N m : ℕ} (α b h : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s u : ℝ)
    {i j : Fin N} (hij : i ≠ j) (side : Bool)
    (W : Config N) (labels : Fin m → Fin N) (dirs : Fin m → Phase)
    {a : Fin m} (ha : labels a = if side then i else j)
    (hP : ContDiff ℝ (m : ℕ∞)
      (fun X : Config N => scalePhase b h
        (predictedPath α χ row Φ n s N i j (if side then j else i) u
          (fun l => unscalePhase b h (X l))))) :
    iteratedFDeriv ℝ m
      (fun X : Config N => scalePhase b h
        (predictedPath α χ row Φ n s N i j (if side then j else i) u
          (fun l => unscalePhase b h (X l)))) W
      (sgbMarkDirections labels dirs) = 0 := by
  cases side
  · simp only [Bool.false_eq_true, ite_false] at ha hP ⊢
    refine sgb_iteratedFDeriv_eq_zero_of_agree (Finset.univ.erase j) hP
      (fun X X' hXX' => ?_) W labels dirs (a := a) (by simp [ha])
    congr 1
    apply predictedPath_left_omission row hij _ u
    intro l hl
    rw [hXX' l (by simp [hl])]
  · simp only [ite_true] at ha hP ⊢
    refine sgb_iteratedFDeriv_eq_zero_of_agree (Finset.univ.erase i) hP
      (fun X X' hXX' => ?_) W labels dirs (a := a) (by simp [ha])
    congr 1
    apply predictedPath_right_omission row hij _ u
    intro l hl
    rw [hXX' l (by simp [hl])]

#print axioms sgb_predictedPath_partner_external

end RieszChaos.ProofsB
