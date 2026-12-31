module

public import RieszChaos.ProofsB.TwoLaw.TwoLawBase
public import RieszChaos.ProofsB.M7Score.Pair.S11Assembly01

/-! Version for two laws of
`RieszChaos.ProofsB.M7Score.Pair.S11Assembly01`:
the paths and the field are those of the profile `f`, the particles are sampled
from `lawN N`, and the estimates for one particle hold for a majorant `lawD`. See `TwoLawBase`. -/

set_option autoImplicit false
set_option linter.all false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology

open RieszChaos RieszChaos.ProofsB.TwoLaw

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

lemma m7sc_integrable_cutoff_mul_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ}
    (hgoodmeas : MeasurableSet {Z : Config N | PredictionGoodRow 1 α T f χ row flow s N Z})
    (hDmeas : Measurable (fun Z : Config N =>
      derivFactor row N u (predRelPos χ row flow n s N i j u Z)))
    (hcutmeas : Measurable (fun Z : Config N =>
      1 - transEta χ row N u * switchCij χ row N i j Z))
    (hcut0 : ∀ Z : Config N, 0 ≤ 1 - transEta χ row N u * switchCij χ row N i j Z)
    (hcut1 : ∀ Z : Config N, 1 - transEta χ row N u * switchCij χ row N i j Z ≤ 1)
    (hDnn : ∀ Z : Config N,
      0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z))
    {g : Config N → ℝ} (hgmeas : Measurable g) (hg0 : ∀ Z : Config N, 0 ≤ g Z)
    (hBig : Integrable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)
      (productLaw (lawN N) s N)) :
    Integrable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw (lawN N) s N) := by
  have hgmeas' : Measurable (goodIndRow α T f χ row flow s N) := goodIndRow_measurable hgoodmeas
  have hsmall_meas : AEStronglyMeasurable (fun Z : Config N =>
      goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)))
      (productLaw (lawN N) s N) :=
    (hgmeas'.mul (hcutmeas.mul (hDmeas.mul hgmeas))).aestronglyMeasurable
  refine hBig.mono' hsmall_meas ?_
  filter_upwards with Z
  have hg := goodIndRow_mem_Icc (α := α) (T := T) (f := f) (χ := χ) (row := row)
    (flow := flow) (s := s) (N := N) Z
  have hprod : 0 ≤ derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_nonneg (hDnn Z) (hg0 Z)
  have hsmall0 : 0 ≤ goodIndRow α T f χ row flow s N Z *
      ((1 - transEta χ row N u * switchCij χ row N i j Z) *
        (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z)) :=
    mul_nonneg hg.1 (mul_nonneg (hcut0 Z) hprod)
  rw [Real.norm_eq_abs, abs_of_nonneg hsmall0]
  have hmul : (1 - transEta χ row N u * switchCij χ row N i j Z) *
      (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) ≤
      derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z :=
    mul_le_of_le_one_left hprod (hcut1 Z)
  calc goodIndRow α T f χ row flow s N Z *
        ((1 - transEta χ row N u * switchCij χ row N i j Z) *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z))
      ≤ goodIndRow α T f χ row flow s N Z *
          (derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z) :=
        mul_le_mul_of_nonneg_left hmul hg.1
    _ = goodIndRow α T f χ row flow s N Z *
          derivFactor row N u (predRelPos χ row flow n s N i j u Z) * g Z := by ring

lemma m7sc_integrable_goodTerm_add_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A) (productLaw (lawN N) s N))
    (hB : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B) (productLaw (lawN N) s N)) :
    Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z))
      (productLaw (lawN N) s N) := by
  have hEq : RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z +
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
    ring
  rw [hEq]
  exact hA.add hB

lemma m7sc_integral_goodTerm_add_gen {lawN : ℕ → ℝ → Phase → ℝ}
    {α T : ℝ} {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {n : ℕ} {s : ℝ} {N : ℕ}
    {i j : Fin N} {u : ℝ} {A B : Config N → ℝ}
    (hA : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A) (productLaw (lawN N) s N))
    (hB : Integrable (RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B) (productLaw (lawN N) s N)) :
    (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) Z
        ∂(productLaw (lawN N) s N)) =
      (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z ∂(productLaw (lawN N) s N)) +
      (∫ Z : Config N, RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z ∂(productLaw (lawN N) s N)) := by
  have hEq : RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u (fun Z => A Z + B Z) =
      fun Z => RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u A Z +
        RieszChaos.ProofsB.S11RowMigrate.goodTermRow α T f χ row flow n s N i j u B Z := by
    funext Z
    unfold RieszChaos.ProofsB.S11RowMigrate.goodTermRow
    ring
  rw [hEq]
  exact integral_add hA hB

end RieszChaos.ProofsB.S11
