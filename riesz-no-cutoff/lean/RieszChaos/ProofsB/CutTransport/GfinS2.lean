module

public import RieszChaos.ProofsB.CutTransport.GfinS1
public import RieszChaos.ProofsB.CutAssembly.CutTransportDefs

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.GfsSplit

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutAssembly

/-! ## Item 2 of PART S: splitting the good part along the cut-off

For a symbol slice `b : ℝ → Phase → Pos` we use the good-part integrand of
`cutGoodPart` (with `D.a N` replaced by `b`). With `R > 0` the *ball event*
says that both predicted paths of the pair `(i,j)` lie in the open ball of
radius `R`. On this event the cut symbol and the original symbol agree near the
predicted pair, hence `cut_LT` agrees: this is proved below without any
regularity hypothesis (a derivative only sees a neighbourhood). -/

/-- The good-part integrand of `cutGoodPart` for a symbol slice `b`. -/
noncomputable def gfsGoodIntegrand (D : CutTrial) (b : ℝ → Phase → Pos) (n : ℕ) (s : ℝ)
    {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
    ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
      |cut_LT D.flow b D.χ D.row n s i j u Z|)

/-- The good part of `cutGoodPart` with the symbol `a : ℕ → ℝ → Phase → Pos` in place
of `D.a`. -/
noncomputable def gfsGoodWith (D : CutTrial) (a : ℕ → ℝ → Phase → Pos) (n : ℕ) (s : ℝ)
    (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N, gfsGoodIntegrand D (a N) n s i j u Z ∂(productLaw (D.F N) s N)

lemma gfsGoodWith_self (D : CutTrial) (n : ℕ) (s : ℝ) (N : ℕ) :
    gfsGoodWith D D.a n s N = cutGoodPart D n s N := rfl

/-- The ball event for the pair `(i, j)`: both predicted paths lie in the open ball
of radius `R` (for the sup norm on `Phase`). -/
def gfsBall (D : CutTrial) (R : ℝ) (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ)
    (Z : Config N) : Prop :=
  ‖predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z‖ < R ∧
    ‖predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z‖ < R

open Classical in
/-- The integrand of the complement of the ball event. -/
noncomputable def gfsOffIntegrand (D : CutTrial) (R : ℝ) (b : ℝ → Phase → Pos) (n : ℕ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  if gfsBall D R n s i j u Z then 0 else gfsGoodIntegrand D b n s i j u Z

/-- The off-ball part of the good part, with symbol `a` and radius `R`. -/
noncomputable def gfsOffPart (D : CutTrial) (R : ℝ) (a : ℕ → ℝ → Phase → Pos) (n : ℕ)
    (s : ℝ) (N : ℕ) : ℝ :=
  (1 / (N : ℝ)) *
    ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j),
      ∫ u in (0 : ℝ)..(signH D.row N),
        ∫ Z : Config N, gfsOffIntegrand D R (a N) n s i j u Z ∂(productLaw (D.F N) s N)

/-- Generic: two functions which agree on a neighbourhood of a point have the same
derivative there. -/
lemma gfs_fderiv_eq_of_eventually {f g : Phase × Phase → ℝ} {p : Phase × Phase}
    (v : Phase × Phase) (h : f =ᶠ[𝓝 p] g) :
    fderiv ℝ f p v = fderiv ℝ g p v := by
  rw [h.fderiv_eq]

/-- On the ball event the cut LT of two symbols that agree on the ball of radius `R`
coincide. -/
lemma gfs_cut_LT_congr_ball (D : CutTrial) {R : ℝ} {a b : ℝ → Phase → Pos}
    (hab : ∀ t : ℝ, ∀ w : Phase, ‖w‖ < R → a t w = b t w)
    (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N)
    (h : gfsBall D R n s i j u Z) :
    cut_LT D.flow a D.χ D.row n s i j u Z = cut_LT D.flow b D.χ D.row n s i j u Z := by
  unfold cut_LT
  have hU : IsOpen {q : Phase × Phase | ‖q.1‖ < R ∧ ‖q.2‖ < R} :=
    (isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
      (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const)
  have hmem : (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z,
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z) ∈
        {q : Phase × Phase | ‖q.1‖ < R ∧ ‖q.2‖ < R} := h
  have hev : (fun q : Phase × Phase =>
      ⟪a (s + u) q.1 - a (s + u) q.2,
        predictionForce D.α D.χ D.row N (position q.1 - position q.2)⟫_ℝ *
          (1 - D.χ (‖velocity q.1 - velocity q.2‖ / signW D.row N))) =ᶠ[𝓝 (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z,
      predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)]
      (fun q : Phase × Phase =>
      ⟪b (s + u) q.1 - b (s + u) q.2,
        predictionForce D.α D.χ D.row N (position q.1 - position q.2)⟫_ℝ *
          (1 - D.χ (‖velocity q.1 - velocity q.2‖ / signW D.row N))) := by
    filter_upwards [hU.mem_nhds hmem] with q hq
    rw [hab (s + u) q.1 hq.1, hab (s + u) q.2 hq.2]
  exact gfs_fderiv_eq_of_eventually _ hev

end RieszChaos.ProofsB.GfsSplit
