module

public import RieszChaos.ProofsB.Dense.CanonicalBlockMeasurable
public import RieszChaos.ProofsB.Dense.SparseMixtureVanishes
public import RieszChaos.ProofsB.Dense.SparseLogAtTop
public import RieszChaos.ProofsB.InfoGram.FixedMixtureMatrixError
public import RieszChaos.ProofsB.InfoGram.MixtureCost

/-! # The canonical optional mixture has a uniformly vanishing Fisher price -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter RieszChaos.Proofs
open scoped Topology

set_option maxHeartbeats 900000 in
theorem dense_canonical_sparse_mixture {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D₀ : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D₀)
    (hA : 0 ≤ A) (hR : 0 ≤ R) (hT : 0<T) {X : CbSmoothProfile→FixedDatumRaw}
    (hData : ∀ v ∈ profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v ∈ profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (B : DenseCommonFrameBounds A T X)
    {c cI Cstar t : ℝ} (hc : 0<c) (hcI : 0<cI) (hC : 0 ≤ Cstar) (ht : t ∈ Ioc 0 T) :
    let ell (j : ℕ) := Fintype.card {z // z ∈ tbCentres R (G.m j)}
    let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (u+G.perturb p))
    ∀ᶠ j in atTop,∀ (ω : (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1)),
      let P := denseCanonicalBlockLaw j .pure Y ω
      let Q := denseCanonicalBlockLaw j .mixture Y ω
      (∀ choice : FixedQChoice,PosteriorDerivativeBounds (denseCanonicalBlockLaw j choice Y ω)
        (G.a j) (G.s j) t (G.m j) Cstar) →
      ∀ η ∈ doubledParameterBox (G.a j) (ell j),
        matrixHSSq (fisherTime Q (G.a j) (G.s j) t η-fisherTime P (G.a j) (G.s j) t η)
           ≤  min ((c/2)^2) ((4*cI*t*Real.log (G.m j:ℝ))/4) := by
  intro ell Y
  let K := (2*R+5)^6
  let C := 2*Cstar^2
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have ht' : t ∈ fixedTimeInterval T := ⟨ht.1.le,ht.2⟩
  have hsmall := (tendsto_order.1 (dense_sparse_mixture_vanishes G (K*C))).2 ((c/2)^2) (by positivity)
  have hlarge := (tendsto_atTop.1 ((dense_sparse_log_atTop G ht.1).const_mul_atTop hcI)) ((c/2)^2)
  filter_upwards [hsmall,hlarge] with j hj hj' ω P Q hd η hη
  let m := G.m j
  let N := G.s j
  let a := G.a j
  have hm : 1 ≤ m := by have := G.hm j; omega
  have hN : 2 ≤ N := (G.population j).1
  have hData' (ξ : ParameterSpace (ell j)) : IsSmoothFixedDatum T (Y (infoGram_patch_block j (ω,ξ))) :=
    dense_canonical_datum_smooth (hData _ (G.stays _ (G.perturb_mem _)))
  have hp := (dense_canonical_block_positive_density (a:=a) j N hN .pure Y ω ht' (fun ξ _=>hData' ξ)).2
  have hq := (dense_canonical_block_positive_density (a:=a) j N hN .mixture Y ω ht' (fun ξ _=>hData' ξ)).2
  have hPm := (dense_canonical_block_measurable G hA hT.le X hData hInit B j N ht' .pure ω).2
  have hQm := (dense_canonical_block_measurable G hA hT.le X hData hInit B j N ht' .mixture ω).2
  have hpI := infoGram_active_fisher_integrable (G.apos j) (P.qt N t) hPm (hd .pure).2 hp
  have hqI := infoGram_active_fisher_integrable (G.apos j) (Q.qt N t) hQm (hd .mixture).2 hq
  have hW : IsPositiveProbabilityDensity fixedW := ⟨fixedW_pos,fixedW_integrable,fixedW_integral_one⟩
  have hE := infoGram_fixed_mixture_matrix_error (G.apos j) hN hC (P.qt N t) fixedW
    (hd .pure).2 hp hW hpI hqI η hη
  have hCount : (ell j:ℝ) ≤ K*(m:ℝ)^6 := by
    dsimp only [ell]
    rw [Fintype.card_coe]
    exact tb_centres_card hR hm
  have hs := infoGram_mixture_HS_bound (fisherTime Q a N t η) (fisherTime P a N t η)
    K C m N hK (by dsimp [C]; positivity) (by positivity) (by exact_mod_cast (show 0<N by omega))
    hCount hE
  refine hs.trans (le_min hj.le ?_)
  calc
    _  ≤  (c/2)^2 := hj.le
    _  ≤  cI*(t*Real.log m) := hj'
    _ = _ := by ring

end RieszChaos.ProofsB
