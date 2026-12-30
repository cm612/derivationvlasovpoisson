module

public import RieszChaos.ProofsB.Dense.LocalActiveBlock
public import RieszChaos.ProofsB.InfoGram.ActiveInitialScore
public import RieszChaos.Proofs.GoodPoints

/-! # Initial score of the canonical profile grid -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set RieszChaos.Proofs

theorem dense_canonical_initial_score {A R T : ℝ} {u : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
    {k : ℕ→ℕ} {r : ℕ→ℝ} {D : ℝ} (G : DenseLocalGridConstruction A R u V₀ k r D)
    (hA : 0≤A) (hD : 31≤D) {X : CbSmoothProfile→FixedDatumRaw}
    (hData : ∀ v∈profileOA A,IsSmoothFixedDatum T (X v))
    (hInit : ∀ v∈profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v)
    (j : ℕ) (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z //z∈tbCentres R (G.m l.1)})) :
    let ell := Fintype.card {z // z∈tbCentres R (G.m j)}
    let Y (η : ParameterSpace ell) := fixedDatumProfile (X (u+G.perturb (infoGram_patch_block j (ω,η)))) 0
    ∀ η∈doubledParameterBox (G.a j) ell,∀ i z,
      fisherScore Y (G.a j) η z i=
        bumpAt (G.m j) (tbCen R (G.m j) i) z-
          ∫ p,bumpAt (G.m j) (tbCen R (G.m j) i) p*Y η p := by
  intro ell Y η hη i z
  obtain ⟨v,_,H,h⟩ := dense_local_active_block G hA hD j ω
  let W := doubledParameterBox (G.a j) ell
  let b (l : Fin ell) := bumpAt (G.m j) (tbCen R (G.m j) l)
  let F := w1PerturbDatum 1 (densePicardBackground v) b
  have hF : ∀ ξ∈W,Y ξ=F ξ := by
    intro ξ hξ
    let q := u+G.perturb (infoGram_patch_block j (ω,ξ))
    have hq : q∈profileOA A := G.stays _ (G.perturb_mem _)
    change fixedDatumProfile (X q) 0=F ξ
    rw [(hData q hq).initial_eq,hInit q hq]
    exact (h ξ hξ).symm
  have hUniq : UniqueDiffWithinAt ℝ W η := by
    unfold W
    rw [doubled_box_eq_cube]
    exact cube_uniqueDiff 0 _ (by positivity [G.apos j]) η (by rwa [←doubled_box_eq_cube])
  have hScore := infoGram_active_initial_score H 1 η hη hUniq i z
  change fderivWithin ℝ (fun ξ=>Real.log (Y ξ z)) W η _ = _
  rw [fderivWithin_congr (fun ξ hξ=>congrArg Real.log (congrFun (hF ξ hξ) z))
    (congrArg Real.log (congrFun (hF η hη) z)),hF η hη]
  exact hScore

end RieszChaos.ProofsB
