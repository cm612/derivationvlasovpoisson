module
public import Mathlib.Data.Fintype.Sets
public import RieszChaos.ProofsB.InfoData.VariantActivePure
public import RieszChaos.ProofsB.InfoData.VariantActiveScale

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Filter Set Metric CoulombCutoff
open scoped NNReal Topology Classical

/-- All local analytic data for the actual reference, at every point of
the small doubled posterior cube, from the actual active trajectory
family and uniform crossing estimate. -/
theorem w1_variant_active_posterior {M N m : ℕ} {a a' U T L R K V A c KL τ cG : ℝ}
    {W : ℕ  →  ℕ  →  ℝ} {α ρ : ℕ  →  ℝ} {χ : ℝ  →  ℝ} {B : Phase  →  ℝ} {C : ℕ  →  ℝ}
    (hM : 6  ≤  M) (hN : 2  ≤  N) (hm : 2  ≤  m) (ha' : 0 < a') (haa : a' < a)
    (hT : 0 < T) (hTU : T  ≤  U) (hL : 0 < L) (hK : 0  ≤  K) (hR : 0  ≤  R)
    (hV : 0  ≤  V) (hA : 0  ≤  A) (hc : 0 < c) (hKL : 1  ≤  KL) (hτ : 0  ≤  τ)
    (hW : ∀ j k,0  ≤  W j k)
    (hχ : VariantTailCutoff χ) (hα : 1 < α N ∧ α N  ≤  2) (hρ : 0  ≤  ρ N)
    (H : W1PerturbInput M m (Fintype.card (tbCentres (5+R) m)) a C B (fun i=>bumpAt m (tbCen (5+R) m i)))
    (P : W1VariantActiveFamily M (Fintype.card (tbCentres (5+R) m)) m a U L R K V A c KL τ W α ρ χ B (fun i=>bumpAt m (tbCen (5+R) m i)))
    {t : ℝ} (ht : t∈fixedMidTimeInterval T)
    (hEntry : ∀ η∈doubledParameterBox a' (Fintype.card (tbCentres (5+R) m)),cG*L^2*t*Real.log (N:ℝ) ≤ ∑ i∈tbCentres (5+R) m,∑ j∈tbCentres (5+R) m,
      (w1_variantEntry (variantDatumProfile (P.x η) N)
        (J_kernel (w1VariantPulledKernel (α N) (ρ N) χ (variantDatumProfile (P.x η) N) (P.Φ N η)) t) m i j)^2)
    (hsmall : let Q := w1VariantScoreCap L V τ*(w1VariantSpatialCap A*(4*Real.pi)+2+R)
      Q*Real.exp (Q*T)*t ≤ 1/2)
    (hrem : let B := w1VariantScoreCap L V τ
      let F := w1VariantSpatialCap A
      let Q := B*(F*(4*Real.pi)+2+R)
      let C₀ := (B*(1+R))^2*(F*(72*Real.pi)+2*(F*(4*Real.pi)+1)+1)
      let C4 := Real.sqrt (Real.sqrt (2*C₀^2*(F*(4*Real.pi)+2)))
      ((A+1)*tbW^2/64)^2 * (((C4*Real.exp (Q*T))^2+2*C4*(C4*Real.exp (Q*T)))*t^2)^2 ≤ (cG*L^2*t*Real.log (N:ℝ))/4)
    {e : ℝ} (he0 : 0  ≤  e)
    (hec' : e ≤ ((c*((1/2:ℝ)^3*tbW)^2*(c*tbW^2/4096)/4)/2)^2)
    (heG : e ≤ (cG*L^2*t*Real.log (N:ℝ))/16)
    (herr : ∀ (A H : Matrix (Fin (Fintype.card (tbCentres (5+R) m))) (Fin (Fintype.card (tbCentres (5+R) m))) ℝ),
      (∀ i j,|A i j-H i j| ≤ (2*KL^2)*(m:ℝ)^18/N) → matrixHSSq (A-H) ≤ e)
    (choice : FixedQChoice) :
    let D : ParameterizedLaw (Fintype.card (tbCentres (5+R) m)) := ⟨fun ξ=>variantDatumProfile (P.x ξ) N 0,
      fun n s ξ=>fixedQ choice (variantDatumProfile (P.x ξ) N) n s⟩
    let cs := c*((1/2:ℝ)^3*tbW)^2*(c*tbW^2/4096)/4
    let Cs := 9*((A+1)*tbW^2/64)/4
    PosteriorDerivativeBounds D a' N t m (7*KL^3) ∧ PosteriorDensityAssumptions D a' N t ∧
    FisherSpectralBounds D a' N t (cs/2) (Cs+cs/2) ∧
    ∀ η∈doubledParameterBox a' (Fintype.card (tbCentres (5+R) m)),(cG*L^2*t*Real.log (N:ℝ))/16 ≤ posteriorFullHSSq D a' N t η := by
  intro D cs Cs
  have hsub : fixedTimeInterval T⊆fixedTimeInterval U := Icc_subset_Icc le_rfl hTU
  have ht0 : 0 < t := (by positivity : 0 < T/2).trans_le ht.1
  have ht' : t∈fixedTimeInterval T := ⟨ht0.le,ht.2⟩
  have hsub' : ({0,t}:Set ℝ)⊆fixedTimeInterval U := by
    intro s hs
    simp only [mem_insert_iff,mem_singleton_iff] at hs
    rcases hs with rfl|rfl
    · exact hsub ⟨le_rfl,hT.le⟩
    · exact hsub ht'
  have hbox := w1_variant_smaller_box_interior haa (Fintype.card (tbCentres (5+R) m))
  have hcs : 0 < cs := by dsimp [cs]; have := tbW_pos; positivity
  have HI := w1_variant_active_pure hM hN hm ha' haa hT hTU hL hK hR hV hA hc hKL hτ hW hχ hα hρ H P ht' hEntry hsmall hrem
  have H' := w1_variant_local_posterior ha' hKL hN hcs (fun ξ=>variantDatumProfile (P.x ξ) N)
    (fun η hη s hs=>⟨(P.valid η (interior_subset (hbox hη))).positive N hN s (hsub' hs),
      ((P.valid η (interior_subset (hbox hη))).classical N hN).integrable s (hsub' hs),
      (P.valid η (interior_subset (hbox hη))).mass_one N hN s (hsub' hs)⟩)
    (fun η hη s hs=>((P.valid η (interior_subset (hbox hη))).contDiff_time N hN s (hsub' hs)).continuous)
    (fun s hs=>w1_variant_posterior_jets_restrict ha' haa (P.jets N hN s (hsub' hs)))
    HI he0 hec' (show e ≤ (cG*L^2*t*Real.log (N:ℝ)/4)/4 by linarith) herr choice
  refine ⟨H'.1,H'.2.1,H'.2.2.1,?_⟩
  intro η hη
  exact (le_of_eq (by ring : cG*L^2*t*Real.log (N:ℝ)/16=(cG*L^2*t*Real.log (N:ℝ)/4)/4)).trans (H'.2.2.2 η hη)

end RieszChaos.ProofsB
